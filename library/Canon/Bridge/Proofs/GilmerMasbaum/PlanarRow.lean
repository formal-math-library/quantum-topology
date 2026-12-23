/-
Planar pieces in smaller coordinate copies of space.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.PlanarMatchings
import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.LoopThreading

/-!
# Planar rows in any three-manifold

A link that is planar over coordinates of space along the straight lines of a row is a planar row.
Smaller coordinates, cut out by products of increasing maps of the line, see the preimage of the
set; what is exchanged over them changes the set only there.

## Main definitions

* `Canon.Skein.BoxAlgebra.AgreesOff`
* `Canon.Skein.BoxAlgebra.IsSubChart`
* `Canon.Skein.BoxAlgebra.CarriesMatching`

## Main results

* `Canon.Skein.BoxAlgebra.IsPlanarOver.glue`
* `Canon.Skein.BoxAlgebra.exists_isSubChart`
* `Canon.Skein.BoxAlgebra.carriesMatching_of_holdsInBox`
-/

noncomputable section

open Set Function Filter Bundle Topology
open scoped Manifold ContDiff

namespace Canon.Skein.BoxAlgebra

open LineKink (Space framed)
open Encircling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {φ ψ : Space → M} {L L' L₀ : FramedLink I M}
  {S S' : Set (ℝ × ℝ)} {P : ℝ × ℝ → ℝ × ℝ} {N : ℕ} {x : Fin N → ℝ} {D : PlanarMatching N N}
  {c : ℕ} {T : Set (ℝ × ℝ)}

/-- The links have the same framed points outside the coordinates. -/
def AgreesOff (φ : Space → M) (L L' : FramedLink I M) : Prop :=
  {z ∈ L.support | z.proj ∉ range φ} = {z ∈ L'.support | z.proj ∉ range φ}

/-- The link agrees with the straight link `L₀` outside the coordinates and is planar over them
along a flat tangle of the matching with `c` circles continued by straight tails. -/
def CarriesMatching (φ : Space → M) (L₀ : FramedLink I M) (x : Fin N → ℝ) (D : PlanarMatching N N)
    (c : ℕ) (L : FramedLink I M) : Prop :=
  ∃ T, IsPlanarTangle x x (-1) 1 T D c ∧ (∀ z ∈ T, |z.1| < 1) ∧
    IsPlanarOver φ L (T ∪ rowTails x) ∧ AgreesOff φ L L₀

/-- The second coordinates are the first read in an injective map of the plane, with the same
heights. -/
structure IsSubChart (φ ψ : Space → M) (P : ℝ × ℝ → ℝ × ℝ) : Prop where
  injective : Injective P
  contDiff : ContDiff ℝ ∞ P
  eq : ψ = φ ∘ verticalShear P (fun _ => 0) 1

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
lemma injective_flatPt : Injective flatPt := fun v w h => by
  simpa using congrArg Canon.planeProj h

/-- A product of two smooth maps of the line with positive derivatives cuts out smaller
coordinates. -/
theorem exists_isSubChart (hφ : IsPositiveEmbedding o φ) {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hf' : ∀ t, 0 < deriv f t) (hg' : ∀ t, 0 < deriv g t) :
    ∃ ψ : Space → M, IsPositiveEmbedding o ψ ∧ IsSubChart φ ψ (Prod.map f g) := by
  have hP : ContDiff ℝ ∞ (Prod.map f g) := hf.prodMap hg
  have hd : ∀ z v, fderiv ℝ (Prod.map f g) z v = (deriv f z.1 * v.1, deriv g z.2 * v.2) := by
    intro z v
    rw [(((hf.differentiable (by simp)).differentiableAt.hasFDerivAt).prodMap z
      ((hg.differentiable (by simp)).differentiableAt.hasFDerivAt)).fderiv]
    simp [Prod.map, fderiv_eq_smul_deriv, mul_comm]
  have hinj : Injective (Prod.map f g) :=
    (strictMono_of_deriv_pos hf').injective.prodMap (strictMono_of_deriv_pos hg').injective
  refine ⟨_, hφ.comp_of_det_pos (contDiff_verticalShear hP contDiff_const) (fun a b e => ?_)
    (fun q => ?_), hinj, hP, rfl⟩
  · have h1 := hinj (show Prod.map f g (Canon.planeProj a) = Prod.map f g (Canon.planeProj b) by
      simpa using congrArg Canon.planeProj e)
    have h2 : a 2 = b 2 := by simpa [verticalShear] using congrArg (fun q : Space => q 2) e
    ext k
    fin_cases k
    exacts [congrArg Prod.fst h1, congrArg Prod.snd h1, h2]
  · simp only [fderiv_verticalShear_apply hP contDiff_const, Matrix.det_fin_three]
    simp [hd, Canon.planeProj, mul_pos (hf' (q 0)) (hg' (q 1))]

namespace IsSubChart

variable (hψ : IsSubChart φ ψ P)
include hψ

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [ChartedSpace H M] [TopologicalSpace M] in
lemma flatPt_eq (u : ℝ × ℝ) : ψ (flatPt u) = φ (flatPt (P u)) := by
  rw [hψ.eq, comp_apply]
  congr 1
  ext i; fin_cases i <;> simp [verticalShear, flatPt, graphPt, Canon.planeProj]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [ChartedSpace H M] [TopologicalSpace M] in
lemma range_subset : range ψ ⊆ range φ := hψ.eq ▸ range_comp_subset_range _ _

/-- The two coordinates frame a flat point alike. -/
lemma framed_flatPt (hφ : IsPositiveEmbedding o φ) (u : ℝ × ℝ) :
    framed I ψ (flatPt u, vertical) = framed I φ (flatPt (P u), vertical) := by
  have hsm : ContDiff ℝ ∞ (verticalShear P (fun _ => 0) 1) :=
    contDiff_verticalShear hψ.contDiff contDiff_const
  have hpt : verticalShear P (fun _ => 0) 1 (flatPt u) = flatPt (P u) := by
    ext i; fin_cases i <;> simp [verticalShear, flatPt, graphPt, Canon.planeProj]
  have hvec : fderiv ℝ (verticalShear P (fun _ => 0) 1) (flatPt u) vertical = vertical := by
    rw [fderiv_verticalShear_apply hψ.contDiff contDiff_const,
      show Canon.planeProj (vertical : Space) = 0 by simp [Canon.planeProj, vertical, Prod.ext_iff]]
    ext i; fin_cases i <;> simp [vertical]
  rw [framed, hψ.eq, tangentMap_comp_at _ (hφ.2.1.mdifferentiableAt (by simp))
    (hsm.contMDiff.mdifferentiableAt (n := ∞) (by simp))]
  refine congrArg (tangentMap (𝓡 3) I φ) (TotalSpace.ext hpt (heq_of_eq ?_))
  exact (DFunLike.congr_fun (Closure.differential_eq_fderiv _ _) _).trans hvec

lemma mem_range_iff (hφ : IsPositiveEmbedding o φ) {w : ℝ × ℝ} :
    φ (flatPt w) ∈ range ψ ↔ w ∈ range P := by
  constructor
  · rintro ⟨q, hq⟩
    rw [hψ.eq] at hq
    exact ⟨Canon.planeProj q, by
      simpa using congrArg Canon.planeProj (hφ.1.injective hq)⟩
  · rintro ⟨u, rfl⟩
    exact ⟨_, hψ.flatPt_eq u⟩

/-- Smaller coordinates see the preimage. -/
lemma isPlanarOver (hφ : IsPositiveEmbedding o φ) (h : IsPlanarOver φ L S) :
    IsPlanarOver ψ L (P ⁻¹' S) := by
  rw [IsPlanarOver]
  ext z
  constructor
  · rintro ⟨hz, hr⟩
    obtain ⟨q, hq, rfl⟩ := h.subset ⟨hz, hψ.range_subset hr⟩
    obtain ⟨w, hw, rfl⟩ := mem_planarLift_iff.1 hq
    obtain ⟨u, rfl⟩ := (hψ.mem_range_iff hφ).1 hr
    exact ⟨_, mem_planarLift_iff.2 ⟨u, hw, rfl⟩, hψ.framed_flatPt hφ u⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨u, hu, rfl⟩ := mem_planarLift_iff.1 hq
    exact ⟨hψ.framed_flatPt hφ u ▸ (h.superset
      (mem_image_of_mem _ (mem_planarLift_iff.2 ⟨_, hu, rfl⟩))).1, mem_range_self _⟩

omit [FiniteDimensional ℝ E] in
lemma agreesOff (h : AgreesOff ψ L L') : AgreesOff φ L L' := by
  have key : ∀ K : FramedLink I M, {z ∈ K.support | z.proj ∉ range φ} =
      {z ∈ {z ∈ K.support | z.proj ∉ range ψ} | z.proj ∉ range φ} := fun K => by
    ext z
    exact ⟨fun hz => ⟨⟨hz.1, fun hr => hz.2 (hψ.range_subset hr)⟩, hz.2⟩,
      fun hz => ⟨hz.1.1, hz.2⟩⟩
  rw [AgreesOff, key L, key L', h]

/-- What is exchanged over smaller coordinates changes the set only there. -/
theorem glue (hφ : IsPositiveEmbedding o φ) (h : IsPlanarOver φ L S) (h' : IsPlanarOver ψ L' S')
    (hout : AgreesOff ψ L' L) : IsPlanarOver φ L' ((S \ range P) ∪ P '' S') := by
  rw [IsPlanarOver]
  ext z
  constructor
  · rintro ⟨hz, hr⟩
    by_cases hr' : z.proj ∈ range ψ
    · obtain ⟨q, hq, rfl⟩ := h'.subset ⟨hz, hr'⟩
      obtain ⟨u, hu, rfl⟩ := mem_planarLift_iff.1 hq
      exact ⟨_, mem_planarLift_iff.2 ⟨P u, .inr (mem_image_of_mem P hu), rfl⟩,
        (hψ.framed_flatPt hφ u).symm⟩
    · obtain ⟨q, hq, rfl⟩ := h.subset ⟨(hout.subset ⟨hz, hr'⟩).1, hr⟩
      obtain ⟨w, hw, rfl⟩ := mem_planarLift_iff.1 hq
      exact mem_image_of_mem _ (mem_planarLift_iff.2
        ⟨w, .inl ⟨hw, fun hm => hr' ((hψ.mem_range_iff hφ).2 hm)⟩, rfl⟩)
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨w, hw, rfl⟩ := mem_planarLift_iff.1 hq
    refine ⟨?_, mem_range_self _⟩
    rcases hw with ⟨hw, hn⟩ | ⟨u, hu, rfl⟩
    · exact (hout.superset ⟨(h.superset
        (mem_image_of_mem _ (mem_planarLift_iff.2 ⟨w, hw, rfl⟩))).1,
        fun hr => hn ((hψ.mem_range_iff hφ).1 hr)⟩).1
    · rw [← hψ.framed_flatPt hφ u]
      exact (h'.superset (mem_image_of_mem _ (mem_planarLift_iff.2 ⟨u, hu, rfl⟩))).1

end IsSubChart

/-- The framed points of a link outside the box of coordinates. -/
def offBox (φ : Space → M) (L : FramedLink I M) : Set (TangentBundle I M) :=
  {z ∈ L.support | z.proj ∉ φ '' modelBox}

omit [FiniteDimensional ℝ E] in
/-- A planar link holds the lift in the box. -/
lemma IsPlanarOver.holdsInBox (hφ : Injective φ) (h : IsPlanarOver φ L S) :
    HoldsInBox φ (offBox φ L) (planarLift S) L := by
  refine ⟨disjoint_left.2 fun y ⟨z, hz, e⟩ hb => hz.2 (e ▸ hb), ?_⟩
  refine Subset.antisymm (fun z hz => ?_) ?_
  · by_cases hb : z.proj ∈ φ '' modelBox
    · obtain ⟨q', hq', e⟩ := hb
      obtain ⟨q, hq, rfl⟩ := h.subset ⟨hz, e ▸ mem_range_self q'⟩
      exact .inr ⟨q, ⟨hq, (show q' = q.1 from hφ e) ▸ hq'⟩, rfl⟩
    · exact .inl ⟨hz, hb⟩
  · rintro z (hz | ⟨q, hq, rfl⟩)
    · exact hz.1
    · exact (h.superset (mem_image_of_mem _ hq.1)).1

omit [FiniteDimensional ℝ E] in
/-- A link that holds a flat tangle in the box of a planar row carries its matching. -/
theorem carriesMatching_of_holdsInBox (hφ : Injective φ) (h₀ : IsPlanarOver φ L₀ (rowLines x))
    (hT : IsPlanarTangle x x (-1) 1 T D c) (hT1 : ∀ z ∈ T, |z.1| < 1) (hx : ∀ i, |x i| < 1)
    (hL : HoldsInBox φ (offBox φ L₀) (planarLift T) L) : CarriesMatching φ L₀ x D c L := by
  refine ⟨T, hT, hT1, ?_, ?_⟩
  · rw [IsPlanarOver]
    ext z
    constructor
    · rintro ⟨hz, hr⟩
      rcases hL.2.subset hz with ⟨hz, hb⟩ | ⟨q, hq, rfl⟩
      · obtain ⟨q, hq, rfl⟩ := h₀.subset ⟨hz, hr⟩
        obtain ⟨w, ⟨i, hi⟩, rfl⟩ := mem_planarLift_iff.1 hq
        refine mem_image_of_mem _ (mem_planarLift_iff.2 ⟨w, .inr ⟨?_, i, hi⟩, rfl⟩)
        exact not_lt.1 fun h1 => hb (mem_image_of_mem _ (flatPt_mem_modelBox.2 ⟨hi ▸ hx i, h1⟩))
      · exact mem_image_of_mem _ ⟨.inl hq.1.1, hq.1.2⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨w, hw, rfl⟩ := mem_planarLift_iff.1 hq
      refine ⟨?_, mem_range_self _⟩
      by_cases h1 : 1 ≤ |w.2|
      · obtain ⟨h1, i, hi⟩ : w ∈ rowTails x :=
          hw.elim (fun h => mem_rowTails_of_one_le hT h h1) id
        refine hL.2.superset (.inl ⟨(h₀.superset (mem_image_of_mem _
          (mem_planarLift_iff.2 ⟨w, ⟨i, hi⟩, rfl⟩))).1, ?_⟩)
        rintro ⟨p, hp, ep⟩
        exact (flatPt_mem_modelBox.1 ((show p = flatPt w from hφ ep) ▸ hp)).2.not_ge h1
      · have hwT : w ∈ T := hw.resolve_right fun h => h1 h.1
        exact hL.framed_mem (mem_planarLift_iff.2 ⟨w, hwT, rfl⟩)
          (flatPt_mem_modelBox_iff.2 ⟨hT1 w hwT, not_le.1 h1⟩)
  · ext z
    constructor
    · rintro ⟨hz, hr⟩
      rcases hL.2.subset hz with hz | ⟨q, -, rfl⟩
      · exact ⟨hz.1, hr⟩
      · exact absurd (mem_range_self _) hr
    · exact fun hz => ⟨hL.2.superset (.inl ⟨hz.1, fun hb => hz.2 (image_subset_range _ _ hb)⟩), hz.2⟩

end Canon.Skein.BoxAlgebra

end
