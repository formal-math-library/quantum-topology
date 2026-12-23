/-
A box with meridians inside planar pieces of links.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.PlanarRow
import Canon.Bridge.Proofs.GilmerMasbaum.PlanarRelations
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.Expansion
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.ClosureTest
import Canon.Other.Proofs.Lemmas.Skein.PointRemoval.Move

/-!
# A box with meridians inside planar pieces of links

A row of strands with meridians, weighted by a polynomial that every loop value of the row
divides, reduces to split tangles.  Closures of the row in a ball beside a link whose class
is not zero read off the coefficients: the value of the polynomial times the inverse of the matrix
of the closed matchings.  So links that are planar over coordinates except for meridians round the row of a
smaller box in them satisfy every relation of the Temperley-Lieb category that this element of
the box gives.

## Main results

* `Canon.Skein.Encircling.Reduces.sum_coef_eq_of_mk_ne_zero`
* `Canon.Skein.BoxAlgebra.sum_coeff_smul_mk_eq_of_box`
-/

noncomputable section

open Set Function Module Bundle CategoryTheory
open scoped Manifold ContDiff

namespace Canon.Skein

open LineKink (Space framed)

variable {K : Type*} [Field K] {A : Kˣ}

namespace Encircling

open PlanarMatching (rowMap loopCount)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : ManifoldOrientation I M} {φ₀ : Space → M} {N : ℕ} {y : Fin N → ℝ} {q : Polynomial K}
  {ι : Type} [Fintype ι] {coef : ι → K} {T : ι → SplitTangle y}

/-- Closures of the row in a ball beside a link test the coefficients of a reduction on its
class. -/
theorem Reduces.sum_coef_mul_pow_smul_eq (hE : finrank ℝ E = 3)
    (hφ₀ : IsPositiveEmbedding o φ₀) {K₀ : FramedLink I M}
    (hK₀ : Disjoint K₀.image (range φ₀)) (hy : StrictMono y) (hys : ∀ i, |y i| < 1 / 16)
    (h : Reduces o A y q coef T) (a b : PlanarMatching 0 N) :
    (∑ i, coef i * (-((A : K) ^ 2 + (↑A⁻¹ : K) ^ 2)) ^ ((T i).circles +
        Gluing.loops (rowMap a) (rowMap (T i).lowerMatching) +
        Gluing.loops (rowMap (T i).upperMatching) (rowMap b))) • SkeinModule.mk o K A K₀ =
      (q.eval (-((A : K) ^ 2 + (↑A⁻¹ : K) ^ 2)) *
        TL.gramMatrix (-((A : K) ^ 2 + (↑A⁻¹ : K) ^ 2)) N a b) • SkeinModule.mk o K A K₀ := by
  classical
  set δ : K := -((A : K) ^ 2 + (↑A⁻¹ : K) ^ 2)
  obtain ⟨φ, L, τ, hφ, hL⟩ := exists_closure_links (K := K) (A := A) (o := standardOrientation 3)
    (φ₀ := fun p : Space => p) Closure.isPositiveEmbedding_identity hy hys a b
  have ho := hφ₀.isOrientationPreserving
  have hF : IsPositiveEmbedding o (φ₀ ∘ φ) := hφ.comp hφ₀.2.1 hφ₀.1.injective ho
  let X : ℕ → FramedLink I M := fun j => ((L j).map hφ₀.2.1 hφ₀.1.injective ho.injective_mfderiv).union
    K₀ ((L j).disjoint_image_map hφ₀.2.1 hφ₀.1.injective ho.injective_mfderiv hK₀)
  set C : Set (TangentBundle I M) :=
    framed I (φ₀ ∘ φ) '' planarLift (closureSet y (1 / 6) a b)
  have hframed : ∀ Q : Set (Space × Space),
      tangentMap (𝓡 3) I φ₀ '' (framed (𝓡 3) φ '' Q) = framed I (φ₀ ∘ φ) '' Q := fun Q => by
    rw [image_image]
    exact image_congr fun p _ => (tangentMap_comp_at _ (hφ₀.2.1.mdifferentiableAt (by simp))
      (hφ.2.1.mdifferentiableAt (by simp))).symm
  have hKout : ∀ z ∈ K₀.support, z.proj ∉ range (φ₀ ∘ φ) := fun z hz hr =>
    Set.disjoint_left.1 hK₀ (mem_image_of_mem _ hz) (range_comp_subset_range φ φ₀ hr)
  have hbox : ∀ j, HoldsInBox (φ₀ ∘ φ) (C ∪ K₀.support) (loopedRow y (τ j)) (X j) := fun j => by
    obtain ⟨-, -, ⟨hd, hs⟩, -⟩ := hL j
    refine ⟨?_, ?_⟩
    · rw [image_union, disjoint_union_left]
      refine ⟨Set.disjoint_left.2 ?_, Set.disjoint_left.2 ?_⟩
      · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ ⟨v, hv, e⟩
        exact Set.disjoint_left.1 hd ⟨_, mem_image_of_mem _ hp, rfl⟩
          ⟨v, hv, hφ₀.1.injective e⟩
      · rintro _ ⟨z, hz, rfl⟩ hm
        exact hKout z hz (image_subset_range _ _ hm)
    · rw [FramedLink.support_union, FramedLink.support_map, hs, image_union, hframed, hframed,
        union_right_comm]
  have hval : ∀ j, SkeinModule.mk o K A (X j) =
      δ ^ (j + Gluing.loops (rowMap a) (rowMap b)) • SkeinModule.mk o K A K₀ := fun j => by
    rw [← SkeinModule.unionMap_mk hφ₀.2.1 hφ₀.1.injective ho K₀ hK₀, (hL j).2.2.2, map_smul,
      SkeinModule.unionMap_mk]
    refine congrArg (_ • ·) (SkeinModule.mk_eq_mk_of_isIsotopic
      (FramedLink.isIsotopic_of_support_eq ?_))
    rw [FramedLink.support_union, FramedLink.support_map]
    simp [FramedLink.support, FramedLink.emptyLink]
  obtain ⟨L', hL', hsum⟩ := h (φ₀ ∘ φ) hF _ X τ fun j _ => ⟨(hL j).1, (hL j).2.1, hbox j⟩
  have hred : ∀ i, SkeinModule.mk o K A (L' i) = δ ^ ((T i).circles +
      Gluing.loops (rowMap a) (rowMap (T i).lowerMatching) +
      Gluing.loops (rowMap (T i).upperMatching) (rowMap b)) • SkeinModule.mk o K A K₀ := fun i => by
    obtain ⟨D, hD⟩ := exists_isPlanarTangle_closed hy a b (T i)
    obtain ⟨Kp, O, hTeq, -, hO, -, -, hOO⟩ := hD.exists_pieces
    rw [iUnion_of_empty Kp, empty_union] at hTeq
    have hsup : (L' i).support = K₀.support ∪ framed I (φ₀ ∘ φ) ''
        planarLift (closureSet y (1 / 6) a b ∪ ((T i).lower ∪ (T i).upper)) := by
      rw [(hL' i).2, union_right_comm, ← image_union, SplitTangle.framedPoints,
        union_inBox_planarLift (fun p hp => ((T i).abs_fst_le p hp).trans_lt (by norm_num))
          fun p hp hp2 => mem_closureSet_of_le_abs a b (T i) hp hp2, union_comm]
    have hP : BoxAlgebra.IsPlanarOver (φ₀ ∘ φ) (L' i)
        (∅ ∪ ⋃ j ∈ (Finset.univ : Finset _), O j) := by
      rw [show (∅ ∪ ⋃ j ∈ (Finset.univ : Finset _), O j) =
          closureSet y (1 / 6) a b ∪ ((T i).lower ∪ (T i).upper) by rw [hTeq]; simp,
        BoxAlgebra.IsPlanarOver, hsup]
      ext z
      refine ⟨fun hz => hz.1.resolve_left fun hm => hKout z hm hz.2, ?_⟩
      rintro ⟨p, hp, rfl⟩
      exact ⟨.inr (mem_image_of_mem _ hp), mem_range_self _⟩
    obtain ⟨L₀, h₀, hout, hmk⟩ := hP.exists_removeCircles (R := K) (A := A) hE hF isClosed_empty
      (fun w hw => hw.elim) (fun j => ⟨(hO j).1, (hO j).2.1⟩) (fun j => disjoint_empty _) hOO
    rw [hmk, Finset.card_univ, Fintype.card_fin]
    refine congrArg (_ • ·) (SkeinModule.mk_eq_mk_of_isIsotopic
      (FramedLink.isIsotopic_of_support_eq ?_))
    refine subset_antisymm (fun z hz => ?_) fun z hz => ?_
    · have hr : z.proj ∉ range (φ₀ ∘ φ) := fun hr => by
        obtain ⟨p, hp, -⟩ := h₀.subset ⟨hz, hr⟩
        exact hp.1
      refine (hsup.subset (hout.subset ⟨hz, hr⟩).1).resolve_right ?_
      rintro ⟨p, -, rfl⟩
      exact hr (mem_range_self _)
    · exact (hout.superset ⟨hsup.superset (.inl hz), hKout z hz⟩).1
  simp only [hval, hred, smul_smul, ← Finset.sum_smul] at hsum
  refine hsum.symm.trans (congrArg (· • _) ?_)
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_add, TL.gramMatrix, Matrix.of_apply]
  ring

/-- The coefficients of a reduction sum, by the matchings below and above, to the value of the
polynomial times the inverse matrix of the closed matchings, unless every class is zero. -/
theorem Reduces.sum_coef_eq_of_mk_ne_zero (hE : finrank ℝ E = 3)
    (hφ : IsPositiveEmbedding o φ₀) (hy : StrictMono y) (hys : ∀ i, |y i| < 1 / 16)
    (hdet : IsUnit (TL.gramMatrix (-((A : K) ^ 2 + (↑A⁻¹ : K) ^ 2)) N).det)
    (h : Reduces o A y q coef T) {K₀ : FramedLink I M} (h₀ : SkeinModule.mk o K A K₀ ≠ 0)
    (m m' : PlanarMatching 0 N) :
    ∑ i ∈ Finset.univ.filter (fun i => (T i).lowerMatching = m ∧ (T i).upperMatching = m'),
        coef i * (-((A : K) ^ 2 + (↑A⁻¹ : K) ^ 2)) ^ (T i).circles =
      q.eval (-((A : K) ^ 2 + (↑A⁻¹ : K) ^ 2)) *
        (TL.gramMatrix (-((A : K) ^ 2 + (↑A⁻¹ : K) ^ 2)) N)⁻¹ m m' := by
  classical
  obtain ⟨w, -, hw⟩ := exists_mem_notMem_of_null MeasureTheory.volume isOpen_univ univ_nonempty
    (hφ.measure_preimage_image_eq_zero K₀)
  obtain ⟨ψ, hψ, -, hψr⟩ := exists_isPositiveEmbedding_centred
    (by simp) (standardOrientation 3) ((K₀.isCompact_image.isClosed.preimage
      hφ.2.1.continuous).isOpen_compl) hw
  have hd : Disjoint K₀.image (range (φ₀ ∘ ψ)) := Set.disjoint_left.2 fun x hx ⟨p, hp⟩ =>
    hψr (mem_range_self p) (show φ₀ (ψ p) ∈ K₀.image from (show φ₀ (ψ p) = x from hp) ▸ hx)
  have hF := hψ.comp hφ.2.1 hφ.1.injective hφ.isOrientationPreserving
  set δ : K := -((A : K) ^ 2 + (↑A⁻¹ : K) ^ 2)
  set G := TL.gramMatrix δ N with hG
  set X : Matrix (PlanarMatching 0 N) (PlanarMatching 0 N) K := Matrix.of fun m m' =>
    ∑ i ∈ Finset.univ.filter (fun i => (T i).lowerMatching = m ∧ (T i).upperMatching = m'),
      coef i * δ ^ (T i).circles
  have hGXG : G * X * G = q.eval δ • G := by
    refine Matrix.ext fun a b => ?_
    rw [Matrix.smul_apply, smul_eq_mul]
    refine Eq.trans ?_ (smul_left_injective K h₀
      (h.sum_coef_mul_pow_smul_eq hE hF hd hy hys a b))
    rw [← Finset.sum_fiberwise Finset.univ (fun i => (T i).upperMatching), Matrix.mul_apply]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul, ← Finset.sum_fiberwise
      (Finset.univ.filter fun i => (T i).upperMatching = m') (fun i => (T i).lowerMatching)]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [X, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul, Finset.filter_filter]
    refine Finset.sum_congr (Finset.filter_congr fun i _ => by rw [and_comm]) fun i hi => ?_
    obtain ⟨e', e⟩ := (Finset.mem_filter.1 hi).2
    simp only [hG, TL.gramMatrix, Matrix.of_apply, ← e, ← e', pow_add]
    ring
  have hX : X = q.eval δ • G⁻¹ := by
    have h' := congrArg (fun Z => G⁻¹ * Z * G⁻¹) hGXG
    simp only [Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_nonsing_inv G hdet,
      Matrix.mul_one] at h'
    rwa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul G hdet, Matrix.one_mul] at h'
  simpa only [X, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul] using congrFun₂ hX m m'

end Encircling

namespace BoxAlgebra

open Encircling TL
open TailEnds (stripTails)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : ManifoldOrientation I M} {φ ψ : Space → M} {G : ℝ × ℝ → ℝ × ℝ} {δ : K}
  {m n N : ℕ} {x : Fin m → ℝ} {x' : Fin n → ℝ} {y : Fin N → ℝ}

omit [T2Space M] in
/-- What a split tangle in the smaller box adds to a planar set around the box makes a planar set
over the larger coordinates. -/
lemma IsSubChart.framed_image_splitTangle (hψ : IsSubChart φ ψ G)
    (hφ : IsPositiveEmbedding o φ) {S : Set (ℝ × ℝ)}
    (hend : ∀ r, G (y r, -1) ∈ S ∧ G (y r, 1) ∈ S) (T : SplitTangle y) :
    framed I φ '' planarLift S ∪ framed I ψ '' inBox T.framedPoints =
      framed I φ '' planarLift (S ∪ G '' (T.lower ∪ T.upper)) := by
  refine subset_antisymm (union_subset ?_ ?_) ?_
  · exact image_mono fun q hq => ⟨.inl hq.1, hq.2⟩
  · rintro _ ⟨q, ⟨hq, -⟩, rfl⟩
    obtain ⟨u, hu, rfl⟩ := mem_planarLift_iff.1 hq
    exact ⟨_, mem_planarLift_iff.2 ⟨_, .inr (mem_image_of_mem G hu), rfl⟩,
      (hψ.framed_flatPt hφ u).symm⟩
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨w, hw | ⟨u, hu, rfl⟩, rfl⟩ := mem_planarLift_iff.1 hq
    · exact .inl (mem_image_of_mem _ (mem_planarLift_iff.2 ⟨w, hw, rfl⟩))
    by_cases h : |u.2| < 1
    · refine .inr ⟨_, ⟨mem_planarLift_iff.2 ⟨u, hu, rfl⟩, ?_⟩, hψ.framed_flatPt hφ u⟩
      exact flatPt_mem_modelBox_iff.2 ⟨(T.abs_fst_le u hu).trans_lt (by norm_num), h⟩
    · obtain ⟨r, hr⟩ := T.eq_end_of_le_abs hu (not_lt.1 h)
      refine .inl (mem_image_of_mem _ (mem_planarLift_iff.2 ⟨G u, ?_, rfl⟩))
      rcases hr with rfl | rfl
      exacts [(hend r).1, (hend r).2]

variable (hδA : δ = -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) (hδ : δ ≠ 0) (hE : finrank ℝ E = 3)
  (hφ : IsPositiveEmbedding o φ) (hψ : IsPositiveEmbedding o ψ) (hsub : IsSubChart φ ψ G)
  (hx : ∀ i, |x i| < 1) (hx' : ∀ j, |x' j| < 1) (hxi : Injective x) (hxi' : Injective x')
  (hy : StrictMono y) (hys : ∀ i, |y i| < 1 / 16) {q : Polynomial K} (hq : rootPoly A N ∣ q)
  (hdet : IsUnit (TL.gramMatrix δ N).det)
include hδA hδ hE hφ hψ hsub hx hx' hxi hxi' hy hys hq hdet

/-- **Relations through a box.** Let links `L j i` be planar over coordinates along sets `S j`
with straight tails, except for `i` meridians round the row of a smaller box which the sets
avoid, let split tangles in the box make flat tangles with these sets, and let links `V v` be
planar along flat tangles, all equal off the coordinates.  A relation between the matchings of
these, with the element of the box in place of the split tangles, holds for the classes. -/
theorem sum_coeff_smul_mk_eq_of_box {κ ν : Type*} (J : Finset κ) (U : Finset ν) (a : κ → K)
    {S : κ → Set (ℝ × ℝ)} (k : κ → ℕ)
    (Dmid : κ → PlanarMatching 0 N → PlanarMatching 0 N → PlanarMatching m n)
    (l : κ → PlanarMatching 0 N → PlanarMatching 0 N → ℕ)
    (hS : ∀ j ∈ J, ∀ z ∈ S j, |z.1| < 1)
    (hG : ∀ u : ℝ × ℝ, |u.1| < 1 → |u.2| ≤ 1 → |(G u).1| < 1)
    (hend : ∀ j ∈ J, ∀ r, G (y r, -1) ∈ S j ∧ G (y r, 1) ∈ S j)
    (hbox : ∀ j ∈ J, ∀ u : ℝ × ℝ, |u.1| < 1 → |u.2| < 1 → G u ∉ S j ∪ stripTails x x')
    (hmid : ∀ j ∈ J, ∀ T : SplitTangle y,
      IsPlanarTangle x x' (-1) 1 (S j ∪ G '' (T.lower ∪ T.upper))
        (Dmid j T.lowerMatching T.upperMatching)
        (k j + T.circles + l j T.lowerMatching T.upperMatching))
    {O : Set (TangentBundle I M)} (hO : Disjoint (TotalSpace.proj '' O) (range φ))
    {τ : ℕ → Finset ℝ}
    (hτ : ∀ i ≤ q.natDegree, (τ i).card = i ∧ ∀ t ∈ τ i, |t| < 3 / 4)
    {L : κ → ℕ → FramedLink I M}
    (hL : ∀ j ∈ J, ∀ i ≤ q.natDegree, (L j i).support = O ∪
      framed I φ '' planarLift (S j ∪ stripTails x x') ∪
      framed I ψ '' inBox (loopedRow y (τ i)))
    (b : ν → K) {P : ν → PlanarMatching m n} {c : ν → ℕ} {W : ν → Set (ℝ × ℝ)}
    (hW : ∀ v ∈ U, IsPlanarTangle x x' (-1) 1 (W v) (P v) (c v))
    (hW1 : ∀ v ∈ U, ∀ z ∈ W v, |z.1| < 1)
    {V : ν → FramedLink I M}
    (hV : ∀ v ∈ U, (V v).support = O ∪ framed I φ '' planarLift (W v ∪ stripTails x x'))
    (hTL : ∑ j ∈ J, a j • ∑ μ, ∑ μ', (q.eval δ * (TL.gramMatrix δ N)⁻¹ μ μ' * δ ^ l j μ μ') •
        diagram δ (Dmid j μ μ') = ∑ v ∈ U, b v • diagram δ (P v)) :
    ∑ j ∈ J, (a j * (δ ^ k j)⁻¹) •
        ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i • SkeinModule.mk o K A (L j i) =
      ∑ v ∈ U, (b v * (δ ^ c v)⁻¹) • SkeinModule.mk o K A (V v) := by
  classical
  have hδ' : δ = -((A : K) ^ 2 + (↑A⁻¹ : K) ^ 2) := by rw [hδA]; ring
  by_cases hzero : ∀ L₀ : FramedLink I M, SkeinModule.mk o K A L₀ = 0
  · simp [hzero]
  obtain ⟨L₀, hL₀⟩ := not_forall.1 hzero
  obtain ⟨ι, hι, coef, T, hred⟩ := exists_reduces_of_dvd (o := o) N y hy hys q hq
  have hsum := hred.sum_coef_eq_of_mk_ne_zero hE hφ hy hys (hδ' ▸ hdet) hL₀
  rw [← hδ'] at hsum
  have hrange : range ψ ⊆ range φ := hsub.range_subset
  -- the links reduced in the box
  have hred' : ∀ j ∈ J, ∃ L' : ι → FramedLink I M,
      (∀ i, (L' i).support = O ∪
        framed I φ '' planarLift (S j ∪ G '' ((T i).lower ∪ (T i).upper) ∪ stripTails x x')) ∧
      ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i • SkeinModule.mk o K A (L j i) =
        ∑ i, coef i • SkeinModule.mk o K A (L' i) := by
    intro j hj
    have hC : Disjoint (TotalSpace.proj '' (O ∪ framed I φ '' planarLift (S j ∪ stripTails x x')))
        (ψ '' modelBox) := by
      rw [image_union, disjoint_union_left]
      refine ⟨hO.mono_right ((image_subset_range _ _).trans hrange), disjoint_left.2 ?_⟩
      rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ ⟨v, hv, e⟩
      obtain ⟨w, hw, rfl⟩ := mem_planarLift_iff.1 hp
      rw [hsub.eq, comp_apply] at e
      have e' : verticalShear G (fun _ => 0) 1 v = flatPt w := hφ.1.injective e
      have e1 : G (Canon.planeProj v) = w := by simpa using congrArg Canon.planeProj e'
      exact hbox j hj _ (hv 0) (hv 1) (e1 ▸ hw)
    obtain ⟨L', hL', he⟩ := hred ψ hψ _ (L j) τ fun i hi =>
      ⟨(hτ i hi).1, (hτ i hi).2, hC, hL j hj i hi⟩
    refine ⟨L', fun i => ?_, he⟩
    rw [(hL' i).2, union_assoc, hsub.framed_image_splitTangle hφ
      (fun r => ⟨.inl (hend j hj r).1, .inl (hend j hj r).2⟩) (T i), union_right_comm]
  have : Nonempty (ι → FramedLink I M) := ⟨fun _ => FramedLink.emptyLink I M⟩
  choose! L' hL' he using hred'
  -- all of them with the targets, as one family
  let D : (κ × ι) ⊕ ν → PlanarMatching m n :=
    Sum.elim (fun z => Dmid z.1 (T z.2).lowerMatching (T z.2).upperMatching) P
  let W' : (κ × ι) ⊕ ν → Set (ℝ × ℝ) :=
    Sum.elim (fun z => S z.1 ∪ G '' ((T z.2).lower ∪ (T z.2).upper)) W
  let X : (κ × ι) ⊕ ν → FramedLink I M := Sum.elim (fun z => L' z.1 z.2) V
  let a' : (κ × ι) ⊕ ν → K := Sum.elim
    (fun z => a z.1 * (coef z.2 * δ ^ (T z.2).circles *
      δ ^ l z.1 (T z.2).lowerMatching (T z.2).upperMatching)) fun v => -b v
  let c' : (κ × ι) ⊕ ν → ℕ := Sum.elim
    (fun z => k z.1 + (T z.2).circles + l z.1 (T z.2).lowerMatching (T z.2).upperMatching) c
  set t := (J ×ˢ (Finset.univ : Finset ι)).disjSum U
  have hmem : ∀ {z : κ × ι}, (Sum.inl z : (κ × ι) ⊕ ν) ∈ t → z.1 ∈ J := fun {z} hz => by
    simpa [t] using hz
  have hmem' : ∀ {v : ν}, (Sum.inr v : (κ × ι) ⊕ ν) ∈ t → v ∈ U := fun {v} hv => by
    simpa [t] using hv
  have hsupp : ∀ z ∈ t, (X z).support = O ∪ framed I φ '' planarLift (W' z ∪ stripTails x x') := by
    rintro (z | v) hz
    exacts [hL' _ (hmem hz) _, hV _ (hmem' hz)]
  have hin : ∀ R : Set (ℝ × ℝ), ∀ z ∈ framed I φ '' planarLift R, z.proj ∈ range φ := by
    rintro R _ ⟨p, -, rfl⟩
    exact mem_range_self _
  have houtO : ∀ z ∈ O, z.proj ∉ range φ := fun z hz h =>
    Set.disjoint_left.1 hO (mem_image_of_mem _ hz) h
  have hrel := sum_smul_mk_eq_zero hδA hδ hE hφ hx hx' hxi hxi' t a'
    (T := W') (c := c') (L := X) (fun z hz => ?_) (fun z hz => ?_) (fun z hz w hw => ?_) D
    (fun z hz => ?_) ?_
  · rw [Finset.sum_disjSum, Finset.sum_product] at hrel
    simp only [X, a', c', Sum.elim_inl, Sum.elim_inr, neg_mul, neg_smul, Finset.sum_neg_distrib,
      ← sub_eq_add_neg, sub_eq_zero] at hrel
    refine Eq.trans (Finset.sum_congr rfl fun j hj => ?_) hrel
    rw [he j hj, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, pow_add, pow_add]
    congr 1
    field_simp
  · rcases z with z | v
    · rintro u (hu | ⟨p, hp, rfl⟩)
      · exact hS _ (hmem hz) u hu
      · refine hG p ((T z.2).abs_fst_le p hp |>.trans_lt (by norm_num)) (abs_le.2 ?_)
        rcases hp with hp | hp
        · obtain ⟨h0, h1⟩ := (T z.2).isPlanarTangle_lower.level_mem hp
          exact ⟨h0, by linarith⟩
        · obtain ⟨h0, h1⟩ := (T z.2).isPlanarTangle_upper.level_mem hp
          exact ⟨by linarith, h1⟩
    · exact hW1 v (hmem' hz)
  · rw [IsPlanarOver, hsupp z hz]
    ext u
    exact ⟨fun h => h.1.resolve_left fun hu => houtO u hu h.2, fun h => ⟨.inr h, hin _ u h⟩⟩
  · rw [hsupp z hz, hsupp w hw]
    ext u
    exact ⟨fun h => ⟨.inl (h.1.resolve_right fun hu => h.2 (hin _ u hu)), h.2⟩,
      fun h => ⟨.inl (h.1.resolve_right fun hu => h.2 (hin _ u hu)), h.2⟩⟩
  · rcases z with z | v
    exacts [hmid _ (hmem hz) _, hW v (hmem' hz)]
  · rw [Finset.sum_disjSum, Finset.sum_product]
    simp only [D, a', Sum.elim_inl, Sum.elim_inr, neg_smul, Finset.sum_neg_distrib,
      ← sub_eq_add_neg, sub_eq_zero, ← hTL]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [← smul_smul (a j), ← Finset.smul_sum]
    congr 1
    calc _ = ∑ μ, ∑ μ', ∑ i ∈ Finset.univ.filter
          (fun i => (T i).lowerMatching = μ ∧ (T i).upperMatching = μ'),
            (coef i * δ ^ (T i).circles * δ ^ l j μ μ') • diagram δ (Dmid j μ μ') := by
          rw [← Finset.sum_fiberwise Finset.univ fun i => (T i).lowerMatching]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [← Finset.sum_fiberwise (Finset.univ.filter fun i => (T i).lowerMatching = μ)
            fun i => (T i).upperMatching]
          refine Finset.sum_congr rfl fun μ' _ => ?_
          rw [Finset.filter_filter]
          refine Finset.sum_congr rfl fun i hi => ?_
          obtain ⟨e, e'⟩ := (Finset.mem_filter.1 hi).2
          rw [e, e']
      _ = _ := Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun μ' _ => by
          rw [← Finset.sum_smul, ← Finset.sum_mul, hsum]

end BoxAlgebra

end Canon.Skein

end
