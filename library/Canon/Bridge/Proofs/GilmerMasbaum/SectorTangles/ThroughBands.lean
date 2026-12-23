/-
Bands through the cylinder with fields along them.
-/
import Canon.Bridge.Proofs.Bordism.Links
import Canon.Bridge.Proofs.GilmerMasbaum.RunningField
import Canon.Lemmas.Skein.Relative.CollaredGluing
import Canon.Lemmas.Skein.Relative.EndSpeeds
import Canon.Lemmas.WRT.PointStateSpace.TangleGluing

/-!
# Bands through the cylinder

A parametrised link which ends at cables on the out end of a bordism, one in the cylinder over
the surface and one which begins at cables on the in end of a second bordism, all products near
the seams, make bands in the bordism glued from the three.  Their middle lines are those of the
pieces, and a field which is one along every piece and along the two seams is transverse to them.

## Main results

* `BordismB.IsGluing.exists_runsAlong_union`: one gluing, with the middle lines and the fields.
* `WRT.BandedPoints.exists_throughBands`: the bands through the cylinder.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein.BoxAlgebra

open _root_.Skein (endGerm RunsAlong)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A field along a piece is one along the piece run through lengthwise by a change of the
parameter without critical points. -/
theorem IsFieldAlong.comp_reparam {r f : ℝ × ℝ → M} {φ : ℝ → ℝ} {s : ℝ} {W : M → E}
    (h : IsFieldAlong I r (φ s) W) (hφ : ContDiff ℝ ∞ φ) (hd : deriv φ s ≠ 0)
    (he : ∀ x t, f (x, t) = r (φ x, t)) : IsFieldAlong I f s W := by
  obtain rfl : f = fun q => r (φ q.1, q.2) := funext fun q => he q.1 q.2
  have hA : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun q : ℝ × ℝ => ((φ q.1, q.2) : ℝ × ℝ) :=
    ((hφ.comp contDiff_fst).prodMk contDiff_snd).contMDiff
  obtain ⟨L, hL⟩ : ∃ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, L =
      (deriv φ s • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ) := ⟨_, rfl⟩
  have hA' : HasFDerivAt (fun q : ℝ × ℝ => ((φ q.1, q.2) : ℝ × ℝ)) L (s, 0) :=
    hL ▸ HasFDerivAt.prodMk (((hφ.differentiable (by simp) s).hasDerivAt).comp_hasFDerivAt
      ((s, 0) : ℝ × ℝ) hasFDerivAt_fst) hasFDerivAt_snd
  have hd' := ((h.piece_smooth.mdifferentiableAt (by simp)).hasMFDerivAt.comp ((s, 0) : ℝ × ℝ)
    hA'.hasMFDerivAt).mfderiv
  have key : ∀ u : ℝ × ℝ, (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q => r (φ q.1, q.2)) (s, 0) u : E) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) I r (φ s, 0) (L u) := fun u =>
    congrArg (fun A : ℝ × ℝ →L[ℝ] E => A u) hd'
  refine ⟨h.piece_smooth.comp_of_eq (hA _) rfl,
    h.smooth.comp_of_eq (hφ.contMDiff s) rfl, ?_⟩
  have h1 : pieceVel I (fun q => r (φ q.1, q.2)) s = deriv φ s • pieceVel I r (φ s) := by
    refine (key (1, 0)).trans ?_
    rw [show L (1, 0) = deriv φ s • ((1, 0) : ℝ × ℝ) by simp [hL]]
    exact map_smul (mfderiv 𝓘(ℝ, ℝ × ℝ) I r (φ s, 0)) (deriv φ s) _
  have h2 : pieceWidth I (fun q => r (φ q.1, q.2)) s = (1 : ℝ) • pieceWidth I r (φ s) := by
    refine (key (0, 1)).trans ?_
    rw [show L (0, 1) = ((0, 1) : ℝ × ℝ) by simp [hL], one_smul]
    rfl
  rw [h1, h2]
  exact linearIndependent_smul_pair hd one_ne_zero h.independent

/-- A field along the inner parameters of a rectangle is one along a piece which runs along an
end of it. -/
theorem IsFieldAlong.of_endGerm {r f : ℝ × ℝ → M} {e : Bool} {s v w : ℝ} {W : M → E}
    (h : ∀ σ ∈ Ioo (0 : ℝ) 1, IsFieldAlong I r σ W) (hv : v ≠ 0) (hw : w ≠ 0)
    (hs : v * s ∈ Ioo (0 : ℝ) 1)
    (he : f =ᶠ[𝓝 ((s, 0) : ℝ × ℝ)] fun q => endGerm r e (v * q.1, w * q.2)) :
    IsFieldAlong I f s W := by
  cases e
  · refine (h _ hs).of_eventuallyEq hv (neg_ne_zero.2 hw) (he.trans (.of_forall fun q => ?_))
    simp only [_root_.Skein.endGerm_false]
    ring_nf
  · refine (h (1 - v * s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).of_eventuallyEq
      (neg_ne_zero.2 hv) hw (he.trans (.of_forall fun q => ?_))
    simp only [_root_.Skein.endGerm_true]
    ring_nf

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- The middle of an end of a rectangle is on its middle line. -/
theorem endGerm_mem_middle (r : ℝ × ℝ → M) (e : Bool) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    endGerm r e (s, 0) ∈ (fun σ => r (σ, 0)) '' Icc 0 1 := by
  cases e
  · exact ⟨s, hs, by simp [_root_.Skein.endGerm_false]⟩
  · exact ⟨1 - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, by simp [_root_.Skein.endGerm_true]⟩

/-- A field along pieces is one along every piece which runs along them, at its inner
parameters. -/
theorem isFieldAlong_of_runsAlong {X ι ι' : Type*} {dc : ι → Set ℝ} {c : ι → ℝ × ℝ → X}
    {dr : ι' → Set ℝ} {r : ι' → ℝ × ℝ → X} (hrun : RunsAlong dc c dr r) (G : X → M) {W : M → E}
    (hW : ∀ y, ∀ σ ∈ interior (dr y), IsFieldAlong I (fun q => G (r y q)) σ W) (x : ι) {s : ℝ}
    (hs : s ∈ interior (dc x)) : IsFieldAlong I (fun q => G (c x q)) s W := by
  obtain ⟨y, σ, v, g, hv, hg, hev⟩ := hrun.1 x s (interior_subset hs)
  have hin : σ ∈ interior (dr y) := by
    have hline : Tendsto (fun t : ℝ => ((s + (t - σ) / v, 0) : ℝ × ℝ)) (𝓝 σ) (𝓝 (s, 0)) := by
      refine Continuous.tendsto' (by fun_prop) _ _ ?_
      simp
    have hline' : Tendsto (fun t : ℝ => s + (t - σ) / v) (𝓝 σ) (𝓝 s) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [hline.eventually hev,
      hline'.eventually (mem_interior_iff_mem_nhds.1 hs)] with t ht hd
    have := (ht hd).1
    rwa [show σ + v * (s + (t - σ) / v - s) = t by field_simp; ring] at this
  refine (hW y σ hin).of_eventuallyEq hv (show g ≠ 0 from fun h => by simp [h] at hg) ?_
  have hfst : Tendsto (fun q : ℝ × ℝ => q.1) (𝓝 ((s, 0) : ℝ × ℝ)) (𝓝 s) :=
    continuous_fst.tendsto' _ _ rfl
  filter_upwards [hev, hfst.eventually (mem_interior_iff_mem_nhds.1 hs)] with q hq hd
  rw [(hq hd).2]

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- Pieces which run along others have the same middle lines. -/
theorem iUnion_middle_eq_of_runsAlong {ι ι' : Type*} {dc : ι → Set ℝ} {c : ι → ℝ × ℝ → M}
    {dr : ι' → Set ℝ} {r : ι' → ℝ × ℝ → M} (hrun : RunsAlong dc c dr r) :
    ⋃ x, (fun s => c x (s, 0)) '' dc x = ⋃ y, (fun σ => r y (σ, 0)) '' dr y := by
  refine Subset.antisymm (iUnion_subset fun x => ?_) (iUnion_subset fun y => ?_)
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨y, σ, v, g, -, -, hev⟩ := hrun.1 x s hs
    obtain ⟨h1, h2⟩ := hev.self_of_nhds hs
    refine mem_iUnion.2 ⟨y, σ, by simpa using h1, ?_⟩
    simpa using h2.symm
  · rintro _ ⟨σ, hσ, rfl⟩
    obtain ⟨x, s, hs, he⟩ := hrun.2 y σ hσ
    exact mem_iUnion.2 ⟨x, s, hs, he⟩

end Canon.Skein.BoxAlgebra

namespace Skein

/-- The middle lines of bands and rectangles. -/
theorem iUnion_middle_coreDom {V : Type*} {n m : ℕ} (b : Fin n → ℝ × ℝ → V)
    (a : Fin m → ℝ × ℝ → V) :
    ⋃ x, (fun s => Sum.elim b a x (s, 0)) '' KRel.coreDom x =
      {z | ∃ i s, b i (s, 0) = z} ∪ {z | ∃ j, ∃ s ∈ Icc (0 : ℝ) 1, a j (s, 0) = z} := by
  ext z
  simp only [KRel.coreDom, mem_iUnion, Sum.exists, Sum.elim_inl, Sum.elim_inr, mem_image,
    mem_univ, true_and, mem_union, mem_ofPred_eq]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [T2Space W]
  [IsManifold I ∞ W] {N : Set W} {k k' n m : ℕ} {ξ : Fin k → ℝ → W} {ξ' : Fin k' → ℝ → W}
  {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

/-- The framed points may be numbered in another way. -/
theorem IsRelLinkParam.congr_framedPoints (h : IsRelLinkParam I N ξ b a)
    (h₁ : ∀ i, ∃ i', EqOn (ξ' i') (ξ i) (Icc (-1) 1))
    (h₂ : ∀ i', ∃ i, EqOn (ξ i) (ξ' i') (Icc (-1) 1)) : IsRelLinkParam I N ξ' b a := by
  obtain ⟨hb, hbN, hsm, himm, hinj, hba, hbd, hends, hall⟩ := h
  refine ⟨hb, hbN, hsm, himm, hinj, hba, hbd, fun j => ?_, fun i' => ?_⟩
  · obtain ⟨i, i₁, hi⟩ := hends j
    obtain ⟨i', hi'⟩ := h₁ i
    obtain ⟨i₁', hi₁'⟩ := h₁ i₁
    refine ⟨i', i₁', fun t ht => ⟨?_, ?_⟩⟩
    · rw [hi' ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩]
      exact (hi t ht).1
    · rw [hi₁' ht]
      exact (hi t ht).2
  · obtain ⟨i, hi⟩ := h₂ i'
    rw [← hi (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 by constructor <;> norm_num)]
    exact hall i

/-- A framed point which is determined by its centre is the whole end of a rectangle. -/
theorem IsRelLinkParam.exists_end_eq_of_centre (h : IsRelLinkParam I N ξ b a) (i : Fin k)
    (hi : ∀ i', ξ i' 0 = ξ i 0 → i' = i) :
    ∃ j e, ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) e (0, t) = ξ i t := by
  obtain ⟨j, e, hje⟩ := h.exists_end_centre i
  obtain ⟨i', hi'⟩ := h.exists_end_eq j e
  obtain rfl := hi i' ((hi' 0 (by constructor <;> norm_num)).symm.trans hje)
  exact ⟨j, e, hi'⟩

end Skein

namespace BordismB.IsGluing

open _root_.Skein
open Canon.Skein.BoxAlgebra

variable {m : ℕ} {M N P : ClosedOrientedManifold m} {W₁ : BordismB M N} {W₂ : BordismB N P}
  {X : BordismB M P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
  {l k₁ k₂ : ℕ} {η : Fin l → ℝ → N.carrier}

/-- **A union along a gluing with its middle lines and fields.**  The union of two parametrised
links which are products of speed `κ` near the seam has the middle lines of the two, each of its
ends runs through one of their rectangles from a free end, and a field along their pieces and
along the seam is one along its pieces, also after a map of the gluing. -/
theorem exists_runsAlong_union (h : IsGluing W₁ W₂ X j₁ j₂)
    (hη : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 m) ∞ (η i) (Icc (-1) 1))
    (hηi : ∀ i i', ∀ t ∈ Icc (-1 : ℝ) 1, ∀ t' ∈ Icc (-1 : ℝ) 1,
      η i t = η i' t' → i = i' ∧ t = t')
    {F₁ : Fin k₁ → ℝ → W₁.carrier}
    (hF₁ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, F₁ i t ∉ W₁.outCollar '' {p | p.1.1 0 = 0})
    {F₂ : Fin k₂ → ℝ → W₂.carrier}
    (hF₂ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, F₂ i t ∉ W₂.inCollar '' {p | p.1.1 0 = 0})
    {n₁ m₁ : ℕ} {b₁ : Fin n₁ → ℝ × ℝ → W₁.carrier} {a₁ : Fin m₁ → ℝ × ℝ → W₁.carrier}
    (hp₁ : IsRelLinkParam (𝓡∂ (m + 1)) univ
      (Fin.append F₁ fun i t => W₁.outCollar (Manifold.halfLineMk 0, η i t)) b₁ a₁)
    {n₂ m₂ : ℕ} {b₂ : Fin n₂ → ℝ × ℝ → W₂.carrier} {a₂ : Fin m₂ → ℝ × ℝ → W₂.carrier}
    (hp₂ : IsRelLinkParam (𝓡∂ (m + 1)) univ
      (Fin.append F₂ fun i t => W₂.inCollar (Manifold.halfLineMk 0, η i (-t))) b₂ a₂)
    {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ)
    (hprod₁ : ∀ j e i, (∀ t ∈ Icc (-1 : ℝ) 1,
        endGerm (a₁ j) e (0, t) = W₁.outCollar (Manifold.halfLineMk 0, η i t)) →
      ∀ s ∈ Icc (0 : ℝ) δ, ∀ t ∈ Icc (-1 : ℝ) 1,
        endGerm (a₁ j) e (s, t) = productEnd W₁.outCollar (η i) κ (s, t))
    (hprod₂ : ∀ j e i, (∀ t ∈ Icc (-1 : ℝ) 1,
        endGerm (a₂ j) e (0, t) = W₂.inCollar (Manifold.halfLineMk 0, η i (-t))) →
      ∀ s ∈ Icc (0 : ℝ) δ, ∀ t ∈ Icc (-1 : ℝ) 1,
        endGerm (a₂ j) e (s, t) = productEnd W₂.inCollar (fun t => η i (-t)) κ (s, t)) :
    ∃ (n mm : ℕ) (c : Fin n → ℝ × ℝ → X.carrier) (a : Fin mm → ℝ × ℝ → X.carrier),
      IsRelLinkParam (𝓡∂ (m + 1)) univ
        (Fin.append (fun i t => j₁ (F₁ i t)) fun i t => j₂ (F₂ i t)) c a ∧
      bandSet c ∪ arcSet a = j₁ '' (bandSet b₁ ∪ arcSet a₁) ∪ j₂ '' (bandSet b₂ ∪ arcSet a₂) ∧
      {z | ∃ i s, c i (s, 0) = z} ∪ {z | ∃ j, ∃ s ∈ Icc (0 : ℝ) 1, a j (s, 0) = z} =
        j₁ '' ({z | ∃ i s, b₁ i (s, 0) = z} ∪ {z | ∃ j, ∃ s ∈ Icc (0 : ℝ) 1, a₁ j (s, 0) = z}) ∪
        j₂ '' ({z | ∃ i s, b₂ i (s, 0) = z} ∪ {z | ∃ j, ∃ s ∈ Icc (0 : ℝ) 1, a₂ j (s, 0) = z}) ∧
      (∀ j ζ, ∃ ν : ℝ, 0 < ν ∧
        ((∃ j' e i, (∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a₁ j') e (0, t) = F₁ i t) ∧
          ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
            endGerm (a j) ζ (ν * s, t) = j₁ (endGerm (a₁ j') e (s, t))) ∨
        ∃ j' e i, (∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a₂ j') e (0, t) = F₂ i t) ∧
          ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
            endGerm (a j) ζ (ν * s, t) = j₂ (endGerm (a₂ j') e (s, t)))) ∧
      ∀ {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
        {I' : ModelWithCorners ℝ E' H'} {M' : Type} [TopologicalSpace M'] [ChartedSpace H' M']
        [IsManifold I' ∞ M'] (G : X.carrier → M') (V : M' → E'),
        (∀ i σ, IsFieldAlong I' (fun q => G (j₁ (b₁ i q))) σ V) →
        (∀ j, ∀ σ ∈ Ioo (0 : ℝ) 1, IsFieldAlong I' (fun q => G (j₁ (a₁ j q))) σ V) →
        (∀ i σ, IsFieldAlong I' (fun q => G (j₂ (b₂ i q))) σ V) →
        (∀ j, ∀ σ ∈ Ioo (0 : ℝ) 1, IsFieldAlong I' (fun q => G (j₂ (a₂ j q))) σ V) →
        (∀ i, IsFieldAlong I' (fun q => G (seamStrip (bicollar W₁ W₂ j₁ j₂) (η i) κ q)) 0 V) →
        (∀ i s, IsFieldAlong I' (fun q => G (c i q)) s V) ∧
          ∀ j, ∀ s ∈ Ioo (0 : ℝ) 1, IsFieldAlong I' (fun q => G (a j q)) s V := by
  have hδ' : 0 < min δ (1 / 4) := lt_min hδ (by norm_num)
  obtain ⟨n, mm, c, a, hp, hset, hrun, hends⟩ := h.exists_relLinkParam_union hη hηi hF₁ hF₂ hp₁
    hp₂ hκ hδ' (min_le_right _ _)
    (fun j e i he s hs => hprod₁ j e i he s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩) hδ'
    (fun j e i he s hs => hprod₂ j e i he s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩)
  rw [min_self] at hrun
  set ρ := min δ (1 / 4) with hρ
  have hρ1 : ρ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hρδ : ρ ≤ δ := min_le_left _ _
  have h0I : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have hz : ∀ y : N.carrier, ((Manifold.halfLineMk 0, y) : EuclideanHalfSpace 1 × N.carrier) ∈
      {p : EuclideanHalfSpace 1 × N.carrier | p.1.1 0 = 0} := fun y => by
    simp [Manifold.halfLineMk]
  -- the rectangles at the seam
  have hseam : ∀ i, (∃ j e, ∀ σ ∈ Icc (-ρ) 0, ∀ t ∈ Icc (-1 : ℝ) 1,
        seamStrip (bicollar W₁ W₂ j₁ j₂) (η i) κ (σ, t) = j₁ (endGerm (a₁ j) e (-σ, t))) ∧
      ∃ j e, ∀ σ ∈ Icc 0 ρ, ∀ t ∈ Icc (-1 : ℝ) 1,
        seamStrip (bicollar W₁ W₂ j₁ j₂) (η i) κ (σ, t) = j₂ (endGerm (a₂ j) e (σ, -t)) := by
    intro i
    constructor
    · obtain ⟨j, e, hje⟩ := hp₁.exists_end_eq_of_centre (Fin.natAdd k₁ i) fun i' hi' => by
        rw [Fin.append_right] at hi'
        induction i' using Fin.addCases with
        | left i' =>
          rw [Fin.append_left] at hi'
          exact absurd ⟨_, hz _, hi'.symm⟩ (hF₁ i' 0 h0I)
        | right i' =>
          rw [Fin.append_right] at hi'
          rw [(hηi i' i 0 h0I 0 h0I (Prod.ext_iff.1 (W₁.injective_outCollar hi')).2).1]
      refine ⟨j, e, fun σ hσ t ht => ?_⟩
      rw [hprod₁ j e i (fun u hu => by rw [hje u hu, Fin.append_right]) (-σ)
        ⟨by linarith [hσ.2], by linarith [hσ.1]⟩ t ht]
      simp only [seamStrip, productEnd]
      rw [bicollar_of_nonpos (by nlinarith [hσ.2]), mul_neg]
    · obtain ⟨j, e, hje⟩ := hp₂.exists_end_eq_of_centre (Fin.natAdd k₂ i) fun i' hi' => by
        rw [Fin.append_right] at hi'
        induction i' using Fin.addCases with
        | left i' =>
          rw [Fin.append_left] at hi'
          exact absurd ⟨_, hz _, hi'.symm⟩ (hF₂ i' 0 h0I)
        | right i' =>
          rw [Fin.append_right] at hi'
          simp only [neg_zero] at hi'
          rw [(hηi i' i 0 h0I 0 h0I (Prod.ext_iff.1 (W₂.injective_inCollar hi')).2).1]
      refine ⟨j, e, fun σ hσ t ht => ?_⟩
      rw [hprod₂ j e i (fun u hu => by rw [hje u hu, Fin.append_right]) σ
        ⟨hσ.1, hσ.2.trans hρδ⟩ (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩]
      simp only [seamStrip, productEnd, neg_neg]
      rw [h.bicollar_of_nonneg (mul_nonneg hκ.le hσ.1)]
  refine ⟨n, mm, c, a, hp, hset, ?_, hends, ?_⟩
  · rw [← iUnion_middle_coreDom, ← iUnion_middle_coreDom, ← iUnion_middle_coreDom,
      iUnion_middle_eq_of_runsAlong hrun]
    simp only [image_iUnion, image_union, image_image, iUnion_sum, Sum.elim_inl, Sum.elim_inr]
    refine union_eq_left.2 (iUnion_subset fun i => ?_)
    rintro _ ⟨σ, hσ, rfl⟩
    obtain ⟨⟨j, e, hje⟩, j', e', hje'⟩ := hseam i
    beta_reduce
    rcases le_total σ 0 with h0 | h0
    · rw [hje σ ⟨hσ.1.le, h0⟩ 0 h0I]
      obtain ⟨s, hs, hse⟩ := endGerm_mem_middle (a₁ j) e
        (s := -σ) ⟨by linarith, by linarith [hσ.1]⟩
      exact Or.inl (Or.inr (mem_iUnion.2 ⟨j, s, hs, congrArg j₁ hse⟩))
    · rw [hje' σ ⟨h0, hσ.2.le⟩ 0 h0I, neg_zero]
      obtain ⟨s, hs, hse⟩ := endGerm_mem_middle (a₂ j') e'
        (s := σ) ⟨h0, by linarith [hσ.2]⟩
      exact Or.inr (Or.inr (mem_iUnion.2 ⟨j', s, hs, congrArg j₂ hse⟩))
  · intro E' _ _ H' _ I' M' _ _ _ G V hb₁ ha₁ hb₂ ha₂ hs₀
    have key := isFieldAlong_of_runsAlong (I := I') (W := V) hrun G fun y σ hσ => by
      rcases y with ((i | j) | (i | j)) | i
      · exact hb₁ i σ
      · simp only [Sum.elim_inl, KRel.coreDom, Sum.elim_inr, interior_Icc] at hσ
        exact ha₁ j σ hσ
      · exact hb₂ i σ
      · simp only [Sum.elim_inl, KRel.coreDom, Sum.elim_inr, interior_Icc] at hσ
        exact ha₂ j σ hσ
      · simp only [Sum.elim_inr, interior_Ioo, mem_Ioo] at hσ
        simp only [Sum.elim_inr]
        obtain ⟨⟨j, e, hje⟩, j', e', hje'⟩ := hseam i
        have hsnd : Tendsto (fun q : ℝ × ℝ => q.2) (𝓝 ((σ, 0) : ℝ × ℝ)) (𝓝 0) :=
          continuous_snd.tendsto' _ _ rfl
        have hfst : Tendsto (fun q : ℝ × ℝ => q.1) (𝓝 ((σ, 0) : ℝ × ℝ)) (𝓝 σ) :=
          continuous_fst.tendsto' _ _ rfl
        have hI : Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
        rcases lt_trichotomy σ 0 with h0 | rfl | h0
        · refine IsFieldAlong.of_endGerm (r := fun q => G (j₁ (a₁ j q))) (e := e) (v := -1)
            (w := 1) (ha₁ j) (by norm_num) one_ne_zero ⟨by linarith, by linarith⟩ ?_
          filter_upwards [hfst.eventually (Icc_mem_nhds hσ.1 h0), hsnd.eventually hI] with q hq hq'
          rw [← Prod.mk.eta (p := q), hje q.1 hq q.2 hq']
          cases e <;> simp [endGerm]
        · exact hs₀ i
        · refine IsFieldAlong.of_endGerm (r := fun q => G (j₂ (a₂ j' q))) (e := e') (v := 1)
            (w := -1) (ha₂ j') one_ne_zero (by norm_num) ⟨by linarith, by linarith⟩ ?_
          filter_upwards [hfst.eventually (Icc_mem_nhds h0 hσ.2), hsnd.eventually hI] with q hq hq'
          rw [← Prod.mk.eta (p := q), hje' q.1 hq q.2 hq']
          cases e' <;> simp [endGerm]
    exact ⟨fun i s => key (Sum.inl i) (by simp [KRel.coreDom]),
      fun j s hs => key (Sum.inr j) (by simpa [KRel.coreDom, interior_Icc] using hs)⟩

end BordismB.IsGluing

namespace WRT.BandedPoints

open BordismB Manifold
open _root_.Skein (bandSet arcSet endGerm productEnd seamStrip)
open Canon.Skein.BoxAlgebra (IsFieldAlong IsTransverseField coreSet)

variable {S : ExtendedSurface} (Q Q' : BandedPoints S) {M R : ClosedOrientedManifold 2}
  {W₁ : BordismB M S.surface} {W₃ : BordismB S.surface R}
  {WZ : BordismB M S.surface} {j₁ : W₁.carrier → WZ.carrier}
  {j₂ : (BordismB.cylinder S.surface).carrier → WZ.carrier}
  {X : BordismB M R} {g₁ : WZ.carrier → X.carrier} {g₂ : W₃.carrier → X.carrier}

/-- **Bands through the cylinder.**  Parametrised links which are products of speed `κ` at the
seams make bands of the double gluing with their middle lines; a field along all their pieces and
along the seams is transverse to the bands. -/
theorem exists_throughBands (h : IsGluing W₁ (BordismB.cylinder S.surface) WZ j₁ j₂)
    (h' : IsGluing WZ W₃ X g₁ g₂) {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ)
    {n₁ m₁ : ℕ} {b₁ : Fin n₁ → ℝ × ℝ → W₁.carrier} {a₁ : Fin m₁ → ℝ × ℝ → W₁.carrier}
    (hp₁ : Skein.IsRelLinkParam (𝓡∂ (2 + 1)) univ
      (fun i t => W₁.outCollar (halfLineMk 0, Q.cable i t)) b₁ a₁)
    (hprod₁ : ∀ j e i,
      (∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a₁ j) e (0, t) = W₁.outCollar (halfLineMk 0, Q.cable i t)) →
        ∀ s ∈ Icc (0 : ℝ) δ, ∀ t ∈ Icc (-1 : ℝ) 1,
          endGerm (a₁ j) e (s, t) = productEnd W₁.outCollar (Q.cable i) κ (s, t))
    {n₂ m₂ : ℕ} {b₂ : Fin n₂ → ℝ × ℝ → (BordismB.cylinder S.surface).carrier}
    {a₂ : Fin m₂ → ℝ × ℝ → (BordismB.cylinder S.surface).carrier}
    (hp₂ : Skein.IsRelLinkParam (𝓡∂ (2 + 1)) univ
      (Fin.append (fun i t => (BordismB.cylinder S.surface).outCollar
          (halfLineMk 0, Q'.cable i t))
        fun i t => (BordismB.cylinder S.surface).inCollar (halfLineMk 0, Q.cable i (-t))) b₂ a₂)
    (hprod₂ : ∀ j e, ∀ s ∈ Icc (0 : ℝ) δ,
      (∀ i, (∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a₂ j) e (0, t) =
            (BordismB.cylinder S.surface).outCollar (halfLineMk 0, Q'.cable i t)) →
        ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a₂ j) e (s, t) =
          productEnd (BordismB.cylinder S.surface).outCollar (Q'.cable i) κ (s, t)) ∧
      ∀ i, (∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a₂ j) e (0, t) =
            (BordismB.cylinder S.surface).inCollar (halfLineMk 0, Q.cable i (-t))) →
        ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a₂ j) e (s, t) =
          productEnd (BordismB.cylinder S.surface).inCollar (fun t => Q.cable i (-t)) κ (s, t))
    {n₃ m₃ : ℕ} {b₃ : Fin n₃ → ℝ × ℝ → W₃.carrier} {a₃ : Fin m₃ → ℝ × ℝ → W₃.carrier}
    (hp₃ : Skein.IsRelLinkParam (𝓡∂ (2 + 1)) univ
      (fun i t => W₃.inCollar (halfLineMk 0, Q'.cable i (-t))) b₃ a₃)
    (hprod₃ : ∀ j e i,
      (∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a₃ j) e (0, t) =
          W₃.inCollar (halfLineMk 0, Q'.cable i (-t))) →
        ∀ s ∈ Icc (0 : ℝ) δ, ∀ t ∈ Icc (-1 : ℝ) 1,
          endGerm (a₃ j) e (s, t) = productEnd W₃.inCollar (fun t => Q'.cable i (-t)) κ (s, t)) :
    ∃ (n : ℕ) (c : Fin n → ℝ × ℝ → X.carrier), Skein.IsBandFamily (𝓡∂ (2 + 1)) c ∧
      bandSet c = g₁ '' (j₁ '' (bandSet b₁ ∪ arcSet a₁) ∪ j₂ '' (bandSet b₂ ∪ arcSet a₂)) ∪
        g₂ '' (bandSet b₃ ∪ arcSet a₃) ∧
      coreSet c = g₁ ''
          (j₁ '' ({z | ∃ i s, b₁ i (s, 0) = z} ∪
              {z | ∃ j, ∃ s ∈ Icc (0 : ℝ) 1, a₁ j (s, 0) = z}) ∪
            j₂ '' ({z | ∃ i s, b₂ i (s, 0) = z} ∪
              {z | ∃ j, ∃ s ∈ Icc (0 : ℝ) 1, a₂ j (s, 0) = z})) ∪
        g₂ '' ({z | ∃ i s, b₃ i (s, 0) = z} ∪
          {z | ∃ j, ∃ s ∈ Icc (0 : ℝ) 1, a₃ j (s, 0) = z}) ∧
      ∀ V : X.toOther.carrier → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1),
        (∀ i σ, IsFieldAlong (M := X.toOther.carrier) (Canon.collarModel 2)
          (fun q => g₁ (j₁ (b₁ i q))) σ V) →
        (∀ j, ∀ σ ∈ Ioo (0 : ℝ) 1, IsFieldAlong (M := X.toOther.carrier) (Canon.collarModel 2)
          (fun q => g₁ (j₁ (a₁ j q))) σ V) →
        (∀ i σ, IsFieldAlong (M := X.toOther.carrier) (Canon.collarModel 2)
          (fun q => g₁ (j₂ (b₂ i q))) σ V) →
        (∀ j, ∀ σ ∈ Ioo (0 : ℝ) 1, IsFieldAlong (M := X.toOther.carrier) (Canon.collarModel 2)
          (fun q => g₁ (j₂ (a₂ j q))) σ V) →
        (∀ i σ, IsFieldAlong (M := X.toOther.carrier) (Canon.collarModel 2)
          (fun q => g₂ (b₃ i q)) σ V) →
        (∀ j, ∀ σ ∈ Ioo (0 : ℝ) 1, IsFieldAlong (M := X.toOther.carrier) (Canon.collarModel 2)
          (fun q => g₂ (a₃ j q)) σ V) →
        (∀ i, IsFieldAlong (M := X.toOther.carrier) (Canon.collarModel 2) (fun q =>
          g₁ (seamStrip (bicollar W₁ (BordismB.cylinder S.surface) j₁ j₂) (Q.cable i) κ q)) 0 V) →
        (∀ i, IsFieldAlong (M := X.toOther.carrier) (Canon.collarModel 2)
          (seamStrip (bicollar WZ W₃ g₁ g₂) (Q'.cable i) κ) 0 V) →
        IsTransverseField (M := X.toOther.carrier) (Canon.collarModel 2) c V := by
  have h0I : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have hout : ∀ i t, (BordismB.cylinder S.surface).outCollar (halfLineMk 0, Q'.cable i t) ∉
      (BordismB.cylinder S.surface).inCollar '' {p | p.1.1 0 = 0} := fun i t ⟨p, _, hp⟩ =>
    disjoint_left.1 (BordismB.cylinder S.surface).disjoint_range ⟨p, hp⟩ (mem_range_self _)
  -- the first gluing
  obtain ⟨n, mm, c, a, hp, hset, hmid, hends, hfield⟩ := h.exists_runsAlong_union
    Q.contMDiffOn_cable (fun _ _ _ ht _ ht' => Q.cable_eq_cable ht ht') (F₁ := Fin.elim0)
    (fun i => i.elim0)
    (F₂ := fun i t => (BordismB.cylinder S.surface).outCollar (halfLineMk 0, Q'.cable i t))
    (fun i t _ => hout i t)
    (hp₁.congr_framedPoints (ξ' := Fin.append Fin.elim0
        fun i t => W₁.outCollar (halfLineMk 0, Q.cable i t))
      (fun i => ⟨Fin.natAdd 0 i, fun t _ => by rw [Fin.append_right]⟩)
      (fun i' => by
        induction i' using Fin.addCases with
        | left i => exact i.elim0
        | right i => exact ⟨i, fun t _ => by rw [Fin.append_right]⟩))
    hp₂ hκ hδ hprod₁
    (fun j e i he s hs t ht => (hprod₂ j e s hs).2 i he t ht)
  choose ν hν hν' using hends
  obtain ⟨φ, δφ, hδφ, hφ, hφd, hφI, hpφ, hsetφ, hgerm⟩ := hp.exists_endSpeeds hν
  obtain ⟨ε₀, hε₀, hZout⟩ := h.exists_outCollar
  set δ' := min (min δφ (min δ 1)) (ε₀ / (2 * κ)) with hδ'
  have hδ'0 : 0 < δ' := lt_min (lt_min hδφ (lt_min hδ one_pos)) (by positivity)
  -- the second gluing
  obtain ⟨n', mm', c', a', hp', hset', hmid', -, hfield'⟩ := h'.exists_runsAlong_union
    Q'.contMDiffOn_cable (fun _ _ _ ht _ ht' => Q'.cable_eq_cable ht ht') (F₁ := Fin.elim0)
    (fun i => i.elim0) (F₂ := Fin.elim0) (fun i => i.elim0)
    (hpφ.congr_framedPoints (ξ' := Fin.append Fin.elim0
        fun i t => WZ.outCollar (halfLineMk 0, Q'.cable i t))
      (fun i => by
        induction i using Fin.addCases with
        | left i => exact i.elim0
        | right i => exact ⟨Fin.natAdd 0 i, fun t _ => by
            rw [Fin.append_right, Fin.append_right, hZout _ (by simpa [halfLineMk] using hε₀)]⟩)
      (fun i' => by
        induction i' using Fin.addCases with
        | left i => exact i.elim0
        | right i => exact ⟨Fin.natAdd 0 i, fun t _ => by
            rw [Fin.append_right, Fin.append_right, hZout _ (by simpa [halfLineMk] using hε₀)]⟩))
    (hp₃.congr_framedPoints (ξ' := Fin.append Fin.elim0
        fun i t => W₃.inCollar (halfLineMk 0, Q'.cable i (-t)))
      (fun i => ⟨Fin.natAdd 0 i, fun t _ => by rw [Fin.append_right]⟩)
      (fun i' => by
        induction i' using Fin.addCases with
        | left i => exact i.elim0
        | right i => exact ⟨i, fun t _ => by rw [Fin.append_right]⟩))
    hκ hδ'0
    (fun j ζ i he s hs t ht => by
      have hle : s ≤ δφ ∧ s ≤ δ ∧ s ≤ 1 ∧ κ * s < ε₀ := by
        refine ⟨hs.2.trans ((min_le_left _ _).trans (min_le_left _ _)),
          hs.2.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
          hs.2.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))), ?_⟩
        calc κ * s ≤ κ * (ε₀ / (2 * κ)) :=
              mul_le_mul_of_nonneg_left (hs.2.trans (min_le_right _ _)) hκ.le
          _ = ε₀ / 2 := by field_simp
          _ < ε₀ := by linarith
      rcases hν' j ζ with ⟨j', e, i', -, -⟩ | ⟨j', e, i', hi', heq⟩
      · exact i'.elim0
      · have hprod : ∀ u ∈ Icc (0 : ℝ) δ', ∀ t ∈ Icc (-1 : ℝ) 1, κ * u < ε₀ →
            endGerm (fun p => a j (φ j p.1, p.2)) ζ (u, t) =
              WZ.outCollar (halfLineMk (κ * u), Q'.cable i' t) := fun u hu t ht hκu => by
          have hu1 : u ≤ δφ := hu.2.trans ((min_le_left _ _).trans (min_le_left _ _))
          have hu2 : u ≤ δ :=
            hu.2.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
          have hu3 : u ≤ 1 :=
            hu.2.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
          rw [(hgerm j ζ u ⟨hu.1, hu1⟩).2 t, heq u ⟨hu.1, hu3⟩ t ht,
            (hprod₂ j' e u ⟨hu.1, hu2⟩).1 i' hi' t ht]
          exact hZout _ (by
            show halfLineCoord (halfLineMk (κ * u)) < ε₀
            rwa [halfLineCoord_mk_of_nonneg (mul_nonneg hκ.le hu.1)])
        obtain rfl : i' = i := by
          have e₀ := hprod 0 ⟨le_rfl, hδ'0.le⟩ 0 h0I (by simpa using hε₀)
          rw [mul_zero] at e₀
          exact (Q'.cable_eq_cable h0I h0I (Prod.ext_iff.1
            (WZ.injective_outCollar (e₀.symm.trans (he 0 h0I)))).2).1
        exact hprod s hs t ht hle.2.2.2)
    (fun j e i he s hs t ht => hprod₃ j e i he s
      ⟨hs.1, hs.2.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
      t ht)
  obtain rfl : mm' = 0 := by
    rcases mm' with _ | k
    · rfl
    · obtain ⟨i, -⟩ := hp'.2.2.2.2.2.2.2.1 0
      exact i.elim0
  have hnoarc : arcSet a' = ∅ := eq_empty_iff_forall_notMem.2 fun x ⟨j, _⟩ => j.elim0
  refine ⟨n', c', hp'.1, ?_, ?_, fun V hb₁ ha₁ hb₂ ha₂ hb₃ ha₃ hs₁ hs₂ => ?_⟩
  · rw [← union_empty (bandSet c'), ← hnoarc, hset', hsetφ, hset]
  · have hmidφ : {z | ∃ j, ∃ s ∈ Icc (0 : ℝ) 1, a j (φ j s, 0) = z} =
        {z | ∃ j, ∃ s ∈ Icc (0 : ℝ) 1, a j (s, 0) = z} := by
      ext z
      simp only [mem_ofPred_eq]
      constructor
      · rintro ⟨j, s, hs, rfl⟩
        exact ⟨j, φ j s, hφI j ▸ mem_image_of_mem _ hs, rfl⟩
      · rintro ⟨j, s, hs, rfl⟩
        obtain ⟨u, hu, rfl⟩ := (hφI j).symm.subset hs
        exact ⟨j, u, hu, rfl⟩
    rw [hmidφ, hmid] at hmid'
    rw [← hmid']
    refine Subset.antisymm (fun z hz => Or.inl hz) ?_
    rintro z (hz | ⟨j, _⟩)
    · exact hz
    · exact j.elim0
  · obtain ⟨hc, ha⟩ := hfield (I' := Canon.collarModel 2) (M' := X.toOther.carrier)
      (fun z => g₁ z) V hb₁ ha₁ hb₂ ha₂ hs₁
    have key := (hfield' (I' := Canon.collarModel 2) (M' := X.toOther.carrier) (fun z => z) V hc
      (fun j σ hσ => by
        have hmono := strictMono_of_deriv_pos (hφd j)
        have h0 := (hφI j).subset (mem_image_of_mem (φ j) (left_mem_Icc.2 zero_le_one))
        have h1 := (hφI j).subset (mem_image_of_mem (φ j) (right_mem_Icc.2 zero_le_one))
        have hin : φ j σ ∈ Ioo (0 : ℝ) 1 :=
          ⟨h0.1.trans_lt (hmono hσ.1), (hmono hσ.2).trans_le h1.2⟩
        exact (ha j (φ j σ) hin).comp_reparam (hφ j) (hφd j σ).ne' fun x t => rfl) hb₃ ha₃ hs₂).1
    exact ⟨fun i s => (key i s).smooth, fun i s => (key i s).independent⟩

end WRT.BandedPoints

end
