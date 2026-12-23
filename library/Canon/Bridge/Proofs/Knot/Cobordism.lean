import Canon.Bridge.Proofs.Knot.Link
import Canon.Bridge.Proofs.Manifold.EulerCharacteristic
import Canon.Lemmas.Knot.Cobordism.FamilyInverse
import Canon.Lemmas.Knot.Cobordism.Straightening
import Canon.Other.Proofs.Knot.Cobordism.Composition
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Product
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Isotopy
import Canon.Knot.CobordismStack
import Canon.Knot.CobordismCylinder
import Mathlib.Topology.PartitionOfUnity

/-!
# Link cobordisms of the two parts of the library

A cobordism `Knot.LinkCobordism` between links of period `2π`, cut to the slab `ℝ³ × [0, 1]`, is a
cobordism `Canon.LinkCobordism` between the same links of period one. A frame is positive for the
second kind when the frame in the other order is positive for the first: at the ends the first
kind has (velocity, upward vector) positive and the second kind (upward vector, velocity).

## Main results

* `Knot.LinkCobordism.toSlab`: this cobordism.
* `Knot.LinkCobordism.isPositiveFrame_toSlab_iff`: its positive frames in a parametrization.
* `Knot.LinkCobordism.isIsotopicRelBoundary_toSlab`: isotopies carry over.
* `Knot.LinkCobordism.eulerCharacteristic_toSlab`: the Euler characteristics agree.
* `Knot.LinkCobordism.isCylinder_toSlab`, `Knot.LinkCobordism.isComposite_toSlab`: the product
  cobordism becomes a cylinder and a stack becomes a composite.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace Knot.LinkCobordism

open Canon (SpaceTime tangentSpan)

variable {n₀ n₁ n₂ : ℕ}
  {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  {L₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₂}
  (S : LinkCobordism L₀ L₁)

/-- Space-time has dimension four. -/
theorem finrank_spaceTime : Module.finrank ℝ SpaceTime = 4 := by simp

/-- The plane of a positive parametrization lies in the tangent span of the surface in the slab,
also at the two ends. -/
theorem range_fderiv_le_tangentSpan {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → SpaceTime}
    (h : IsPositiveChart S.carrier S.coframe V φ) {q : ℝ × ℝ} (hq : q ∈ V)
    (hp : φ q ∈ S.surface) :
    LinearMap.range (fderiv ℝ φ q : ℝ × ℝ →ₗ[ℝ] SpaceTime) ≤ tangentSpan S.surface (φ q) := by
  by_cases hint : (φ q).2 ∈ Ioo (0 : ℝ) 1
  · rintro _ ⟨v, rfl⟩
    have hγ : HasDerivAt (fun t : ℝ => φ (q + t • v)) (fderiv ℝ φ q v) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => q + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
      exact (h.differentiableAt hq).hasFDerivAt.comp_hasDerivAt_of_eq 0 h1 (by simp)
    have hev : ∀ᶠ t : ℝ in 𝓝 0, φ (q + t • v) ∈ S.surface := by
      have ht : Tendsto (fun t : ℝ => q + t • v) (𝓝 0) (𝓝 q) :=
        Continuous.tendsto' (by fun_prop) 0 q (by simp)
      filter_upwards [ht.eventually (h.isOpen.mem_nhds hq),
        ((h.differentiableAt hq).continuousAt.tendsto.comp ht).eventually
          ((isOpen_Ioo.preimage continuous_snd).mem_nhds hint)] with t htV htI
      exact ⟨h.mapsTo htV, htI.1.le, htI.2.le⟩
    simpa [tangentSpan] using Canon.mem_tangentSpan_of_eventually hγ hev
  -- at an end the cylinder over the link is another parametrization
  obtain ⟨n, L, J, hJ, hpJ, hcol⟩ : ∃ (n : ℕ)
      (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (J : Set ℝ),
      IsOpen J ∧ (φ q).2 ∈ J ∧ IsCollarOn S.carrier S.coframe J L := by
    rcases hp.2.1.lt_or_eq with h0 | h0
    · obtain ⟨ε, hε, hcol⟩ := S.top'
      have h1 : 1 ≤ (φ q).2 := not_lt.1 fun h1 => hint ⟨h0, h1⟩
      exact ⟨n₁, L₁, _, isOpen_Ioi, show 1 - ε < (φ q).2 by linarith, fun t ht => hcol t ht⟩
    · obtain ⟨ε, hε, hcol⟩ := S.bottom'
      exact ⟨n₀, L₀, _, isOpen_Iio, show (φ q).2 < ε by linarith, fun t ht => hcol t ht⟩
  obtain ⟨i, s₀, hs₀⟩ := mem_iUnion.1 (((hcol _ hpJ).1 (φ q).1).1 hp.1)
  have hξ : IsPositiveChart S.carrier S.coframe (Ioo (s₀ - Real.pi) (s₀ + Real.pi) ×ˢ J)
      (fun r : ℝ × ℝ => (L i r.1, r.2)) := by
    refine (isPositiveChart_cylinderMap L S.coframe i hJ s₀ le_rfl fun τ hτ s => ?_).of_inter_eq
      (U₀ := {p | p.2 ∈ J}) (hJ.preimage continuous_snd) ?_ (fun r hr => hr.2) fun _ _ => rfl
    · rw [(hcol τ hτ).2 i s]
      exact wedge_collarCoframe_pos (L.deriv_ne_zero i s)
    · ext r
      exact ⟨fun hr => ⟨((hcol r.2 hr.2).1 r.1).2 hr.1, hr.2⟩,
        fun hr => ⟨((hcol r.2 hr.2).1 r.1).1 hr.1, hr.2⟩⟩
  have hr : (s₀, (φ q).2) ∈ Ioo (s₀ - Real.pi) (s₀ + Real.pi) ×ˢ J :=
    ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, hpJ⟩
  have hqr : φ q = (L i s₀, (φ q).2) := Prod.ext hs₀.symm rfl
  have hvel : (deriv (L i) s₀, (0 : ℝ)) ∈ tangentSpan S.surface (φ q) := by
    have := Canon.mem_tangentSpan_of_eventually (S := S.surface)
      (γ := fun t => (L i t, (φ q).2))
      (((L.contDiff i).differentiable (by simp) s₀).hasDerivAt.prodMk
        (hasDerivAt_const s₀ (φ q).2))
      (Eventually.of_forall fun t =>
        ⟨((hcol _ hpJ).1 (L i t)).2 (mem_iUnion.2 ⟨i, t, rfl⟩), hp.2⟩)
    rwa [← hqr] at this
  have hup : ((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ)) ∈ tangentSpan S.surface (φ q) := by
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hJ _ hpJ
    let A : Set ℝ := Icc 0 1 ∩ Metric.closedBall (φ q).2 (δ / 2)
    have hA : AccPt (φ q).2 (𝓟 A) := by
      rw [accPt_iff_frequently_nhdsNE]
      have h1 := accPt_iff_frequently_nhdsNE.1 (uniqueDiffOn_Icc one_pos (φ q).2 hp.2).accPt
      exact (h1.and_eventually (eventually_nhdsWithin_of_eventually_nhds
        (Metric.closedBall_mem_nhds _ (half_pos hδ)))).mono fun t ht => ht
    have := Canon.mem_tangentSpan_of_hasDerivWithinAt (S := S.surface)
      (γ := fun t => (L i s₀, t)) (A := A)
      ((hasDerivAt_const (φ q).2 (L i s₀)).prodMk (hasDerivAt_id _)).hasDerivWithinAt hA
      fun t ht => ⟨((hcol t (hsub (Metric.closedBall_subset_ball (half_lt_self hδ) ht.2))).1
        (L i s₀)).2 (mem_iUnion.2 ⟨i, s₀, rfl⟩), ht.1⟩
    simpa [tangentSpan, ← hqr] using this
  rintro _ ⟨v, rfl⟩
  obtain ⟨⟨a, b⟩, hab⟩ := h.fderiv_mem_range hξ hq hr hqr v
  rw [ContinuousLinearMap.coe_coe, ← hab, ContinuousLinearMap.coe_coe,
    continuousLinearMap_apply_prodMk,
    L.fderiv_cylinderMap_fst, L.fderiv_cylinderMap_snd]
  exact Submodule.add_mem _ (Submodule.smul_mem _ a hvel) (Submodule.smul_mem _ b hup)

/-- At a point of the surface the tangent span of the surface in the slab is the plane of any
positive parametrization. -/
theorem tangentSpan_surface {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → SpaceTime}
    (h : IsPositiveChart S.carrier S.coframe V φ) {q : ℝ × ℝ} (hq : q ∈ V)
    (hp : φ q ∈ S.surface) :
    tangentSpan S.surface (φ q) = LinearMap.range (fderiv ℝ φ q : ℝ × ℝ →ₗ[ℝ] SpaceTime) :=
  le_antisymm (Submodule.span_le.2 fun _ hv => h.tangentConeAt_subset_range finrank_spaceTime hq
    (tangentConeAt_mono inter_subset_left hv)) (S.range_fderiv_le_tangentSpan h hq hp)

/-- The value of a pair of forms on two combinations of two vectors. -/
theorem wedge_fderiv {φ : ℝ × ℝ → SpaceTime} {q : ℝ × ℝ}
    (ab : (SpaceTime →L[ℝ] ℝ) × (SpaceTime →L[ℝ] ℝ)) (z w : ℝ × ℝ) :
    wedge ab (fderiv ℝ φ q z) (fderiv ℝ φ q w) = (z.1 * w.2 - z.2 * w.1) *
      wedge ab (fderiv ℝ φ q (1, 0)) (fderiv ℝ φ q (0, 1)) := by
  obtain ⟨a, c⟩ := z
  obtain ⟨b, d⟩ := w
  rw [continuousLinearMap_apply_prodMk _ a c, continuousLinearMap_apply_prodMk _ b d]
  simp only [wedge, map_add, map_smul, smul_eq_mul]
  ring

/-- An alternating bilinear map on two combinations of two vectors. -/
theorem form_fderiv {φ : ℝ × ℝ → SpaceTime} {q : ℝ × ℝ}
    (B : SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ) (halt : ∀ u, B u u = 0) (z w : ℝ × ℝ) :
    B (fderiv ℝ φ q z) (fderiv ℝ φ q w) = (z.1 * w.2 - z.2 * w.1) *
      B (fderiv ℝ φ q (1, 0)) (fderiv ℝ φ q (0, 1)) := by
  obtain ⟨a, c⟩ := z
  obtain ⟨b, d⟩ := w
  set X := fderiv ℝ φ q (1, 0)
  set Y := fderiv ℝ φ q (0, 1)
  have hswap : B Y X = -B X Y := by
    have := halt (X + Y)
    simp only [map_add, add_apply, halt] at this
    linarith
  rw [continuousLinearMap_apply_prodMk _ a c, continuousLinearMap_apply_prodMk _ b d]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, halt,
    X, Y] at hswap ⊢
  rw [hswap]
  ring

/-- The cross product of the parameters of two vectors in straightening coordinates, as a
two-form. -/
def areaForm (Γ : OpenPartialHomeomorph SpaceTime ((ℝ × ℝ) × (ℝ × ℝ))) (x : SpaceTime) :
    SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ :=
  Canon.Revolution.wedge
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))).comp
      (fderiv ℝ Γ x))
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))).comp
      (fderiv ℝ Γ x))

theorem areaForm_apply (Γ : OpenPartialHomeomorph SpaceTime ((ℝ × ℝ) × (ℝ × ℝ)))
    (x u v : SpaceTime) : areaForm Γ x u v =
      (fderiv ℝ Γ x u).1.1 * (fderiv ℝ Γ x v).1.2 -
        (fderiv ℝ Γ x u).1.2 * (fderiv ℝ Γ x v).1.1 := by
  simp [areaForm, Canon.Revolution.wedge]

/-- A surface carries a continuous two-form that is positive on every positive parametrization. -/
theorem exists_surfaceForm :
    ∃ form : SpaceTime → SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ, Continuous form ∧
      (∀ p u, form p u u = 0) ∧
      ∀ (V : Set (ℝ × ℝ)) (φ : ℝ × ℝ → SpaceTime), IsPositiveChart S.carrier S.coframe V φ →
        ∀ q ∈ V, φ q ∈ S.surface →
          0 < form (φ q) (fderiv ℝ φ q (1, 0)) (fderiv ℝ φ q (0, 1)) := by
  classical
  have : ContinuousAdd (SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ) :=
    ⟨(inferInstance : IsTopologicalAddGroup
      (SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ)).continuous_add⟩
  have hchart : ∀ x : S.surface, ∃ (V : Set (ℝ × ℝ)) (φ : ℝ × ℝ → SpaceTime)
      (Γ : OpenPartialHomeomorph SpaceTime ((ℝ × ℝ) × (ℝ × ℝ))),
      IsPositiveChart S.carrier S.coframe V φ ∧ (x : SpaceTime) ∈ Γ.source ∧
      ContDiffOn ℝ ∞ Γ Γ.source ∧
      ∀ p ∈ Γ.source, p ∈ S.carrier → (Γ p).1 ∈ V ∧ φ (Γ p).1 = p := by
    intro x
    obtain ⟨V, φ, h, q, hq, hqx⟩ := S.exists_chart' x x.2.1
    obtain ⟨Γ, hs, hΓ, -, -, hmem⟩ := h.exists_straightening finrank_spaceTime hq
    exact ⟨V, φ, Γ, h, hqx ▸ hs, hΓ, hmem⟩
  choose W ξ Γ hξ hxs hΓ hmem using hchart
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate (S.isCompact'.isClosed)
    (fun x => (Γ x).source) (fun x => (Γ x).open_source)
    fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, hxs _⟩
  refine ⟨fun p => ∑ᶠ i, ρ i p • areaForm (Γ i) p,
    ρ.continuous_finsum_smul fun i p hp => ?_, fun p u => ?_, fun V φ h q hq hqS => ?_⟩
  · have hd : ContinuousOn (fderiv ℝ (Γ i)) (Γ i).source :=
      (hΓ i).continuousOn_fderiv_of_isOpen (Γ i).open_source (by simp)
    have hB : Continuous fun A : SpaceTime →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ) =>
        Canon.Revolution.wedge
          (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
            (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))).comp A)
          (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))).comp A) := by
      unfold Canon.Revolution.wedge
      have h₁ := (continuous_const (y := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)))).clm_comp (continuous_id
          (X := SpaceTime →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ)))
      have h₂ := (continuous_const (y := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)))).clm_comp (continuous_id
          (X := SpaceTime →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ)))
      have hs := (ContinuousLinearMap.smulRightL ℝ SpaceTime (SpaceTime →L[ℝ] ℝ)).continuous
      exact ((hs.comp h₁).clm_apply h₂).sub ((hs.comp h₂).clm_apply h₁)
    exact hB.continuousAt.comp (hd.continuousAt ((Γ i).open_source.mem_nhds (hρ i hp)))
  · change (∑ᶠ i, ρ i p • areaForm (Γ i) p) u u = 0
    rw [← ρ.sum_finsupport_smul_eq_finsum fun i => areaForm (Γ i)]
    simp [areaForm_apply, mul_comm]
  · change 0 < (∑ᶠ i, ρ i (φ q) • areaForm (Γ i) (φ q)) (fderiv ℝ φ q (1, 0)) (fderiv ℝ φ q (0, 1))
    rw [← ρ.sum_finsupport_smul_eq_finsum fun i => areaForm (Γ i)]
    simp only [sum_apply, smul_apply, smul_eq_mul]
    have hpos : ∀ i, ρ i (φ q) ≠ 0 →
        0 < areaForm (Γ i) (φ q) (fderiv ℝ φ q (1, 0)) (fderiv ℝ φ q (0, 1)) := by
      intro i hi
      have his : φ q ∈ (Γ i).source := hρ i (subset_tsupport _ hi)
      obtain ⟨hrV, hr⟩ := hmem i _ his hqS.1
      obtain ⟨a, b, c', d, hdet, h1, h2⟩ := h.exists_fderiv_eq (hξ i) hq hrV hr.symm
      have e : ∀ v, (fderiv ℝ (Γ i) (φ q) (fderiv ℝ (ξ i) ((Γ i) (φ q)).1 v)).1 = v := by
        intro v
        have := (hξ i).fderiv_straightening_fst (hΓ i) (hmem i) hrV (by rwa [hr]) v
        rwa [hr] at this
      rw [h1, h2, areaForm_apply]
      simp only [map_add, map_smul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, e,
        smul_eq_mul]
      linarith
    have hsum : ∑ i ∈ ρ.finsupport (φ q), ρ i (φ q) = 1 := ρ.sum_finsupport hqS
    refine Finset.sum_pos (fun i hi => mul_pos ?_ (hpos i ?_)) ?_
    · exact lt_of_le_of_ne (ρ.nonneg i _) (Ne.symm ((ρ.mem_finsupport _).1 hi))
    · exact (ρ.mem_finsupport _).1 hi
    · by_contra he
      rw [Finset.not_nonempty_iff_eq_empty.1 he] at hsum
      simp at hsum

/-- Interior coordinates `((z₁, z₂), (w₁, w₂))` as a point `(z₁, z₂, w₁, w₂)` of `ℝ⁴`. -/
def coordEquiv : ((ℝ × ℝ) × (ℝ × ℝ)) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => !₂[y.1.1, y.1.2, y.2.1, y.2.2]
      invFun := fun x => ((x 0, x 1), (x 2, x 3))
      map_add' := fun y y' => by ext i; fin_cases i <;> simp
      map_smul' := fun r y => by ext i; fin_cases i <;> simp
      left_inv := fun y => by simp
      right_inv := fun x => by ext i; fin_cases i <;> simp }

/-- Coordinates of space-time adapted to the slab and the surface in it. -/
theorem exists_slabChart {p : SpaceTime} (hp : p ∈ S.surface) :
    ∃ φ : OpenPartialHomeomorph SpaceTime (EuclideanSpace ℝ (Fin 4)),
      p ∈ φ.source ∧ ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      (∀ x ∈ φ.source, x.2 ∈ Icc (0 : ℝ) 1 ↔ 0 ≤ φ x 0) ∧
      ∀ x ∈ φ.source, x ∈ S.surface ↔ 0 ≤ φ x 0 ∧ φ x 2 = 0 ∧ φ x 3 = 0 := by
  by_cases hint : p.2 ∈ Ioo (0 : ℝ) 1
  · obtain ⟨V, χ, h, q, hq, rfl⟩ := S.exists_chart' p hp.1
    obtain ⟨Γ, hs, hΓ, hΓ', hS, -⟩ := h.exists_straightening finrank_spaceTime hq
    let v : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 (1 - (Γ (χ q)).1.1)
    let ψ := Γ.transHomeomorph (coordEquiv.toHomeomorph.trans (Homeomorph.addRight v))
    let O : Set SpaceTime := {x | x.2 ∈ Ioo (0 : ℝ) 1} ∩
      (Γ.source ∩ Γ ⁻¹' {y | 0 < y.1.1 + (1 - (Γ (χ q)).1.1)})
    have hO : IsOpen O := (isOpen_Ioo.preimage continuous_snd).inter
      (Γ.isOpen_inter_preimage (isOpen_lt continuous_const (by fun_prop)))
    have h0 : ∀ x, ψ x = coordEquiv (Γ x) + v := fun x => rfl
    refine ⟨ψ.restrOpen O hO, ⟨hs, hint, hs, ?_⟩, ?_, ?_, fun x hx => ?_, fun x hx => ?_⟩
    · change (0 : ℝ) < (Γ (χ q)).1.1 + (1 - (Γ (χ q)).1.1)
      linarith
    · exact ((coordEquiv.contDiff.comp_contDiffOn hΓ).add contDiffOn_const).mono fun x hx => hx.1
    · have := hΓ'.comp (s := (coordEquiv.toHomeomorph.trans (Homeomorph.addRight v)).symm ⁻¹'
        Γ.target) ((coordEquiv.symm.contDiff.comp
          (contDiff_id.add (contDiff_const (c := -v)))).contDiffOn) fun y hy => hy
      exact this.mono fun y hy => hy.1
    · have hx0 : 0 < (Γ x).1.1 + (1 - (Γ (χ q)).1.1) := hx.2.2.2
      refine iff_of_true (Ioo_subset_Icc_self hx.2.1) ?_
      change 0 ≤ ψ x 0
      simpa [h0, coordEquiv, v] using hx0.le
    · have hx0 : 0 < (Γ x).1.1 + (1 - (Γ (χ q)).1.1) := hx.2.2.2
      change _ ↔ 0 ≤ ψ x 0 ∧ ψ x 2 = 0 ∧ ψ x 3 = 0
      have hI : x.2 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx.2.1
      simp only [h0, coordEquiv, v]
      simp [surface, hS x hx.1, hI.1, hI.2, Prod.ext_iff, hx0.le]
  · obtain ⟨n, L, J, hJ, hpJ, hcol⟩ : ∃ (n : ℕ)
        (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (J : Set ℝ),
        IsOpen J ∧ p.2 ∈ J ∧ IsCollarOn S.carrier S.coframe J L := by
      rcases hp.2.1.lt_or_eq with h0 | h0
      · obtain ⟨ε, hε, hcol⟩ := S.top'
        have h1 : 1 ≤ p.2 := not_lt.1 fun h1 => hint ⟨h0, h1⟩
        exact ⟨n₁, L₁, _, isOpen_Ioi, show 1 - ε < p.2 by linarith, fun t ht => hcol t ht⟩
      · obtain ⟨ε, hε, hcol⟩ := S.bottom'
        exact ⟨n₀, L₀, _, isOpen_Iio, show p.2 < ε by linarith, fun t ht => hcol t ht⟩
    obtain ⟨φ, hps, hφ, hφ', hslab, hmem⟩ := Canon.LinkCobordism.Product.exists_productChart
      L.toPeriodOne (p := p)
      ⟨L.image_toPeriodOne ▸ ((hcol _ hpJ).1 p.1).1 hp.1, hp.2⟩
    refine ⟨φ.restrOpen _ (hJ.preimage continuous_snd), ⟨hps, hpJ⟩, hφ.mono fun x hx => hx.1,
      hφ'.mono fun x hx => hx.1, fun x hx => hslab x hx.1, fun x hx => ?_⟩
    change _ ↔ 0 ≤ φ x 0 ∧ φ x 2 = 0 ∧ φ x 3 = 0
    rw [← hmem x hx.1, L.image_toPeriodOne]
    exact ⟨fun h => ⟨((hcol x.2 hx.2).1 x.1).1 h.1, h.2⟩,
      fun h => ⟨((hcol x.2 hx.2).1 x.1).2 h.1, h.2⟩⟩

/-- The positive frames of the surface in the slab: a tangent frame is positive when in the other
order the orientation of the cobordism is positive on it. -/
def IsSlabFrame (p u v : SpaceTime) : Prop :=
  p ∈ S.surface ∧ u ∈ tangentSpan S.surface p ∧ v ∈ tangentSpan S.surface p ∧
    0 < wedge (S.coframe p) v u

/-- An end of the surface in the slab is the link of that end, with its orientation. -/
theorem isOrientedSlice_end {n : ℕ}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1)
    (h : (∀ x, (x, t) ∈ S.carrier ↔ x ∈ L.carrier) ∧
      ∀ i s, S.coframe (L i s, t) = collarCoframe (deriv (L i) s))
    {J : Set ℝ} (hJ : IsOpen J) (htJ : t ∈ J) (hcol : IsCollarOn S.carrier S.coframe J L) :
    Canon.IsOrientedSlice S.surface S.IsSlabFrame t L.toPeriodOne := by
  refine ⟨?_, ?_⟩
  · ext x
    rw [L.image_toPeriodOne]
    exact ⟨fun hx => (h.1 x).1 hx.1, fun hx => ⟨(h.1 x).2 hx, ht⟩⟩
  intro (i : Fin n) s
  let y := 2 * Real.pi * s
  have hξ : IsPositiveChart S.carrier S.coframe (Ioo (y - Real.pi) (y + Real.pi) ×ˢ J)
      (fun r : ℝ × ℝ => (L i r.1, r.2)) := by
    refine (isPositiveChart_cylinderMap L S.coframe i hJ y le_rfl fun τ hτ s => ?_).of_inter_eq
      (U₀ := {p | p.2 ∈ J}) (hJ.preimage continuous_snd) ?_ (fun r hr => hr.2) fun _ _ => rfl
    · rw [(hcol τ hτ).2 i s]
      exact wedge_collarCoframe_pos (L.deriv_ne_zero i s)
    · ext r
      exact ⟨fun hr => ⟨((hcol r.2 hr.2).1 r.1).2 hr.1, hr.2⟩,
        fun hr => ⟨((hcol r.2 hr.2).1 r.1).1 hr.1, hr.2⟩⟩
  have hy : (y, t) ∈ Ioo (y - Real.pi) (y + Real.pi) ×ˢ J :=
    ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, htJ⟩
  have hp : (L i y, t) ∈ S.surface := ⟨(h.1 _).2 (mem_iUnion.2 ⟨i, y, rfl⟩), ht⟩
  have hd : deriv (L.toPeriodOne.curve i) s = (2 * Real.pi) • deriv (L i) y :=
    Link.deriv_curve_comp_const_mul (L i) _ s
  refine ⟨((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ)), one_pos, hp, ?_, ?_, ?_⟩
  · change _ ∈ tangentSpan S.surface (L i y, t)
    rw [S.tangentSpan_surface hξ hy hp]
    exact ⟨(0, 1), by simpa using L.fderiv_cylinderMap_snd i (y, t)⟩
  · change _ ∈ tangentSpan S.surface (L i y, t)
    rw [S.tangentSpan_surface hξ hy hp, hd]
    refine ⟨(2 * Real.pi, 0), ?_⟩
    rw [ContinuousLinearMap.coe_coe, continuousLinearMap_apply_prodMk,
      L.fderiv_cylinderMap_fst, L.fderiv_cylinderMap_snd]
    simp
  · change 0 < Knot.wedge (S.coframe (L i y, t)) _ _
    rw [h.2 i y, hd]
    have := wedge_collarCoframe_pos (L.deriv_ne_zero i y)
    simp only [wedge, collarCoframe] at this ⊢
    simp only [ContinuousLinearMap.coprod_apply, coe_innerSL_apply, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_real_eq_id, id_eq, zero_apply, add_zero, ContinuousLinearMap.id_apply, zero_add,
      mul_one, inner_zero_right, mul_zero, sub_zero, map_smul, smul_eq_mul, gt_iff_lt] at this ⊢
    exact mul_pos (by positivity) this

/-- The positive frames of the surface in the slab are those of a continuous form. -/
theorem exists_slabForm : ∃ form : SpaceTime → SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ,
    ContinuousOn form S.surface ∧ (∀ p ∈ S.surface, ∀ u, form p u u = 0) ∧
    (∀ p ∈ S.surface, ∀ u ∈ tangentSpan S.surface p, ∀ v ∈ tangentSpan S.surface p,
      LinearIndependent ℝ ![u, v] → form p u v ≠ 0) ∧
    ∀ p u v, S.IsSlabFrame p u v ↔ p ∈ S.surface ∧ u ∈ tangentSpan S.surface p ∧
      v ∈ tangentSpan S.surface p ∧ 0 < form p u v := by
  obtain ⟨B, hB, halt, hpos⟩ := S.exists_surfaceForm
  have : ContinuousNeg (SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ) :=
    ⟨(inferInstance : IsTopologicalAddGroup
      (SpaceTime →L[ℝ] SpaceTime →L[ℝ] ℝ)).continuous_neg⟩
  refine ⟨fun p => -B p, hB.neg.continuousOn, fun p _ u => by simp [halt], ?_, fun p u v => ?_⟩
  · intro p hp u hu v hv hli h0
    obtain ⟨V, φ, h, q, hq, rfl⟩ := S.exists_chart' p hp.1
    rw [S.tangentSpan_surface h hq hp] at hu hv
    obtain ⟨z, rfl⟩ := hu
    obtain ⟨w, rfl⟩ := hv
    simp only [ContinuousLinearMap.coe_coe, neg_apply, neg_eq_zero,
      form_fderiv _ (halt _) z w, mul_eq_zero, (hpos V φ h q hq hp).ne', or_false] at h0
    rw [LinearIndependent.pair_iff] at hli
    obtain ⟨a, c⟩ := z
    obtain ⟨b, d⟩ := w
    obtain ⟨hd, hc⟩ := hli d (-c) (by
      simp only [ContinuousLinearMap.coe_coe, ← map_smul, ← map_add, Prod.smul_mk, Prod.mk_add_mk,
        smul_eq_mul]
      rw [show d * a + -c * b = 0 by linarith, show d * c + -c * d = 0 by ring]
      exact map_zero _)
    obtain ⟨hb, ha⟩ := hli b (-a) (by
      simp only [ContinuousLinearMap.coe_coe, ← map_smul, ← map_add, Prod.smul_mk, Prod.mk_add_mk,
        smul_eq_mul]
      rw [show b * a + -a * b = 0 by ring, show b * c + -a * d = 0 by linarith]
      exact map_zero _)
    rw [neg_eq_zero] at hc ha
    subst hc ha
    exact one_ne_zero (hli 1 0 (by
      rw [zero_smul, add_zero, one_smul]
      exact map_zero _)).1
  · refine and_congr_right fun hp => and_congr_right fun hu => and_congr_right fun hv => ?_
    obtain ⟨V, φ, h, q, hq, rfl⟩ := S.exists_chart' p hp.1
    rw [S.tangentSpan_surface h hq hp] at hu hv
    obtain ⟨z, rfl⟩ := hu
    obtain ⟨w, rfl⟩ := hv
    simp only [ContinuousLinearMap.coe_coe, neg_apply]
    rw [wedge_fderiv _ w z, form_fderiv _ (halt _) z w]
    have h1 := h.wedge_pos hq
    have h2 := hpos V φ h q hq hp
    rw [← neg_mul, mul_pos_iff_of_pos_right h1, mul_pos_iff_of_pos_right h2]
    constructor <;> intro <;> linarith

/-- The cobordism of links of period one that is the surface of `S` in the slab. -/
def toSlab : Canon.LinkCobordism L₀.toPeriodOne L₁.toPeriodOne where
  carrier := S.surface
  IsPositiveFrame := S.IsSlabFrame
  isCompact := S.isCompact'
  exists_chart := fun _ hp => S.exists_slabChart hp
  exists_form := S.exists_slabForm
  slice_zero := by
    obtain ⟨ε, hε, hcol⟩ := S.bottom'
    exact S.isOrientedSlice_end (L := L₀) (t := 0) (by simp) (hcol 0 hε) (J := Iio ε) isOpen_Iio
      hε fun t ht => hcol t ht
  slice_one := by
    obtain ⟨ε, hε, hcol⟩ := S.top'
    exact S.isOrientedSlice_end (L := L₁) (t := 1) (by simp) (hcol 1 (by linarith))
      (J := Ioi (1 - ε)) isOpen_Ioi (show 1 - ε < 1 by linarith) fun t ht => hcol t ht

@[simp] theorem carrier_toSlab : S.toSlab.carrier = S.surface := rfl

/-- The positive frames of the cobordism in the slab, read in a positive parametrization. -/
theorem isPositiveFrame_toSlab_iff {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → SpaceTime}
    (h : IsPositiveChart S.carrier S.coframe V φ) {q : ℝ × ℝ} (hq : q ∈ V)
    (hp : φ q ∈ S.surface) {u v : SpaceTime} :
    S.toSlab.IsPositiveFrame (φ q) u v ↔ ∃ z w : ℝ × ℝ,
      u = fderiv ℝ φ q z ∧ v = fderiv ℝ φ q w ∧ z.1 * w.2 - z.2 * w.1 < 0 := by
  change S.IsSlabFrame (φ q) u v ↔ _
  rw [IsSlabFrame, S.tangentSpan_surface h hq hp]
  have h1 := h.wedge_pos hq
  constructor
  · rintro ⟨-, ⟨z, rfl⟩, ⟨w, rfl⟩, hpos⟩
    rw [ContinuousLinearMap.coe_coe, wedge_fderiv _ w z, mul_pos_iff_of_pos_right h1] at hpos
    exact ⟨z, w, rfl, rfl, by linarith⟩
  · rintro ⟨z, w, rfl, rfl, hneg⟩
    refine ⟨hp, ⟨z, rfl⟩, ⟨w, rfl⟩, ?_⟩
    rw [wedge_fderiv _ w z]
    exact mul_pos (by linarith) h1

/-- Isotopic cobordisms stay isotopic relative to the boundary in the slab. -/
theorem isIsotopicRelBoundary_toSlab {S S' : LinkCobordism L₀ L₁} (h : S.IsotopicB S') :
    S.toSlab.IsIsotopicRelBoundary S'.toSlab := by
  obtain ⟨ψ, hsm, h0, hfix, himg, hch⟩ := h
  have hslab : ∀ u p, (ψ u p).2 ∈ Icc (0 : ℝ) 1 ↔ p.2 ∈ Icc (0 : ℝ) 1 := by
    intro u p
    constructor
    · intro h1
      by_contra h2
      rw [hfix u p (by
        rw [mem_Icc, not_and_or, not_le, not_le] at h2
        exact h2.imp le_of_lt le_of_lt)]
        at h1
      exact h2 h1
    · intro h1
      by_contra h2
      have h3 := hfix u (ψ u p)
        (by rw [mem_Icc, not_and_or, not_le, not_le] at h2; exact h2.imp le_of_lt le_of_lt)
      rw [(ψ u).injective h3] at h2
      exact h2 h1
  have hsurf : ψ 1 '' S.surface = S'.surface := by
    ext p
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨himg ▸ mem_image_of_mem _ hr.1, (hslab 1 r).2 hr.2⟩
    · rintro ⟨hp, hpI⟩
      rw [← himg] at hp
      obtain ⟨r, hr, rfl⟩ := hp
      exact ⟨r, ⟨hr, (hslab 1 r).1 hpI⟩, rfl⟩
  refine ⟨fun u => (ψ u).toEquiv, hsm, contDiff_symm_family ψ hsm, Equiv.ext h0,
    fun s x => ⟨hfix s _ (Or.inl le_rfl), hfix s _ (Or.inr le_rfl)⟩, fun s p => hslab s p, hsurf,
    fun p u v hpos => ?_⟩
  have hp : p ∈ S.surface := hpos.1
  obtain ⟨V, φ, hφ, q, hq, rfl⟩ := S.exists_chart' p hp.1
  obtain ⟨z, w, rfl, rfl, hzw⟩ := (S.isPositiveFrame_toSlab_iff hφ hq hp).1 hpos
  refine (S'.isPositiveFrame_toSlab_iff (hch V φ hφ) hq ?_).2 ⟨z, w, ?_, ?_, hzw⟩
  · exact hsurf ▸ mem_image_of_mem _ hp
  all_goals
    rw [fderiv_comp q ((ψ 1).contMDiff.contDiff.differentiable (by simp) _)
      (hφ.differentiableAt hq)]
    rfl

/-- The product cobordism becomes a cylinder. -/
theorem isCylinder_toSlab (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀) :
    (cylinder L).toSlab.IsCylinder := by
  change (cylinder L).surface = L.toPeriodOne.image ×ˢ Icc (0 : ℝ) 1
  rw [L.image_toPeriodOne]
  rfl

/-- In the slab a stack runs each cobordism, with its positive frames, in one half of the time. -/
theorem toSlab_stack_spec (S : LinkCobordism L₀ L₁) (S' : LinkCobordism L₁ L₂) :
    (S.stack S').toSlab.carrier = (fun p => (p.1, p.2 / 2)) '' S.surface ∪
        (fun p => (p.1, (1 + p.2) / 2)) '' S'.surface ∧
      (∀ p u v, S.toSlab.IsPositiveFrame p u v →
        (S.stack S').toSlab.IsPositiveFrame (p.1, p.2 / 2) (u.1, u.2 / 2) (v.1, v.2 / 2)) ∧
      ∀ p u v, S'.toSlab.IsPositiveFrame p u v →
        (S.stack S').toSlab.IsPositiveFrame (p.1, (1 + p.2) / 2) (u.1, u.2 / 2) (v.1, v.2 / 2) := by
  have himg : (S.stack S').surface = (fun p => (p.1, p.2 / 2)) '' S.surface ∪
      (fun p => (p.1, (1 + p.2) / 2)) '' S'.surface := by
    ext ⟨x, t⟩
    constructor
    · rintro ⟨hc, h0, h1⟩
      have h0 : 0 ≤ t := h0
      have h1 : t ≤ 1 := h1
      rcases hc with ⟨ht, hx⟩ | ⟨ht, hx⟩
      · have ht : t ≤ 1 / 2 := ht
        exact Or.inl ⟨(x, 2 * t), ⟨hx, (show 0 ≤ 2 * t by linarith),
          (show 2 * t ≤ 1 by linarith)⟩, Prod.ext rfl (show 2 * t / 2 = t by ring)⟩
      · have ht : 1 / 2 ≤ t := ht
        exact Or.inr ⟨(x, 2 * t - 1), ⟨hx, (show 0 ≤ 2 * t - 1 by linarith),
          (show 2 * t - 1 ≤ 1 by linarith)⟩, Prod.ext rfl (show (1 + (2 * t - 1)) / 2 = t by ring)⟩
    · rintro (⟨⟨y, τ⟩, ⟨hy, hτ0, hτ1⟩, h⟩ | ⟨⟨y, τ⟩, ⟨hy, hτ0, hτ1⟩, h⟩) <;>
        (have hτ0 : 0 ≤ τ := hτ0; have hτ1 : τ ≤ 1 := hτ1; obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h)
      · refine ⟨Or.inl ⟨show τ / 2 ≤ 1 / 2 by linarith, ?_⟩, show 0 ≤ τ / 2 by linarith,
          show τ / 2 ≤ 1 by linarith⟩
        simpa [mul_div_cancel₀] using hy
      · refine ⟨Or.inr ⟨show 1 / 2 ≤ (1 + τ) / 2 by linarith, ?_⟩,
          show 0 ≤ (1 + τ) / 2 by linarith, show (1 + τ) / 2 ≤ 1 by linarith⟩
        simpa [mul_div_cancel₀] using hy
  refine ⟨himg, fun p u v h => ?_, fun p u v h => ?_⟩
  · obtain ⟨hp, hu, hv, hpos⟩ := h
    have hd : HasFDerivAt (fun p : SpaceTime => (p.1, p.2 / 2)) (timeScale 2⁻¹) p :=
      hasFDerivAt_prodMk_fst_comp_snd
        (by simpa using (hasDerivAt_id p.2).div_const (2 : ℝ))
    have hmaps : MapsTo (fun p : SpaceTime => (p.1, p.2 / 2)) S.surface (S.stack S').surface :=
      fun r hr => himg ▸ Or.inl (mem_image_of_mem _ hr)
    have hw : ∀ w : SpaceTime, timeScale 2⁻¹ w = (w.1, w.2 / 2) := fun w => by simp [div_eq_inv_mul]
    refine ⟨hmaps hp, ?_, ?_, ?_⟩
    · exact Eq.subst (motive := fun z => z ∈ tangentSpan _ _) (hw u)
        (Canon.tangentSpan_le_comap hd.hasFDerivWithinAt hmaps hu)
    · exact Eq.subst (motive := fun z => z ∈ tangentSpan _ _) (hw v)
        (Canon.tangentSpan_le_comap hd.hasFDerivWithinAt hmaps hv)
    · change 0 < Knot.wedge (if p.2 / 2 ≤ 1 / 2 then _ else _) _ _
      rw [if_pos (by linarith [hp.2.2]), wedge_rescaleCoframe]
      simpa [mul_div_cancel₀] using mul_pos (inv_pos.2 two_pos) hpos
  · obtain ⟨hp, hu, hv, hpos⟩ := h
    have hd : HasFDerivAt (fun p : SpaceTime => (p.1, (1 + p.2) / 2)) (timeScale 2⁻¹) p :=
      hasFDerivAt_prodMk_fst_comp_snd
        (by simpa using ((hasDerivAt_id p.2).const_add 1).div_const (2 : ℝ))
    have hmaps : MapsTo (fun p : SpaceTime => (p.1, (1 + p.2) / 2)) S'.surface
        (S.stack S').surface := fun r hr => himg ▸ Or.inr (mem_image_of_mem _ hr)
    have hw : ∀ w : SpaceTime, timeScale 2⁻¹ w = (w.1, w.2 / 2) := fun w => by simp [div_eq_inv_mul]
    refine ⟨hmaps hp, ?_, ?_, ?_⟩
    · exact Eq.subst (motive := fun z => z ∈ tangentSpan _ _) (hw u)
        (Canon.tangentSpan_le_comap hd.hasFDerivWithinAt hmaps hu)
    · exact Eq.subst (motive := fun z => z ∈ tangentSpan _ _) (hw v)
        (Canon.tangentSpan_le_comap hd.hasFDerivWithinAt hmaps hv)
    · have hc : (S.stack S').coframe (p.1, (1 + p.2) / 2) = rescaleCoframe 2 (S'.coframe p) := by
        have := ((isPieceOn_stack_right S S') ((1 + p.2) / 2)
          (show 1 / 2 ≤ (1 + p.2) / 2 by linarith [hp.2.1]) p.1).2 (hmaps hp).1
        have e : (2 * ((1 + p.2) / 2) + -1 : ℝ) = p.2 := by ring
        rw [e] at this
        exact this
      change 0 < Knot.wedge ((S.stack S').coframe (p.1, (1 + p.2) / 2)) _ _
      rw [hc, wedge_rescaleCoframe]
      simpa [mul_div_cancel₀] using mul_pos (inv_pos.2 two_pos) hpos

/-- A stack becomes a composite. -/
theorem isComposite_toSlab (S : LinkCobordism L₀ L₁) (S' : LinkCobordism L₁ L₂) :
    S.toSlab.IsComposite S'.toSlab (S.stack S').toSlab :=
  ⟨S.toSlab, S'.toSlab, .refl _, .refl _, toSlab_stack_spec S S'⟩

/-- The Euler characteristic of the surface is that of the cobordism in the slab. -/
theorem eulerCharacteristic_toSlab :
    Canon.eulerCharacteristic S.toSlab.carrier =
      AlgebraicTopology.eulerCharacteristic S.surface :=
  (AlgebraicTopology.eulerCharacteristic_eq_other _).symm

end Knot.LinkCobordism
