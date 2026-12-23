import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Extremum.Margins

/-!
# The disc of a squeezed member

At a margin the points of the plane whose height is below the cube of the margin times the width
form an open set inside the disc of the margin.  The points over them are exactly the points of
the member with that height, so they give one patch of the family squeezed to these heights.

## Main definitions

* `CobordismLow.Sites.discDomain`: the points of small height.

## Main results

* `CobordismLow.Sites.IsExtremum.exists_coords_of_height`: the points of small height are over
  the disc.
* `CobordismLow.Sites.IsExtremum.isPatchOf_disc`: the patch.
-/

open Set Filter Function Metric Canon Canon.Bordism
open CobordismLow.DimensionTwo.Framed (labelType)
open scoped ContDiff Topology

noncomputable section

namespace CobordismLow.Sites

variable {m : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory}
  (σ : StructuredFamily (fieldStructure labelType) m k a) (ε : ℝ)
  (ρ : Canon.TopologicalSimplex a.len → ℝ)

/-- The points of the plane of height less than the cube of the margin times the width. -/
def discDomain : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex a.len) :=
  {q | ε * heightAt σ ρ q < ρ q.2 ^ 3 * outerWidth σ ε q.2}

variable {σ ε ρ} (hσ : IsExtremum σ ε) (hρ : ∀ s, AllowsMargin σ ε s (ρ s))
include hσ hρ

/-- The origin is in the disc. -/
theorem IsExtremum.zero_mem_discDomain (hε : ε = 1 ∨ ε = -1)
    (s : Canon.TopologicalSimplex a.len) : ((0 : Fin 2 → ℝ), s) ∈ discDomain σ ε ρ := by
  show ε * scaleExtension (timeAt σ) ρ (0, s) < _
  rw [(hσ.isCriticalFamily_timeAt.scaleExtension_zero hρ s).1, mul_zero]
  exact mul_pos (pow_pos (hρ s).1 3) (hσ.outerWidth_pos hε s)

omit hσ in
/-- The disc of twice the margin is in the domain of the coordinates. -/
theorem AllowsMargin.mem_coordDomain_of_norm_le {q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len}
    (hq : ‖q.1‖ ≤ 2 * ρ q.2) : q ∈ coordDomain σ := by
  have hpos := (hρ q.2).1
  have := ((hρ q.2).2.2 _ ⟨hpos.le, le_rfl⟩).mem ((ρ q.2)⁻¹ • q.1) (by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hpos.le,
      inv_mul_le_iff₀ hpos]
    linarith)
  rwa [smul_inv_smul₀ hpos.ne'] at this

/-- In the closed disc of the margin the last time is that of the centre plus the height. -/
theorem IsExtremum.coordPoint_snd {q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len}
    (hq : ‖q.1‖ ≤ ρ q.2) :
    (coordPoint σ q).2 1 = (centre σ q.2).2 1 + heightAt σ ρ q := by
  rw [heightAt, hσ.isCriticalFamily_timeAt.scaleExtension_eq hρ hq, timeAt]
  exact (add_sub_cancel _ _).symm

variable (hc : Continuous ρ)
include hc

/-- The disc is open. -/
theorem IsExtremum.isOpen_discDomain : IsOpen (discDomain σ ε ρ) :=
  isOpen_lt (continuous_const.mul (continuousOn_univ.1
    (hσ.isCriticalFamily_timeAt.isSmoothAlongFibres_scaleExtension hρ hc).continuousOn))
    (((hc.pow 3).comp continuous_snd).mul (hσ.continuous_outerWidth.comp continuous_snd))

/-- The disc is inside the disc of the margin and in the domain of the coordinates. -/
theorem IsExtremum.discDomain_spec {q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len}
    (hq : q ∈ discDomain σ ε ρ) : ‖q.1‖ < ρ q.2 ∧ q ∈ coordDomain σ ∧
      (coordPoint σ q).2 1 = (centre σ q.2).2 1 + heightAt σ ρ q := by
  have hlt := AllowsMargin.norm_lt hσ hρ hc (le_of_lt hq)
  exact ⟨hlt, AllowsMargin.mem_coordDomain_of_norm_le hρ (by linarith [(hρ q.2).1]),
    hσ.coordPoint_snd hρ hlt.le⟩

omit hσ hρ hc in
/-- The segment from the centre to a point of small height stays in the coordinates and has small
height. -/
theorem IsPatchOf.segment_mem_of_height {N : ℕ}
    {dom : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex a.len)}
    {φ : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × (Fin 2 → ℝ)}
    {F : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → ℝ}
    (h : IsPatchOf σ.family.total univ dom φ) (hF : IsSmoothAlongFibres F univ)
    (hsign : ∀ q v, v ≠ 0 → 0 < ε * fibreDeriv (fibreDeriv F) q v v)
    (ht : ∀ q ∈ dom, (φ q).2 1 = F q) (hε : ε = 1 ∨ ε = -1) {x₀ x : Fin 2 → ℝ}
    {s : Canon.TopologicalSimplex a.len} (hz : fibreDeriv F (x₀, s) = 0) (hzd : (x₀, s) ∈ dom)
    (hxd : (x, s) ∈ dom) {δ : ℝ} (hlt : ε * (F (x, s) - F (x₀, s)) < δ) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) :
    (x₀ + r • (x - x₀), s) ∈ dom ∧ ε * (F (x₀ + r • (x - x₀), s) - F (x₀, s)) < δ := by
  rcases eq_or_ne x x₀ with rfl | hne
  · simpa using And.intro hxd hlt
  have hmono := (extremum_radial hF hsign hz hne).monotoneOn
  have h₀ : ε * F (x₀, s) ≤ ε * F (x₀ + r • (x - x₀), s) := by
    simpa using hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hr.1) hr.1
  have h₁ : ε * F (x₀ + r • (x - x₀), s) ≤ ε * F (x, s) := by
    simpa using hmono (mem_Ici.2 hr.1) (mem_Ici.2 zero_le_one) hr.2
  refine ⟨?_, by linarith⟩
  have hR := h.setOf_eq_extremumDisc hF hsign ht hzd hz
  have hz' := hR.subset (show x₀ ∈ {u | (u, s) ∈ dom} from hzd)
  have hx' := hR.subset (show x ∈ {u | (u, s) ∈ dom} from hxd)
  refine hR.symm.subset (show F (x₀ + r • (x - x₀), s) ∈ Ioo _ _ from ?_)
  rcases hε with rfl | rfl
  · exact ⟨hz'.1.trans_le (by linarith), lt_of_le_of_lt (by linarith) hx'.2⟩
  · exact ⟨hx'.1.trans_le (by linarith), lt_of_le_of_lt (by linarith) hz'.2⟩

/-- A point of small height is over a point of the disc. -/
theorem IsExtremum.exists_coords_of_height (hε : ε = 1 ∨ ε = -1) {e : Ambient 2}
    {s : Canon.TopologicalSimplex a.len} (he : (e, s) ∈ σ.family.total)
    (hlt : ε * (e.2 1 - (centre σ s).2 1) < ρ s ^ 3 * outerWidth σ ε s) :
    ∃ y, (y, s) ∈ discDomain σ ε ρ ∧ coordPoint σ (y, s) = e := by
  obtain ⟨N, dom, φ, F, h, hF, hsign, ht⟩ := hσ.form
  obtain ⟨x₀, hx₀⟩ := hσ.exists_coords h hF hsign ht
  obtain ⟨hzd, hz, hzc⟩ := hx₀ s
  obtain ⟨x, hxd, rfl⟩ := exists_param h he
  have htime : ∀ w, (w, s) ∈ dom → (inclLinear 2 N (φ (w, s))).2 1 = F (w, s) :=
    fun w hw ↦ ht _ hw
  have hcz : (centre σ s).2 1 = F (x₀ s, s) := by rw [← hzc, htime _ hzd]
  rw [htime _ hxd, hcz] at hlt
  set γ : ℝ → Fin 2 → ℝ := fun r ↦ x₀ s + r • (x - x₀ s)
  set A : Set (Fin 2 → ℝ) := γ '' Icc 0 1
  have hA : ∀ w ∈ A, (w, s) ∈ dom ∧
      ε * (F (w, s) - F (x₀ s, s)) < ρ s ^ 3 * outerWidth σ ε s := by
    rintro _ ⟨r, hr, rfl⟩
    exact h.segment_mem_of_height hF hsign ht hε hz hzd hxd hlt hr
  set U : Set (Fin 2 → ℝ) := {w | ∃ y, (y, s) ∈ discDomain σ ε ρ ∧ (w, s) ∈ dom ∧
    coordPoint σ (y, s) = inclLinear 2 N (φ (w, s))}
  have hUo : IsOpen U := isOpen_iff_mem_nhds.2 fun w ⟨y, hy, hwd, hye⟩ ↦ by
    obtain ⟨V, θ, hV, hyV, hθ, hall⟩ :=
      hσ.exists_local_inverse h (hσ.discDomain_spec hρ hc hy).2.1
    obtain ⟨-, hθd, hθe, hinj⟩ := hall _ hyV
    obtain rfl : θ (y, s) = w := (Prod.ext_iff.1 (h.injOn hθd hwd
      (Prod.ext (LeftInverse.injective projLinear_inclLinear (hθe.trans hye)) rfl))).1
    have hd : HasStrictFDerivAt (fun z ↦ θ (z, s))
        (LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv.toContinuousLinearMap y :=
      (hθ.1 (y, s) hyV).hasStrictFDerivAt' (hθ.hasFDerivAt (q := (y, s)) hyV) (by simp)
    rw [← hd.map_nhds_eq_of_equiv, mem_map]
    filter_upwards [((hσ.isOpen_discDomain hρ hc).inter hV).preimage
      (Continuous.prodMk_left s) |>.mem_nhds ⟨hy, hyV⟩] with z hz
    exact ⟨z, hz.1, (hall _ hz.2).2.1, (hall _ hz.2).2.2.1.symm⟩
  have hcl : closure U ∩ A ⊆ U := by
    rintro w ⟨hw, hwA⟩
    obtain ⟨hwd, hwlt⟩ := hA w hwA
    have hball : ∀ y ∈ closedBall (0 : Fin 2 → ℝ) (ρ s), (y, s) ∈ coordDomain σ := fun y hy ↦
      AllowsMargin.mem_coordDomain_of_norm_le hρ (q := (y, s))
        ((mem_closedBall_zero_iff.1 hy).trans (le_mul_of_one_le_left (hρ s).1.le one_le_two))
    have hK : IsCompact ((fun y ↦ inclLinear 2 (coordBound σ)
        (projLinear 2 (coordBound σ) (coordPoint σ (y, s)))) '' closedBall 0 (ρ s)) :=
      (isCompact_closedBall _ _).image_of_continuousOn
        ((inclLinear 2 _).continuous.comp_continuousOn
          (hσ.isSmoothAlongFibres_coordPoint.continuousOn.comp
            (Continuous.continuousOn (Continuous.prodMk_left s)) hball))
    have hg : ContinuousAt (fun w ↦ inclLinear 2 N (φ (w, s))) w :=
      (inclLinear 2 N).continuous.continuousAt.comp
        (ContinuousAt.comp (f := fun w ↦ (w, s)) (x := w)
          (h.smooth.continuousOn.continuousAt (h.isOpen.mem_nhds hwd))
          (Continuous.prodMk_left s).continuousAt)
    have hsub : (fun w ↦ inclLinear 2 N (φ (w, s))) '' U ⊆ (fun y ↦ inclLinear 2 (coordBound σ)
        (projLinear 2 (coordBound σ) (coordPoint σ (y, s)))) '' closedBall 0 (ρ s) := by
      rintro _ ⟨w', ⟨y, hy, -, hye⟩, rfl⟩
      obtain ⟨hyn, hyd, -⟩ := hσ.discDomain_spec hρ hc hy
      exact ⟨y, mem_closedBall_zero_iff.2 hyn.le,
        (inclLinear_projLinear_coordBound (hσ.coordPoint_spec hyd).1).trans hye⟩
    obtain ⟨y, hy, hye⟩ := hK.isClosed.closure_subset_iff.2 hsub (mem_closure_image hg hw)
    simp only [inclLinear_projLinear_coordBound (hσ.coordPoint_spec (hball y hy)).1] at hye
    refine ⟨y, ?_, hwd, hye⟩
    have hy' : (coordPoint σ (y, s)).2 1 = (centre σ s).2 1 + heightAt σ ρ (y, s) :=
      hσ.coordPoint_snd hρ (q := (y, s)) (mem_closedBall_zero_iff.1 hy)
    rw [hye, htime w hwd, hcz] at hy'
    show ε * heightAt σ ρ (y, s) < _
    rwa [show heightAt σ ρ (y, s) = F (w, s) - F (x₀ s, s) by linarith]
  have hAc : IsPreconnected A :=
    isPreconnected_Icc.image γ (Continuous.continuousOn (by fun_prop))
  have hne : (A ∩ U).Nonempty := ⟨x₀ s, ⟨0, left_mem_Icc.2 zero_le_one, by simp [γ]⟩, 0,
    hσ.zero_mem_discDomain hρ hε s, hzd, by rw [hσ.coordPoint_zero, hzc]⟩
  obtain ⟨y, hy, -, hye⟩ := hAc.subset_of_closure_inter_subset hUo hne hcl
    (show x ∈ A from ⟨1, right_mem_Icc.2 zero_le_one, by simp [γ]⟩)
  exact ⟨y, hy, hye⟩

/-- **The disc is a patch of the points of small height.** -/
theorem IsExtremum.isPatchOf_disc (hε : ε = 1 ∨ ε = -1) {M : Set (Point 2 a.len)}
    (hM : ∀ p, p ∈ M ↔ p ∈ σ.family.total ∧
      ε * (p.1.2 1 - (centre σ p.2).2 1) < ρ p.2 ^ 3 * outerWidth σ ε p.2) :
    IsPatchOf M univ (discDomain σ ε ρ)
      (fun q ↦ projLinear 2 (coordBound σ) (coordPoint σ q)) where
  isOpen := hσ.isOpen_discDomain hρ hc
  smooth := hσ.isSmoothAlongFibres_coordPoint.mono fun _ hq ↦ (hσ.discDomain_spec hρ hc hq).2.1
  injOn q hq q' hq' e := by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    obtain ⟨hm, hy, -⟩ := hσ.coordPoint_spec (hσ.discDomain_spec hρ hc hq).2.1
    obtain ⟨hm', hy', -⟩ := hσ.coordPoint_spec (hσ.discDomain_spec hρ hc hq').2.1
    have ep : coordPoint σ q = coordPoint σ q' := by
      rw [← inclLinear_projLinear_coordBound hm, ← inclLinear_projLinear_coordBound hm']
      exact congrArg _ e₁
    refine Prod.ext ?_ e₂
    rw [← hy, ← hy', ep]
    exact congrArg (fun t ↦ coordAt σ t (coordPoint σ q')) e₂
  injective_fibreDeriv q hq := by
    obtain ⟨y, s⟩ := q
    have hd := hσ.isSmoothAlongFibres_coordPoint.hasFDerivAt (q := (y, s))
      (hσ.discDomain_spec hρ hc hq).2.1
    have h₁ := (centreCoords σ s).hasFDerivAt.comp y
      (hd.sub_const (projLinear 2 (coordBound σ) (centre σ s)))
    have h₂ : HasFDerivAt (fun z : Fin 2 → ℝ ↦ coordAt σ s (coordPoint σ (z, s)))
        (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) y := by
      refine (hasFDerivAt_id y).congr_of_eventuallyEq ?_
      filter_upwards [((hσ.isOpen_discDomain hρ hc).preimage
        (Continuous.prodMk_left s)).mem_nhds hq] with z hz
      exact (hσ.coordPoint_spec (hσ.discDomain_spec hρ hc hz).2.1).2.1
    have e := h₁.unique h₂
    intro v w hvw
    have hv := congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ ↦ L v) e
    have hw := congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ ↦ L w) e
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hv hw
    rw [← hv, ← hw, hvw]
  image_eq := by
    ext ⟨e, s⟩
    rw [univ_inter, hM]
    constructor
    · rintro ⟨⟨y, t⟩, hq, hqe⟩
      obtain ⟨-, hd, ht⟩ := hσ.discDomain_spec hρ hc hq
      have hm := (hσ.coordPoint_spec hd).1
      simp only [inclPoint_eq, inclLinear_projLinear_coordBound hm, Prod.mk.injEq] at hqe
      obtain ⟨rfl, rfl⟩ := hqe
      refine ⟨hm, ?_⟩
      show ε * ((coordPoint σ (y, t)).2 1 - (centre σ t).2 1) < _
      rw [ht, add_sub_cancel_left]
      exact hq
    · rintro ⟨he, hlt⟩
      obtain ⟨y, hy, rfl⟩ := hσ.exists_coords_of_height hρ hc hε he hlt
      exact ⟨(y, s), hy, by simp [inclPoint_eq, inclLinear_projLinear_coordBound he]⟩

end CobordismLow.Sites
