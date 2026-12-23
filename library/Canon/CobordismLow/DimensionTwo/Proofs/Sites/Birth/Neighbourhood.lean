import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Allowed
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Window

/-!
# Allowed births have neighbourhoods with their form

Let a part around a birth be a fold with positive third derivative.  Its data there are those of
the fold, so the curvature vanishes and, with the slope of the step, the fold is aligned there
with the frame and the label; hence it is so on an open part around the birth.

## Main results

* `CobordismLow.Sites.exists_isBirthForm_of_birthZeroOne`, `exists_isBirthForm_of_birthOneTwo`.
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open CobordismLow.DimensionTwo.Framed
open CobordismLow.Opens (value)
open scoped Topology

noncomputable section

namespace CobordismLow.Sites

variable {m N : ℕ} {k : Fin 2 → ℕ} {b : SimplexCategory}
  {σ : StructuredFamily (fieldStructure labelType) m k b} {W : Set (Point 2 b.len)}
  {dom : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex b.len)}
  {φ : (Fin 2 → ℝ) × Canon.TopologicalSimplex b.len → (Fin N → ℝ) × (Fin 2 → ℝ)}
  {μ : ℝ × Canon.TopologicalSimplex b.len → ℝ} {ε : ℝ}

/-- The frame of a family read in the coordinates of a patch is independent. -/
theorem IsPatchOf.frameDet_coordinateFrame_ne_zero (h : IsPatchOf σ.family.total W dom φ)
    {q : (Fin 2 → ℝ) × Canon.TopologicalSimplex b.len} (hq : q ∈ dom) :
    frameDet (coordinateFrame σ φ q) ≠ 0 := by
  refine frameDet_ne_zero (LinearIndependent.of_comp
    ((inclLinear 2 N).toLinearMap.comp (fibreDeriv φ q).toLinearMap) ?_)
  have hi := ((σ.str : TangentField labelType σ.family.total).isAdmissible
    ⟨_, (h.mem_inter hq).2⟩).1
  exact (funext fun j ↦ h.fibreDeriv_frame hq j :
    ((inclLinear 2 N).toLinearMap.comp (fibreDeriv φ q).toLinearMap) ∘ coordinateFrame σ φ q =
      (value σ ⟨_, (h.mem_inter hq).2⟩).1) ▸ hi

/-- Data allowed at a point of a fold are met by data of the fold. -/
theorem IsPatchOf.exists_foldData (hφ : IsPatchOf σ.family.total W dom φ) (hε : ε ≠ 0)
    (hμ : IsSmoothAlongFibres μ univ)
    (ht : ∀ q ∈ dom, (φ q).2 0 = q.1 0 ∧ (φ q).2 1 = μ (q.1 0, q.2) + ε * q.1 1 ^ 2)
    {q : (Fin 2 → ℝ) × Canon.TopologicalSimplex b.len} (hq : q ∈ dom) {p : σ.family.total}
    (hp : p.1 = inclPoint N (φ q, q.2)) {C : ℝ × ℝ → Ambient 2}
    (hC : IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 C)
    (hcrit : fderiv ℝ (fun ξ ↦ (C ξ).2 1) 0 = 0) {Q : CriticalData → Prop}
    (hQ : IsKernelDetermined Q) (hQC : Q (criticalData C (value σ p).2)) :
    ∃ J, IsFoldData ε (iteratedDeriv 2 (fun x ↦ μ (x, q.2)) (q.1 0))
      (iteratedDeriv 3 (fun x ↦ μ (x, q.2)) (q.1 0)) (coordinateFrame σ φ q)
      (coordinateTag σ φ 0 q) J ∧ Q J := by
  obtain rfl : p = ⟨_, (hφ.mem_inter hq).2⟩ := Subtype.ext hp
  have ha : coordinateTag σ φ 0 q = (value σ ⟨_, (hφ.mem_inter hq).2⟩).2 :=
    congrArg Prod.snd (hφ.coordinateValue_eq hq)
  by_contra hne
  simp only [not_exists, not_and] at hne
  exact (hφ.fold_criticalData hε hμ ht hq rfl (fun j ↦ (hφ.fibreDeriv_frame hq j).symm)
    (hφ.frameDet_coordinateFrame_ne_zero hq) hC hcrit).2 hQ.not
      (fun J hJ ↦ hne J (ha ▸ hJ)) hQC

/-- An open part around a point where a fold with positive third derivative is aligned has the
form of a birth. -/
theorem IsPatchOf.exists_isBirthForm (hφ : IsPatchOf σ.family.total W dom φ)
    (hμ : IsSmoothAlongFibres μ univ) (hR : ∀ s, HasPositiveThird fun x ↦ μ (x, s))
    (ht : ∀ q ∈ dom, (φ q).2 0 = q.1 0 ∧ (φ q).2 1 = μ (q.1 0, q.2) + ε * q.1 1 ^ 2)
    {q : (Fin 2 → ℝ) × Canon.TopologicalSimplex b.len} (hq : q ∈ dom)
    (hA : IsAligned ε (iteratedDeriv 2 (fun x ↦ μ (x, q.2)) (q.1 0)) (coordinateFrame σ φ q)
      (coordinateTag σ φ 0 q)) :
    ∃ W' : Set (Point 2 b.len), IsOpen W' ∧ inclPoint N (φ q, q.2) ∈ W' ∧ IsBirthForm ε σ W' := by
  obtain ⟨W', hW', hWp⟩ :=
    hφ.exists_isPatchOf_subset (fun _ hq ↦ hq.1) (hφ.isOpen_setOf_aligned hμ ε)
  exact ⟨W', hW', (hWp.mem_inter ⟨hq, hA⟩).1, N, _, φ, μ, hWp, hμ, hR,
    fun q hq ↦ ht q hq.1, (isAlignedPatch_iff hWp).2 fun q hq ↦ hq.2⟩

/-- A birth of indices zero and one with a cone slope in a fold of sign one with positive third
derivative has a neighbourhood with the form of such a birth. -/
theorem exists_isBirthForm_of_birthZeroOne (hφ : IsPatchOf σ.family.total W dom φ)
    (hμ : IsSmoothAlongFibres μ univ) (hR : ∀ s, HasPositiveThird fun x ↦ μ (x, s))
    (ht : ∀ q ∈ dom, (φ q).2 0 = q.1 0 ∧ (φ q).2 1 = μ (q.1 0, q.2) + 1 * q.1 1 ^ 2)
    {p : σ.family.total} (hpW : p.1 ∈ W) {C : ℝ × ℝ → Ambient 2}
    (hC : IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 C)
    (hcrit : fderiv ℝ (fun ξ ↦ (C ξ).2 1) 0 = 0)
    (hb : (criticalData C (value σ p).2).IsBirthZeroOne)
    (hs : (criticalData C (value σ p).2).IsConeSlope) :
    ∃ W' : Set (Point 2 b.len), IsOpen W' ∧ p.1 ∈ W' ∧ IsBirthForm 1 σ W' := by
  obtain ⟨q, hq, hqp⟩ : p.1 ∈ (fun q ↦ inclPoint N (φ q, q.2)) '' dom := by
    rw [hφ.image_eq]
    exact ⟨hpW, p.2⟩
  obtain ⟨J, hJ, hJb, hJs⟩ := hφ.exists_foldData one_ne_zero hμ ht hq hqp.symm hC hcrit
    (isKernelDetermined_isBirthZeroOne.and isKernelDetermined_isConeSlope) ⟨hb, hs⟩
  have hd := hφ.frameDet_coordinateFrame_ne_zero hq
  have hc : iteratedDeriv 2 (fun x ↦ μ (x, q.2)) (q.1 0) = 0 := by
    have h₀ := hJb.1
    rw [hJ.hessian.det_eq] at h₀
    simpa [hd] using h₀
  rw [hc] at hJ
  obtain ⟨W', hW', hqW', hform⟩ :=
    hφ.exists_isBirthForm hμ hR ht hq (hc.symm ▸ hJ.isAligned_of_coneSlope hd hJs)
  exact ⟨W', hW', hqp ▸ hqW', hform⟩

/-- A birth of indices one and two with a fold slope in a fold of sign minus one with positive
third derivative has a neighbourhood with the form of such a birth. -/
theorem exists_isBirthForm_of_birthOneTwo (hφ : IsPatchOf σ.family.total W dom φ)
    (hμ : IsSmoothAlongFibres μ univ) (hR : ∀ s, HasPositiveThird fun x ↦ μ (x, s))
    (ht : ∀ q ∈ dom, (φ q).2 0 = q.1 0 ∧ (φ q).2 1 = μ (q.1 0, q.2) + (-1) * q.1 1 ^ 2)
    {p : σ.family.total} (hpW : p.1 ∈ W) {C : ℝ × ℝ → Ambient 2}
    (hC : IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 C)
    (hcrit : fderiv ℝ (fun ξ ↦ (C ξ).2 1) 0 = 0)
    (hb : (criticalData C (value σ p).2).IsBirthOneTwo)
    (hs : (criticalData C (value σ p).2).IsFoldSlope) :
    ∃ W' : Set (Point 2 b.len), IsOpen W' ∧ p.1 ∈ W' ∧ IsBirthForm (-1) σ W' := by
  obtain ⟨q, hq, hqp⟩ : p.1 ∈ (fun q ↦ inclPoint N (φ q, q.2)) '' dom := by
    rw [hφ.image_eq]
    exact ⟨hpW, p.2⟩
  obtain ⟨J, hJ, hJb, hJs⟩ := hφ.exists_foldData (ε := -1) (neg_ne_zero.2 one_ne_zero) hμ ht hq
    hqp.symm hC hcrit (isKernelDetermined_isBirthOneTwo.and isKernelDetermined_isFoldSlope)
    ⟨hb, hs⟩
  have hd := hφ.frameDet_coordinateFrame_ne_zero hq
  have hc : iteratedDeriv 2 (fun x ↦ μ (x, q.2)) (q.1 0) = 0 := by
    have h₀ := hJb.1
    rw [hJ.hessian.det_eq] at h₀
    simpa [hd] using h₀
  rw [hc] at hJ
  obtain ⟨W', hW', hqW', hform⟩ := hφ.exists_isBirthForm hμ hR ht hq
    (hc.symm ▸ hJ.isAligned_of_foldSlope hd (hJ.label ▸ hJb.2.2.1) hJs)
  exact ⟨W', hW', hqp ▸ hqW', hform⟩

end CobordismLow.Sites
