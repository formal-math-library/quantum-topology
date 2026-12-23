/-
Retracts of quasi-isomorphisms.
-/
import Canon.Lemmas.ChainFactorization.ClosedSector.Filtration

/-!
# Retracts of quasi-isomorphisms

* `ChainFactorization.AnnulusFreeness.isHomologyIso_of_retract`: a retract of a quasi-isomorphism
  is a quasi-isomorphism.
* `ChainFactorization.AnnulusFreeness.isHomologyIso_smul`: so is a quasi-isomorphism for
  differentials multiplied by the same unit.
-/

universe w v₁ v₂ v₃ v₄

namespace ChainFactorization.AnnulusFreeness

variable {R : Type w} [CommRing R] {S : Type v₁} [AddCommGroup S] [Module R S] {T : Type v₂}
  [AddCommGroup T] [Module R T] {X : Type v₃} [AddCommGroup X] [Module R X] {Y : Type v₄}
  [AddCommGroup Y] [Module R Y] {dS : S →ₗ[R] S} {dT : T →ₗ[R] T} {dX : X →ₗ[R] X}
  {dY : Y →ₗ[R] Y} {g : X →ₗ[R] Y} {g' : S →ₗ[R] T}

/-- A retract of a quasi-isomorphism is a quasi-isomorphism. -/
theorem isHomologyIso_of_retract (i : S →ₗ[R] X) (r : X →ₗ[R] S) (j : T →ₗ[R] Y) (q : Y →ₗ[R] T)
    (hir : r ∘ₗ i = LinearMap.id) (hjq : q ∘ₗ j = LinearMap.id) (hi : i ∘ₗ dS = dX ∘ₗ i)
    (hr : r ∘ₗ dX = dS ∘ₗ r) (hj : j ∘ₗ dT = dY ∘ₗ j) (hq : q ∘ₗ dY = dT ∘ₗ q)
    (hgi : g ∘ₗ i = j ∘ₗ g') (hgr : q ∘ₗ g = g' ∘ₗ r) (hg : IsHomologyIso dX dY g) :
    IsHomologyIso dS dT g' := by
  have eir : ∀ s, r (i s) = s := fun s => LinearMap.congr_fun hir s
  have ejq : ∀ t, q (j t) = t := fun t => LinearMap.congr_fun hjq t
  have ci : ∀ s, i (dS s) = dX (i s) := fun s => LinearMap.congr_fun hi s
  have cr : ∀ x, r (dX x) = dS (r x) := fun x => LinearMap.congr_fun hr x
  have cj : ∀ t, j (dT t) = dY (j t) := fun t => LinearMap.congr_fun hj t
  have cq : ∀ y, q (dY y) = dT (q y) := fun y => LinearMap.congr_fun hq y
  have cgi : ∀ s, g (i s) = j (g' s) := fun s => LinearMap.congr_fun hgi s
  have cgr : ∀ x, q (g x) = g' (r x) := fun x => LinearMap.congr_fun hgr x
  have cg : ∀ x, g (dX x) = dY (g x) := fun x => LinearMap.congr_fun hg.1 x
  refine ⟨LinearMap.ext fun s => ?_, fun s hs ⟨t, ht⟩ => ?_, fun z hz => ?_⟩
  · show g' (dS s) = dT (g' s)
    rw [← ejq (g' (dS s)), ← cgi, ci, cg, cq, cgi, ejq]
  · obtain ⟨a, ha⟩ := hg.2.1 (i s) (by rw [← ci, hs, map_zero])
      ⟨j t, by rw [← cj, ht, cgi]⟩
    exact ⟨r a, by rw [← cr, ha, eir]⟩
  · obtain ⟨x, hx, w, hw⟩ := hg.2.2 (j z) (by rw [← cj, hz, map_zero])
    refine ⟨r x, by rw [← cr, hx, map_zero], q w, ?_⟩
    rw [← cq, hw, map_sub, ejq, cgr]

/-- Multiplying both differentials by one unit keeps a quasi-isomorphism. -/
theorem isHomologyIso_smul (c : Rˣ) (hg : IsHomologyIso dX dY g) :
    IsHomologyIso ((c : R) • dX) ((c : R) • dY) g := by
  refine ⟨?_, fun x hx hgx => ?_, fun z hz => ?_⟩
  · rw [LinearMap.comp_smul, LinearMap.smul_comp, hg.1]
  · obtain ⟨w, hw⟩ := hgx
    have hx' : dX x = 0 := by simpa using congrArg ((↑c⁻¹ : R) • ·) hx
    obtain ⟨a, ha⟩ := hg.2.1 x hx' ⟨(c : R) • w, by simpa using hw⟩
    exact ⟨(↑c⁻¹ : R) • a, by simp [ha, smul_smul]⟩
  · have hz' : dY z = 0 := by simpa using congrArg ((↑c⁻¹ : R) • ·) hz
    obtain ⟨x, hx, w, hw⟩ := hg.2.2 z hz'
    exact ⟨x, by simp [hx], (↑c⁻¹ : R) • w, by simp [hw, smul_smul]⟩

end ChainFactorization.AnnulusFreeness
