import Canon.DerivedGeometry.DG.Homology
import Canon.Lemmas.DerivedGeometry.DGModule.SurjectiveBaseChange

/-!
# Vanishing homology and acyclic surjections of algebras

If `χ : B → C` is onto with acyclic kernel, the vanishing of the homology of the base change of a
semifree module to `B` passes to the base change to `C`.

* `DerivedGeometry.SemifreeModule.homologyVanishes_baseChange_of_acyclicKernel`: the transfer.
-/

universe u

open CategoryTheory

namespace DerivedGeometry.SemifreeModule

variable {k : Type u} [CommRing k] {A B C : DGAlgCat.{u} k}

/-- Vanishing homology passes along a surjection of algebras with acyclic kernel. -/
theorem homologyVanishes_baseChange_of_acyclicKernel (M : SemifreeModule A) (φ : A ⟶ B)
    (ψ : A ⟶ C) (χ : B ⟶ C) (h : φ ≫ χ = ψ)
    (hsurj : ∀ (n : ℤ) (c : C.carrier), c ∈ C.deg n → ∃ b ∈ B.deg n, χ.toAlgHom b = c)
    (hker : ∀ (m : ℤ) (b : B.carrier), b ∈ B.deg (m - 1) → χ.toAlgHom b = 0 → B.d b = 0 →
      ∃ c ∈ B.deg m, χ.toAlgHom c = 0 ∧ B.d c = b)
    {n : ℤ} (hB : (M.baseChange φ).toDGModule.HomologyVanishes n) :
    (M.baseChange ψ).toDGModule.HomologyVanishes n := by
  intro y hy
  obtain ⟨hyn, hdy⟩ := AddSubgroup.mem_inf.1 hy
  obtain ⟨hlift, hk⟩ := DGModule.isAcyclicSurjection_toBaseChangeHom_of_kernel χ hsurj hker
    (M.baseChange φ)
  obtain ⟨x, hx, hxy⟩ := hlift n y hyn
  let T : (M.baseChange φ).toDGModule.carrier →+ (M.baseChange ψ).toDGModule.carrier :=
    M.baseChangeMap φ ψ χ
  have hTy : T x = y := hxy
  have hT0 : T ((M.baseChange φ).toDGModule.d x) = 0 := by
    rw [show T ((M.baseChange φ).toDGModule.d x) = _ from M.baseChangeMap_d χ h x,
      show M.baseChangeMap φ ψ χ x = y from hTy]
    exact hdy
  obtain ⟨w, hw, hw₀, hdw⟩ := hk (n - 1) _ ((M.baseChange φ).toDGModule.d_mem hx) hT0
    ((M.baseChange φ).toDGModule.d_d x)
  rw [sub_add_cancel] at hw
  obtain ⟨v, hv, hdv⟩ := hB (AddSubgroup.mem_inf.2
    ⟨sub_mem (H := (M.baseChange φ).toDGModule.deg n) hx hw, by
      change (M.baseChange φ).toDGModule.d (x - w) = 0
      rw [map_sub, hdw, sub_self]⟩)
  refine ⟨T v, M.baseChangeMap_mem χ hv, ?_⟩
  rw [← show T ((M.baseChange φ).toDGModule.d v) = _ from M.baseChangeMap_d χ h v, hdv, map_sub,
    show T w = 0 from hw₀, sub_zero, hTy]

end DerivedGeometry.SemifreeModule
