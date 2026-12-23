import Canon.Lemmas.DerivedGeometry.ClassifyingStack.ComplexBridge.FiniteCohomology

/-!
# Vanishing of the cohomology of a complex of comodules, degree by degree

The homology of a complex of comodules vanishes in degree `n` exactly when the cochain complex of
its pieces has no cohomology in degree `-n`.

## Main results

* `DerivedGeometry.ComoduleComplex.homologyVanishes_iff`.
-/

universe u

open CategoryTheory Limits

noncomputable section

namespace DerivedGeometry.ComoduleComplex

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]
  (M : ComoduleComplex k H)

/-- The classes of degree `n` are zero exactly when the cycles of degree `n` are boundaries. -/
theorem degreePart_eq_bot_iff (n : ℤ) :
    M.degreePart n = ⊥ ↔ M.toDGModule.HomologyVanishes n := by
  constructor
  · intro h x hx
    let c : LinearMap.ker M.diff := ⟨x, LinearMap.mem_ker.2 hx.2⟩
    have hc : Submodule.mkQ _ c ∈ M.degreePart n := ⟨c, hx.1, rfl⟩
    rw [h, Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hc
    obtain ⟨y, hy, e⟩ := M.exists_diff_eq (n := n) hx.1 hc
    exact ⟨y, hy, e⟩
  · intro h
    refine eq_bot_iff.2 ?_
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨y, -, e⟩ := h ⟨hc, LinearMap.mem_ker.1 c.2⟩
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨y, e⟩

/-- The homology vanishes in degree `n` exactly when the cochain complex of pieces has no
cohomology in degree `-n`. -/
theorem homologyVanishes_iff (n : ℤ) :
    M.toDGModule.HomologyVanishes n ↔ IsZero (M.toCochain.homology (-n)) := by
  obtain ⟨e⟩ := M.nonempty_homologyEquiv (-n)
  rw [← degreePart_eq_bot_iff, show M.degreePart n = M.degreePart (- -n) by rw [neg_neg],
    ← Submodule.subsingleton_iff_eq_bot, ← e.toEquiv.subsingleton_congr,
    ← ModuleCat.isZero_iff_subsingleton]
  exact ⟨fun h => (IsZero.iff_id_eq_zero _).2
    ((Comod.forget k H).map_injective (h.eq_of_src _ _)), fun h => (Comod.forget k H).map_isZero h⟩

end DerivedGeometry.ComoduleComplex

end
