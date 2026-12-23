import Canon.CobordismLow.DimensionTwo.Proofs.Generation.Step

/-!
# The cell of a Morse step as the first boxes of a pair step

The Morse step attaches a cell with parameters to a small class to reach the bordisms which are
one allowed part, and these include locally in a middle class.  So the same cell attaches the
middle class, through any lift of the map of the cell there.

## Main results

* `CobordismGeneral.Generation.exists_attached_trans_of_isLocal`.
-/

open CategoryTheory Limits HigherCat CobordismLow CobordismLow.Local

noncomputable section

namespace CobordismGeneral.Generation

variable {N : ℕ} {F A T : Diagram N} {i : A ⟶ T} {V M U : Sub F}

/-- **An attachment followed by a local inclusion.** A cell attached to `V` reaching `M` up to a
local map attaches `U`, in which `M` includes locally, with the cell going to any map into `U`
over the same families. -/
theorem exists_attached_trans_of_isLocal {hVM : V ≤ M} {hMU : M ≤ U}
    (hloc : IsLocal (Sub.homOfLE hMU)) {φ : T ⟶ F} {g : T ⟶ M.toDiagram} (hg : g ≫ M.ι = φ)
    {Φ : T ⟶ U.toDiagram} (hΦ : Φ ≫ U.ι = φ) {v : A ⟶ V.toDiagram}
    (h : ∃ (P : Diagram N) (a : V.toDiagram ⟶ P) (c : T ⟶ P) (e : P ⟶ M.toDiagram),
      IsPushout v i a c ∧ IsLocal e ∧ a ≫ e = Sub.homOfLE hVM ∧ c ≫ e = g) :
    ∃ (P : Diagram N) (w₀ : A ⟶ V.toDiagram) (a : V.toDiagram ⟶ P) (c : T ⟶ P)
      (e : P ⟶ U.toDiagram),
      IsPushout w₀ i a c ∧ IsLocal e ∧ a ≫ e = Sub.homOfLE (hVM.trans hMU) ∧ c ≫ e = Φ := by
  obtain ⟨P, a, c, e, sq, he, hae, hce⟩ := h
  refine ⟨P, v, a, c, e ≫ Sub.homOfLE hMU, sq, he.comp hloc, ?_, ?_⟩
  · rw [reassoc_of% hae, Sub.homOfLE_comp]
  · refine (cancel_mono U.ι).1 ?_
    rw [Category.assoc, Category.assoc, Sub.homOfLE_ι, reassoc_of% hce, hg, hΦ]

end CobordismGeneral.Generation
