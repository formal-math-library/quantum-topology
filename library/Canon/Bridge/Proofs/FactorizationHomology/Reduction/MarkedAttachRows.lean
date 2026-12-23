/-
The lifted isotopies of the attachment beside the marked plane, on planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.RowPaths
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedShapes

/-!
# The lifted isotopies of the attachment are row paths

Along the identity collar of the plane, the isotopies of associativity and of the unit of the
attachment move the planes in straight strips in a row.  So a path of marked planes over either,
with the marks forgotten, is a row path.

* `attachAssocStrips`, `attachUnitStrips`: the strips.
* `isRowPath_markedAssoc`, `isRowPath_markedUnit`: the paths over the two isotopies.
-/

universe w u

open CategoryTheory InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface Disk2Op IncreasingMap Mfld2Op MarkedPointSurface

/-- The maps of the strips of associativity of the attachment at a time. -/
abbrev attachAssocMaps (t : unitInterval) : Fin 3 → IncreasingMap :=
  fun i => mix t
    ((![IncreasingMap.squeeze, negExp.comp beyond, IncreasingMap.exp.comp beyond] :
      Fin 3 → IncreasingMap) i)
    ((![IncreasingMap.squeeze.comp IncreasingMap.squeeze, beyond.comp IncreasingMap.squeeze,
      beyond] : Fin 3 → IncreasingMap) i)

theorem attachAssocMaps_lt (t : unitInterval) (i i' : Fin 3) (h : i < i') (x y : ℝ) :
    attachAssocMaps t i x < attachAssocMaps t i' y := by
  rcases fin_three_lt h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (attachAssoc_lt t x y).1
  · exact (attachAssoc_lt t x 0).1.trans (attachAssoc_lt t 0 y).2
  · exact (attachAssoc_lt t x y).2

/-- The strips of associativity of the attachment. -/
def attachAssocStrips (t : unitInterval) : PlanesEmbedding 3 1 :=
  strips (fun _ => 0) (attachAssocMaps t) fun i i' h _ x y => (attachAssocMaps_lt t i i' h x y).ne

theorem isTame_attachAssocStrips : IsTame attachAssocStrips :=
  isTame_strips_mix _ _ _ continuous_id _

theorem isAxial_attachAssocStrips (t : unitInterval) : IsAxial (attachAssocStrips t) :=
  isAxial_strips _ _ _ monotone_const fun i i' h _ => attachAssocMaps_lt t i i' h

/-- The strips of the unit of the attachment. -/
def attachUnitStrips (t : unitInterval) : PlanesEmbedding 1 1 :=
  strips (fun _ => 0) (fun i => mix t
      ((![IncreasingMap.id] : Fin 1 → IncreasingMap) i)
      ((![IncreasingMap.squeeze] : Fin 1 → IncreasingMap) i))
    fun _ _ h _ => absurd h (by omega)

theorem isTame_attachUnitStrips : IsTame attachUnitStrips :=
  isTame_strips_mix _ _ _ continuous_id _

theorem isAxial_attachUnitStrips (t : unitInterval) : IsAxial (attachUnitStrips t) :=
  isAxial_strips _ _ _ monotone_const fun _ _ h _ => absurd h (by omega)

theorem attachAssocPath_heq_strips (t : unitInterval) :
    attachAssocPath (𝟙 (Surface.plane.{u} false)) isProperAtEnd_id t ≍
      (attachAssocStrips t).toHom.{u} := by
  refine heq_toHom (fun i => by fin_cases i <;> rfl) (fun _ => rfl) rfl _ (fun i => ?_) _
    fun _ => rfl
  fin_cases i
  · exact heq_of_eq (push_id_collar _
      (fixesNonpos_squeeze.mix (fixesNonpos_squeeze.comp fixesNonpos_squeeze) t))
  all_goals exact heq_of_eq (Category.comp_id _)

theorem attachUnitPath_heq_strips (t : unitInterval) :
    attachUnitPath (𝟙 (Surface.plane.{u} false)) isProperAtEnd_id t ≍
      (attachUnitStrips t).toHom.{u} := by
  refine heq_toHom (fun _ => rfl) (fun _ => rfl) rfl _ (fun i => ?_) _ fun _ => rfl
  fin_cases i
  exact heq_of_eq (push_id_collar _ (fixesNonpos_id.mix fixesNonpos_squeeze t))

/-- A path of marked planes over the isotopy of associativity of the attachment is a row path. -/
theorem isRowPath_markedAssoc
    {h : ∀ i i', i < i' → (![0, 0, 1] : Fin 3 → Fin 2) i = ![0, 0, 1] i' → ∀ x y,
      dotMaps i x ≠ dotMaps i' y}
    (γ : Path (markedHom.{w + 1} keepsMarks_mulBeside ≫ markedHom keepsMarks_attach)
      (markedHom (keepsMarks_dotBeside h) ≫ markedHom keepsMarks_attach))
    (hγ : ∀ t, forgetFam.map (γ t).1 ≍
      attachAssocPath (𝟙 (Surface.plane.{w + 1} false)) isProperAtEnd_id t) :
    IsRowPath (γ.map (markedForget.{w}.map tripleColour oneColour).continuous) :=
  ⟨attachAssocStrips, isTame_attachAssocStrips, isAxial_attachAssocStrips,
    fun t => eq_of_heq ((hγ t).trans (attachAssocPath_heq_strips t))⟩

/-- A path of marked planes over the isotopy of the unit of the attachment is a row path. -/
theorem isRowPath_markedUnit
    (γ : Path (𝟙 (coveringClass.{w + 1}.pieces markedPiece.{w + 1} oneColour))
      (markedHom keepsMarks_emptyBeside ≫ markedHom keepsMarks_attach))
    (hγ : ∀ t, forgetFam.map (γ t).1 ≍
      attachUnitPath (𝟙 (Surface.plane.{w + 1} false)) isProperAtEnd_id t) :
    IsRowPath (γ.map (markedForget.{w}.map oneColour oneColour).continuous) :=
  ⟨attachUnitStrips, isTame_attachUnitStrips, isAxial_attachUnitStrips,
    fun t => eq_of_heq ((hγ t).trans (attachUnitPath_heq_strips t))⟩

end FactorizationHomology.Bridge

end
