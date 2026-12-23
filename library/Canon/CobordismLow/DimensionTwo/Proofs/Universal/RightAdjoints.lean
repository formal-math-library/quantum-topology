import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.AdjointablePart
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.DualizablePart
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.ConfigurationPoint
import Canon.CobordismLow.Powers.Proofs.Completeness
import Canon.Lemmas.CategoryTheory.Bicategory.ConjugateLoop

/-!
# Right adjoints in the homotopy bicategory

A pinned edge over an adjointable morphism of a complete 2-fold Segal space is a left adjoint in
the homotopy bicategory of the pinned space: an adjunction cell with this left adjoint is read
backwards, lifted there over the given edge, and read forwards again.  In a symmetric monoidal
complete 2-fold Segal space with duals every morphism is adjointable, also after passing to the
cobar construction.

## Main results

* `CobordismLow.DimensionTwo.DualPart.exists_rightAdjoint`: adjointable pinned edges are left
  adjoints.
* `CobordismLow.DimensionTwo.DualPart.isAdjointable_model`: with duals every morphism is
  adjointable in the model.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge

namespace CobordismLow.DimensionTwo.DualPart

variable {Y : SimplicialObject (SimplicialObject SSet.{u})} (hrows : ∀ a, IsSegalSpace (Y.obj a))
  (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))

include hrows hcols in
/-- A pinned edge over an adjointable morphism has a right adjoint in the homotopy bicategory. -/
theorem exists_rightAdjoint (hc₂ : IsCompleteSegalSpace (Y _⦋2⦌))
    {a b : MarkedBicat (isMarked_pinned hrows hcols)} (c : a ⟶ b)
    (hadj : IsAdjointable Y (mapPoint (pinnedι Y) c.edge)) :
    ∃ g : b ⟶ a, Nonempty (Bicategory.Adjunction c g) := by
  let h := isMarked_pinned hrows hcols
  obtain ⟨z, hz, hzc, -⟩ := hadj.exists_right
  obtain ⟨w, hw, -, hw₂⟩ := exists_isAdjunctionCell_reverseFirst hrows hcols hc₂ hz
  let φ := (pinnedReverse Y).hom
  let ψ : reverseFirst.obj (pinned (reverseFirst.obj Y)) ⟶ pinned Y :=
    reverseFirst.map (pinnedReverse Y).inv ≫ unreverse (pinned Y)
  have hψφ : antiPoint ψ (antiPoint φ c.edge) = c.edge :=
    congrArg (fun t : reverseFirst.obj (pinned Y) ⟶ reverseFirst.obj (pinned Y) =>
      ((t.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) c.edge) (pinnedReverse Y).hom_inv_id
  have hι : mapPoint (pinnedι (reverseFirst.obj Y)) (antiPoint φ c.edge) =
      mapPoint (pinnedι Y) c.edge :=
    congrArg (fun t : reverseFirst.obj (pinned Y) ⟶ reverseFirst.obj Y =>
      ((t.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) c.edge) (pinnedReverse_hom_comp_pinnedι Y)
  let hR := isPinned_pinned (isSegalSpace_reverseFirst_row hrows)
    (isSegalSpace_reverseFirst_column hcols)
  obtain ⟨ω, α, β, _, _, η, ε, -, hω, hd⟩ :=
    exists_pinned_adjunction (isSegalSpace_reverseFirst_row hrows)
      (isSegalSpace_reverseFirst_column hcols) hc₂ hw (antiPoint φ c.edge)
      ((congrArg SSet.π₀.mk hι).trans (hw₂.trans hzc).symm)
  obtain ⟨A, B, _, _, η', ε', hd'⟩ :=
    IsPinned.exists_isTriangleData_antiMap ψ hR h.isPinned hd
  obtain ⟨a', b', f, g, hf, -, ⟨adj⟩⟩ := exists_adjunction (h := h) hd'
  have e : SSet.π₀.mk f.edge = SSet.π₀.mk c.edge := by
    rw [hf, ← IsPinned.antiPoint_edgeOf ψ ω (by decide)]
    exact (π₀_mk_app_eq ((ψ.app (op ⦋1⦌)).app (op ⦋0⦌)) hω).trans (congrArg SSet.π₀.mk hψφ)
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  obtain ⟨a'⟩ := a'
  obtain ⟨b'⟩ := b'
  obtain rfl : a' = a := f.start_eq.symm.trans
    ((IsMarked.mark_eq_of_π₀_eq _ (IsMarked.π₀_levelMap_eq _ e)).trans c.start_eq)
  obtain rfl : b' = b := f.end_eq.symm.trans
    ((IsMarked.mark_eq_of_π₀_eq _ (IsMarked.π₀_levelMap_eq _ e)).trans c.end_eq)
  obtain ⟨i⟩ : Nonempty (MarkedArr.point f ≅ MarkedArr.point c) := HoPoint.nonempty_iso_of_π₀_eq e
  exact ⟨g, ⟨adj.ofIsoLeft (isoOfCell i)⟩⟩

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- In the model of a symmetric monoidal complete 2-fold Segal space with duals every morphism is
adjointable. -/
theorem isAdjointable_model (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C)
    (f : levelPoint (diagramCells (Local.model C)) 1) :
    IsAdjointable (diagramCells (Local.model C)) f := by
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  let F : C ⟶ Functor.curry.obj (Local.model C) :=
    Functor.currying.unitIso.hom.app C ≫
      Functor.curry.map (Canon.InjectiveReplacement.unit (Functor.uncurry.obj C))
  have hF : ∀ m k, IsWeakEquivalence ((F.app m).app k) := fun m k =>
    (isWeakEquivalence_of_isIso _).comp ((Bridge.isWeakEquivalence_iff _).1
      (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ (m, k)))
  obtain ⟨u, hu⟩ := (hF (1 : ℕ) (op (cellIndex 1 0))).bijective_mapπ₀.2 (SSet.π₀.mk f)
  obtain ⟨t, rfl⟩ := SSet.π₀.mk_surjective u
  rw [SSet.mapπ₀_mk] at hu
  have h := hasAdjointableEdges_map (Local.isSymmetricMonoidalComplete_curry_model hC) hd.2 F
      (1 : ℕ)
    (op (cellIndex 1 0)) t (𝟙 _) (𝟙 _)
  rw [edgeImage_id, op_id, CategoryTheory.Functor.map_id] at h
  exact h.congr hu

end CobordismLow.DimensionTwo.DualPart
