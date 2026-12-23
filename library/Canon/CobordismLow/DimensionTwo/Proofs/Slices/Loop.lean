import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Truncation
import Canon.CobordismLow.GeneralFormOne.Proofs
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.MappingTensor
import Canon.Lemmas.HigherCat.CoherentYoneda

/-!
# Loops of objects

For a symmetric monoidal complete target with duals in two directions, theories of framed curves
with colours, read in two directions, are families of objects over the simplices of colours: they
are given by their values on the points with their colours.

## Main definitions

* `CobordismLow.Slices.elementMap x`: the map out of a corepresented diagram given by a vertex.
* `CobordismLow.Slices.curvePoints`: the points among the framed curves.
* `CobordismLow.Slices.colourPoints X`: the points with their colours.

## Main results

* `CobordismLow.Slices.isWeakEquivalence_precomp_colourPoints`: theories of coloured curves are
  families of objects.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord Canon.Bordism

noncomputable section

namespace CobordismLow.Slices

/-- The map out of a corepresented diagram given by a vertex. -/
def elementMap {N : ℕ} {F : Local.Diagram N} {d : Local.Index N} (x : (F.obj d) _⦋0⦌) :
    Local.corep d ⟶ F where
  app e :=
    { app := fun l ↦ ↾fun f ↦ (F.map f).app l
        ((F.obj d).map (SimplexCategory.const l.unop ⦋0⦌ 0).op x)
      naturality := fun l l' g ↦ by
        ext f
        refine Eq.trans ?_ (NatTrans.naturality_apply (F.map f) g _)
        exact congrArg ((F.map f).app l') (by
          rw [← Functor.map_comp_apply]
          rfl) }
  naturality e e' g := by
    ext l f
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_comp f g) l) _

/-- The map of a vertex takes the identity to it. -/
theorem elementMap_app_id {N : ℕ} {F : Local.Diagram N} {d : Local.Index N}
    (x : (F.obj d) _⦋0⦌) : ((elementMap x).app d).app (op ⦋0⦌) (𝟙 d) = x := by
  show (F.map (𝟙 d)).app _ ((F.obj d).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x) = x
  rw [F.map_id, Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id,
    Functor.map_id_apply]
  rfl

/-- Evaluation at a vertex is restriction along its map followed by evaluation at the identity. -/
theorem precomp_elementMap_evalAt {N : ℕ} {F : Local.Diagram N} (G : Local.Diagram N)
    {d : Local.Index N} (x : (F.obj d) _⦋0⦌) :
    coherentNat.precomp (elementMap x) G ≫
        coherentNat.evalAt (F := Local.corep d) (G := G) d (𝟙 d) =
      coherentNat.evalAt (G := G) d x :=
  (coherentNat.precomp_evalAt (elementMap x) d (𝟙 d : ((Local.corep d).obj d) _⦋0⦌)).trans
    (congrArg (coherentNat.evalAt (G := G) d) (elementMap_app_id x))

/-- The points among the framed curves, given by the framed point. -/
def curvePoints : Local.corep (objectIndex 1) ⟶ Functor.uncurry.obj (PBordFrGamma 1 1) :=
  elementMap (F := Functor.uncurry.obj (PBordFrGamma 1 1)) (d := objectIndex 1)
    (PBordFrGamma.point 1)

/-- In a target with duals, theories of framed curves are objects. -/
theorem isWeakEquivalence_precomp_curvePoints
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1} (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) :
    IsWeakEquivalence (coherentNat.precomp curvePoints (Functor.uncurry.obj C)) := by
  have h := ((cobordism_hypothesis_framed_general_form_one_proved C hC).2 hD).2
  rw [DimensionOne.evalPoint_eq] at h
  have h' := (DimensionOne.isWeakEquivalence_coreToContBord C hC).of_comp_left h
  have he := precomp_elementMap_evalAt (Functor.uncurry.obj C) (d := objectIndex 1)
    (F := Functor.uncurry.obj (PBordFrGamma 1 1)) (PBordFrGamma.point 1)
  have h'' : IsWeakEquivalence (coherentNat.precomp curvePoints (Functor.uncurry.obj C) ≫
      coherentNat.evalAt (F := Local.corep (objectIndex 1)) (G := Functor.uncurry.obj C)
        (objectIndex 1) (𝟙 (objectIndex 1))) := by
    rw [curvePoints, he]
    exact h'
  refine IsWeakEquivalence.of_comp_right ?_ h''
  exact UniversalElement.isWeakEquivalence_evalAt
    (P := coyoneda.obj (op (objectIndex 1)))
    { elt := 𝟙 _
      arrow := fun p ↦ p
      map_arrow := fun p ↦ Category.id_comp p
      arrow_map := fun f ↦ Category.id_comp f } (Functor.uncurry.obj C)

variable (X : Type) [TopologicalSpace X]

/-- Framed curves and simplices of colours as a product with parameters. -/
def tensorColours :
    Functor.uncurry.obj (PBordFrGamma 1 1) ⋙
        tensorRight (ContinuousMap.yonedaPresheaf extSimplexTop X) ⟶
      Functor.uncurry.obj (PBordFrGamma 1 1) ⊗
        (Functor.const _).obj (ContinuousMap.yonedaPresheaf extSimplexTop X) where
  app _ := 𝟙 _

/-- Reading the products in this way changes nothing. -/
theorem isIso_tensorColours : IsIso (tensorColours X) := by
  have : ∀ d, IsIso ((tensorColours X).app d) := fun _ ↦ inferInstanceAs (IsIso (𝟙 _))
  exact NatIso.isIso_of_isIso_app _

/-- The points with their colours, read in two directions. -/
def colourPoints :
    (forgetLast ⋙ Local.corep (objectIndex 1)) ⋙
        tensorRight (ContinuousMap.yonedaPresheaf extSimplexTop X) ⟶
      forgetLast ⋙ (Functor.uncurry.obj (PBordFrGamma 1 1) ⊗
        (Functor.const _).obj (ContinuousMap.yonedaPresheaf extSimplexTop X)) :=
  Functor.whiskerLeft forgetLast
    (Functor.whiskerRight curvePoints
      (tensorRight (ContinuousMap.yonedaPresheaf extSimplexTop X)) ≫ tensorColours X)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- **Theories of framed curves with colours, read in two directions, are families of objects
over the simplices of the colours**, for targets with duals. -/
theorem isWeakEquivalence_precomp_colourPoints (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) :
    Canon.IsWeakEquivalence (Canon.mapSpace.precomp (colourPoints X) (Local.model C)) := by
  have hfib := Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete hC)
  have := isIso_tensorColours X
  have hT := isSymmetricMonoidalComplete_truncation hC
  have hD' := (DualLink.hasDuals_iff_forall_isDualizable hT.1).2 (isDualizable_truncation hC hD)
  rw [colourPoints, Functor.whiskerLeft_comp, Canon.mapSpace.precomp_comp]
  have hpoints := isWeakEquivalence_precomp_curvePoints hT hD'
  rw [← Bridge.isWeakEquivalence_iff, Bridge.precomp_eq,
    Canon.IsWeakEquivalence.comp_iff_right (Canon.IsWeakEquivalence.of_isIso _),
    Canon.IsWeakEquivalence.comp_iff_left (Canon.IsWeakEquivalence.of_isIso _)] at hpoints
  exact (isWeakEquivalence_precomp_forgetLast
      (Local.isLocal_of_isIso (tensorColours X)) hC).comp
    (MappingTensor.isWeakEquivalence_precomp_tensorRight hfib
      (isWeakEquivalence_precomp_forgetLast_of hC hpoints) _)

/-- The point in two directions, as the point of curves read in two directions. -/
def pointCurves :
    Local.corep (objectIndex 2) ⟶ forgetLast ⋙ Local.corep (objectIndex 1) :=
  elementMap (F := forgetLast ⋙ Local.corep (objectIndex 1)) (d := objectIndex 2)
    (𝟙 (objectIndex 1))

/-- Zero indices being terminal, the point in two directions is the point read in two
directions. -/
theorem isIso_pointCurves : IsIso pointCurves := by
  have : ∀ e, IsIso (pointCurves.app e) := fun e ↦ by
    have : ∀ l, IsIso ((pointCurves.app e).app l) := fun l ↦ by
      refine (isIso_iff_bijective _).2 ⟨fun f g h ↦ Prod.ext ?_ ?_, fun p ↦
        ⟨Prod.mkHom p.1 (Quiver.Hom.op (toZero _)), Prod.ext (Category.id_comp p.1) ?_⟩⟩
      · exact (Category.id_comp f.1).symm.trans ((congrArg Prod.fst h).trans (Category.id_comp g.1))
      · exact Quiver.Hom.unop_inj (funext fun _ ↦ SimplexCategory.isTerminalZero.hom_ext _ _)
      · exact Quiver.Hom.unop_inj (funext fun _ ↦ SimplexCategory.isTerminalZero.hom_ext _ _)
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

end CobordismLow.Slices
