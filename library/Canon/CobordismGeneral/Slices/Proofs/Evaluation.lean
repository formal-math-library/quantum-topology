import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Loop
import Canon.CobordismGeneral.Slices.Proofs.Reindex

/-!
# Evaluation read in one more direction

The point in `n + 1` directions is the point in `n` directions read in one more. So where
evaluation at a vertex of a diagram is an equivalence into the truncation of a target, evaluation
at that vertex of the diagram read in one more direction is one into the target.

## Main definitions

* `CobordismGeneral.Slices.pointForget n`: the point read in one more direction.

## Main results

* `CobordismGeneral.Slices.isWeakEquivalence_coherentNat_precomp_forgetLast`: coherent
  transformations out of diagrams read in one more direction.
* `CobordismGeneral.Slices.isWeakEquivalence_evalAt_forgetLast`: evaluation at a vertex read in
  one more direction.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat CobordismLow

noncomputable section

namespace CobordismGeneral.Slices

variable {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)}

/-- Coherent transformations and maps into the model are restricted to equivalences together. -/
theorem isWeakEquivalence_coherentNat_precomp_iff {N : ℕ} {X Y : Local.Diagram N} (α : X ⟶ Y)
    (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} N) :
    HigherCat.IsWeakEquivalence (coherentNat.precomp α (Functor.uncurry.obj D)) ↔
      Canon.IsWeakEquivalence (Canon.mapSpace.precomp α (Local.model D)) := by
  rw [← Bridge.isWeakEquivalence_iff, Bridge.precomp_eq,
    Canon.IsWeakEquivalence.comp_iff_right (Canon.IsWeakEquivalence.of_isIso _),
    Canon.IsWeakEquivalence.comp_iff_left (Canon.IsWeakEquivalence.of_isIso _)]

/-- A map that coherent transformations into the truncation see as an equivalence is seen so by
those into the target when read in one more direction. -/
theorem isWeakEquivalence_coherentNat_precomp_forgetLast {X Y : Local.Diagram n} {α : X ⟶ Y}
    (hC : IsSymmetricMonoidalComplete C)
    (h : HigherCat.IsWeakEquivalence (coherentNat.precomp α
      (Functor.uncurry.obj (C ⋙ NUpleSimplicialSpace.truncation n 1)))) :
    HigherCat.IsWeakEquivalence
      (coherentNat.precomp (Functor.whiskerLeft (forgetLast n) α) (Functor.uncurry.obj C)) :=
  (isWeakEquivalence_coherentNat_precomp_iff _ C).2 (isWeakEquivalence_precomp_forgetLast_of hC
    ((isWeakEquivalence_coherentNat_precomp_iff α _).1 h))

/-- The point in `n + 1` directions, as the point in `n` read in one more. -/
def pointForget (n : ℕ) :
    Local.corep (objectIndex (n + 1)) ⟶ forgetLast n ⋙ Local.corep (objectIndex n) :=
  CobordismLow.Slices.elementMap (F := forgetLast n ⋙ Local.corep (objectIndex n))
    (d := objectIndex (n + 1)) (𝟙 (objectIndex n))

/-- Zero indices being terminal, the point in `n + 1` directions is the point in `n` directions
read in one more. -/
theorem isIso_pointForget (n : ℕ) : IsIso (pointForget n) := by
  have : ∀ e, IsIso ((pointForget n).app e) := fun e ↦ by
    have : ∀ l, IsIso (((pointForget n).app e).app l) := fun l ↦ by
      refine (isIso_iff_bijective _).2 ⟨fun f g h ↦ Prod.ext ?_ ?_, fun p ↦
        ⟨Prod.mkHom p.1 (Quiver.Hom.op (toZero _)), Prod.ext (Category.id_comp p.1) ?_⟩⟩
      · exact (Category.id_comp f.1).symm.trans ((congrArg Prod.fst h).trans (Category.id_comp g.1))
      · exact Quiver.Hom.unop_inj (funext fun _ ↦ SimplexCategory.isTerminalZero.hom_ext _ _)
      · exact Quiver.Hom.unop_inj (funext fun _ ↦ SimplexCategory.isTerminalZero.hom_ext _ _)
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- The map of a vertex followed by a map is the map of the image of the vertex. -/
theorem elementMap_comp {N : ℕ} {F G : Local.Diagram N} {d : Local.Index N}
    (x : (F.obj d) _⦋0⦌) (f : F ⟶ G) :
    CobordismLow.Slices.elementMap x ≫ f =
      CobordismLow.Slices.elementMap ((f.app d).app (op ⦋0⦌) x) := by
  ext e l p
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality p) l) _).trans
    (congrArg ((G.map p).app l)
      (NatTrans.naturality_apply (f.app d) (SimplexCategory.const l.unop ⦋0⦌ 0).op x))

/-- The point in `n + 1` directions goes to a vertex as the point in `n` directions does. -/
theorem pointForget_elementMap {F : Local.Diagram n} (x : (F.obj (objectIndex n)) _⦋0⦌) :
    pointForget n ≫ Functor.whiskerLeft (forgetLast n) (CobordismLow.Slices.elementMap x) =
      CobordismLow.Slices.elementMap (F := forgetLast n ⋙ F) (d := objectIndex (n + 1)) x :=
  (elementMap_comp (F := forgetLast n ⋙ Local.corep (objectIndex n))
    (d := objectIndex (n + 1)) (𝟙 (objectIndex n)) _).trans
      (congrArg (CobordismLow.Slices.elementMap (F := forgetLast n ⋙ F)
        (d := objectIndex (n + 1))) (CobordismLow.Slices.elementMap_app_id x))

/-- Evaluation at a vertex is an equivalence exactly when restriction along its map is one. -/
theorem isWeakEquivalence_evalAt_iff_precomp {N : ℕ} {F G : Local.Diagram N} {d : Local.Index N}
    (x : (F.obj d) _⦋0⦌) :
    HigherCat.IsWeakEquivalence (coherentNat.evalAt (G := G) d x) ↔
      HigherCat.IsWeakEquivalence
        (coherentNat.precomp (CobordismLow.Slices.elementMap x) G) := by
  have hu : HigherCat.IsWeakEquivalence
      (coherentNat.evalAt (F := Local.corep d) (G := G) d (𝟙 d)) :=
    UniversalElement.isWeakEquivalence_evalAt
      (P := coyoneda.obj (op d))
      { elt := 𝟙 _
        arrow := fun p ↦ p
        map_arrow := fun p ↦ Category.id_comp p
        arrow_map := fun f ↦ Category.id_comp f } G
  rw [← CobordismLow.Slices.precomp_elementMap_evalAt]
  exact ⟨fun h ↦ IsWeakEquivalence.of_comp_right hu h, fun h ↦ h.comp hu⟩

/-- **A point at which evaluation into the truncation is an equivalence is one at which
evaluation into the target is, when read in one more direction.** -/
theorem isWeakEquivalence_evalAt_forgetLast {W : Local.Diagram n}
    (x : (W.obj (objectIndex n)) _⦋0⦌) (hC : IsSymmetricMonoidalComplete C)
    (h : HigherCat.IsWeakEquivalence (coherentNat.evalAt
      (G := Functor.uncurry.obj (C ⋙ NUpleSimplicialSpace.truncation n 1)) (objectIndex n) x)) :
    HigherCat.IsWeakEquivalence (coherentNat.evalAt (F := forgetLast n ⋙ W)
      (G := Functor.uncurry.obj C) (objectIndex (n + 1)) x) := by
  refine (isWeakEquivalence_evalAt_iff_precomp (F := forgetLast n ⋙ W)
    (d := objectIndex (n + 1)) x).2 ?_
  rw [isWeakEquivalence_evalAt_iff_precomp] at h
  rw [← pointForget_elementMap, isWeakEquivalence_coherentNat_precomp_iff,
    Canon.mapSpace.precomp_comp]
  have := isIso_pointForget n
  exact ((isWeakEquivalence_coherentNat_precomp_iff _ C).1
    (isWeakEquivalence_coherentNat_precomp_forgetLast hC h)).comp
      ((Local.isLocal_of_isIso (pointForget n)).isWeakEquivalence
        (Local.isTarget_of_isSymmetricMonoidalComplete hC))

end CobordismGeneral.Slices
