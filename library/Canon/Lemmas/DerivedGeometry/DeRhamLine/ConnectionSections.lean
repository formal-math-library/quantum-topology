import Canon.Lemmas.DerivedGeometry.DeRhamLine.ConnectionModel
import Canon.Lemmas.InfinityCat.CoCartesianSections
import Mathlib.RingTheory.FiniteType

/-!
# Tuples of connections as coCartesian sections over the points of finite type

The crystal of connections on the line, read at the points whose algebras are of finite type,
gives each tuple of connections a coCartesian section of the family of modules over the semifree
resolutions of these algebras, compatibly with the positions.

## Main definitions and results

* `DerivedGeometry.DeRhamLine.finiteTaut k`: the tautological point;
* `DerivedGeometry.DeRhamLine.finitePointsMap k`: the points of finite type, as dg algebras;
* `DerivedGeometry.DeRhamLine.connectionSections k`: the sections, with
  `DerivedGeometry.DeRhamLine.connectionSections_proj` and
  `DerivedGeometry.DeRhamLine.connectionSections_eval`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace DerivedGeometry.DeRhamLine

variable (k : Type u) [Field k] [CharZero k]

/-- The points whose algebras are of finite type. -/
abbrev finitePoints : ObjectProperty (LinePoint k) := fun z => Algebra.FiniteType k z.alg

omit [CharZero k] in
/-- The tautological point is of finite type. -/
theorem finitePoints_taut : finitePoints k (LinePoint.taut k) :=
  inferInstanceAs (Algebra.FiniteType k (Polynomial k))

/-- The tautological point, among the points of finite type. -/
abbrev finiteTaut : (finitePoints k).FullSubcategory := ⟨LinePoint.taut k, finitePoints_taut k⟩

/-- The semifree resolutions of the algebras of the points of finite type. -/
def finitePointsMap : nerve (finitePoints k).FullSubcategory ⟶ DGAlgebra k :=
  nerveMap (finitePoints k).ι ≫ pointsMap k

/-- A chain of points and one of tuples, as a chain of their pairs. -/
def pointTuplePairs :
    nerve (finitePoints k).FullSubcategory ⊗ nerve (ConnectionTuples (lineDerivation k)) ⟶
      nerve (LinePoint k × ConnectionTuples (lineDerivation k)) where
  app _ := ↾fun x => Functor.prod' (x.1 ⋙ (finitePoints k).ι) x.2
  naturality _ _ _ := rfl

omit [CharZero k] in
/-- The pairs lie over the points. -/
theorem pointTuplePairs_fst :
    pointTuplePairs k ≫ nerveMap (CategoryTheory.Prod.fst _ _) =
      fst _ _ ≫ nerveMap (finitePoints k).ι :=
  rfl

omit [CharZero k] in
/-- The pairs lie over the tuples. -/
theorem pointTuplePairs_snd :
    pointTuplePairs k ≫ nerveMap (CategoryTheory.Prod.snd _ _) = snd _ _ :=
  rfl

/-- The crystal at the points of finite type lies over their algebras and the positions. -/
theorem pointTuplePairs_connectionFamily_proj :
    (pointTuplePairs k ≫ connectionFamily k) ≫ moduleFamilyProj k =
      nerve (finitePoints k).FullSubcategory ◁ ConnectionTuples.toNFin (lineDerivation k) ≫
        finitePointsMap k ▷ NFin.{u + 1} := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [moduleFamilyProj, Category.assoc, lift_fst, Category.assoc, connectionFamily_toAlgebra,
      Category.assoc, whiskerRight_fst, whiskerLeft_fst_assoc, reassoc_of% (pointTuplePairs_fst k)]
    rfl
  · rw [moduleFamilyProj, Category.assoc, lift_snd, Category.assoc, connectionFamily_toNFin,
      Category.assoc, whiskerRight_snd, whiskerLeft_snd, reassoc_of% (pointTuplePairs_snd k)]

/-- The crystal sends maps of points to coCartesian edges. -/
theorem isCoCartesianEdge_pointTuplePairs
    (e : (nerve (finitePoints k).FullSubcategory) _⦋1⦌)
    (y : (nerve (ConnectionTuples (lineDerivation k))) _⦋0⦌) :
    IsCoCartesianEdge (moduleFamilyProj k) ((pointTuplePairs k ≫ connectionFamily k).app _
      (e, (nerve (ConnectionTuples (lineDerivation k))).σ 0 y)) := by
  let e' : ComposableArrows (finitePoints k).FullSubcategory 1 := e
  let y' : ComposableArrows (ConnectionTuples (lineDerivation k)) 0 := y
  let F : ComposableArrows (LinePoint k × ConnectionTuples (lineDerivation k)) 1 :=
    (pointTuplePairs k).app (op ⦋1⦌) (e, (nerve (ConnectionTuples (lineDerivation k))).σ 0 y)
  let G : ComposableArrows (SemifreeTuples k) 1 := F ⋙ connectionModel k
  have hF : F.hom = (show F.left ⟶ F.right from
      ((finitePoints k).ι.map e'.hom, 𝟙 (y'.obj 0))) := Prod.ext rfl (y'.map_id 0)
  have h : ((connectionFamily k).app (op ⦋1⦌) F : (moduleFamily k) _⦋1⦌) =
      SemifreeTuples.edge ((connectionModel k).map F.hom) :=
    congrArg ((SemifreeTuples.toFamily k).app (op ⦋1⦌))
      (ComposableArrows.ext₁ (F := G) (G := ComposableArrows.mk₁ ((connectionModel k).map F.hom))
        rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  show IsCoCartesianEdge _ ((connectionFamily k).app (op ⦋1⦌) F)
  rw [h, hF]
  exact isCoCartesianEdge_connectionModel (y'.obj 0) ((finitePoints k).ι.map e'.hom)

/-- The tuples of connections, as families over the points of finite type. -/
theorem exists_connectionSections :
    ∃ h : nerve (ConnectionTuples (lineDerivation k)) ⟶
        (coCartesianSections (moduleFamilyProj k) (finitePointsMap k ▷ NFin.{u + 1}) :
          SSet.{u + 1}),
      MonoidalClosed.uncurry (h ≫ (coCartesianSections (moduleFamilyProj k)
          (finitePointsMap k ▷ NFin.{u + 1})).ι ≫ fst _ _) =
        pointTuplePairs k ≫ connectionFamily k ∧
      h ≫ coCartesianSectionsProj (moduleFamilyProj k) (finitePointsMap k ▷ NFin.{u + 1}) =
        ConnectionTuples.toNFin (lineDerivation k) :=
  exists_hom_coCartesianSections _ _ (pointTuplePairs_connectionFamily_proj k)
    (isCoCartesianEdge_pointTuplePairs k)

/-- The tuples of connections as coCartesian sections over the points of finite type. -/
def connectionSections : nerve (ConnectionTuples (lineDerivation k)) ⟶
    (coCartesianSections (moduleFamilyProj k) (finitePointsMap k ▷ NFin.{u + 1}) : SSet.{u + 1}) :=
  (exists_connectionSections k).choose

/-- The family of the sections is the crystal. -/
theorem uncurry_connectionSections :
    MonoidalClosed.uncurry (connectionSections k ≫ (coCartesianSections (moduleFamilyProj k)
        (finitePointsMap k ▷ NFin.{u + 1})).ι ≫ fst _ _) =
      pointTuplePairs k ≫ connectionFamily k :=
  (exists_connectionSections k).choose_spec.1

/-- The sections lie over the positions. -/
theorem connectionSections_proj :
    connectionSections k ≫
        coCartesianSectionsProj (moduleFamilyProj k) (finitePointsMap k ▷ NFin.{u + 1}) =
      ConnectionTuples.toNFin (lineDerivation k) :=
  (exists_connectionSections k).choose_spec.2

/-- The value of the sections at a point is the crystal at it. -/
theorem connectionSections_eval (z : (finitePoints k).FullSubcategory) :
    connectionSections k ≫ coCartesianSectionsEval (moduleFamilyProj k)
        (finitePointsMap k ▷ NFin.{u + 1}) (nerveEquiv.symm z) =
      nerveMap (CategoryTheory.Prod.sectR z.obj (ConnectionTuples (lineDerivation k))) ≫
        connectionFamily k := by
  unfold InfinityCat.coCartesianSectionsEval
  refine (comp_lift_const_assoc _ _ _).trans ?_
  refine (congrArg (lift _ (𝟙 _) ≫ ·) ((MonoidalClosed.uncurry_natural_left _ _).symm.trans
    (uncurry_connectionSections k))).trans ((Category.assoc _ _ _).symm.trans ?_)
  refine congrArg (· ≫ connectionFamily k) ?_
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  exact rfl

end DerivedGeometry.DeRhamLine
