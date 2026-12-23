import Canon.Bridge.Proofs.InfinityCat.SingularHomotopyEquiv
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Loop
import Canon.CobordismLow.Structured.Proofs.SmallSimplices.Exhaustion

/-!
# Theories of coloured curves on the parts of a space of colours

Over a contractible space of colours a theory of coloured curves is the object at one coloured
point.  The theories of curves coloured by a space covered by two open sets are the pairs of
theories on the two sets which agree on their intersection.

## Main definitions

* `CobordismLow.Slices.colouredCurves X`: framed curves with colours, read in two directions.
* `CobordismLow.Slices.colourMap c`: recolouring along a map.
* `CobordismLow.Slices.pointAt x`: the point of colour `x`.

## Main results

* `CobordismLow.Slices.isWeakEquivalence_precomp_pointAt`: for contractible colours, evaluation at
  a coloured point is a weak equivalence.
* `CobordismLow.Slices.isWeakEquivalence_restrictCover`: restriction to the two sets of an open
  cover is a weak equivalence onto the pullback over their intersection.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits HigherCat
  HigherBord Canon.Bordism Set
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace CobordismLow.Slices

attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Framed curves with colours in a simplicial set, read in two directions, depending on the
simplicial set. -/
def curveTensor : SSet.{0} ⥤ Local.Diagram 2 where
  obj K := forgetLast ⋙ (Functor.uncurry.obj (PBordFrGamma 1 1) ⊗ (Functor.const _).obj K)
  map k := Functor.whiskerLeft forgetLast
    (Functor.uncurry.obj (PBordFrGamma 1 1) ◁ (Functor.const _).map k)
  map_id K := by simp
  map_comp k k' := by simp [← Functor.whiskerLeft_comp]

/-- Framed curves with colours, read in two directions. -/
abbrev colouredCurves (X : Type) [TopologicalSpace X] : Local.Diagram 2 :=
  curveTensor.obj (extComplex X)

/-- Recolouring along a map. -/
abbrev colourMap (c : C(X, Y)) : colouredCurves X ⟶ colouredCurves Y :=
  curveTensor.map (extSing.map c)

/-- The vertex of a colour. -/
def colourVertex (x : X) : (extComplex X) _⦋0⦌ := ContinuousMap.const (ExtSimplex 0) x

/-- A coloured point, as a map out of the point in two directions. -/
def pointAt (x : X) : Local.corep (objectIndex 2) ⟶ colouredCurves X :=
  elementMap (F := colouredCurves X) (d := objectIndex 2)
    (PBordFrGamma.point 1, colourVertex x)

/-- Recolouring moves the coloured points. -/
theorem pointAt_colourMap (c : C(X, Y)) (x : X) : pointAt x ≫ colourMap c = pointAt (c x) := by
  ext e l f
  rfl

/-- The points with all their colours. -/
def pointColours (X : Type) [TopologicalSpace X] :
    Local.corep (objectIndex 2) ⋙ tensorRight (extComplex X) ⟶ colouredCurves X :=
  Functor.whiskerRight pointCurves (tensorRight (extComplex X)) ≫ colourPoints X

/-- A point with one colour. -/
def colourSection (x : X) :
    Local.corep (objectIndex 2) ⟶ Local.corep (objectIndex 2) ⋙ tensorRight (extComplex X) where
  app e := CartesianMonoidalCategory.lift (𝟙 _)
    (SSet.const (colourVertex x))
  naturality e e' f := by
    ext l z
    rfl

/-- A coloured point is the point with that colour. -/
theorem colourSection_pointColours (x : X) :
    colourSection x ≫ pointColours X = pointAt x := by
  ext e l f
  rfl

/-- The singular simplices of a contractible space are those of a point, at any point. -/
theorem isWeakEquivalence_const_extComplex [ContractibleSpace X] (x : X) :
    Canon.IsWeakEquivalence
      (SSet.const (colourVertex x) : 𝟙_ SSet.{0} ⟶ extComplex X) := by
  let toPt : C(X, PUnit) := ContinuousMap.const X PUnit.unit
  let e : ContinuousMap.HomotopyEquiv X PUnit :=
    (ContractibleSpace.hequiv X PUnit).some
  have he : e.toFun = toPt := Subsingleton.elim _ _
  have hs : Canon.IsWeakEquivalence (TopCat.toSSet.map (TopCat.ofHom toPt)) := by
    rw [← he]
    exact Canon.IsWeakEquivalence.toSSet_map (X := TopCat.of X) (Y := TopCat.of PUnit) e
  have hX : Canon.IsWeakEquivalence (extSing.map toPt) := by
    have hn : extSing.map toPt ≫ extSing.toSing PUnit =
        extSing.toSing X ≫ TopCat.toSSet.map (TopCat.ofHom toPt) := rfl
    refine (Canon.IsWeakEquivalence.comp_iff_left
      ((Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_toSing PUnit))).1 ?_
    rw [hn]
    exact ((Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_toSing X)).comp hs
  have : IsIso ((SSet.const (colourVertex x) : 𝟙_ SSet.{0} ⟶ extComplex X) ≫
      extSing.map toPt) := by
    have : ∀ l, IsIso (((SSet.const (colourVertex x) :
        𝟙_ SSet.{0} ⟶ extComplex X) ≫ extSing.map toPt).app l) := fun l ↦
      (isIso_iff_bijective _).2
        ⟨fun f g _ ↦ (show Subsingleton PUnit from inferInstance).elim f g,
        fun _ ↦ ⟨PUnit.unit, ContinuousMap.ext fun _ ↦ rfl⟩⟩
    exact NatIso.isIso_of_isIso_app _
  exact (Canon.IsWeakEquivalence.comp_iff_left hX).1 (Canon.IsWeakEquivalence.of_isIso _)

/-- Points with colours in a contractible space are points. -/
theorem isWeakEquivalence_colourSection [ContractibleSpace X] (x : X)
    (e : Local.Index 2) : Canon.IsWeakEquivalence ((colourSection x).app e) := by
  have hk := isWeakEquivalence_const_extComplex x
  have hfac : (colourSection x).app e = (ρ_ ((Local.corep (objectIndex 2)).obj e)).inv ≫
      ((Local.corep (objectIndex 2)).obj e) ◁
        (SSet.const (X := 𝟙_ SSet.{0}) (colourVertex x)) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, whiskerLeft_fst, rightUnitor_inv_fst]
      exact CartesianMonoidalCategory.lift_fst _ _
    · rw [Category.assoc, whiskerLeft_snd, SSet.comp_const, SSet.comp_const]
      exact CartesianMonoidalCategory.lift_snd _ _
  rw [hfac]
  exact (Canon.IsWeakEquivalence.of_isIso _).comp (hk.whiskerLeft _)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- **Over contractible colours theories of coloured curves are objects**, by evaluation at any
coloured point, for targets with duals. -/
theorem isWeakEquivalence_precomp_pointAt [ContractibleSpace X] (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) (x : X) :
    Canon.IsWeakEquivalence (Canon.mapSpace.precomp (pointAt x) (Local.model C)) := by
  have hfib := Local.isInjectivelyFibrant_model (Local.isTarget_of_isSymmetricMonoidalComplete hC)
  have hp := isIso_pointCurves
  have hpc : Canon.mapSpace.precomp (pointColours X) (Local.model C) =
      Canon.mapSpace.precomp (colourPoints X) (Local.model C) ≫
        Canon.mapSpace.precomp (Functor.whiskerRight pointCurves (tensorRight (extComplex X)))
          (Local.model C) :=
    Canon.mapSpace.precomp_comp _ _ _
  rw [← colourSection_pointColours, Canon.mapSpace.precomp_comp, hpc]
  exact ((isWeakEquivalence_precomp_colourPoints X hC hD).comp
    ((Local.isLocal_of_isIso _).isWeakEquivalence
      (Local.isTarget_of_isSymmetricMonoidalComplete hC))).comp
    (Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise (isWeakEquivalence_colourSection x) hfib)

/-- Tensoring with curves keeps injections. -/
theorem mono_curveTensor_map {K L : SSet.{0}} (k : K ⟶ L) [Mono k] :
    Mono (curveTensor.map k) := by
  have : ∀ d, Mono ((curveTensor.map k).app d) := fun d ↦ by
    have : ∀ l, Mono (((curveTensor.map k).app d).app l) := fun l ↦
      (mono_iff_injective _).2 fun p q h ↦ Prod.ext (congrArg Prod.fst h :)
        ((mono_iff_injective (k.app l)).1 inferInstance (congrArg Prod.snd h :))
    exact NatTrans.mono_of_mono_app _
  exact NatTrans.mono_of_mono_app _

/-- Tensoring with curves keeps weak equivalences. -/
theorem isLevelwiseWeakEquivalence_curveTensor_map {K L : SSet.{0}} {k : K ⟶ L}
    (hk : Canon.IsWeakEquivalence k) (d : Local.Index 2) :
    Canon.IsWeakEquivalence ((curveTensor.map k).app d) :=
  hk.whiskerLeft _

/-- Tensoring with curves keeps pushouts. -/
theorem isPushout_curveTensor_map {K L M N : SSet.{0}} {a : K ⟶ L} {b : K ⟶ M} {c : L ⟶ N}
    {e : M ⟶ N} (sq : IsPushout a b c e) :
    IsPushout (curveTensor.map a) (curveTensor.map b) (curveTensor.map c) (curveTensor.map e) :=
  Local.Sub.isPushout_of_app
    (by rw [← Functor.map_comp, sq.w, Functor.map_comp]) fun d l ↦
    (sq.map ((evaluation _ (Type _)).obj l)).map
      (tensorLeft ((((forgetLast ⋙ Functor.uncurry.obj (PBordFrGamma 1 1)).obj d)).obj l))

variable (U V : Set X)

/-- The inclusion of a part of the colours. -/
abbrev partColours (U : Set X) : C(U, X) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The inclusion of the intersection in the first part. -/
abbrev interLeft : C((U ∩ V : Set X), U) := ⟨fun x ↦ ⟨x.1, x.2.1⟩, by fun_prop⟩

/-- The inclusion of the intersection in the second part. -/
abbrev interRight : C((U ∩ V : Set X), V) := ⟨fun x ↦ ⟨x.1, x.2.2⟩, by fun_prop⟩

/-- Restriction of theories to the two parts of a cover, into those which agree on the
intersection. -/
def restrictCover (Z : Local.Diagram 2) :
    Canon.mapSpace (colouredCurves X) Z ⟶
      pullback (Canon.mapSpace.precomp (colourMap (interLeft U V)) Z)
        (Canon.mapSpace.precomp (colourMap (interRight U V)) Z) :=
  pullback.lift (Canon.mapSpace.precomp (colourMap (partColours U)) Z)
    (Canon.mapSpace.precomp (colourMap (partColours V)) Z)
    (by
      rw [← Canon.mapSpace.precomp_comp, ← Canon.mapSpace.precomp_comp, ← Functor.map_comp,
        ← Functor.map_comp]
      rfl)

/-- **Theories of coloured curves glue over an open cover of the colours.** -/
theorem isWeakEquivalence_restrictCover {Z : Local.Diagram 2}
    (hZ : Canon.IsInjectivelyFibrant Z) (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) :
    Canon.IsWeakEquivalence (restrictCover U V Z) := by
  let S := extSub U ⊔ extSub V
  have hI : extSub (U ∩ V) = extSub U ⊓ extSub V := extSub_inter U V
  have sq : IsPushout (SSet.Subcomplex.homOfLE (hI.le.trans inf_le_left))
      (SSet.Subcomplex.homOfLE (hI.le.trans inf_le_right))
      (SSet.Subcomplex.homOfLE (le_sup_left : extSub U ≤ S))
      (SSet.Subcomplex.homOfLE (le_sup_right : extSub V ≤ S)) :=
    SSet.Subcomplex.BicartSq.isPushout (A₁ := extSub (U ∩ V)) (A₂ := extSub U)
      (A₃ := extSub V) (A₄ := S) ⟨rfl, hI.symm⟩
  let iI := subspaceSimplices (U ∩ V)
  let iU := subspaceSimplices U
  let iV := subspaceSimplices V
  have sq' : IsPushout (extSing.map (interLeft U V)) (extSing.map (interRight U V))
      (iU.hom ≫ SSet.Subcomplex.homOfLE (le_sup_left : extSub U ≤ S))
      (iV.hom ≫ SSet.Subcomplex.homOfLE (le_sup_right : extSub V ≤ S)) :=
    sq.of_iso' iI iU iV (Iso.refl _) rfl rfl (Category.comp_id _).symm (Category.comp_id _).symm
  have pb := Canon.mapSpace.isPullback_precomp (isPushout_curveTensor_map sq') Z
  have hfac : restrictCover U V Z =
      Canon.mapSpace.precomp (curveTensor.map S.ι) Z ≫ pb.isoPullback.hom := by
    refine pullback.hom_ext ?_ ?_
    · rw [restrictCover, pullback.lift_fst, Category.assoc, IsPullback.isoPullback_hom_fst,
        ← Canon.mapSpace.precomp_comp, ← Functor.map_comp, Category.assoc]
      rfl
    · rw [restrictCover, pullback.lift_snd, Category.assoc, IsPullback.isoPullback_hom_snd,
        ← Canon.mapSpace.precomp_comp, ← Functor.map_comp, Category.assoc]
      rfl
  rw [hfac]
  exact (Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise
    (isLevelwiseWeakEquivalence_curveTensor_map
      ((Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_extSub_sup_ι U V hU hV hUV))) hZ).comp
    (Canon.IsWeakEquivalence.of_isIso _)

/-- Restriction to a part of the colours is a Kan fibration. -/
theorem fibration_precomp_colourMap {Z : Local.Diagram 2} (hZ : Canon.IsInjectivelyFibrant Z)
    (c : C(X, Y)) (hc : Function.Injective c) :
    HomotopicalAlgebra.Fibration (Canon.mapSpace.precomp (colourMap c) Z) := by
  have : Mono (extSing.map c) := by
    have : ∀ l, Mono ((extSing.map c).app l) := fun l ↦ (mono_iff_injective _).2 fun u v h ↦
      ContinuousMap.ext fun s ↦ hc (DFunLike.congr_fun
        (show c.comp (show C(_, X) from u) = c.comp (show C(_, X) from v) from h) s)
    exact NatTrans.mono_of_mono_app _
  have : Mono (colourMap c) := mono_curveTensor_map _
  exact Canon.mapSpace.fibration_precomp _ hZ

end CobordismLow.Slices
