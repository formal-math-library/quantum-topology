/-
The algebra of a finite bimodule category is written by the collage of its code.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Readings.Tensor

/-!
# The algebra of a finite bimodule category is written by its collage

The collage on `[1]` of a finite bimodule category `M` consists of the coded categories that are
equivalent to `M` and to the finite tensor categories that act on it.  So it writes the bimodule
that `M` is in the bicategory of finitely cocomplete linear categories.

* `ComparisonTheorems.TCPresentation.bimoduleReading`.
-/

universe w

open CategoryTheory Bicategory Canon Simplicial SSet MonoidalCategory

noncomputable section

namespace ComparisonTheorems.TCPresentation

variable {k : Type w} [Field k] {S T : FiniteTensorCat.{w, w, w + 1} k}
  (M : FiniteBimoduleCat.{w, w, w + 1} k S.carrier T.carrier)

/-- The equivalences of the codes of a finite bimodule category and of the finite tensor categories
that act on it with these categories. -/
def edgeDecode : ∀ {i j : Fin 2} (h : i ≤ j), M.collage.Cell i j h ⥤
    Published3.BimoduleCollage.Hom S.carrier T.carrier M.carrier
      (![false, true] i) (![false, true] j) :=
  fun {i j} h => match i, j, h with
  | 0, 0, _ => S.decode
  | 0, 1, _ => M.decode.toFunctor
  | 1, 1, _ => T.decode
  | 1, 0, h => absurd h (by decide)

/-- The equivalence of the code of a finite bimodule category with the category is right exact and
linear. -/
theorem isRightExactLinear_bimoduleCode : IsRightExactLinear k M.decode.toFunctor :=
  M.decode.rightExactLinear

open Functor.LaxLeftLinear Functor.LaxRightLinear
open scoped MonoidalLeftAction

/-- The comparison of the units. -/
def edgeUnit : ∀ i : Fin 2, Published3.BimoduleCollage.id (![false, true] i) ⟶
    (edgeDecode M (le_refl i)).obj (M.collage.unit i)
  | 0 => Functor.LaxMonoidal.ε S.decode
  | 1 => Functor.LaxMonoidal.ε T.decode

/-- The comparison of the composites. -/
def edgeComp : ∀ {i j l : Fin 2} (h : i ≤ j) (h' : j ≤ l) (X : M.collage.Cell i j h)
    (Y : M.collage.Cell j l h'),
    Published3.BimoduleCollage.comp ((edgeDecode M h).obj X) ((edgeDecode M h').obj Y) ⟶
      (edgeDecode M (h.trans h')).obj (M.collage.mul h h' X Y) :=
  fun {i j l} h h' => match i, j, l, h, h' with
  | 0, 0, 0, _, _ => fun X Y => Functor.LaxMonoidal.μ S.decode X Y
  | 0, 0, 1, _, _ => fun (X : S.code.Obj) (Y : M.code.Obj) => μₗ M.decode.toFunctor X Y
  | 0, 1, 1, _, _ => fun (X : M.code.Obj) (Y : T.code.Obj) => μᵣ M.decode.toFunctor X Y
  | 1, 1, 1, _, _ => fun X Y => Functor.LaxMonoidal.μ T.decode X Y
  | 0, 1, 0, _, h => absurd h (by decide)
  | 1, 0, 0, h, _ => absurd h (by decide)
  | 1, 0, 1, h, _ => absurd h (by decide)
  | 1, 1, 0, _, h => absurd h (by decide)

/-- The comparison of the composites is natural on the left. -/
theorem edgeComp_naturality_left : ∀ {i j l : Fin 2} (h : i ≤ j) (h' : j ≤ l)
    {X X' : M.collage.Cell i j h} (f : X ⟶ X') (Y : M.collage.Cell j l h'),
    edgeComp M h h' X Y ≫ (edgeDecode M (h.trans h')).map (M.collage.mulRight h h' f Y) =
      Published3.BimoduleCollage.whiskerRight _ _ ((edgeDecode M h).map f) _ ≫
        edgeComp M h h' X' Y :=
  fun {i j l} h h' => match i, j, l, h, h' with
  | 0, 0, 0, _, _ => fun f Y => (Functor.LaxMonoidal.μ_natural_left S.decode f Y).symm
  | 0, 0, 1, _, _ => fun f (Y : M.code.Obj) =>
    (μₗ_naturality_left M.decode.toFunctor (C := S.code.Obj) f Y).symm
  | 0, 1, 1, _, _ => fun f (Y : T.code.Obj) =>
    (μᵣ_naturality_left M.decode.toFunctor (C := T.code.Obj) f Y).symm
  | 1, 1, 1, _, _ => fun f Y => (Functor.LaxMonoidal.μ_natural_left T.decode f Y).symm
  | 0, 1, 0, _, h => absurd h (by decide)
  | 1, 0, 0, h, _ => absurd h (by decide)
  | 1, 0, 1, h, _ => absurd h (by decide)
  | 1, 1, 0, _, h => absurd h (by decide)

/-- The comparison of the composites is natural on the right. -/
theorem edgeComp_naturality_right : ∀ {i j l : Fin 2} (h : i ≤ j) (h' : j ≤ l)
    (X : M.collage.Cell i j h) {Y Y' : M.collage.Cell j l h'} (f : Y ⟶ Y'),
    edgeComp M h h' X Y ≫ (edgeDecode M (h.trans h')).map (M.collage.mulLeft h h' X f) =
      Published3.BimoduleCollage.whiskerLeft _ ((edgeDecode M h').map f) ≫ edgeComp M h h' X Y' :=
  fun {i j l} h h' => match i, j, l, h, h' with
  | 0, 0, 0, _, _ => fun X _ _ f => (Functor.LaxMonoidal.μ_natural_right S.decode X f).symm
  | 0, 0, 1, _, _ => fun (X : S.code.Obj) {Y Y' : M.code.Obj} (f : Y ⟶ Y') =>
    (μₗ_naturality_right M.decode.toFunctor X f).symm
  | 0, 1, 1, _, _ => fun (X : M.code.Obj) {Y Y' : T.code.Obj} (f : Y ⟶ Y') =>
    (μᵣ_naturality_right M.decode.toFunctor X f).symm
  | 1, 1, 1, _, _ => fun X _ _ f => (Functor.LaxMonoidal.μ_natural_right T.decode X f).symm
  | 0, 1, 0, _, h => absurd h (by decide)
  | 1, 0, 0, h, _ => absurd h (by decide)
  | 1, 0, 1, h, _ => absurd h (by decide)
  | 1, 1, 0, _, h => absurd h (by decide)

/-- The comparison of the composites respects the left unitors. -/
theorem edgeComp_leftUnitor : ∀ {i j : Fin 2} (h : i ≤ j) (X : M.collage.Cell i j h),
    (edgeDecode M h).map (M.collage.lu h X).inv =
      (Published3.BimoduleCollage.leftUnitor ((edgeDecode M h).obj X)).inv ≫
        Published3.BimoduleCollage.whiskerRight _ _ (edgeUnit M i) _ ≫
          edgeComp M le_rfl h (M.collage.unit i) X :=
  fun {i j} h => match i, j, h with
  | 0, 0, _ => fun X => (Functor.LaxMonoidal.left_unitality_inv S.decode X).symm
  | 0, 1, _ => fun (X : M.code.Obj) =>
    (μₗ_unitality_inv M.decode.toFunctor (C := S.code.Obj) X).symm.trans (Category.assoc _ _ _)
  | 1, 1, _ => fun X => (Functor.LaxMonoidal.left_unitality_inv T.decode X).symm
  | 1, 0, h => absurd h (by decide)

/-- The comparison of the composites respects the right unitors. -/
theorem edgeComp_rightUnitor : ∀ {i j : Fin 2} (h : i ≤ j) (X : M.collage.Cell i j h),
    (edgeDecode M h).map (M.collage.ru h X).inv =
      (Published3.BimoduleCollage.rightUnitor ((edgeDecode M h).obj X)).inv ≫
        Published3.BimoduleCollage.whiskerLeft _ (edgeUnit M j) ≫
          edgeComp M h le_rfl X (M.collage.unit j) :=
  fun {i j} h => match i, j, h with
  | 0, 0, _ => fun X => (Functor.LaxMonoidal.right_unitality_inv S.decode X).symm
  | 0, 1, _ => fun (X : M.code.Obj) =>
    (μᵣ_unitality_inv M.decode.toFunctor (C := T.code.Obj) X).symm.trans (Category.assoc _ _ _)
  | 1, 1, _ => fun X => (Functor.LaxMonoidal.right_unitality_inv T.decode X).symm
  | 1, 0, h => absurd h (by decide)

variable [TensorCat.BimoduleCategory S.carrier T.carrier M.carrier]
  (hM : ∀ (c : S.carrier) (m : M.carrier) (d : T.carrier),
    TensorCat.BimoduleCategory.middleAssocIso c m d = M.bimodule.middle c m d)

include hM in
/-- The comparison of the composites respects the associators. -/
theorem edgeComp_associator : ∀ {i j l q : Fin 2} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ q)
    (X : M.collage.Cell i j h) (Y : M.collage.Cell j l h') (Z : M.collage.Cell l q h''),
    Published3.BimoduleCollage.whiskerRight _ _ (edgeComp M h h' X Y) _ ≫
        edgeComp M (h.trans h') h'' (M.collage.mul h h' X Y) Z ≫
          (edgeDecode M _).map (M.collage.assoc h h' h'' X Y Z).hom =
      (Published3.BimoduleCollage.associator ((edgeDecode M h).obj X) ((edgeDecode M h').obj Y)
          ((edgeDecode M h'').obj Z)).hom ≫
        Published3.BimoduleCollage.whiskerLeft _ (edgeComp M h' h'' Y Z) ≫
          edgeComp M h (h'.trans h'') X (M.collage.mul h' h'' Y Z) :=
  fun {i j l q} h h' h'' => match i, j, l, q, h, h', h'' with
  | 0, 0, 0, 0, _, _, _ => fun X Y Z => Functor.LaxMonoidal.associativity S.decode X Y Z
  | 0, 0, 0, 1, _, _, _ => fun (X Y : S.code.Obj) (Z : M.code.Obj) => by
    have h : Functor.LaxMonoidal.μ S.decode X Y ⊵ₗ M.decode.toFunctor.obj Z ≫
        Functor.OplaxMonoidal.δ S.decode X Y ⊵ₗ M.decode.toFunctor.obj Z = 𝟙 _ := by
      rw [← MonoidalLeftAction.comp_actionHomLeft, Functor.Monoidal.μ_δ,
        MonoidalLeftAction.id_actionHomLeft]
    refine (congrArg (_ ≫ ·) ((μₗ_associativity M.decode.toFunctor X Y Z).trans
      (Category.assoc _ _ _))).trans ((Category.assoc _ _ _).symm.trans ?_)
    exact (congrArg (· ≫ _) h).trans (Category.id_comp _)
  | 0, 0, 1, 1, _, _, _ => fun (X : S.code.Obj) (Y : M.code.Obj) (Z : T.code.Obj) =>
    (M.decode.μ_middle X Y Z).trans (congrArg (· ≫ _) (congrArg Iso.hom (hM _ _ _).symm))
  | 0, 1, 1, 1, _, _, _ => fun (X : M.code.Obj) (Y Z : T.code.Obj) =>
    (μᵣ_associativity_inv M.decode.toFunctor X Y Z).trans (Category.assoc _ _ _)
  | 1, 1, 1, 1, _, _, _ => fun X Y Z => Functor.LaxMonoidal.associativity T.decode X Y Z
  | 0, 0, 1, 0, _, _, h => absurd h (by decide)
  | 0, 1, 0, 0, _, h, _ => absurd h (by decide)
  | 0, 1, 0, 1, _, h, _ => absurd h (by decide)
  | 0, 1, 1, 0, _, _, h => absurd h (by decide)
  | 1, 0, 0, 0, h, _, _ => absurd h (by decide)
  | 1, 0, 0, 1, h, _, _ => absurd h (by decide)
  | 1, 0, 1, 0, h, _, _ => absurd h (by decide)
  | 1, 0, 1, 1, h, _, _ => absurd h (by decide)
  | 1, 1, 0, 0, _, h, _ => absurd h (by decide)
  | 1, 1, 0, 1, _, h, _ => absurd h (by decide)
  | 1, 1, 1, 0, _, _, h => absurd h (by decide)

/-- The equivalences of the codes of a finite bimodule category and of the finite tensor categories
that act on it with these categories, as a lax functor of bicategories. -/
def bimoduleDecodeLax : Published3.Links.CollagePoint M.collage ⥤ᴸ
    Published3.BimoduleCollage S.carrier T.carrier M.carrier where
  obj i := ![false, true] i.point
  map X := (edgeDecode M X.leq).obj X.cell
  map₂ {_ _ X _} f := (edgeDecode M X.leq).map f
  map₂_id X := (edgeDecode M X.leq).map_id X.cell
  map₂_comp {_ _ X _ _} f g := (edgeDecode M X.leq).map_comp f g
  mapId i := edgeUnit M i.point
  mapComp X Y := edgeComp M X.leq Y.leq X.cell Y.cell
  mapComp_naturality_left {_ _ _ X _} η Y := edgeComp_naturality_left M X.leq Y.leq η Y.cell
  mapComp_naturality_right {_ _ _} X {Y _} η := edgeComp_naturality_right M X.leq Y.leq X.cell η
  map₂_associator X Y Z := edgeComp_associator M hM X.leq Y.leq Z.leq X.cell Y.cell Z.cell
  map₂_leftUnitor X := edgeComp_leftUnitor M X.leq X.cell
  map₂_rightUnitor X := edgeComp_rightUnitor M X.leq X.cell

omit [TensorCat.BimoduleCategory S.carrier T.carrier M.carrier] in
/-- The comparison of the units is invertible. -/
theorem isIso_edgeUnit : ∀ i : Fin 2, IsIso (edgeUnit M i)
  | 0 => (Functor.Monoidal.εIso S.decode).isIso_hom
  | 1 => (Functor.Monoidal.εIso T.decode).isIso_hom

omit [TensorCat.BimoduleCategory S.carrier T.carrier M.carrier] in
/-- The comparison of the composites is invertible. -/
theorem isIso_edgeComp : ∀ {i j l : Fin 2} (h : i ≤ j) (h' : j ≤ l) (X : M.collage.Cell i j h)
    (Y : M.collage.Cell j l h'), IsIso (edgeComp M h h' X Y) :=
  fun {i j l} h h' => match i, j, l, h, h' with
  | 0, 0, 0, _, _ => fun X Y => (Functor.Monoidal.μIso S.decode X Y).isIso_hom
  | 0, 0, 1, _, _ => fun (X : S.code.Obj) (Y : M.code.Obj) =>
    (Functor.LeftLinear.μₗIso M.decode.toFunctor X Y).isIso_hom
  | 0, 1, 1, _, _ => fun (X : M.code.Obj) (Y : T.code.Obj) =>
    (Functor.RightLinear.μᵣIso M.decode.toFunctor X Y).isIso_hom
  | 1, 1, 1, _, _ => fun X Y => (Functor.Monoidal.μIso T.decode X Y).isIso_hom
  | 0, 1, 0, _, h => absurd h (by decide)
  | 1, 0, 0, h, _ => absurd h (by decide)
  | 1, 0, 1, h, _ => absurd h (by decide)
  | 1, 1, 0, _, h => absurd h (by decide)

/-- The equivalences of the codes of a finite bimodule category and of the finite tensor categories
that act on it with these categories, as a pseudofunctor. -/
def bimoduleDecode : Published3.Links.CollagePoint M.collage ⥤ᵖ
    Published3.BimoduleCollage S.carrier T.carrier M.carrier :=
  have (a : Published3.Links.CollagePoint M.collage) : IsIso ((bimoduleDecodeLax M hM).mapId a) :=
    isIso_edgeUnit M a.point
  have {a b c : Published3.Links.CollagePoint M.collage} (f : a ⟶ b) (g : b ⟶ c) :
      IsIso ((bimoduleDecodeLax M hM).mapComp f g) :=
    isIso_edgeComp M f.leq g.leq f.cell g.cell
  .mkOfLax' (bimoduleDecodeLax M hM)

/-- The categories of the collage of a finite bimodule category are equivalent to the category and
to the finite tensor categories that act on it. -/
theorem isEquivalence_bimoduleDecode {i j : Fin 2} (h : i ≤ j) :
    (nodeFunctor (bimoduleDecode M hM) h).IsEquivalence :=
  match i, j, h with
  | 0, 0, _ => inferInstanceAs S.decode.IsEquivalence
  | 0, 1, _ => inferInstanceAs M.codeEquivalence.functor.IsEquivalence
  | 1, 1, _ => inferInstanceAs T.decode.IsEquivalence
  | 1, 0, h => absurd h (by decide)

attribute [local instance] preadditiveCollageHom linearCollageHom

variable {C D : TensorCat.FinTensorCat.{w, w, w + 1} k} (N : TensorCat.FinBimodCat k C D)

/-- These equivalences are right exact and linear. -/
theorem isRightExactLinear_bimoduleDecode {i j : Fin 2} (h : i ≤ j) :
    IsRightExactLinear k
      (nodeFunctor (E := collage N) (bimoduleDecode N.toOther fun _ _ _ => rfl) h) :=
  match i, j, h with
  | 0, 0, _ => C.toOther.isRightExactLinear_decode
  | 0, 1, _ => isRightExactLinear_bimoduleCode N.toOther
  | 1, 1, _ => D.toOther.isRightExactLinear_decode
  | 1, 0, h => absurd h (by decide)

/-- The algebra of a finite bimodule category is written by its collage. -/
def bimoduleReading : PointReading N.toOther.collage
    (HasRightExactComposition.strings (E := collage N) (x := ![false, true])
      (hasRightExactComposition_collage N)) :=
  stringsReading (E := collage N) (bimoduleDecode N.toOther fun _ _ _ => rfl)
    (hasRightExactComposition_collage N) (isRightExactLinear_bimoduleDecode N)
    (isEquivalence_bimoduleDecode N.toOther _)

end ComparisonTheorems.TCPresentation
