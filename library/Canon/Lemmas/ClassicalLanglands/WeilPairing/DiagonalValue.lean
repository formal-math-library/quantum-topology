import Canon.Lemmas.ClassicalLanglands.WeilPairing.FibreLine
import Canon.Lemmas.ClassicalLanglands.WeilPairing.PointValue
import Canon.Lemmas.StatementNotions.AmpleGenerator.SchemeModule

/-!
# The Weil pairing with the line bundle of the diagonal

For a family of line bundles `E` on a smooth projective curve `X` over a stack that maps to `X` the
Weil pairing of `E` with the inverse images of the line bundle of the diagonal of `X` is the fibre
of `E` at the points of `X`, up to an isomorphism natural in the points of the stack.

## Main definitions

* `AlgebraicGeometry.DetCohomology.BundleFamily.ofPoints`: the family given by a module on `X × T`
  and a map to `T`.

## Main results

* `AlgebraicGeometry.DetCohomology.BundleFamily.weilClass_diagonal`.
-/

noncomputable section

universe u v w

open CategoryTheory Limits

namespace AlgebraicGeometry

namespace Scheme.Modules

/-- Maps out of inverse images that compose give a square, after inverting two of them. -/
theorem IsPullbackComp.isPullbackSquare {X Y Z : Scheme.{u}} {g₁ : X ⟶ Y} {g₂ : Y ⟶ Z}
    {g₃ : X ⟶ Z} {e : g₁ ≫ g₂ = g₃} {L : Z.Modules} {M M' : Y.Modules} {N N' : X.Modules}
    {b : (pullback g₂).obj L ≅ M} {m : (pullback g₁).obj M ⟶ N} {c : (pullback g₃).obj L ≅ N}
    {b' : (pullback g₂).obj L ⟶ M'} {m' : (pullback g₁).obj M' ⟶ N'}
    {c' : (pullback g₃).obj L ⟶ N'} (h : IsPullbackComp g₁ g₂ e b.hom m c.hom)
    (h' : IsPullbackComp g₁ g₂ e b' m' c') :
    IsPullbackSquare g₁ (b.inv ≫ b') (c.inv ≫ c') m m' := by
  have key : m ≫ c.inv = (pullback g₁).map b.inv ≫ (pullbackCompCongrIso e L).hom := by
    rw [Iso.comp_inv_eq, Category.assoc, ← h, ← Functor.map_comp_assoc, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  rw [IsPullbackSquare, Functor.map_comp, Category.assoc, h', ← Category.assoc m, key,
    Category.assoc]

/-- The identifications of inverse images along composites compose. -/
theorem isPullbackComp_pullbackCompCongrIso {W X Y Z : Scheme.{u}} {g₁ : W ⟶ X} {g₂ : X ⟶ Y}
    {g₃ : W ⟶ Y} (e : g₁ ≫ g₂ = g₃) {p : W ⟶ Z} {q : X ⟶ Z} {r : Y ⟶ Z} (hp : g₁ ≫ q = p)
    (hq : g₂ ≫ r = q) (hr : g₃ ≫ r = p) (L : Z.Modules) :
    IsPullbackComp g₁ g₂ e (pullbackCompCongrIso hq L).hom (pullbackCompCongrIso hp L).hom
      (pullbackCompCongrIso hr L).hom :=
  pullbackCompCongrIso_assoc g₁ g₂ r e hq hp hr L

/-- Maps to the structure sheaf, pulled back, compose. -/
theorem isPullbackComp_toUnit {X Y Z : Scheme.{u}} {g₁ : X ⟶ Y} {g₂ : Y ⟶ Z} {g₃ : X ⟶ Z}
    (e : g₁ ≫ g₂ = g₃) {L : Z.Modules} (t : L ⟶ structureModule Z) :
    IsPullbackComp g₁ g₂ e ((pullback g₂).map t ≫ unitPullback g₂) (unitPullback g₁)
      ((pullback g₃).map t ≫ unitPullback g₃) := by
  have h : (pullback g₁).map ((pullback g₂).map t) ≫ (pullbackCompCongrIso e _).hom =
      (pullbackCompCongrIso e L).hom ≫ (pullback g₃).map t :=
    isPullbackSquare_pullbackCompCongrIso e t
  rw [IsPullbackComp, Functor.map_comp, Category.assoc, unitPullback_comp g₁ g₂ e,
    ← Category.assoc, h, Category.assoc]

end Scheme.Modules

namespace DetCohomology

open Scheme.Modules hiding pullback

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}

/-- The identification of inverse images along an identity of bases. -/
theorem pullbackCompCongrIso_eq_totalIdIso {S S' : Over (Spec (.of k))} {φ : S ⟶ S} (h : φ = 𝟙 S)
    {p : Total f S ⟶ Total f S'} (w : totalMap f φ ≫ p = p) (L : (Total f S').Modules) :
    (pullbackCompCongrIso w L).hom =
      (totalIdIso f φ h ((Scheme.Modules.pullback p).obj L)).hom := by
  rw [totalIdIso, pullbackIdCongrIso_hom]
  exact StatementNotions.pullbackCompCongrIso_eq_identityMap (totalMap_id f h) w L

variable {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over (Spec (.of k))}

/-- The inverse images of a module on `X × T` along a family of points of `T`. -/
def BundleFamily.ofPoints {T : Over (Spec (.of k))} {x : ∀ y, π.obj y ⟶ T}
    (hx : ∀ (a b : Y) (g : a ⟶ b), π.map g ≫ x b = x a) {L : (Total f T).Modules}
    (hL : L.IsVectorBundle) : BundleFamily f π where
  obj y := (Scheme.Modules.pullback (totalMap f (x y))).obj L
  prop _ := hL.pullback _
  map g := pullbackCompCongrIso (totalMap_comp f (hx _ _ g).symm).symm L
  map_id a := Iso.ext (pullbackCompCongrIso_eq_totalIdIso (π.map_id a) _ L)
  map_comp g h := eq_trans_of_comp_eq _ _ _
    (totalCompIso_eq_symm f (π.map g) (π.map h) (π.map (g ≫ h)) (π.map_comp g h) _
      (totalMap_map_comp f π g h)) _ _ _
    (isPullbackComp_pullbackCompCongrIso (totalMap_map_comp f π g h)
      (totalMap_comp f (hx _ _ g).symm).symm (totalMap_comp f (hx _ _ h).symm).symm
      (totalMap_comp f (hx _ _ (g ≫ h)).symm).symm L)

variable {X : Over (Spec (.of k))}

/-- The graph of a point of a curve. -/
def graph {S : Over (Spec (.of k))} (x : S ⟶ X) : S.left ⟶ Total X.hom S :=
  pullback.lift x.left (𝟙 _) ((Over.w x).trans (Category.id_comp _).symm)

/-- The graph of the image of a point. -/
theorem graph_comp_totalMap {S S' : Over (Spec (.of k))} {φ : S' ⟶ S} {x : S ⟶ X} {x' : S' ⟶ X}
    (h : φ ≫ x = x') : graph x' ≫ totalMap X.hom φ = φ.left ≫ graph x := by
  subst h
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, totalMap, pullback.lift_fst, graph, pullback.lift_fst,
      graph, pullback.lift_fst, Over.comp_left]
  · rw [Category.assoc, Category.assoc, totalMap, pullback.lift_snd, graph,
      pullback.lift_snd_assoc, graph, pullback.lift_snd, Category.id_comp, Category.comp_id]

variable [IsSmoothProjectiveCurve X.hom] [GeometricallyConnected X.hom]

/-- The inverse image of the product of a module on `X × X` with the ideals of the diagonal. -/
def diagonalIso {S : Over (Spec (.of k))} (x : S ⟶ X) (M : (Total X.hom X).Modules) :
    (Scheme.Modules.pullback (totalMap X.hom x)).obj (tensorObj M (idealModule (graph (𝟙 X)))) ≅
      tensorObj ((Scheme.Modules.pullback (totalMap X.hom x)).obj M) (idealModule (graph x)) :=
  have : IsIso (idealComparison (graph_comp_totalMap (Category.comp_id x))) :=
    isIso_idealComparison_section (pullback.lift_snd _ _ _) (pullback.lift_snd _ _ _) _
  @asIso _ _ _ _ (tensorPullback _ _ _ ≫ tensorMap (𝟙 _)
    (idealComparison (graph_comp_totalMap (Category.comp_id x))))
    (FurtherNotions.TensorComparison.isIso_tensorPullback_tensorMap _ _ _)

/-- The comparison maps of the products of a module with the ideals of graphs. -/
def diagonalMap (M : (Total X.hom X).Modules) {S S' : Over (Spec (.of k))} {φ : S' ⟶ S}
    {x : S ⟶ X} {x' : S' ⟶ X} (h : φ ≫ x = x') :
    (Scheme.Modules.pullback (totalMap X.hom φ)).obj
        (tensorObj ((Scheme.Modules.pullback (totalMap X.hom x)).obj M) (idealModule (graph x))) ⟶
      tensorObj ((Scheme.Modules.pullback (totalMap X.hom x')).obj M) (idealModule (graph x')) :=
  tensorPullback _ _ _ ≫ tensorMap (pullbackCompCongrIso (totalMap_comp X.hom h.symm).symm M).hom
    (idealComparison (graph_comp_totalMap h))

/-- Inverse images of the product with the ideals of the diagonal compose. -/
theorem isPullbackComp_diagonalIso (M : (Total X.hom X).Modules) {S S' : Over (Spec (.of k))}
    {φ : S' ⟶ S} {x : S ⟶ X} {x' : S' ⟶ X} (h : φ ≫ x = x') :
    IsPullbackComp (totalMap X.hom φ) (totalMap X.hom x) (totalMap_comp X.hom h.symm).symm
      (diagonalIso x M).hom (diagonalMap M h) (diagonalIso x' M).hom := by
  refine isPullbackComp_iff.2 (FurtherNotions.TensorComparison.map_tensorPullback_tensorMap _
    (IsPullbackComp.map_comp ?_) (isPullbackComp_idealComparison _ _ _ _).map_comp)
  rw [IsPullbackComp, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

/-- A line bundle inverse to the ideals of the diagonal is inverse to those of a graph. -/
def graphIso {M : (Total X.hom X).Modules}
    (e : tensorObj M (idealModule (graph (𝟙 X))) ≅ structureModule (Total X.hom X))
    {S : Over (Spec (.of k))} (x : S ⟶ X) :
    tensorObj ((Scheme.Modules.pullback (totalMap X.hom x)).obj M) (idealModule (graph x)) ≅
      structureModule (Total X.hom S) :=
  (diagonalIso x M).symm ≪≫ (Scheme.Modules.pullback (totalMap X.hom x)).mapIso e ≪≫
    @asIso _ _ _ _ (unitPullback (totalMap X.hom x)) (isIso_unitPullback _)

/-- The isomorphisms of `graphIso` are compatible with inverse images. -/
theorem isPullbackSquare_graphIso {M : (Total X.hom X).Modules}
    (e : tensorObj M (idealModule (graph (𝟙 X))) ≅ structureModule (Total X.hom X))
    {S S' : Over (Spec (.of k))} {φ : S' ⟶ S} {x : S ⟶ X} {x' : S' ⟶ X} (h : φ ≫ x = x') :
    IsPullbackSquare (totalMap X.hom φ) (graphIso e x).hom (graphIso e x').hom (diagonalMap M h)
      (unitPullback (totalMap X.hom φ)) :=
  (isPullbackComp_diagonalIso M h).isPullbackSquare (isPullbackComp_toUnit _ e.hom)

section Points

variable {x : ∀ y, π.obj y ⟶ X} (hx : ∀ (a b : Y) (g : a ⟶ b), π.map g ≫ x b = x a)

/-- The graphs of a family of points. -/
private def graphs : StackSection X.hom π where
  obj y := graph (x y)
  comp_snd _ := pullback.lift_snd _ _ _
  comp_totalMap g := graph_comp_totalMap (hx _ _ g)

/-- The comparison maps of the product of the two families. -/
private theorem tensor_ideal_map_hom {M : (Total X.hom X).Modules} (hM : M.IsVectorBundle) {a b : Y}
    (g : a ⟶ b) : (((BundleFamily.ofPoints hx hM).tensor (graphs hx).ideal).map g).hom =
      diagonalMap M (hx _ _ g) :=
  (BundleFamily.tensor_map_hom _ _ g).trans
    (congrArg (tensorPullback _ _ _ ≫ ·) (congrArg₂ tensorMap rfl rfl))

/-- The Weil pairing with the line bundle of the diagonal. -/
private theorem weilClass_graphs (E : BundleFamily X.hom π) (hE : ∀ y, (E.obj y).IsInvertible)
    (hN : ((graphs hx).fibre E).IsLineBundle) {M : (Total X.hom X).Modules} (hM : M.IsInvertible)
    (e : tensorObj M (idealModule (graph (𝟙 X))) ≅ structureModule (Total X.hom X)) :
    E.weilClass (BundleFamily.ofPoints hx hM.isVectorBundle) = hN.class :=
  (graphs hx).weilClass_eq_fibre E (BundleFamily.ofPoints hx hM.isVectorBundle) hE
    (fun _ => hM.pullback _) hN (fun y => graphIso e (x y)) fun g => by
      rw [tensor_ideal_map_hom hx hM.isVectorBundle g]
      exact isPullbackSquare_graphIso e (hx _ _ g)

end Points

/-- **The Weil pairing with the line bundle of the diagonal is the fibre**: for a line bundle on
`X × X` that is inverse to the ideals of the diagonal. -/
theorem BundleFamily.weilClass_diagonal (x : π ⟶ (Functor.const Y).obj X) (E : BundleFamily X.hom π)
    (hE : ∀ y, (E.obj y).IsInvertible) (hN : ((StackSection.ofPoints x).fibre E).IsLineBundle)
    {M : (Total X.hom X).Modules} (hM : M.IsInvertible)
    (e : tensorObj M (idealModule (graph (𝟙 X))) ≅ structureModule (Total X.hom X)) :
    E.weilClass (ofPoints (x := x.app) (fun _ _ g => (x.naturality g).trans (Category.comp_id _))
      hM.isVectorBundle) = hN.class :=
  weilClass_graphs _ E hE hN hM e

end DetCohomology

end AlgebraicGeometry
