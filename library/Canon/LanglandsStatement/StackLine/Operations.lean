import Canon.LanglandsStatement.StackLine.Tensor

/-!
# Maps and products of gerbes of square roots

## Main definitions

* `LanglandsStatement.squareRootGerbeMap F e`: the map of gerbes of square roots given by a
  morphism `F` and an isomorphism of a line with the inverse image of another.
* `LanglandsStatement.squareRootGerbeTensor L M`: the product of square roots, from the fibre
  product of two gerbes to the gerbe of the tensor product.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct

namespace LanglandsStatement

open DerivedGeometry

variable {k : Type u} [CommRing k] {X Y Z : ClassicalPrestack k}

section GerbeMap

variable {L : StackLine X} {L' : StackLine Y} (F : Y.toBasedCategory ⥤ᵇ X.toBasedCategory)
  (e : StackLine.Iso L' (L.pullback F))

/-- The point of the gerbe of a line given by a square root of an isomorphic inverse image. -/
def SquareRootPoint.image (P : SquareRootPoint L') : SquareRootPoint L where
  point := F.obj P.point
  root := transportModule (F.w_obj P.point) P.root
  invertible := invertible_transportModule _ _
  square := transportPairing (F.w_obj P.point) (P.square.compr₂ (e.app P.point).toLinearMap)
  square_surjective := transportPairing_surjective _ _ (by
    have h : TensorProduct.lift (P.square.compr₂ (e.app P.point).toLinearMap) =
        (e.app P.point).toLinearMap ∘ₗ TensorProduct.lift P.square :=
      TensorProduct.ext' fun x y => rfl
    intro z
    obtain ⟨w, hw⟩ := ((e.app P.point).surjective.comp P.square_surjective) z
    exact ⟨w, (DFunLike.congr_fun h w).trans hw⟩)

/-- A morphism of square roots as one of their images. -/
def SquareRootPoint.imageMap {P Q : SquareRootPoint L'} (m : P ⟶ Q) :
    SquareRootPoint.image F e P ⟶ SquareRootPoint.image F e Q where
  point := F.map m.point
  root := transportMap (F.w_obj P.point) (F.w_obj Q.point) m.root
  root_smul := transportMap_smul (F.w_obj P.point) (F.w_obj Q.point) m.root
    (map_eq_conj F m.point)
    m.root_smul
  span_range_root := span_transportModule_eq_top (F.w_obj Q.point) _ m.span_range_root
  map_square x y := (e.naturality m.point _).symm.trans
    (congrArg (e.app Q.point) (m.map_square x y))

/-- The map of gerbes of square roots given by a morphism and an isomorphism of a line with the
inverse image of another: the same root, read as a root of the other line.

See more: glc-i-construction-functor p.9 -/
def squareRootGerbeMap :
    (squareRootGerbe L').toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory where
  obj P := SquareRootPoint.image F e P
  map m := SquareRootPoint.imageMap F e m
  map_id P := SquareRootPoint.Hom.ext (F.map_id _) rfl
  map_comp f g := SquareRootPoint.Hom.ext (F.map_comp _ _) rfl
  w := by
    refine CategoryTheory.Functor.ext (fun P => F.w_obj P.point) fun P Q m => ?_
    exact Functor.congr_hom F.w m.point

end GerbeMap

section GerbeTensor

variable {L M : StackLine X}

/-- The prestack of pairs of a square root of `L` and one of `M` at the same point. -/
abbrev rootPairs (L M : StackLine X) : ClassicalPrestack k :=
  ClassicalPrestack.fiberProduct (squareRootGerbeProj L) (squareRootGerbeProj M)

/-- The square root of the first line in a pair. -/
abbrev rootPairs.fstRoot (P : (rootPairs L M).obj) : SquareRootPoint L := P.fst

/-- The square root of the second line in a pair. -/
abbrev rootPairs.sndRoot (P : (rootPairs L M).obj) : SquareRootPoint M := P.snd

/-- The isomorphism between the points of a pair. -/
abbrev rootPairs.pointIso (P : (rootPairs L M).obj) :
    (rootPairs.fstRoot P).point ≅ (rootPairs.sndRoot P).point := P.iso

/-- The first component of a morphism of pairs. -/
abbrev rootPairs.homFst {P Q : (rootPairs L M).obj} (m : P ⟶ Q) :
    rootPairs.fstRoot P ⟶ rootPairs.fstRoot Q := m.fst

/-- The second component of a morphism of pairs. -/
abbrev rootPairs.homSnd {P Q : (rootPairs L M).obj} (m : P ⟶ Q) :
    rootPairs.sndRoot P ⟶ rootPairs.sndRoot Q := m.snd

open rootPairs (fstRoot sndRoot pointIso homFst homSnd)

/-- The components of a morphism of pairs commute with the isomorphisms. -/
theorem rootPairs.comp_pointIso {P Q : (rootPairs L M).obj} (m : P ⟶ Q) :
    (homFst m).point ≫ (pointIso Q).hom = (pointIso P).hom ≫ (homSnd m).point :=
  m.w

/-- The two points of a pair lie over one algebra. -/
theorem rootPairs.base_eq (P : (rootPairs L M).obj) :
    X.p.obj (fstRoot P).point = X.p.obj (sndRoot P).point :=
  P.base_eq.symm

/-- The inverse of the isomorphism of a pair lies over the identity. -/
theorem rootPairs.map_inv (P : (rootPairs L M).obj) :
    X.p.map (pointIso P).inv = eqToHom (rootPairs.base_eq P).symm := by
  have : X.p.IsHomLift (𝟙 (X.p.obj (fstRoot P).point)) (pointIso P).hom := P.isHomLift
  have h : (X.p.mapIso (pointIso P)).hom = (eqToIso (rootPairs.base_eq P)).hom :=
    (IsHomLift.fac' X.p (𝟙 (X.p.obj (fstRoot P).point)) (pointIso P).hom).trans (by simp)
  exact congrArg CategoryTheory.Iso.inv (CategoryTheory.Iso.ext h)

/-- The line `M` carried to the first point of a pair. -/
def rootPairs.carry (P : (rootPairs L M).obj) :
    M.module (sndRoot P).point →ₗ[X.p.obj (sndRoot P).point]
      transportModule (rootPairs.base_eq P).symm (M.module (fstRoot P).point) where
  toFun := M.map (pointIso P).inv
  map_add' := map_add _
  map_smul' r x := (M.map_smul (pointIso P).inv r x).trans
    (congrArg (fun c : X.p.obj (fstRoot P).point => c • M.map (pointIso P).inv x)
      (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (rootPairs.map_inv P)) r))

/-- The carried pairing of the second root. -/
def rootPairs.sndSquare (P : (rootPairs L M).obj) :
    transportModule (rootPairs.base_eq P) (sndRoot P).root →ₗ[X.p.obj (fstRoot P).point]
      transportModule (rootPairs.base_eq P) (sndRoot P).root →ₗ[X.p.obj (fstRoot P).point]
        M.module (fstRoot P).point :=
  transportPairing (rootPairs.base_eq P) ((sndRoot P).square.compr₂ (rootPairs.carry P))

theorem rootPairs.sndSquare_surjective (P : (rootPairs L M).obj) :
    Function.Surjective (TensorProduct.lift (rootPairs.sndSquare P)) := by
  refine transportPairing_surjective _ _ fun z => ?_
  obtain ⟨w, hw⟩ := (sndRoot P).square_surjective (M.map (pointIso P).hom z)
  have h : TensorProduct.lift ((sndRoot P).square.compr₂ (rootPairs.carry P)) =
      rootPairs.carry P ∘ₗ TensorProduct.lift (sndRoot P).square :=
    TensorProduct.ext' fun x y => rfl
  refine ⟨w, (DFunLike.congr_fun h w).trans ?_⟩
  change M.map (pointIso P).inv (TensorProduct.lift (sndRoot P).square w) = (show M.module (fstRoot P).point from z)
  rw [hw]
  exact (M.map_comp _ _ _).symm.trans
    ((congrArg (fun χ => M.map χ (show M.module (fstRoot P).point from z)) (pointIso P).hom_inv_id).trans (M.map_id _ _))

/-- The pairing of a product of two roots, as a map on the tensor square. -/
def rootPairs.squareMap (P : (rootPairs L M).obj) :
    ((fstRoot P).root ⊗[X.p.obj (fstRoot P).point] transportModule (rootPairs.base_eq P) (sndRoot P).root)
      ⊗[X.p.obj (fstRoot P).point]
        ((fstRoot P).root ⊗[X.p.obj (fstRoot P).point] transportModule (rootPairs.base_eq P) (sndRoot P).root)
      →ₗ[X.p.obj (fstRoot P).point] L.module (fstRoot P).point ⊗[X.p.obj (fstRoot P).point] M.module (fstRoot P).point :=
  TensorProduct.map (TensorProduct.lift (fstRoot P).square)
      (TensorProduct.lift (rootPairs.sndSquare P)) ∘ₗ
    (TensorProduct.tensorTensorTensorComm _ _ _ _ _).toLinearMap

/-- The product of the two roots of a pair, a root of the tensor product. -/
def rootPairs.product (P : (rootPairs L M).obj) : SquareRootPoint (L.tensor M) where
  point := (fstRoot P).point
  root := ModuleCat.of _
    ((fstRoot P).root ⊗[X.p.obj (fstRoot P).point] transportModule (rootPairs.base_eq P) (sndRoot P).root)
  invertible :=
    have := invertible_transportModule (rootPairs.base_eq P) (sndRoot P).root
    inferInstanceAs (Module.Invertible _
      ((fstRoot P).root ⊗[X.p.obj (fstRoot P).point] transportModule (rootPairs.base_eq P) (sndRoot P).root))
  square := TensorProduct.curry (rootPairs.squareMap P)
  square_surjective := by
    have h : TensorProduct.lift (TensorProduct.curry (rootPairs.squareMap P)) =
        rootPairs.squareMap P :=
      TensorProduct.ext' fun x y => rfl
    intro z
    obtain ⟨w, hw⟩ := ((TensorProduct.map_surjective (fstRoot P).square_surjective
      (rootPairs.sndSquare_surjective P)).comp (TensorProduct.tensorTensorTensorComm
        (X.p.obj (fstRoot P).point) (fstRoot P).root
        (transportModule (rootPairs.base_eq P) (sndRoot P).root) (fstRoot P).root
        (transportModule (rootPairs.base_eq P) (sndRoot P).root)).surjective) z
    exact ⟨w, (DFunLike.congr_fun h w).trans hw⟩

/-- A morphism of pairs lies over one map of algebras through both components. -/
theorem rootPairs.map_homSnd {P Q : (rootPairs L M).obj} (m : P ⟶ Q) :
    X.p.map (homSnd m).point = eqToHom (rootPairs.base_eq P).symm ≫ X.p.map (homFst m).point ≫
      eqToHom (rootPairs.base_eq Q) := by
  have : (squareRootGerbe M).p.IsHomLift (X.p.map (homFst m).point) m.snd :=
    ClassicalPrestack.FiberProductPoint.isHomLift_snd m
  exact IsHomLift.fac' (squareRootGerbe M).p (X.p.map (homFst m).point) m.snd

/-- The map of a product of roots along a morphism of pairs. -/
def rootPairs.productRoot {P Q : (rootPairs L M).obj} (m : P ⟶ Q) :
    (fstRoot P).root ⊗[X.p.obj (fstRoot P).point]
        transportModule (rootPairs.base_eq P) (sndRoot P).root →+
      (fstRoot Q).root ⊗[X.p.obj (fstRoot Q).point]
        transportModule (rootPairs.base_eq Q) (sndRoot Q).root :=
  semilinearTensor (σ := (X.p.map (homFst m).point).hom.toRingHom) (homFst m).root
    (homFst m).root_smul
    (transportMap (rootPairs.base_eq P) (rootPairs.base_eq Q) (homSnd m).root)
    (transportMap_smul _ _ _ (rootPairs.map_homSnd m) (homSnd m).root_smul)

theorem rootPairs.span_range_productRoot {P Q : (rootPairs L M).obj} (m : P ⟶ Q) :
    Submodule.span (X.p.obj (fstRoot Q).point) (Set.range (rootPairs.productRoot m)) = ⊤ :=
  span_range_semilinearTensor (σ := (X.p.map (homFst m).point).hom.toRingHom) _ _ _ _
    (homFst m).span_range_root
    (span_transportModule_eq_top (rootPairs.base_eq Q) _ (homSnd m).span_range_root)

/-- The maps of products of roots respect the pairings. -/
theorem rootPairs.squareMap_productRoot {P Q : (rootPairs L M).obj} (m : P ⟶ Q)
    (x y : (fstRoot P).root ⊗[X.p.obj (fstRoot P).point]
      transportModule (rootPairs.base_eq P) (sndRoot P).root) :
    semilinearTensor (σ := (X.p.map (homFst m).point).hom.toRingHom) (L.map (homFst m).point)
        (L.map_smul _) (M.map (homFst m).point) (M.map_smul _) (rootPairs.squareMap P (x ⊗ₜ y)) =
      rootPairs.squareMap Q (rootPairs.productRoot m x ⊗ₜ rootPairs.productRoot m y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, TensorProduct.zero_tmul]
  | add x x' hx hx' => simp only [map_add, TensorProduct.add_tmul, hx, hx']
  | tmul a c =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero, TensorProduct.tmul_zero]
    | add y y' hy hy' => simp only [map_add, TensorProduct.tmul_add, hy, hy']
    | tmul a' c' =>
      let d : (sndRoot P).root := c
      let d' : (sndRoot P).root := c'
      change L.map (homFst m).point ((fstRoot P).square a a') ⊗ₜ[X.p.obj (fstRoot Q).point]
          M.map (homFst m).point (M.map (pointIso P).inv ((sndRoot P).square d d')) =
        (fstRoot Q).square ((homFst m).root a) ((homFst m).root a') ⊗ₜ[X.p.obj (fstRoot Q).point]
          M.map (pointIso Q).inv ((sndRoot Q).square ((homSnd m).root d) ((homSnd m).root d'))
      have w : (pointIso P).inv ≫ (homFst m).point = (homSnd m).point ≫ (pointIso Q).inv :=
        (Iso.inv_comp_eq _).2
          (((Iso.eq_comp_inv _).2 (rootPairs.comp_pointIso m)).trans (Category.assoc _ _ _))
      rw [(homFst m).map_square, ← (homSnd m).map_square, ← M.map_comp, ← M.map_comp, w]

/-- A morphism of pairs on the products of the roots. -/
def rootPairs.productMap {P Q : (rootPairs L M).obj} (m : P ⟶ Q) :
    rootPairs.product P ⟶ rootPairs.product Q where
  point := (homFst m).point
  root := rootPairs.productRoot m
  root_smul := semilinearTensor_smul (σ := (X.p.map (homFst m).point).hom.toRingHom) _ _ _ _
  span_range_root := rootPairs.span_range_productRoot m
  map_square x y := rootPairs.squareMap_productRoot m x y

theorem rootPairs.productRoot_id (P : (rootPairs L M).obj) :
    rootPairs.productRoot (𝟙 P) = AddMonoidHom.id _ := by
  refine AddMonoidHom.ext fun z => ?_
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x y => rfl
  | add z w hz hw => simp only [map_add, hz, hw]

theorem rootPairs.productRoot_comp {P Q R : (rootPairs L M).obj} (f : P ⟶ Q) (g : Q ⟶ R) :
    rootPairs.productRoot (f ≫ g) =
      (rootPairs.productRoot g).comp (rootPairs.productRoot f) := by
  refine AddMonoidHom.ext fun z => ?_
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x y => rfl
  | add z w hz hw => simp only [map_add, hz, hw]

/-- The product of square roots, from pairs of square roots of two lines at one point to square
roots of their tensor product.

See more: glc-i-construction-functor p.9 -/
def squareRootGerbeTensor (L M : StackLine X) :
    (rootPairs L M).toBasedCategory ⥤ᵇ (squareRootGerbe (L.tensor M)).toBasedCategory where
  obj P := rootPairs.product P
  map m := rootPairs.productMap m
  map_id P := SquareRootPoint.Hom.ext rfl (rootPairs.productRoot_id P)
  map_comp f g := SquareRootPoint.Hom.ext rfl (rootPairs.productRoot_comp f g)
  w := rfl

end GerbeTensor

end LanglandsStatement

end
