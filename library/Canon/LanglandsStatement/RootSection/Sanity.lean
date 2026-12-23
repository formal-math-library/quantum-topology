import Canon.LanglandsStatement.RootSection
import Canon.Lemmas.FurtherNotions.RootIdeal

/-!
# Tests of constant lines and of sections of gerbes of square roots

A constant line is given by its value, with inverse images and tensor products taken on values, and
a lift to a gerbe of square roots by the root, its pairing and its maps.  If the inverse image of a
line is the constant line of `V`, a module `W` with `W ⊗ W ≅ V` gives a lift.  The ideal
`(2, 1 + √-5)` of `ℤ[√-5]` gives a root of the line of functions that is not isomorphic to the
root `1`.
-/

noncomputable section

namespace LanglandsStatement.RootSectionSanity

universe u

open CategoryTheory TensorProduct DerivedGeometry

variable {k : Type u} [CommRing k] {X Y : ClassicalPrestack k}

/-- The maps of a constant line are the maps of algebras, the value being carried along. -/
theorem constant_map (V : ModuleCat.{u} k) [Module.Invertible k V] {a b : X.obj} (φ : a ⟶ b)
    (r : X.p.obj a) (v : V) :
    (StackLine.constant X V).map φ (r ⊗ₜ v) = (X.p.map φ).hom r ⊗ₜ v :=
  rfl

/-- The constant line with value the ground ring is the trivial line. -/
theorem constant_self :
    Nonempty ((StackLine.constant X (ModuleCat.of k k)).Iso (StackLine.trivial X)) :=
  ⟨{ app := fun a => AlgebraTensorModule.rid k (X.p.obj a) (X.p.obj a)
     naturality := fun {a b} φ z => by
      let T : X.p.obj a ⊗[k] k := z
      change AlgebraTensorModule.rid k (X.p.obj b) (X.p.obj b)
          ((X.p.map φ).hom.toLinearMap.rTensor k T) =
        (X.p.map φ).hom (AlgebraTensorModule.rid k (X.p.obj a) (X.p.obj a) T)
      induction T using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | tmul r c =>
        simp only [LinearMap.rTensor_tmul, AlgebraTensorModule.rid_tmul,
          AlgHom.toLinearMap_apply, map_smul]
      | add u v hu hv => simp only [map_add, hu, hv] }⟩

/-- On the point the constant line has its value. -/
theorem constant_base (V : ModuleCat.{u} k) [Module.Invertible k V] :
    ∃ e : (StackLine.constant (ClassicalPrestack.base k) V).module (CommAlgCat.of k k) ≃+ V,
      ∀ (r : (ClassicalPrestack.base k).p.obj (CommAlgCat.of k k))
        (x : (StackLine.constant (ClassicalPrestack.base k) V).module (CommAlgCat.of k k)),
        e (r • x) = (show k from r) • e x :=
  ⟨(TensorProduct.lid k V).toAddEquiv, fun r x => (TensorProduct.lid k V).map_smul r x⟩

section

variable {L : StackLine X} {M : StackLine Y} (F : Y.toBasedCategory ⥤ᵇ X.toBasedCategory)
  (e : StackLine.Iso (M.tensor M) (L.pullback F))

/-- The section is a lift of the morphism. -/
theorem rootSection_proj :
    (rootSection F e).toFunctor ⋙ (squareRootGerbeProj L).toFunctor = F.toFunctor :=
  rfl

/-- The root at a point is the given line there. -/
theorem rootSection_root (a : Y.obj) :
    ((rootSection F e).obj a).root = transportModule (F.w_obj a) (M.module a) :=
  rfl

/-- The pairing is the product followed by the given isomorphism. -/
theorem rootSection_square (a : Y.obj) (x y : M.module a) :
    ((rootSection F e).obj a).square
        (show transportModule (F.w_obj a) (M.module a) from x)
        (show transportModule (F.w_obj a) (M.module a) from y) =
      e.app a (x ⊗ₜ y) :=
  rfl

/-- The map of roots along a morphism of points is that of the given line. -/
theorem rootSection_map {a b : Y.obj} (φ : a ⟶ b) (x : M.module a) :
    ((rootSection F e).map φ).root (show transportModule (F.w_obj a) (M.module a) from x) =
      M.map φ x :=
  rfl

end

/-- The line of functions is a square root of itself, by multiplication. -/
def mulIso (X : ClassicalPrestack k) :
    StackLine.Iso ((StackLine.trivial X).tensor (StackLine.trivial X))
      ((StackLine.trivial X).pullback (BasedFunctor.id X.toBasedCategory)) where
  app a :=
    { toFun := fun z => TensorProduct.lid (X.p.obj a) (X.p.obj a) z
      invFun := fun z => (TensorProduct.lid (X.p.obj a) (X.p.obj a)).symm z
      map_add' := fun z w => map_add (TensorProduct.lid (X.p.obj a) (X.p.obj a)) z w
      map_smul' := fun r z => by
        refine (LinearEquiv.map_smul (TensorProduct.lid (X.p.obj a) (X.p.obj a)) r z).trans ?_
        change r * _ = (eqToHom (rfl : X.p.obj a = X.p.obj a)).hom r * _
        simp
      left_inv := fun z => (TensorProduct.lid (X.p.obj a) (X.p.obj a)).symm_apply_apply z
      right_inv := fun z => (TensorProduct.lid (X.p.obj a) (X.p.obj a)).apply_symm_apply z }
  naturality {a b} φ z := by
    let T : X.p.obj a ⊗[X.p.obj a] X.p.obj a := z
    change TensorProduct.lid (X.p.obj b) (X.p.obj b)
        (semilinearTensor (σ := (X.p.map φ).hom.toRingHom)
          (X.p.map φ).hom.toRingHom.toAddMonoidHom (fun r x => map_mul (X.p.map φ).hom r x)
          (X.p.map φ).hom.toRingHom.toAddMonoidHom (fun r x => map_mul (X.p.map φ).hom r x) T) =
      (X.p.map φ).hom (TensorProduct.lid (X.p.obj a) (X.p.obj a) T)
    induction T using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul r x =>
      simp only [semilinearTensor_tmul, TensorProduct.lid_tmul, smul_eq_mul]
      exact (map_mul (X.p.map φ).hom r x).symm
    | add u v hu hv => simp only [map_add, hu, hv]

/-- The root `1` of the line of functions squares to `1`. -/
theorem trivial_root_square (a : X.obj) :
    (((rootSection (BasedFunctor.id X.toBasedCategory) (mulIso X)).obj a).square
        (show transportModule _ ((StackLine.trivial X).module a) from (1 : X.p.obj a))
        (show transportModule _ ((StackLine.trivial X).module a) from (1 : X.p.obj a)) :
      X.p.obj a) = (1 : X.p.obj a) :=
  one_mul (1 : X.p.obj a)

/-- The base change of an isomorphism `W ⊗ W' ≅ V`. -/
def baseChangeProduct (A : Type u) [CommRing A] [Algebra k A] {V W W' : Type u} [AddCommGroup V]
    [Module k V] [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k W']
    (f : W ⊗[k] W' ≃ₗ[k] V) : (A ⊗[k] W) ⊗[A] (A ⊗[k] W') ≃ₗ[A] A ⊗[k] V :=
  (AlgebraTensorModule.distribBaseChange k A W W').symm ≪≫ₗ
    AlgebraTensorModule.congr (LinearEquiv.refl A A) f

theorem baseChangeProduct_tmul {A : Type u} [CommRing A] [Algebra k A] {V W W' : Type u}
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k W']
    (f : W ⊗[k] W' ≃ₗ[k] V) (r s : A) (x : W) (y : W') :
    baseChangeProduct A f ((r ⊗ₜ x) ⊗ₜ (s ⊗ₜ y)) = (r * s) ⊗ₜ f (x ⊗ₜ y) := by
  rw [baseChangeProduct, LinearEquiv.trans_apply, AlgebraTensorModule.distribBaseChange_symm_tmul]
  rfl

/-- An isomorphism `W ⊗ W' ≅ V` gives one of constant lines. -/
def constantProduct (Y : ClassicalPrestack k) {V W W' : ModuleCat.{u} k} [Module.Invertible k V]
    [Module.Invertible k W] [Module.Invertible k W'] (f : W ⊗[k] W' ≃ₗ[k] V) :
    ((StackLine.constant Y W).tensor (StackLine.constant Y W')).Iso (StackLine.constant Y V) where
  app a := baseChangeProduct (Y.p.obj a) f
  naturality {a b} φ z := by
    let g : (Y.p.obj a ⊗[k] W) ⊗[Y.p.obj a] (Y.p.obj a ⊗[k] W') →+ Y.p.obj b ⊗[k] V :=
      (baseChangeProduct (Y.p.obj b) f).toLinearMap.toAddMonoidHom.comp
        (((StackLine.constant Y W).tensor (StackLine.constant Y W')).map φ)
    let h : (Y.p.obj a ⊗[k] W) ⊗[Y.p.obj a] (Y.p.obj a ⊗[k] W') →+ Y.p.obj b ⊗[k] V :=
      ((StackLine.constant Y V).map φ).comp
        (baseChangeProduct (Y.p.obj a) f).toLinearMap.toAddMonoidHom
    have key : ∀ (z : Y.p.obj a ⊗[k] W) (z' : Y.p.obj a ⊗[k] W'), g (z ⊗ₜ z') = h (z ⊗ₜ z') :=
        fun z z' => by
      induction z using TensorProduct.induction_on with
      | zero => rw [zero_tmul, map_zero, map_zero]
      | add z₁ z₂ h₁ h₂ => rw [add_tmul, map_add, map_add, h₁, h₂]
      | tmul r x =>
        induction z' using TensorProduct.induction_on with
        | zero => rw [tmul_zero, map_zero, map_zero]
        | add z₁ z₂ h₁ h₂ => rw [tmul_add, map_add, map_add, h₁, h₂]
        | tmul s y =>
          refine (baseChangeProduct_tmul f ((Y.p.map φ).hom r) ((Y.p.map φ).hom s) x y).trans ?_
          refine Eq.trans ?_ (congrArg ((StackLine.constant Y V).map φ)
            (baseChangeProduct_tmul f r s x y).symm)
          exact congrArg (· ⊗ₜ[k] f (x ⊗ₜ y)) (map_mul (Y.p.map φ).hom r s).symm
    change g z = h z
    induction z using TensorProduct.induction_on with
    | zero => exact (map_zero g).trans (map_zero h).symm
    | add z z' hz hz' =>
      exact (map_add g z z').trans ((congrArg₂ (· + ·) hz hz').trans (map_add h z z').symm)
    | tmul z z' => exact key z z'

/-- The tensor product of two constant lines is the constant line of the tensor product. -/
theorem nonempty_constant_tensor_iso (V W : ModuleCat.{u} k) [Module.Invertible k V]
    [Module.Invertible k W] :
    haveI : Module.Invertible k (ModuleCat.of k (V ⊗[k] W)) :=
      inferInstanceAs (Module.Invertible k (V ⊗[k] W))
    Nonempty (((StackLine.constant X V).tensor (StackLine.constant X W)).Iso
      (StackLine.constant X (ModuleCat.of k (V ⊗[k] W)))) :=
  haveI : Module.Invertible k (ModuleCat.of k (V ⊗[k] W)) :=
    inferInstanceAs (Module.Invertible k (V ⊗[k] W))
  ⟨constantProduct X (V := ModuleCat.of k (V ⊗[k] W)) (LinearEquiv.refl k (V ⊗[k] W))⟩

theorem rTensor_eqToHom {R : CommAlgCat.{u} k} (V : ModuleCat.{u} k) (x : R ⊗[k] V) :
    (eqToHom (rfl : R = R)).hom.toLinearMap.rTensor V x = x :=
  DFunLike.congr_fun (LinearMap.rTensor_id V R) x

/-- A constant module over an equal algebra. -/
def constantTransport {R S : CommAlgCat.{u} k} (h : R = S) (V : ModuleCat.{u} k) :
    transportModule h (ModuleCat.of S (S ⊗[k] V)) ≃ₗ[R] R ⊗[k] V where
  toFun := (eqToHom h.symm).hom.toLinearMap.rTensor V
  map_add' := map_add _
  map_smul' r x := by
    subst h
    refine (congrArg ((eqToHom (rfl : R = R)).hom.toLinearMap.rTensor V)
      (transportModule_smul_self (ModuleCat.of R (R ⊗[k] V)) r x)).trans ?_
    exact (rTensor_eqToHom V _).trans (congrArg (r • ·) (rTensor_eqToHom V x).symm)
  invFun := (eqToHom h).hom.toLinearMap.rTensor V
  left_inv x := by
    subst h
    exact (rTensor_eqToHom V _).trans (rTensor_eqToHom V x)
  right_inv x := by
    subst h
    exact (rTensor_eqToHom V _).trans (rTensor_eqToHom V x)

/-- The inverse image of a constant line is the constant line. -/
theorem nonempty_constant_pullback_iso (F : Y.toBasedCategory ⥤ᵇ X.toBasedCategory)
    (V : ModuleCat.{u} k) [Module.Invertible k V] :
    Nonempty (((StackLine.constant X V).pullback F).Iso (StackLine.constant Y V)) :=
  ⟨{ app := fun a => constantTransport (F.w_obj a).symm V
     naturality := fun {a b} φ z => by
      have h : X.p.map (F.map φ) ≫ eqToHom (F.w_obj b) = eqToHom (F.w_obj a) ≫ Y.p.map φ := by
        rw [map_eq_conj F φ]
        simp
      refine (LinearMap.rTensor_comp_apply V (eqToHom (F.w_obj b)).hom.toLinearMap
        (X.p.map (F.map φ)).hom.toLinearMap z).symm.trans ((congrArg
          (fun f : X.p.obj (F.obj a) ⟶ Y.p.obj b => f.hom.toLinearMap.rTensor V z) h).trans
            (LinearMap.rTensor_comp_apply V (Y.p.map φ).hom.toLinearMap
              (eqToHom (F.w_obj a)).hom.toLinearMap z)) }⟩

/-- The composite of two isomorphisms of lines. -/
def isoTrans {L L' L'' : StackLine X} (e : L.Iso L') (e' : L'.Iso L'') : L.Iso L'' where
  app a := e.app a ≪≫ₗ e'.app a
  naturality φ x := (congrArg (e'.app _) (e.naturality φ x)).trans (e'.naturality φ _)

/-- If the inverse image of `L` along `F` is the constant line of `V` and `W ⊗ W ≅ V`, the constant
line of `W` is a square root of the inverse image. -/
def constantRoot {L : StackLine X} (F : Y.toBasedCategory ⥤ᵇ X.toBasedCategory)
    {V W : ModuleCat.{u} k} [Module.Invertible k V] [Module.Invertible k W]
    (e : (StackLine.constant Y V).Iso (L.pullback F)) (f : W ⊗[k] W ≃ₗ[k] V) :
    ((StackLine.constant Y W).tensor (StackLine.constant Y W)).Iso (L.pullback F) :=
  isoTrans (constantProduct Y f) e

/-- The source's case: a square root `W` of the value of a constant inverse image lifts `F` to the
gerbe, and the pairing of the root is that of `W`. -/
theorem rootSection_constantRoot_square {L : StackLine X}
    (F : Y.toBasedCategory ⥤ᵇ X.toBasedCategory)
    {V W : ModuleCat.{u} k} [Module.Invertible k V] [Module.Invertible k W]
    (e : (StackLine.constant Y V).Iso (L.pullback F)) (f : W ⊗[k] W ≃ₗ[k] V) (a : Y.obj)
    (r s : Y.p.obj a) (x y : W) :
    ((rootSection F (constantRoot F e f)).obj a).square
        (show transportModule (F.w_obj a) ((StackLine.constant Y W).module a) from r ⊗ₜ[k] x)
        (show transportModule (F.w_obj a) ((StackLine.constant Y W).module a) from s ⊗ₜ[k] y) =
      e.app a ((r * s) ⊗ₜ[k] f (x ⊗ₜ y)) :=
  congrArg (e.app a) (baseChangeProduct_tmul f r s x y)

/-- The constant line of the ground ring is the line of functions. -/
def constantSelf (X : ClassicalPrestack k) :
    (StackLine.constant X (ModuleCat.of k k)).Iso
      ((StackLine.trivial X).pullback (BasedFunctor.id X.toBasedCategory)) where
  app a :=
    { (AlgebraTensorModule.rid k (X.p.obj a) (X.p.obj a)).toAddEquiv with
      map_smul' := fun r z => by
        refine ((AlgebraTensorModule.rid k (X.p.obj a) (X.p.obj a)).map_smul r z).trans ?_
        change r * _ = (eqToHom (rfl : X.p.obj a = X.p.obj a)).hom r * _
        simp }
  naturality {a b} φ z := by
    let T : X.p.obj a ⊗[k] k := z
    change AlgebraTensorModule.rid k (X.p.obj b) (X.p.obj b)
        ((X.p.map φ).hom.toLinearMap.rTensor k T) =
      (X.p.map φ).hom (AlgebraTensorModule.rid k (X.p.obj a) (X.p.obj a) T)
    induction T using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul r c =>
      simp only [LinearMap.rTensor_tmul, AlgebraTensorModule.rid_tmul,
        AlgHom.toLinearMap_apply, map_smul]
    | add u v hu hv => simp only [map_add, hu, hv]

/-- Isomorphic points of the gerbe have isomorphic roots over the ground ring. -/
theorem exists_root_addEquiv {L : StackLine X} {P Q : SquareRootPoint L} (i : P ≅ Q) :
    ∃ e : P.root ≃+ Q.root, ∀ (r : k) (x : P.root),
      e (algebraMap k (X.p.obj P.point) r • x) = algebraMap k (X.p.obj Q.point) r • e x :=
  ⟨{ i.hom.root with
      invFun := i.inv.root
      left_inv := fun x => DFunLike.congr_fun (congrArg SquareRootPoint.Hom.root i.hom_inv_id) x
      right_inv := fun y => DFunLike.congr_fun (congrArg SquareRootPoint.Hom.root i.inv_hom_id) y },
    fun r x => (i.hom.root_smul _ x).trans
      (congrArg (· • i.hom.root x) ((X.p.map i.hom.point).hom.commutes r))⟩

section Ideal

open FurtherNotions.RootIdeal

/-- The ideal `(2, 1 + √-5)` as a square root of the line of functions, by `x ⊗ y ↦ x y / 2`. -/
def idealRoot (X : ClassicalPrestack K) :
    ((StackLine.constant X (ModuleCat.of K (ideal : Submodule K F))).tensor
        (StackLine.constant X (ModuleCat.of K (ideal : Submodule K F)))).Iso
      ((StackLine.trivial X).pullback (BasedFunctor.id X.toBasedCategory)) :=
  constantRoot _ (constantSelf X) square

/-- The root of the line of functions given by this ideal is not isomorphic to the root `1`. -/
theorem isEmpty_rootSection_idealRoot_iso :
    IsEmpty ((rootSection (BasedFunctor.id (ClassicalPrestack.base K).toBasedCategory)
          (idealRoot (ClassicalPrestack.base K))).obj (CommAlgCat.of K K) ≅
        (rootSection (BasedFunctor.id (ClassicalPrestack.base K).toBasedCategory)
          (mulIso (ClassicalPrestack.base K))).obj (CommAlgCat.of K K)) := by
  refine ⟨fun i => ?_⟩
  obtain ⟨e, he⟩ := exists_root_addEquiv i
  let f : K ⊗[K] (ideal : Submodule K F) ≃ₗ[K] K :=
    { e with
      map_smul' := fun r x => by
        let A : CommAlgCat K := CommAlgCat.of K K
        have h₁ := transportModule_smul_self (R := A)
          (ModuleCat.of A (K ⊗[K] (ideal : Submodule K F))) (show A from r) x
        have h₂ := transportModule_smul_self (R := A) (ModuleCat.of A A) (show A from r)
          (show A from e x)
        exact (congrArg e h₁.symm).trans ((he r x).trans h₂) }
  exact isEmpty_equiv.elim (f.symm ≪≫ₗ TensorProduct.lid K _)

end Ideal

end LanglandsStatement.RootSectionSanity

end
