import Canon.ClassicalLanglands.Picard.Rigidified
import Canon.Lemmas.ClassicalLanglands.Connection.TwoPointGroup
import Canon.Lemmas.ClassicalLanglands.Picard.CubicWitness

/-!
# A non-trivial rigidified bundle on the group with two points

Over an affine cubic with a rational point and a non-trivial bundle, the bundle that is constant
on the component of the identity and is the given one on the other component is rigidified along
the identity and is not trivial.

## Main results

* `ClassicalLanglands.TwoPointGroup.exists_nontrivial_family`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite
  DerivedGeometry

namespace ClassicalLanglands.TwoPointGroup

attribute [local instance] sectionsAlgebra



/-- The character of the group algebra at the point other than the identity. -/
def otherCounit : Functions ℚ →ₐ[ℚ] ℚ :=
  AddMonoidAlgebra.lift ℚ ℚ (ZMod 2)
    { toFun := fun a => if a.toAdd = 0 then 1 else -1
      map_one' := if_pos rfl
      map_mul' := by decide +kernel }

theorem otherCounit_idem : otherCounit (idem ℚ) = 0 := by
  rw [map_mul, map_add, map_one, show otherCounit (flip ℚ) = -1 by simp [otherCounit],
    add_neg_cancel, mul_zero]

/-- The point of the two-point group other than the identity. -/
def otherPoint : TrivialFamily.point ℚ ⟶ space ℚ :=
  Over.homMk (Spec.map (CommRingCat.ofHom otherCounit.toRingHom)) <| by
    change Spec.map _ ≫ Spec.map _ = 𝟙 (Spec (CommRingCat.of ℚ))
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext c
    exact otherCounit.commutes c

/-- Functions on the two points at a rational point. -/
theorem appTop_specMap (f : Functions ℚ →+* ℚ) (x : Functions ℚ) :
    (Spec.map (CommRingCat.ofHom f)).appTop.hom (functionsEquiv ℚ x) =
      (Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv.hom (f x) :=
  (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f)) x).symm

/-- A scheme map into an affine scheme with given map on global functions. -/
theorem appTop_toAffine {Y X : Scheme.{u}} [IsAffine X] (ψ : Γ(X, ⊤) ⟶ Γ(Y, ⊤)) :
    (Y.toSpecΓ ≫ Spec.map ψ ≫ X.isoSpec.inv).appTop = ψ := by
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop,
    Category.assoc, Scheme.ΓSpecIso_naturality, ← Category.assoc]
  refine (congrArg (· ≫ ψ) ?_).trans (Category.id_comp ψ)
  rw [← X.toSpecΓ_appTop, ← Scheme.isoSpec_hom, ← Scheme.Hom.comp_appTop, Iso.hom_inv_id,
    Scheme.Hom.id_appTop]

variable {X : Over (Spec (CommRingCat.of ℚ))}

/-- The idempotent of the first component of the product with the two points. -/
abbrev idemFn (X : Over (Spec (CommRingCat.of ℚ))) : Γ((space ℚ ⊗ X).left, ⊤) :=
  (fst (space ℚ) X).left.appTop.hom (functionsEquiv ℚ (idem ℚ))

/-- On the identity component the constant point, on the other the second projection. -/
def componentMapRing (x : TrivialFamily.point ℚ ⟶ X) :
    Γ(X.left, ⊤) →+* Γ((space ℚ ⊗ X).left, ⊤) where
  toFun r := idemFn X * (toUnit (space ℚ ⊗ X) ≫ x).left.appTop.hom r +
    (1 - idemFn X) * (snd (space ℚ) X).left.appTop.hom r
  map_one' := by simp only [map_one]; ring
  map_zero' := by simp only [map_zero]; ring
  map_add' r r' := by simp only [map_add]; ring
  map_mul' r r' := by
    have h : idemFn X * idemFn X = idemFn X := by
      rw [← map_mul, ← map_mul, (isIdempotentElem_idem ℚ).eq]
    simp only [map_mul]
    linear_combination (-((toUnit (space ℚ ⊗ X) ≫ x).left.appTop.hom r *
      (toUnit (space ℚ ⊗ X) ≫ x).left.appTop.hom r') - (snd (space ℚ) X).left.appTop.hom r *
      (snd (space ℚ) X).left.appTop.hom r' + (toUnit (space ℚ ⊗ X) ≫ x).left.appTop.hom r *
      (snd (space ℚ) X).left.appTop.hom r' + (snd (space ℚ) X).left.appTop.hom r *
      (toUnit (space ℚ ⊗ X) ≫ x).left.appTop.hom r') * h

variable [IsAffine X.left]

/-- The map to `X` given by the two components. -/
def componentMap (x : TrivialFamily.point ℚ ⟶ X) : (space ℚ ⊗ X).left ⟶ X.left :=
  (space ℚ ⊗ X).left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (componentMapRing x)) ≫
    X.left.isoSpec.inv

/-- The map along a section through a rational point of the group. -/
theorem comp_componentMap (x : TrivialFamily.point ℚ ⟶ X) (p : TrivialFamily.point ℚ ⟶ space ℚ)
    (c : ℚ) (hp : p.left.appTop.hom (functionsEquiv ℚ (idem ℚ)) =
      (Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv.hom c) (r : Γ(X.left, ⊤)) :
    ((lift (toUnit X ≫ p) (𝟙 X)).left ≫ componentMap x).appTop.hom r =
      (toUnit X).left.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv.hom c) *
        (toUnit X ≫ x).left.appTop.hom r +
      (1 - (toUnit X).left.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv.hom c)) * r := by
  let s := lift (toUnit X ≫ p) (𝟙 X)
  have e : componentMapRing x r = (componentMap x).appTop.hom r :=
    (congrArg (fun f => f.hom r) (appTop_toAffine (CommRingCat.ofHom (componentMapRing x)))).symm
  have h1 : s.left.appTop.hom (idemFn X) =
      (toUnit X).left.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv.hom c) := by
    change (s ≫ fst (space ℚ) X).left.appTop.hom _ = _
    rw [lift_fst, ← hp]
    rfl
  have h2 : ∀ z, s.left.appTop.hom ((toUnit (space ℚ ⊗ X) ≫ x).left.appTop.hom z) =
      (toUnit X ≫ x).left.appTop.hom z := fun z => by
    change (s ≫ toUnit (space ℚ ⊗ X) ≫ x).left.appTop.hom z = _
    rw [comp_toUnit_assoc]
  have h3 : ∀ z, s.left.appTop.hom ((snd (space ℚ) X).left.appTop.hom z) = z := fun z => by
    change (s ≫ snd (space ℚ) X).left.appTop.hom z = _
    rw [lift_snd]
    rfl
  change s.left.appTop.hom ((componentMap x).appTop.hom r) = _
  rw [← e]
  change s.left.appTop.hom (idemFn X * _ + (1 - idemFn X) * _) = _
  rw [map_add, map_mul, map_mul, map_sub, map_one, h1, h2, h3]

/-- Along the identity the map is the constant point. -/
theorem sectionAlong_componentMap (x : TrivialFamily.point ℚ ⟶ X) :
    (sectionAlong η[space ℚ] X).left ≫ componentMap x = (toUnit X).left ≫ x.left :=
  ext_of_isAffine (CommRingCat.hom_ext (RingHom.ext fun r => by
    refine (comp_componentMap x η[space ℚ] 1
      ((appTop_specMap _ _).trans (congrArg _ (counit_idem ℚ))) r).trans ?_
    simp only [map_one, _root_.one_mul, sub_self, zero_mul, _root_.add_zero]
    rfl))

/-- Along the other point it is the identity. -/
theorem otherSection_componentMap (x : TrivialFamily.point ℚ ⟶ X) :
    (lift (toUnit X ≫ otherPoint) (𝟙 X)).left ≫ componentMap x = 𝟙 X.left :=
  ext_of_isAffine (CommRingCat.hom_ext (RingHom.ext fun r => by
    refine (comp_componentMap x otherPoint 0
      ((appTop_specMap _ _).trans (congrArg _ otherCounit_idem)) r).trans ?_
    simp only [map_zero, zero_mul, sub_zero, _root_.one_mul, zero_add]
    rfl))

omit [IsAffine X.left] in
/-- There is a family whose rigidified line bundle is not trivial. -/
theorem exists_nontrivial_family :
    ∃ (T : Over (Spec (CommRingCat.of ℚ))) (Q : RigidifiedLineBundle η[space ℚ] T),
      IsEmpty (Q.bundle.1 ≅ SheafOfModules.unit (space ℚ ⊗ T).left.ringCatSheaf) := by
  obtain ⟨X, x, M, hX, hM, ⟨α⟩⟩ := exists_nontrivial_lineBundle_rat
  let φ := componentMap x
  let σ := (lift (toUnit X ≫ otherPoint) (𝟙 X)).left
  refine ⟨X, ⟨(Scheme.LineBundle.pullback φ).obj M,
    (Scheme.Modules.pullbackComp _ φ).app M.1 ≪≫
      (Scheme.Modules.pullbackCongr (sectionAlong_componentMap x)).app M.1 ≪≫
      ((Scheme.Modules.pullbackComp _ x.left).app M.1).symm ≪≫
      (Scheme.Modules.pullback _).mapIso α ≪≫ Scheme.Modules.pullbackUnitIso _⟩, ⟨fun e => ?_⟩⟩
  exact hM.false (((Scheme.Modules.pullbackId _).app M.1).symm ≪≫
    ((Scheme.Modules.pullbackCongr (otherSection_componentMap x)).app M.1).symm ≪≫
    ((Scheme.Modules.pullbackComp σ φ).app M.1).symm ≪≫ (Scheme.Modules.pullback σ).mapIso e ≪≫
    Scheme.Modules.pullbackUnitIso σ)

end ClassicalLanglands.TwoPointGroup

end
