import Canon.Lemmas.CategoricalGroup.MonoidGraded
import Canon.CategoryTheory.Monoidal.TensorCategory.GrCategory

/-!
# The action of automorphisms of the scalars on the gr-category of a group

A group `G` acting on the abelian group `A` by automorphisms acts on `DeltaCategory Γ A`:
an element fixes every object and is applied to the scalar of every morphism. These are strict
tensor autoequivalences, composing on the nose up to the isomorphisms with scalar `1`, so the
monoidal functor `G → Aut⊗` is written down by hand. The category is not thin, which makes the
action a test case for conditions on morphisms: it respects the braiding of a bicharacter
exactly when the values of the bicharacter are fixed by `G`.
-/

universe u w

namespace TensorCat.DeltaCategory

open CategoryTheory

open MonoidalCategory Functor.LaxMonoidal

variable {Γ : Type u} {A : Type w} [CommGroup A]

/-- The endofunctor of `DeltaCategory Γ A` that fixes the objects and applies an
endomorphism `ψ` of `A` to the scalars. -/
abbrev scalarTwist (ψ : A →* A) : DeltaCategory Γ A ⥤ DeltaCategory Γ A where
  obj X := X
  map f := homMk (as_eq_of_hom f) (ψ (scalar f))
  map_id _ := hom_ext (map_one ψ)
  map_comp _ _ := hom_ext (map_mul ψ _ _)

variable [Monoid Γ]

/-- The scalar twist is strictly monoidal: its structure maps are identities. -/
instance scalarTwistMonoidal (ψ : A →* A) :
    (scalarTwist (Γ := Γ) ψ).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ => hom_ext (by simp)
      μIso_hom_natural_right := fun _ _ => hom_ext (by simp)
      associativity := fun _ _ _ => hom_ext (by simp)
      left_unitality := fun _ => hom_ext (by simp)
      right_unitality := fun _ => hom_ext (by simp) }

/-- The unit map of the scalar twist has scalar `1`. -/
@[simp] theorem scalar_ε_scalarTwist (ψ : A →* A) :
    scalar (ε (scalarTwist (Γ := Γ) ψ)) = 1 := rfl

/-- The tensorator of the scalar twist has scalar `1`. -/
@[simp] theorem scalar_μ_scalarTwist (ψ : A →* A) (X Y : DeltaCategory Γ A) :
    scalar (μ (scalarTwist (Γ := Γ) ψ) X Y) = 1 := rfl

/-- Two lax monoidal endofunctors of `DeltaCategory Γ A` that agree on the degrees of
objects and on the scalars of morphisms, of the unit map and of the tensorators are isomorphic,
by the isomorphism with scalar `1` at every object. -/
def laxIsoOfScalar (F F' : LaxMonoidalFunctor (DeltaCategory Γ A) (DeltaCategory Γ A))
    (hobj : ∀ X, (F.obj X).as = (F'.obj X).as)
    (hmap : ∀ {X Y : DeltaCategory Γ A} (f : X ⟶ Y),
      scalar (F.map f) = scalar (F'.map f))
    (hε : scalar (ε F.toFunctor) = scalar (ε F'.toFunctor))
    (hμ : ∀ X Y, scalar (μ F.toFunctor X Y) = scalar (μ F'.toFunctor X Y)) : F ≅ F' :=
  LaxMonoidalFunctor.isoOfComponents (fun X => isoOfEq (hobj X) 1)
    (fun f => hom_ext (by simp [hmap f]))
    (hom_ext (by simp [hε]))
    (fun X Y => hom_ext (by simp [hμ X Y]))

/-- The components of `laxIsoOfScalar` have scalar `1`. -/
@[simp] theorem scalar_laxIsoOfScalar_hom_app
    (F F' : LaxMonoidalFunctor (DeltaCategory Γ A) (DeltaCategory Γ A))
    (hobj : ∀ X, (F.obj X).as = (F'.obj X).as)
    (hmap : ∀ {X Y : DeltaCategory Γ A} (f : X ⟶ Y),
      scalar (F.map f) = scalar (F'.map f))
    (hε : scalar (ε F.toFunctor) = scalar (ε F'.toFunctor))
    (hμ : ∀ X Y, scalar (μ F.toFunctor X Y) = scalar (μ F'.toFunctor X Y))
    (X : DeltaCategory Γ A) :
    scalar ((laxIsoOfScalar F F' hobj hmap hε hμ).hom.hom.app X) = 1 := rfl

/-- The scalar twist by an automorphism `ψ` of `A`, as a tensor autoequivalence: its inverse is
the scalar twist by `ψ⁻¹`. -/
def scalarTwistAut (ψ : MulAut A) : MonoidalAutGroupoid (DeltaCategory Γ A) :=
  ⟨⟨LaxMonoidalFunctor.of (scalarTwist ψ.toMonoidHom),
    ⟨inferInstance, fun _ _ => inferInstance⟩, by
    refine isUnit_iff_exists.mpr ⟨toSkeleton ⟨LaxMonoidalFunctor.of
      (scalarTwist ψ.symm.toMonoidHom), ⟨inferInstance, fun _ _ => inferInstance⟩⟩, ?_, ?_⟩
    · rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq]
      exact _root_.Quotient.sound (s := isIsomorphicSetoid _)
        ⟨ObjectProperty.isoMk _ (laxIsoOfScalar _ _ (fun _ => rfl)
          (fun f => ψ.apply_symm_apply (scalar f))
          ((one_mul _).trans (map_one ψ)) (fun _ _ => (one_mul _).trans (map_one ψ)))⟩
    · rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq]
      exact _root_.Quotient.sound (s := isIsomorphicSetoid _)
        ⟨ObjectProperty.isoMk _ (laxIsoOfScalar _ _ (fun _ => rfl)
          (fun f => ψ.symm_apply_apply (scalar f))
          ((one_mul _).trans (map_one ψ.symm)) (fun _ _ => (one_mul _).trans (map_one ψ.symm)))⟩⟩⟩

/-- Two morphisms of `Aut⊗` of `DeltaCategory Γ A` with the same scalars at every object
are equal. -/
theorem aut_hom_ext {F F' : MonoidalAutGroupoid (DeltaCategory Γ A)} (a b : F ⟶ F')
    (h : ∀ X, scalar (a.iso.hom.hom.hom.app X) = scalar (b.iso.hom.hom.hom.app X)) :
    a = b :=
  Core.hom_ext (ObjectProperty.hom_ext _ (LaxMonoidalFunctor.hom_ext
    (NatTrans.ext (funext fun X => hom_ext (h X)))))

/-- The functor `G → Aut⊗` of the scalar action sends every morphism of `G` (an equality of
group elements) to a morphism whose components have scalar `1`. -/
theorem scalar_map_scalarTwistAut_app {G : Type*} [Group G] (σ : G →* MulAut A)
    {x y : Discrete G} (f : x ⟶ y) (X : DeltaCategory Γ A) :
    scalar (((Discrete.functor fun g => scalarTwistAut (Γ := Γ) (σ g)).map
      f).iso.hom.hom.hom.app X) = 1 := by
  obtain ⟨x⟩ := x
  obtain ⟨y⟩ := y
  obtain rfl : x = y := Discrete.eq_of_hom f
  obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
  rw [CategoryTheory.Functor.map_id]
  rfl

/-- The action of a group `G` on `DeltaCategory Γ A` through automorphisms of the scalars:
`g` fixes the objects and applies `σ g` to the scalars of morphisms. -/
def scalarAction {G : Type*} [Group G] (σ : G →* MulAut A) :
    MonoidalCategoryAction G (DeltaCategory Γ A) where
  functor := Discrete.functor fun g => scalarTwistAut (σ g)
  monoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := Core.isoMk (ObjectProperty.isoMk _ (laxIsoOfScalar _ _ (fun _ => rfl)
        (fun f => by
          change scalar f = σ 1 (scalar f)
          rw [map_one]; rfl) rfl (fun _ _ => rfl)))
      μIso := fun g h => Core.isoMk (ObjectProperty.isoMk _ (laxIsoOfScalar _ _ (fun _ => rfl)
        (fun f => by
          change σ g.as (σ h.as (scalar f)) = σ (g.as * h.as) (scalar f)
          rw [map_mul]; rfl)
        ((one_mul _).trans (map_one (σ g.as))) (fun _ _ => (one_mul _).trans (map_one (σ g.as)))))
      μIso_hom_natural_left := fun f Z => by
        refine aut_hom_ext _ _ fun X => ?_
        change scalar (((Discrete.functor fun g => scalarTwistAut (Γ := Γ) (σ g)).map
            f).iso.hom.hom.hom.app _) * 1 =
          1 * scalar (((Discrete.functor fun g => scalarTwistAut (Γ := Γ) (σ g)).map
            (f ▷ Z)).iso.hom.hom.hom.app X)
        rw [scalar_map_scalarTwistAut_app, scalar_map_scalarTwistAut_app]
      μIso_hom_natural_right := fun Z f => by
        refine aut_hom_ext _ _ fun X => ?_
        change σ Z.as (scalar (((Discrete.functor fun g => scalarTwistAut (Γ := Γ)
            (σ g)).map f).iso.hom.hom.hom.app X)) * 1 =
          1 * scalar (((Discrete.functor fun g => scalarTwistAut (Γ := Γ) (σ g)).map
            (Z ◁ f)).iso.hom.hom.hom.app X)
        rw [scalar_map_scalarTwistAut_app, scalar_map_scalarTwistAut_app, map_one]
      associativity := fun g h k => by
        refine aut_hom_ext _ _ fun X => ?_
        change (1 : A) * (1 * scalar (((Discrete.functor fun g => scalarTwistAut (Γ := Γ)
            (σ g)).map (α_ g h k).hom).iso.hom.hom.hom.app X)) = 1 * (σ g.as 1 * 1)
        rw [scalar_map_scalarTwistAut_app, map_one]
      left_unitality := fun g => by
        refine aut_hom_ext _ _ fun X => ?_
        change (1 : A) = 1 * (1 * scalar (((Discrete.functor fun g => scalarTwistAut (Γ := Γ)
            (σ g)).map (λ_ g).hom).iso.hom.hom.hom.app X))
        rw [scalar_map_scalarTwistAut_app, mul_one, mul_one]
      right_unitality := fun g => by
        refine aut_hom_ext _ _ fun X => ?_
        change (1 : A) = σ g.as 1 * (1 * scalar (((Discrete.functor fun g =>
            scalarTwistAut (Γ := Γ) (σ g)).map (ρ_ g).hom).iso.hom.hom.hom.app X))
        rw [scalar_map_scalarTwistAut_app, map_one, mul_one, mul_one] }

/-- In the scalar action the functor of `g` fixes the objects. -/
theorem scalarAction_obj_obj {G : Type*} [Group G] (σ : G →* MulAut A) (g : G)
    (X : DeltaCategory Γ A) :
    ((scalarAction (Γ := Γ) σ).functor.obj ⟨g⟩).of.obj.obj X = X := rfl

/-- In the scalar action the functor of `g` applies `σ g` to the scalar of a morphism. -/
theorem scalar_scalarAction_obj_map {G : Type*} [Group G] (σ : G →* MulAut A) (g : G)
    {X Y : DeltaCategory Γ A} (f : X ⟶ Y) :
    scalar (((scalarAction (Γ := Γ) σ).functor.obj ⟨g⟩).of.obj.map f) =
      σ g (scalar f) := rfl

/-- In the scalar action the tensorators of the functor of `g` have scalar `1`. -/
theorem scalar_μ_scalarAction_obj {G : Type*} [Group G] (σ : G →* MulAut A) (g : G)
    (X Y : DeltaCategory Γ A) :
    scalar (μ ((scalarAction (Γ := Γ) σ).functor.obj ⟨g⟩).of.obj.toFunctor X Y) = 1 := rfl

/-- The pairing `(x, y) ↦ x y` of `ℤ/n` with itself, written multiplicatively. -/
def mulPairing (n : ℕ) (x y : Multiplicative (ZMod n)) : Multiplicative (ZMod n) :=
  Multiplicative.ofAdd (Multiplicative.toAdd x * Multiplicative.toAdd y)

/-- The pairing `mulPairing n` is multiplicative in its first argument. -/
theorem mulPairing_mul_left (n : ℕ) (x y z : Multiplicative (ZMod n)) :
    mulPairing n (x * y) z = mulPairing n x z * mulPairing n y z :=
  congrArg Multiplicative.ofAdd (add_mul (Multiplicative.toAdd x) (Multiplicative.toAdd y)
    (Multiplicative.toAdd z))

/-- The pairing `mulPairing n` is multiplicative in its second argument. -/
theorem mulPairing_mul_right (n : ℕ) (x y z : Multiplicative (ZMod n)) :
    mulPairing n x (y * z) = mulPairing n x y * mulPairing n x z :=
  congrArg Multiplicative.ofAdd (mul_add (Multiplicative.toAdd x) (Multiplicative.toAdd y)
    (Multiplicative.toAdd z))

/-- The `ℤ/3`-lines braided by the pairing `b(x, y) = x y`: two lines of degree `1` pass each
other with the scalar `1`, which inversion of the scalars does not fix. -/
@[instance_reducible]
def cubicBraided : BraidedCategory
    (DeltaCategory (Multiplicative (ZMod 3)) (Multiplicative (ZMod 3))) :=
  braidedOfBicharacter (mulPairing 3) (mulPairing_mul_left 3) (mulPairing_mul_right 3)

/-- The `ℤ/3`-lines with the braiding all of whose scalars are `1`. -/
@[instance_reducible]
def flipBraided : BraidedCategory
    (DeltaCategory (Multiplicative (ZMod 3)) (Multiplicative (ZMod 3))) :=
  braidedOfBicharacter (fun _ _ => 1) (fun _ _ _ => (mul_one 1).symm)
    (fun _ _ _ => (mul_one 1).symm)

end TensorCat.DeltaCategory
