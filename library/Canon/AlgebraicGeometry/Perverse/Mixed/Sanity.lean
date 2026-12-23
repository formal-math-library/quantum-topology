import Canon.AlgebraicGeometry.Perverse.Mixed
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Monoidal.Discrete

open CategoryTheory Limits MonoidalCategory Opposite

noncomputable section

universe v₁ u₁ v u

namespace CategoryTheory.PullbackTensorFormalism

section General

variable {C : Type u} [Category.{v} C] (F : PullbackTensorFormalism.{v₁, u₁} C)

/-- Pseudofunctoriality: the inverse image along an identity is isomorphic to the identity
functor, `(𝟙 X)^* ≅ 𝟭`. -/
theorem nonempty_inverseImage_id_iso (X : C) :
    Nonempty (F.inverseImage (𝟙 X) ≅ 𝟭 (F.Fiber X)) :=
  ⟨Cat.Hom.toNatIso (F.sheaves.mapId ⟨op X⟩)⟩

/-- Inverse images are monoidal: `f^* 𝟙 ≅ 𝟙`. -/
theorem nonempty_inverseImage_unit_iso {X Y : C} (f : X ⟶ Y) :
    Nonempty ((F.inverseImage f).obj (𝟙_ (F.Fiber Y)) ≅ 𝟙_ (F.Fiber X)) :=
  ⟨(Functor.Monoidal.εIso (F.inverseImage f)).symm⟩

/-- The external tensor product with the unit is the pullback along the first projection:
`K ⊠ 𝟙 ≅ pr₁^* K`. -/
theorem nonempty_externalTensor_unit_iso {S X Y : C} (p : X ⟶ S) (q : Y ⟶ S)
    [HasPullback p q] (K : F.Fiber X) :
    Nonempty ((F.externalTensor p q).obj (K, 𝟙_ (F.Fiber Y)) ≅
      (F.inverseImage (pullback.fst p q)).obj K) :=
  ⟨whiskerLeftIso _ (Functor.Monoidal.εIso (F.inverseImage (pullback.snd p q))).symm ≪≫
    ρ_ _⟩

end General

section Functions

variable (M : Type u) [Monoid M]

/-- Precomposition with `f : X ⟶ Y` as a monoid morphism `(Y → M) →* (X → M)`. -/
def precomp {X Y : Type u} (f : X ⟶ Y) : (Y → M) →* (X → M) where
  toFun g x := g (f x)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Any two morphisms of a discrete category are equal. -/
theorem discrete_hom_eq {α : Type u} {X Y : Discrete α} (f g : X ⟶ Y) : f = g :=
  Subsingleton.elim f g

/-- Precomposition along an identity is the identity functor. -/
def precompIdIso (X : (Type u)ᵒᵖ) :
    Discrete.monoidalFunctor (precomp M (𝟙 X).unop) ≅ 𝟭 (Discrete (X.unop → M)) :=
  Discrete.natIso fun _ => Iso.refl _

/-- Precomposition along a composite is the composite of the precompositions. -/
def precompCompIso {X Y Z : (Type u)ᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Discrete.monoidalFunctor (precomp M (f ≫ g).unop) ≅
      Discrete.monoidalFunctor (precomp M f.unop) ⋙ Discrete.monoidalFunctor (precomp M g.unop) :=
  Discrete.natIso fun _ => Iso.refl _

/-- The function–sheaf dictionary as a pullback–tensor formalism on `Type u`: `D(X)` is the
discrete monoidal category on the pointwise monoid `X → M`, and `f^*` is precomposition. -/
def functions :=
  ({ sheaves := LocallyDiscrete.mkPseudofunctor
        (fun X : (Type u)ᵒᵖ => Cat.of (Discrete (X.unop → M)))
        (fun f => (Discrete.monoidalFunctor (precomp M f.unop)).toCatHom)
        (fun X => Cat.Hom.isoMk (precompIdIso M X))
        (fun f g => Cat.Hom.isoMk (precompCompIso M f g))
        (by intros; ext; exact discrete_hom_eq _ _)
        (by intros; ext; exact discrete_hom_eq _ _)
        (by intros; ext; exact discrete_hom_eq _ _),
     monoidal := fun a => Discrete.monoidal (a.as.unop → M),
     inverseImageMonoidal := fun φ => Discrete.monoidalFunctorMonoidal (precomp M φ.as.unop) } :
    PullbackTensorFormalism (Type u))

/-- Function–sheaf dictionary: `(K ⊠ L)(z) = K(pr₁ z) · L(pr₂ z)` at every point `z` of
`X ×_S Y`, first factor on the left. -/
theorem functions_externalTensor_apply {S X Y : Type u} (p : X ⟶ S) (q : Y ⟶ S)
    (K : X → M) (L : Y → M) (z : pullback p q) :
    (((functions M).externalTensor p q).obj (⟨K⟩, ⟨L⟩)).as z =
      K (pullback.fst p q z) * L (pullback.snd p q z) :=
  rfl

/-- The restriction of `K ⊠ L` to the diagonal `Δ : X ⟶ X ×_S X` is `K ⊗ L`. -/
theorem functions_diagonal_externalTensor {S X : Type u} (p : X ⟶ S) (K L : X → M) :
    ((functions M).inverseImage (pullback.lift (𝟙 X) (𝟙 X) rfl : X ⟶ pullback p p)).obj
        (((functions M).externalTensor p p).obj (⟨K⟩, ⟨L⟩)) =
      (⟨K⟩ ⊗ ⟨L⟩ : (functions M).Fiber X) := by
  have h₁ : ∀ x, pullback.fst p p (pullback.lift (𝟙 X) (𝟙 X) rfl x) = x := fun x => by
    change (pullback.lift (𝟙 X) (𝟙 X) rfl ≫ pullback.fst p p) x = x
    rw [pullback.lift_fst]; rfl
  have h₂ : ∀ x, pullback.snd p p (pullback.lift (𝟙 X) (𝟙 X) rfl x) = x := fun x => by
    change (pullback.lift (𝟙 X) (𝟙 X) rfl ≫ pullback.snd p p) x = x
    rw [pullback.lift_snd]; rfl
  refine congrArg Discrete.mk (funext fun x => ?_)
  change K (pullback.fst p p (pullback.lift (𝟙 X) (𝟙 X) rfl x)) *
    L (pullback.snd p p (pullback.lift (𝟙 X) (𝟙 X) rfl x)) = K x * L x
  rw [h₁, h₂]

/-- The terminal map from `Bool`. -/
def toUnit : Bool ⟶ PUnit.{1} := TypeCat.ofHom fun _ => PUnit.unit

/-- The point `(true, false)` of `Bool × Bool = Bool ×_pt Bool`. -/
def truePoint : pullback toUnit toUnit :=
  (Types.pullbackIsoPullback toUnit toUnit).inv ⟨(true, false), rfl⟩

/-- Test (order of the factors): for `K = L = of : Bool → FreeMonoid Bool`,
`(K ⊠ L)(true, false) = [true, false]`, not `[false, true]`. -/
theorem functions_externalTensor_freeMonoid :
    (((functions (FreeMonoid Bool)).externalTensor toUnit toUnit).obj
        (⟨FreeMonoid.of⟩, ⟨FreeMonoid.of⟩)).as truePoint = FreeMonoid.ofList [true, false] := by
  have h₁ : pullback.fst toUnit toUnit truePoint = true := by simp [truePoint]
  have h₂ : pullback.snd toUnit toUnit truePoint = false := by simp [truePoint]
  change FreeMonoid.of (pullback.fst toUnit toUnit truePoint) *
    FreeMonoid.of (pullback.snd toUnit toUnit truePoint) = _
  rw [h₁, h₂]
  rfl

end Functions

end CategoryTheory.PullbackTensorFormalism
