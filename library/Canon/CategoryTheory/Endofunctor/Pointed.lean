import Canon.CategoryTheory.LiftingProperties.LiftingFunction
import Canon.CategoryTheory.Monad.Algebra
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

universe v u

namespace CategoryTheory
open Limits

variable (C : Type u) [Category.{v} C]

/-- A pointed endofunctor: an endofunctor `R` of `C` with a natural transformation `η : 1 ⇒ R`.
Original citation: Riehl, Categorical Homotopy Theory, §12.4.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, §2, prose before Lemma 2.8.
Catalogue: ht-def-left-and-right-functors-of-a-functorial-factorization-as-poi. -/
structure PointedEndofunctor extends C ⥤ C where
  /-- The point `η : 1 ⇒ R`. -/
  η : 𝟭 C ⟶ toFunctor

/-- An endofunctor pointed on the left (copointed): an endofunctor `L` with `ε : L ⇒ 1`.
Original citation: Riehl, Categorical Homotopy Theory, §12.4.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, §2, prose before Lemma 2.8.
Catalogue: ht-def-left-and-right-functors-of-a-functorial-factorization-as-poi. -/
structure CopointedEndofunctor extends C ⥤ C where
  /-- The copoint `ε : L ⇒ 1`. -/
  ε : toFunctor ⟶ 𝟭 C

variable {C}

namespace PointedEndofunctor

/-- A map of pointed endofunctors `(R, η) ⟶ (S, η')`: a natural transformation `τ : R ⇒ S` with
`τ ∘ η = η'`.
Original citation: Riehl, Categorical Homotopy Theory.
See more: Cavallo, Sattler, The algebraic small object argument as a saturation, arXiv:2506.02759,
Definition 2.0.2.
Catalogue: ht-def-free-monad. -/
@[ext]
structure Hom (R S : PointedEndofunctor C) where
  /-- The underlying natural transformation. -/
  τ : R.toFunctor ⟶ S.toFunctor
  /-- Compatibility with the points. -/
  comm : ∀ X : C, R.η.app X ≫ τ.app X = S.η.app X := by cat_disch

attribute [reassoc (attr := simp)] Hom.comm

/-- The category of pointed endofunctors of `C`.
Original citation: Riehl, Categorical Homotopy Theory.
See more: Cavallo, Sattler, The algebraic small object argument as a saturation, arXiv:2506.02759,
Definition 2.0.2.
Catalogue: ht-def-free-monad. -/
instance category : Category (PointedEndofunctor C) where
  Hom := Hom
  id R := { τ := 𝟙 R.toFunctor }
  comp f g := { τ := f.τ ≫ g.τ }

/-- The underlying pointed endofunctor `(T, η)` of a monad, as a functor.
Original citation: Riehl, Categorical Homotopy Theory.
See more: Cavallo, Sattler, The algebraic small object argument as a saturation, arXiv:2506.02759,
Notation 2.0.1, Definition 2.0.2.
Catalogue: ht-def-free-monad. -/
def ofMonad : Monad C ⥤ PointedEndofunctor C where
  obj T := ⟨T.toFunctor, T.η⟩
  map β := { τ := β.toNatTrans, comm := β.app_η }

/-- An algebra for a pointed endofunctor `(R, η)`: an object `A` with `a : R A ⟶ A` such that
`a ∘ η_A = 1`; unlike a monad algebra there is no associativity law.
Original citation: Riehl, Categorical Homotopy Theory, §12.4.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, Lemma 2.8, proof; Garner, Understanding
the small object argument, arXiv:0712.0724; Loregian, Coend calculus, arXiv:1501.02503.
Catalogue: ht-def-algebra-for-a-pointed-endofunctor. -/
structure Algebra (R : PointedEndofunctor C) where
  /-- The underlying object. -/
  A : C
  /-- The structure map. -/
  a : R.obj A ⟶ A
  /-- The unit law. -/
  unit : R.η.app A ≫ a = 𝟙 A := by cat_disch

/-- A morphism of `R`-algebras: a map `f` with `f ∘ a = b ∘ R f`.
Original citation: Riehl, Categorical Homotopy Theory, §12.4.
See more: Garner, Understanding the small object argument, arXiv:0712.0724; Riehl, Algebraic model
structures, arXiv:0910.2733, Lemma 2.8, proof.
Catalogue: ht-def-algebra-for-a-pointed-endofunctor. -/
@[ext]
structure Algebra.Hom {R : PointedEndofunctor C} (A B : R.Algebra) where
  /-- The underlying map. -/
  f : A.A ⟶ B.A
  /-- Compatibility with the structure maps. -/
  h : R.map f ≫ B.a = A.a ≫ f := by cat_disch

/-- The category of algebras for a pointed endofunctor.
Original citation: Riehl, Categorical Homotopy Theory, §12.4.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, Lemma 2.8, proof; Garner, Understanding
the small object argument, arXiv:0712.0724; Loregian, Coend calculus, arXiv:1501.02503.
Catalogue: ht-def-algebra-for-a-pointed-endofunctor. -/
instance Algebra.category (R : PointedEndofunctor C) : Category R.Algebra where
  Hom := Algebra.Hom
  id A := { f := 𝟙 A.A }
  comp {_ _ D} f g := { f := f.f ≫ g.f, h := by rw [Functor.map_comp, Category.assoc, g.h, reassoc_of% f.h] }

/-- A pointed endofunctor `(R, η)` is well-pointed if `ηR = Rη : R ⇒ R²`, i.e. `η_{RX} = R(η_X)`.
Original citation: Riehl, Categorical Homotopy Theory.
See more: Cavallo, Sattler, The algebraic small object argument as a saturation, arXiv:2506.02759,
§2.2, first paragraph.
Catalogue: ht-def-well-pointed-endofunctor. -/
def WellPointed (R : PointedEndofunctor C) : Prop :=
  ∀ X : C, R.η.app (R.obj X) = R.map (R.η.app X)

/-- `ι : R ⟶ T` exhibits the monad `T` as the free monad on the pointed endofunctor `R`: for
every monad `S`, precomposition with `ι` is a bijection from monad maps `T ⟶ S` to maps of pointed
endofunctors `R ⟶ S`.
Original citation: Riehl, Categorical Homotopy Theory.
See more: Cavallo, Sattler, The algebraic small object argument as a saturation, arXiv:2506.02759,
Notation 2.0.1, Definition 2.0.2.
Catalogue: ht-def-free-monad. -/
def IsFreeMonad {R : PointedEndofunctor C} {T : Monad C} (ι : R ⟶ ofMonad.obj T) : Prop :=
  ∀ S : Monad C, Function.Bijective (fun β : T ⟶ S ↦ ι ≫ ofMonad.map β)

/-- A stage of Kelly's iterative construction of the free monad on `R`: consecutive approximations
`X_n`, `X_{n+1}` with the connecting map `x_n` and the quotient map `σ_n : R X_n ⟶ X_{n+1}`.
Original citation: Riehl, Categorical Homotopy Theory.
See more: Garner, Understanding the small object argument, arXiv:0712.0724, 4.16; Cavallo, Sattler,
The algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-iterative-construction-of-the-free-monad-on-a-pointed-endofu. -/
structure FreeMonadStage (R : PointedEndofunctor C) where
  /-- The approximation `X_n`. -/
  F : C ⥤ C
  /-- The approximation `X_{n+1}`. -/
  G : C ⥤ C
  /-- The connecting map `x_n : X_n ⟶ X_{n+1}`. -/
  x : F ⟶ G
  /-- The quotient map `σ_n : R X_n ⟶ X_{n+1}`. -/
  σ : F ⋙ R.toFunctor ⟶ G

variable {R : PointedEndofunctor C} [HasCoequalizers C]

/-- The initial stage `X₀ = 1`, `X₁ = R`, `x₀ = η`, `σ₀ = 1`.
Original citation: Riehl, Categorical Homotopy Theory.
See more: Garner, Understanding the small object argument, arXiv:0712.0724, 4.16; Cavallo, Sattler,
The algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-iterative-construction-of-the-free-monad-on-a-pointed-endofu. -/
def FreeMonadStage.initial (R : PointedEndofunctor C) : FreeMonadStage R :=
  ⟨𝟭 C, R.toFunctor, R.η, (Functor.leftUnitor _).hom⟩

/-- One correction step: `X_{n+2}` is the coequalizer of `R x_n` and `η X_{n+1} ∘ σ_n`.
Original citation: Riehl, Categorical Homotopy Theory.
See more: Garner, Understanding the small object argument, arXiv:0712.0724, 4.16; Cavallo, Sattler,
The algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-iterative-construction-of-the-free-monad-on-a-pointed-endofu. -/
noncomputable def FreeMonadStage.step (s : FreeMonadStage R) : FreeMonadStage R :=
  let e := (Functor.rightUnitor s.G).inv ≫ Functor.whiskerLeft s.G R.η
  let f := Functor.whiskerRight s.x R.toFunctor
  ⟨s.G, coequalizer f (s.σ ≫ e), e ≫ coequalizer.π f (s.σ ≫ e), coequalizer.π f (s.σ ≫ e)⟩

/-- The `n`-th stage of the iterative construction of the free monad on `R`.
Original citation: Riehl, Categorical Homotopy Theory.
See more: Garner, Understanding the small object argument, arXiv:0712.0724, 4.16; Cavallo, Sattler,
The algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-iterative-construction-of-the-free-monad-on-a-pointed-endofu. -/
noncomputable def freeMonadStage (R : PointedEndofunctor C) : ℕ → FreeMonadStage R
  | 0 => FreeMonadStage.initial R
  | n + 1 => (freeMonadStage R n).step

/-- The chain `1 → R → X₂ → ⋯` of approximations to the free monad on `R`.
Original citation: Riehl, Categorical Homotopy Theory.
See more: Garner, Understanding the small object argument, arXiv:0712.0724, 4.16; Cavallo, Sattler,
The algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-iterative-construction-of-the-free-monad-on-a-pointed-endofu. -/
noncomputable def freeMonadChain (R : PointedEndofunctor C) : ℕ ⥤ C ⥤ C :=
  Functor.ofSequence (X := fun n ↦ (freeMonadStage R n).F) fun n ↦ (freeMonadStage R n).x

/-- The `ω`-th stage of the construction, the colimit of `freeMonadChain R`.
Original citation: Riehl, Categorical Homotopy Theory.
See more: Garner, Understanding the small object argument, arXiv:0712.0724, 4.16; Cavallo, Sattler,
The algebraic small object argument as a saturation, arXiv:2506.02759.
Catalogue: ht-con-iterative-construction-of-the-free-monad-on-a-pointed-endofu. -/
noncomputable def freeMonadOmega (R : PointedEndofunctor C) [HasColimitsOfShape ℕ C] : C ⥤ C :=
  colimit (freeMonadChain R)

end PointedEndofunctor

/-- A coalgebra for a copointed endofunctor `(L, ε)`: an object `A` with `a : A ⟶ L A` such that
`ε_A ∘ a = 1`; unlike a comonad coalgebra there is no coassociativity law.
Original citation: Riehl, Categorical Homotopy Theory, §12.4.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, Lemma 2.8, proof; Garner, Understanding
the small object argument, arXiv:0712.0724; Loregian, Coend calculus, arXiv:1501.02503.
Catalogue: ht-def-coalgebra-for-a-pointed-endofunctor. -/
structure CopointedEndofunctor.Coalgebra (L : CopointedEndofunctor C) where
  /-- The underlying object. -/
  A : C
  /-- The structure map. -/
  a : A ⟶ L.obj A
  /-- The counit law. -/
  counit : a ≫ L.ε.app A = 𝟙 A := by cat_disch

namespace MorphismProperty
namespace FunctorialFactorizationData

variable {W₁ W₂ : MorphismProperty C}
variable (F : FunctorialFactorizationData W₁ W₂)

/-- `L` as an endofunctor of `Arrow C` copointed by `ε_f = (1, R f) : L f ⟶ f`.
Original citation: Riehl, Categorical Homotopy Theory, §12.4.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, §2, prose before Lemma 2.8.
Catalogue: ht-def-left-and-right-functors-of-a-functorial-factorization-as-poi. -/
def copointedL : CopointedEndofunctor (Arrow C) where
  toFunctor := F.L
  ε.app f := Arrow.homMk (𝟙 _) (F.p.app f) ((Category.id_comp f.hom).trans F.fac_app.symm)
  ε.naturality _ _ φ := by
    ext; exacts [(Category.comp_id φ.left).trans (Category.id_comp _).symm, F.p.naturality φ]

/-- `R` as an endofunctor of `Arrow C` pointed by `η_f = (L f, 1) : f ⟶ R f`.
Original citation: Riehl, Categorical Homotopy Theory, §12.4.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, §2, prose before Lemma 2.8.
Catalogue: ht-def-left-and-right-functors-of-a-functorial-factorization-as-poi. -/
def pointedR : PointedEndofunctor (Arrow C) where
  toFunctor := F.R
  η.app f := Arrow.homMk (F.i.app f) (𝟙 _) (F.fac_app.trans (Category.comp_id f.hom).symm)
  η.naturality _ _ φ := by
    ext; exacts [F.i.naturality φ, (Category.comp_id φ.right).trans (Category.id_comp _).symm]

end FunctorialFactorizationData
end MorphismProperty

end CategoryTheory
