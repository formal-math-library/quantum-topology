import Canon.CategoryTheory.Endofunctor.Pointed
import Mathlib.CategoryTheory.MorphismProperty.Retract

universe w' w v u

namespace CategoryTheory

open MorphismProperty

variable (C : Type u) [Category.{v} C]

/-- An *algebraic weak factorization system* `(C, F)` on `C`: a functorial factorization
`f = Rf ∘ Lf` whose left functor `L`, copointed by `ε_f = (1, Rf) : Lf ⟶ f`, carries a
comultiplication `δ` making it a comonad `C` on `Arrow C`, and whose right functor `R`, pointed by
`η_f = (Lf, 1) : f ⟶ Rf`, carries a multiplication `μ` making it a monad `F`, such that the
canonical map `Δ_f = (δ_f.right, μ_f.left) : LRf ⟶ RLf` is a distributive law `CF ⇒ FC`
(`distrib`, the component equation the distributive-law laws reduce to).
Original citation: Riehl, Categorical Homotopy Theory, Definition 12.6.1.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, Definition 2.9; Cavallo, Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759; Barthel, May, Riehl, Six model
structures for DG-modules over DGAs, arXiv:1310.1159.
Catalogue: ht-def-algebraic-weak-factorization-system. -/
structure AlgebraicWeakFactorizationSystem where
  /-- The functorial factorization `f = Rf ∘ Lf` through `Ef = fact.Z.obj f`. -/
  fact : FunctorialFactorizationData (⊤ : MorphismProperty C) ⊤
  /-- The comultiplication `δ : L ⇒ LL` of the comonad `C`. -/
  δ : fact.L ⟶ fact.L ⋙ fact.L
  /-- Coassociativity of `δ`. -/
  coassoc : ∀ f, δ.app f ≫ fact.L.map (δ.app f) = δ.app f ≫ δ.app (fact.L.obj f)
  /-- The left counit law. -/
  left_counit : ∀ f, δ.app f ≫ fact.copointedL.ε.app (fact.L.obj f) = 𝟙 _
  /-- The right counit law. -/
  right_counit : ∀ f, δ.app f ≫ fact.L.map (fact.copointedL.ε.app f) = 𝟙 _
  /-- The multiplication `μ : RR ⇒ R` of the monad `F`. -/
  μ : fact.R ⋙ fact.R ⟶ fact.R
  /-- Associativity of `μ`. -/
  assoc : ∀ f, fact.R.map (μ.app f) ≫ μ.app f = μ.app (fact.R.obj f) ≫ μ.app f
  /-- The left unit law. -/
  left_unit : ∀ f, fact.pointedR.η.app (fact.R.obj f) ≫ μ.app f = 𝟙 _
  /-- The right unit law. -/
  right_unit : ∀ f, fact.R.map (fact.pointedR.η.app f) ≫ μ.app f = 𝟙 _
  /-- Distributivity of `Δ : CF ⇒ FC`, an equation of maps `E(Rf) ⟶ E(Lf)`. -/
  distrib : ∀ f, (μ.app f).left ≫ (δ.app f).right = (δ.app (fact.R.obj f)).right ≫
    fact.Z.map (Arrow.homMk (f := fact.L.obj (fact.R.obj f)) (g := fact.R.obj (fact.L.obj f))
      (δ.app f).right (μ.app f).left ((congrArg Arrow.Hom.right (left_counit f)).trans
        (congrArg Arrow.Hom.left (left_unit f)).symm)) ≫ (μ.app (fact.L.obj f)).left

namespace AlgebraicWeakFactorizationSystem

variable {C} (A : AlgebraicWeakFactorizationSystem C)

/-- The comonad `C = (L, ε, δ)` on `Arrow C` of an algebraic weak factorization system.
Original citation: Riehl, Categorical Homotopy Theory, Definition 12.6.1.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, Definition 2.9; Cavallo, Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759; Barthel, May, Riehl, Six model
structures for DG-modules over DGAs, arXiv:1310.1159.
Catalogue: ht-def-algebraic-weak-factorization-system. -/
def toComonad : Comonad (Arrow C) where
  toFunctor := A.fact.L
  ε := A.fact.copointedL.ε
  δ := A.δ
  coassoc := A.coassoc
  left_counit := A.left_counit
  right_counit := A.right_counit

/-- The monad `F = (R, η, μ)` on `Arrow C` of an algebraic weak factorization system.
Original citation: Riehl, Categorical Homotopy Theory, Definition 12.6.1.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, Definition 2.9; Cavallo, Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759; Barthel, May, Riehl, Six model
structures for DG-modules over DGAs, arXiv:1310.1159.
Catalogue: ht-def-algebraic-weak-factorization-system. -/
def toMonad : Monad (Arrow C) where
  toFunctor := A.fact.R
  η := A.fact.pointedR.η
  μ := A.μ
  assoc := A.assoc
  left_unit := A.left_unit
  right_unit := A.right_unit

/-- The canonical map `Δ : CF ⇒ FC`, `Δ_f = (δ_f.right, μ_f.left) : LRf ⟶ RLf`, which `distrib`
makes a distributive law.
Original citation: Riehl, Categorical Homotopy Theory, Definition 12.6.1.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, Definition 2.9; Cavallo, Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759; Barthel, May, Riehl, Six model
structures for DG-modules over DGAs, arXiv:1310.1159.
Catalogue: ht-def-algebraic-weak-factorization-system. -/
@[simps]
def distributiveLaw : A.fact.R ⋙ A.fact.L ⟶ A.fact.L ⋙ A.fact.R where
  app f := Arrow.homMk (A.δ.app f).right (A.μ.app f).left
    ((congrArg Arrow.Hom.right (A.left_counit f)).trans
      (congrArg Arrow.Hom.left (A.left_unit f)).symm)
  naturality _ _ φ := by
    ext
    · exact congrArg Arrow.Hom.right (A.δ.naturality φ)
    · exact congrArg Arrow.Hom.left (A.μ.naturality φ)

/-- `C` is `L` on objects.
Original citation: Riehl, Categorical Homotopy Theory, Definition 12.6.1.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, Definition 2.9; Cavallo, Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759; Barthel, May, Riehl, Six model
structures for DG-modules over DGAs, arXiv:1310.1159.
Catalogue: ht-def-algebraic-weak-factorization-system. -/
@[simp] lemma toComonad_obj (f : Arrow C) : A.toComonad.obj f = A.fact.L.obj f := rfl
/-- `C` is `L` on morphisms.
Original citation: Riehl, Categorical Homotopy Theory, Definition 12.6.1.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, Definition 2.9; Cavallo, Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759; Barthel, May, Riehl, Six model
structures for DG-modules over DGAs, arXiv:1310.1159.
Catalogue: ht-def-algebraic-weak-factorization-system. -/
@[simp] lemma toComonad_map {f g : Arrow C} (φ : f ⟶ g) : A.toComonad.map φ = A.fact.L.map φ :=
  rfl
/-- The comultiplication of `C` is `δ`.
Original citation: Riehl, Categorical Homotopy Theory, Definition 12.6.1.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, Definition 2.9; Cavallo, Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759; Barthel, May, Riehl, Six model
structures for DG-modules over DGAs, arXiv:1310.1159.
Catalogue: ht-def-algebraic-weak-factorization-system. -/
@[simp] lemma toComonad_δ_app (f : Arrow C) : A.toComonad.δ.app f = A.δ.app f := rfl
/-- The counit of `C` has identity domain component.
Original citation: Riehl, Categorical Homotopy Theory, Definition 12.6.1.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, Definition 2.9; Cavallo, Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759; Barthel, May, Riehl, Six model
structures for DG-modules over DGAs, arXiv:1310.1159.
Catalogue: ht-def-algebraic-weak-factorization-system. -/
@[simp] lemma toComonad_ε_app_left (f : Arrow C) : (A.toComonad.ε.app f).left = 𝟙 f.left := rfl
/-- The counit of `C` has codomain component `Rf`.
Original citation: Riehl, Categorical Homotopy Theory, Definition 12.6.1.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, Definition 2.9; Cavallo, Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759; Barthel, May, Riehl, Six model
structures for DG-modules over DGAs, arXiv:1310.1159.
Catalogue: ht-def-algebraic-weak-factorization-system. -/
@[simp] lemma toComonad_ε_app_right (f : Arrow C) :
    (A.toComonad.ε.app f).right = A.fact.p.app f := rfl
/-- `F` is `R` on objects.
Original citation: Riehl, Categorical Homotopy Theory, Definition 12.6.1.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, Definition 2.9; Cavallo, Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759; Barthel, May, Riehl, Six model
structures for DG-modules over DGAs, arXiv:1310.1159.
Catalogue: ht-def-algebraic-weak-factorization-system. -/
@[simp] lemma toMonad_obj (f : Arrow C) : A.toMonad.obj f = A.fact.R.obj f := rfl
/-- `F` is `R` on morphisms.
Original citation: Riehl, Categorical Homotopy Theory, Definition 12.6.1.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, Definition 2.9; Cavallo, Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759; Barthel, May, Riehl, Six model
structures for DG-modules over DGAs, arXiv:1310.1159.
Catalogue: ht-def-algebraic-weak-factorization-system. -/
@[simp] lemma toMonad_map {f g : Arrow C} (φ : f ⟶ g) : A.toMonad.map φ = A.fact.R.map φ := rfl
/-- The multiplication of `F` is `μ`.
Original citation: Riehl, Categorical Homotopy Theory, Definition 12.6.1.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, Definition 2.9; Cavallo, Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759; Barthel, May, Riehl, Six model
structures for DG-modules over DGAs, arXiv:1310.1159.
Catalogue: ht-def-algebraic-weak-factorization-system. -/
@[simp] lemma toMonad_μ_app (f : Arrow C) : A.toMonad.μ.app f = A.μ.app f := rfl
/-- The unit of `F` has domain component `Lf`.
Original citation: Riehl, Categorical Homotopy Theory, Definition 12.6.1.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, Definition 2.9; Cavallo, Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759; Barthel, May, Riehl, Six model
structures for DG-modules over DGAs, arXiv:1310.1159.
Catalogue: ht-def-algebraic-weak-factorization-system. -/
@[simp] lemma toMonad_η_app_left (f : Arrow C) : (A.toMonad.η.app f).left = A.fact.i.app f := rfl
/-- The unit of `F` has identity codomain component.
Original citation: Riehl, Categorical Homotopy Theory, Definition 12.6.1.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, Definition 2.9; Cavallo, Sattler, The
algebraic small object argument as a saturation, arXiv:2506.02759; Barthel, May, Riehl, Six model
structures for DG-modules over DGAs, arXiv:1310.1159.
Catalogue: ht-def-algebraic-weak-factorization-system. -/
@[simp] lemma toMonad_η_app_right (f : Arrow C) : (A.toMonad.η.app f).right = 𝟙 f.right := rfl

/-- A map of `C` is *cellular* for an awfs `(C, F)` if it admits the structure of a
`C`-coalgebra, i.e. it is the carrier of a coalgebra for the comonad `C` on `Arrow C`, not merely
a retract of one.
Original citation: Riehl, Categorical Homotopy Theory, p. 167.
See more: Riehl, Monoidal algebraic model structures, arXiv:1109.2883, §1 (Introduction), prose.
Catalogue: ht-def-cellular-cofibration. -/
def cellular : MorphismProperty C :=
  fun _ _ g ↦ ∃ c : A.toComonad.Coalgebra, c.A = Arrow.mk g

/-- The maps of `C` admitting the structure of an algebra for the monad `F` on `Arrow C`.
Original citation: Riehl, Categorical Homotopy Theory, p. 166-167.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, §2.3, prose between (2.10) and Remark
2.11.
Catalogue: ht-def-underlying-weak-factorization-system. -/
def algebraMaps : MorphismProperty C :=
  fun _ _ g ↦ ∃ c : A.toMonad.Algebra, c.A = Arrow.mk g

/-- The left class of the weak factorization system underlying the awfs `(C, F)`: the retracts
of maps admitting a `C`-coalgebra structure.
Original citation: Riehl, Categorical Homotopy Theory, p. 166-167.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, §2.3, prose between (2.10) and Remark
2.11.
Catalogue: ht-def-underlying-weak-factorization-system. -/
def leftClass : MorphismProperty C := A.cellular.retracts

/-- The right class of the weak factorization system underlying the awfs `(C, F)`: the retracts
of maps admitting an `F`-algebra structure.
Original citation: Riehl, Categorical Homotopy Theory, p. 166-167.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, §2.3, prose between (2.10) and Remark
2.11.
Catalogue: ht-def-underlying-weak-factorization-system. -/
def rightClass : MorphismProperty C := A.algebraMaps.retracts

end AlgebraicWeakFactorizationSystem

end CategoryTheory
