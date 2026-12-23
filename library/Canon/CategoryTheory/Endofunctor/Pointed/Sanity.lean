import Canon.CategoryTheory.Endofunctor.Pointed
import Mathlib.CategoryTheory.Monad.Types
import Mathlib.Data.List.Monad
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Limits.Lattice

universe v u

namespace CategoryTheory.PointedEndofunctor.Sanity

open Limits

variable {C : Type u} [Category.{v} C]

/-- The identity endofunctor pointed by the identity. -/
abbrev idPointed (C : Type u) [Category.{v} C] : PointedEndofunctor C := ⟨𝟭 C, 𝟙 _⟩

/-- The identity endofunctor copointed by the identity. -/
abbrev idCopointed (C : Type u) [Category.{v} C] : CopointedEndofunctor C := ⟨𝟭 C, 𝟙 _⟩

/-- The constant endofunctor of `Type u` at `PUnit`, pointed by the unique maps. -/
abbrev constPUnit : PointedEndofunctor (Type u) :=
  ⟨(Functor.const _).obj PUnit, { app _ := TypeCat.ofHom fun _ ↦ PUnit.unit }⟩

/-- The structure map `List ℕ → ℕ` sending `[n]` to `n` and every other list to `0`. -/
def singletonOrZero : List ℕ → ℕ
  | [n] => n
  | _ => 0

/-- Every monad algebra is an algebra for the underlying pointed endofunctor, with the same
structure map. -/
theorem exists_algebra_of_monadAlgebra (T : Monad C) (A : T.Algebra) :
    ∃ B : (ofMonad.obj T).Algebra, ∃ h : B.A = A.A,
      B.a ≫ eqToHom h = T.map (eqToHom h) ≫ A.a :=
  ⟨⟨A.A, A.a, A.unit⟩, rfl, (Category.comp_id _).trans
    (by simp only [eqToHom_refl, Functor.map_id, Category.id_comp]; rfl)⟩

/-- An algebra for the identity pointed by the identity has the identity as structure map. -/
theorem algebra_idPointed_a (A : (idPointed C).Algebra) : A.a = 𝟙 A.A :=
  (Category.id_comp _).symm.trans A.unit

/-- The underlying pointed endofunctor of the list monad has an algebra that is not associative:
`ℕ` with `[n] ↦ n` and every other list `↦ 0`. -/
theorem exists_algebra_not_assoc : ∃ A : (ofMonad.obj (ofTypeMonad List.{0})).Algebra,
    ¬ ((ofTypeMonad List).μ.app A.A ≫ A.a = (ofTypeMonad List).map A.a ≫ A.a) := by
  refine ⟨⟨ℕ, TypeCat.ofHom singletonOrZero, by ext n; rfl⟩, fun h ↦ ?_⟩
  exact absurd (show (5 : ℕ) = 0 from ConcreteCategory.congr_hom (FC := TypeCat.Fun)
    (CC := fun X ↦ X) h ([[5], []] : List (List ℕ))) (by decide)

/-- Every comonad coalgebra is a coalgebra for the underlying copointed endofunctor, with the same
structure map. -/
theorem exists_coalgebra_of_comonadCoalgebra (G : Comonad C) (A : G.Coalgebra) :
    ∃ B : CopointedEndofunctor.Coalgebra ⟨G.toFunctor, G.ε⟩, ∃ h : B.A = A.A,
      eqToHom h.symm ≫ B.a = A.a ≫ G.map (eqToHom h.symm) :=
  ⟨⟨A.A, A.a, A.counit⟩, rfl,
    by simp only [eqToHom_refl, Category.id_comp, Functor.map_id, Category.comp_id]⟩

/-- A coalgebra for the identity copointed by the identity has the identity as structure map. -/
theorem coalgebra_idCopointed_a (A : (idCopointed C).Coalgebra) : A.a = 𝟙 A.A :=
  (Category.comp_id _).symm.trans A.counit

section Factorization

variable {W₁ W₂ : MorphismProperty C} (F : MorphismProperty.FunctorialFactorizationData W₁ W₂)

/-- An `R`-algebra structure on `f` solves the lifting problem `ε_f : L f ⟶ f`. -/
theorem nonempty_liftStruct_of_algebra (A : F.pointedR.Algebra) :
    Nonempty (Arrow.LiftStruct (F.copointedL.ε.app A.A)) := by
  have hl : F.i.app A.A ≫ A.a.left = 𝟙 _ := congrArg CommaMorphism.left A.unit
  have hr : A.a.right = 𝟙 _ :=
    (Category.id_comp _).symm.trans (congrArg CommaMorphism.right A.unit)
  have hw : A.a.left ≫ A.A.hom = F.p.app A.A ≫ A.a.right := A.a.w
  exact ⟨⟨A.a.left, hl, hw.trans (by rw [hr]; exact Category.comp_id _)⟩⟩

/-- An `L`-coalgebra structure on `f` solves the lifting problem `η_f : f ⟶ R f`. -/
theorem nonempty_liftStruct_of_coalgebra (A : F.copointedL.Coalgebra) :
    Nonempty (Arrow.LiftStruct (F.pointedR.η.app A.A)) := by
  have hl : A.a.left = 𝟙 _ :=
    (Category.comp_id _).symm.trans (congrArg CommaMorphism.left A.counit)
  have hr : A.a.right ≫ F.p.app A.A = 𝟙 _ := congrArg CommaMorphism.right A.counit
  have hw : A.a.left ≫ F.i.app A.A = A.A.hom ≫ A.a.right := A.a.w
  exact ⟨⟨A.a.right, hw.symm.trans (by rw [hl]; exact Category.id_comp _), hr⟩⟩

/-- Conversely, a solution `l` of the lifting problem `ε_f : L f ⟶ f` determines an `R`-algebra
structure on `f`: the structure map `(l, 1) : R f ⟶ f` satisfies the unit law. -/
theorem exists_algebra_of_liftStruct (f : Arrow C) (l : Arrow.LiftStruct (F.copointedL.ε.app f)) :
    ∃ a : F.pointedR.obj f ⟶ f, F.pointedR.η.app f ≫ a = 𝟙 f ∧ a.left = l.l :=
  ⟨Arrow.homMk l.l (𝟙 _) (l.fac_right.trans (Category.comp_id _).symm),
    Comma.hom_ext _ _ l.fac_left (Category.id_comp _), rfl⟩

end Factorization

/-- The constant endofunctor at a point, pointed by the unique maps, is well-pointed, although its
point is not an isomorphism. -/
theorem wellPointed_constPUnit : (constPUnit.{u}).WellPointed := fun _ ↦ rfl

/-- The `Option` (maybe) monad is not well-pointed: `η_{RX}` and `R η_X` differ at `none`. -/
theorem not_wellPointed_option : ¬ (ofMonad.obj (ofTypeMonad Option.{u})).WellPointed := fun h ↦
  Option.some_ne_none _ (show (some none : Option (Option PUnit.{u + 1})) = none from
    ConcreteCategory.congr_hom (FC := TypeCat.Fun) (CC := fun X ↦ X) (h PUnit)
      (none : Option PUnit.{u + 1}))

/-- The identity monad is the free monad on the identity pointed by the identity. -/
theorem isFreeMonad_id :
    IsFreeMonad (R := idPointed C) (T := Monad.id C)
      ({ τ := 𝟙 (𝟭 C), comm := fun _ ↦ Category.id_comp _ } : idPointed C ⟶ _) := by
  intro S
  constructor
  · intro β β' _
    apply MonadHom.ext'
    funext X
    exact ((Category.id_comp _).symm.trans (β.app_η X)).trans
      ((Category.id_comp _).symm.trans (β'.app_η X)).symm
  · intro α
    have hμ : ∀ X, (Monad.id C).μ.app X ≫ S.η.app X =
        ((Monad.id C).map (S.η.app X) ≫ S.η.app (S.obj X)) ≫ S.μ.app X := fun X ↦
      (Category.id_comp _).trans ((Category.comp_id _).symm.trans
        ((congrArg (S.η.app X ≫ ·) (S.left_unit X)).symm.trans (Category.assoc _ _ _).symm))
    refine ⟨{ toNatTrans := S.η, app_η := fun _ ↦ Category.id_comp _, app_μ := hμ }, ?_⟩
    apply Hom.ext
    ext X
    exact (Category.id_comp _).trans ((Category.id_comp _).symm.trans (α.comm X)).symm

/-- The `Option` monad, with its unit, is not the free monad on the identity pointed by the
identity: there is no monad map from `Option` to the identity monad. -/
theorem not_isFreeMonad_option :
    ¬ IsFreeMonad (R := idPointed (Type u)) (T := ofTypeMonad Option)
      { τ := (ofTypeMonad Option).η } := fun h ↦ by
  obtain ⟨β, -⟩ := (h (Monad.id _)).2 { τ := 𝟙 (𝟭 (Type u)) }
  exact (β.app PEmpty none).elim

section Iteration

variable (R : PointedEndofunctor C) [HasCoequalizers C]

/-- Each correction step satisfies `x_{n+1} ∘ σ_n = σ_{n+1} ∘ R x_n`. -/
theorem step_comm (s : FreeMonadStage R) (X : C) :
    s.σ.app X ≫ s.step.x.app X = R.map (s.x.app X) ≫ s.step.σ.app X := by
  have h := NatTrans.congr_app (coequalizer.condition (Functor.whiskerRight s.x R.toFunctor)
    (s.σ ≫ (Functor.rightUnitor s.G).inv ≫ Functor.whiskerLeft s.G R.η)) X
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.rightUnitor_inv_app, Category.id_comp, Category.assoc] at h
  simp only [FreeMonadStage.step, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.rightUnitor_inv_app, Category.id_comp, Category.assoc]
  exact h.symm

/-- The second guess `X₂` is a quotient of `R²` coequalizing `ηR` and `Rη`. -/
theorem freeMonadStage_one_coequalizes (X : C) :
    R.map (R.η.app X) ≫ (freeMonadStage R 1).σ.app X =
      R.η.app (R.obj X) ≫ (freeMonadStage R 1).σ.app X := by
  have h := step_comm R (FreeMonadStage.initial R) X
  simp only [FreeMonadStage.initial, FreeMonadStage.step, Functor.leftUnitor_hom_app,
    NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_inv_app,
    Category.id_comp] at h
  exact h.symm.trans (Category.id_comp _)

end Iteration

/-- `(X, a)` is an algebra for the identity pointed by the identity iff `a = 1`: the unit law
forces the structure map. Catches an `Algebra` without the unit law, for which every endomorphism
of `X` would be an algebra structure.
Catalogue: ht-def-algebra-for-a-pointed-endofunctor. -/
theorem algebra_mk_idPointed_iff (X : C) (a : X ⟶ X) :
    (∃ h, (PointedEndofunctor.Algebra.mk (R := idPointed C) X a h).a = a) ↔ a = 𝟙 X :=
  ⟨fun ⟨h, _⟩ ↦ (Category.id_comp a).symm.trans h,
    fun h ↦ ⟨(Category.id_comp a).trans h, rfl⟩⟩

/-- `(X, a)` is a coalgebra for the identity copointed by the identity iff `a = 1`: the counit
law forces the structure map. Catches a `Coalgebra` without the counit law, for which every
endomorphism of `X` would be a coalgebra structure.
Catalogue: ht-def-coalgebra-for-a-pointed-endofunctor. -/
theorem coalgebra_mk_idCopointed_iff (X : C) (a : X ⟶ X) :
    (∃ h, (CopointedEndofunctor.Coalgebra.mk (L := idCopointed C) X a h).a = a) ↔ a = 𝟙 X :=
  ⟨fun ⟨h, _⟩ ↦ (Category.comp_id a).symm.trans h,
    fun h ↦ ⟨(Category.comp_id a).trans h, rfl⟩⟩

/-- The endofunctor of the poset `Bool` constant at `true`, pointed by `b ≤ true`. -/
def constTrue : PointedEndofunctor Bool where
  obj _ := true
  map _ := 𝟙 true
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _
  η := { app b := homOfLE (Bool.le_true b), naturality _ _ _ := Subsingleton.elim _ _ }

/-- Kelly's iteration starts at `X₀ = 1` and `X₁ = R`: for `R` constant at `true` on `Bool`,
`X₀` fixes `false` and `X₁` sends it to `true`. Catches an initial stage shifted to
`X₀ = R`, `X₁ = R²` (the naive chain, with `R²` itself as the second guess).
Catalogue: ht-con-iterative-construction-of-the-free-monad-on-a-pointed-endofu. -/
theorem initial_constTrue_obj :
    (FreeMonadStage.initial constTrue).F.obj false = false ∧
      (FreeMonadStage.initial constTrue).G.obj false = true :=
  ⟨rfl, rfl⟩

namespace PrepWitness

/-- The graph factorization `X → X × Y → Y` of functions, functorial in the arrow. -/
def graphFactorization : MorphismProperty.FunctorialFactorizationData
    (MorphismProperty.monomorphisms (Type)) (⊤ : MorphismProperty (Type)) where
  Z :=
    { obj f := f.left × f.right
      map φ := TypeCat.ofHom fun z ↦ (φ.left z.1, φ.right z.2) }
  i :=
    { app f := TypeCat.ofHom fun x ↦ (x, f.hom x)
      naturality _ _ φ := by
        ext x
        exacts [rfl, types_congr_hom φ.w x] }
  p := { app _ := TypeCat.ofHom _root_.Prod.snd }
  hi _ := (mono_iff_injective _).2 fun _ _ h ↦ congrArg _root_.Prod.fst h
  hp _ := trivial

/-- The arrow `ℤ × ℕ → ℕ`, the second projection. -/
abbrev sndArrow : Arrow (Type) := Arrow.mk (TypeCat.ofHom (_root_.Prod.snd : ℤ × ℕ → ℕ))

/-- The arrow `ℕ → ℤ`, the inclusion. -/
abbrev inclArrow : Arrow (Type) := Arrow.mk (TypeCat.ofHom (Nat.cast : ℕ → ℤ))

/-- The maybe functor `X ↦ Option X`, pointed by `some`. -/
abbrev optionPointed : PointedEndofunctor (Type) :=
  PointedEndofunctor.ofMonad.obj (ofTypeMonad Option)

/-- The list functor `X ↦ List X`, pointed by `x ↦ [x]`. -/
abbrev listPointed : PointedEndofunctor (Type) :=
  PointedEndofunctor.ofMonad.obj (ofTypeMonad List)

end PrepWitness

open PrepWitness

/-- The right factor functor `R f = (X × Y → Y)` of the graph factorization on `Type`, pointed by
`η_f = (x ↦ (x, f x), 1) : f ⟶ R f`.
The graph factorization itself is not taken from the source. Setting: the standard definition,
where the left and right functors of a
functorial factorization are viewed as copointed and pointed endofunctors.
Catalogue: ht-def-left-and-right-functors-of-a-functorial-factorization-as-poi. -/
def graphR : PointedEndofunctor (Arrow (Type)) :=
  graphFactorization.pointedR

/-- The left factor functor `L f = (x ↦ (x, f x) : X → X × Y)` of the graph factorization on
`Type`, copointed by `ε_f = (1, Prod.snd) : L f ⟶ f`.
The graph factorization itself is not taken from the source. Setting: the standard definition,
where the left and right functors of a
functorial factorization are viewed as copointed and pointed endofunctors.
Catalogue: ht-def-left-and-right-functors-of-a-functorial-factorization-as-poi. -/
def graphL : CopointedEndofunctor (Arrow (Type)) :=
  graphFactorization.copointedL

/-- The map of pointed endofunctors `Option ⟶ List`, `Option.toList`: it sends `some x` to `[x]`.
Context: Riehl, Digression 12.4.8 on free monads, printed p.158, pdf p.174; the source does not
define such a map.
Catalogue: ht-def-free-monad. -/
def optionToList : PointedEndofunctor.Hom optionPointed listPointed where
  τ :=
    { app _ := TypeCat.ofHom Option.toList
      naturality _ _ f := by
        ext o
        cases o <;> rfl }
  comm _ := rfl

/-- The map of pointed endofunctors `optionToList` checked against the full name of its
structure. -/
example : CategoryTheory.PointedEndofunctor.Hom optionPointed listPointed := optionToList

/-- The projection `ℤ × ℕ → ℕ` as an algebra for the pointed right factor functor of the graph
factorization: the structure map `(z, n, m) ↦ (z, m)` solves the lifting problem `ε_f : L f ⟶ f`.
Setting: Riehl, Categorical homotopy theory, §12.4, p. 157, where algebras for a pointed
endofunctor are defined.
Catalogue: ht-def-algebra-for-a-pointed-endofunctor. -/
def sndAlgebra : graphFactorization.pointedR.Algebra where
  A := sndArrow
  a := Arrow.homMk (TypeCat.ofHom fun q : (ℤ × ℕ) × ℕ ↦ (q.1.1, q.2)) (𝟙 _) rfl
  unit := rfl

/-- The stage `(X₁, X₂)` of Kelly's construction of the free monad on the maybe functor:
`X₁ = Option`, `X₂` the coequalizer of `Option (some)` and `some_{Option}` on `Option²`.
The structure has no law of its own; the term is the stage produced by step, and its content is
the `optionStage_sigma_app` theorems below.
Riehl, Categorical homotopy theory, Digression 12.4.8, pp. 158–159: the iterative construction of
the free monad on a pointed endofunctor.
Catalogue: ht-con-iterative-construction-of-the-free-monad-on-a-pointed-endofu. -/
noncomputable def optionStage : FreeMonadStage optionPointed :=
  freeMonadStage optionPointed 1

/-- The inclusion `ℕ → ℤ` as a coalgebra for the copointed left factor functor of the graph
factorization: the structure map `(1, z ↦ (z.toNat, z))` solves `η_f : f ⟶ R f`.
Setting: Riehl, Categorical homotopy theory, §12.4, pp. 157–158, where algebras for a pointed
endofunctor and, dually, coalgebras for a copointed endofunctor are defined.
Catalogue: ht-def-coalgebra-for-a-pointed-endofunctor. -/
def inclCoalgebra : CopointedEndofunctor.Coalgebra graphFactorization.copointedL where
  A := inclArrow
  a := Arrow.homMk (𝟙 _) (TypeCat.ofHom fun z : ℤ ↦ (z.toNat, z)) (by
    ext n
    exact _root_.Prod.ext (Int.toNat_natCast n).symm rfl)
  counit := rfl

/-- An endomorphism of the `R`-algebra `ℤ × ℕ → ℕ` of the graph factorization: the square with
top `(z, n) ↦ (-z, 2n)` and bottom `m ↦ 2m`; it carries the algebra's lift `(z, n, m) ↦ (z, m)`
to itself.
Original citation: Riehl, Categorical Homotopy Theory, §12.4.
See more: Barthel, May, Riehl, Six model structures for DG-modules over DGAs, arXiv:1310.1159; the
compatibility condition used here for a map of `R`-algebras is the one for maps of monad algebras.
Catalogue: ht-def-algebra-for-a-pointed-endofunctor. -/
def sndAlgebraHom : PointedEndofunctor.Algebra.Hom sndAlgebra sndAlgebra where
  f := Arrow.homMk (TypeCat.ofHom fun p : ℤ × ℕ ↦ (-p.1, 2 * p.2))
    (TypeCat.ofHom fun m : ℕ ↦ 2 * m) rfl
  h := rfl

/-- The map of `R`-algebras `sndAlgebraHom` checked against the full name of its structure. -/
example : CategoryTheory.PointedEndofunctor.Algebra.Hom sndAlgebra sndAlgebra := sndAlgebraHom

/-- The clause `h` of `sndAlgebraHom` evaluated on top maps at one point (a computation, not a
theorem of the source); `t` is the top map of the structure map, the lift of Lemma 12.4.4:
`f ∘ t = t ∘ E(f)` at `((3, 1), 5)`, both sides `(-3, 10)`. -/
theorem sndAlgebraHom_lift_apply :
    (sndAlgebra.a.left ≫ sndAlgebraHom.f.left) (((3 : ℤ), (1 : ℕ)), (5 : ℕ)) = (-3, 10) ∧
      (graphFactorization.Z.map sndAlgebraHom.f ≫ sndAlgebra.a.left)
        (((3 : ℤ), (1 : ℕ)), (5 : ℕ)) = (-3, 10) :=
  ⟨rfl, rfl⟩

/-- The map `sndAlgebraHom` is not the identity of the algebra `ℤ × ℕ → ℕ`: on the base it sends
`1` to `2`. -/
theorem sndAlgebraHom_ne_id : sndAlgebraHom ≠ 𝟙 sndAlgebra := fun h ↦ by
  have := types_congr_hom (congrArg (fun g : sndAlgebra ⟶ sndAlgebra ↦ g.f.right) h) (1 : ℕ)
  exact (by decide : (2 : ℕ) ≠ 1) this

/-- The shear square `(z, n) ↦ (z + n, n)` over the identity of `ℕ`, a map of arrows from
`ℤ × ℕ → ℕ` to itself. -/
def shearSquare : sndArrow ⟶ sndArrow :=
  Arrow.homMk (TypeCat.ofHom fun p : ℤ × ℕ ↦ (p.1 + p.2, p.2)) (𝟙 _) rfl

/-- The shear square is a map of arrows but not a map of `R`-algebras from `ℤ × ℕ → ℕ` to itself:
at `((0, 1), 0)` the two sides give `(1, 0)` and `(0, 0)`. -/
theorem not_algebraHom_shearSquare :
    ¬ (graphFactorization.pointedR.map shearSquare ≫ sndAlgebra.a =
      sndAlgebra.a ≫ shearSquare) := fun h ↦ by
  have := types_congr_hom (congrArg CommaMorphism.left h) (((0 : ℤ), (1 : ℕ)), (0 : ℕ))
  exact (by decide : ((1 : ℤ), (0 : ℕ)) ≠ (0, 0)) this

/-- No map of `R`-algebras from `ℤ × ℕ → ℕ` to itself has the shear square as underlying map.
Catches an `Algebra.Hom` without its compatibility clause, for which every map of arrows would be
a map of algebras. -/
theorem not_exists_algebraHom_shearSquare :
    ¬ ∃ g : PointedEndofunctor.Algebra.Hom sndAlgebra sndAlgebra, g.f = shearSquare :=
  fun ⟨g, hg⟩ ↦ not_algebraHom_shearSquare (by rw [← hg]; exact g.h)

/-- The point of `graphR` at `ℤ × ℕ → ℕ`, as in (12.4.3): its top map is `(z, n) ↦ ((z, n), n)`
and its bottom map is the identity. -/
theorem graphR_eta_app_sndArrow :
    (∀ (z : ℤ) (n : ℕ), (graphR.η.app sndArrow).left (z, n) = ((z, n), n)) ∧
      (graphR.η.app sndArrow).right = 𝟙 _ :=
  ⟨fun _ _ ↦ rfl, rfl⟩

/-- The point of `graphR` at `ℤ × ℕ → ℕ` is not invertible: its top map misses `((0, 0), 1)`. -/
theorem not_isIso_graphR_eta_app : ¬ IsIso (graphR.η.app sndArrow) := fun _ ↦ by
  obtain ⟨x, hx⟩ := ((isIso_iff_bijective (graphR.η.app sndArrow).left).1 inferInstance).2
    (((0 : ℤ), (0 : ℕ)), (1 : ℕ))
  have h0 : x.2 = 0 := congrArg (fun p : (ℤ × ℕ) × ℕ ↦ p.1.2) hx
  have h1 : x.2 = 1 := congrArg (fun p : (ℤ × ℕ) × ℕ ↦ p.2) hx
  exact Nat.zero_ne_one (h0.symm.trans h1)

/-- The pointed endofunctor `graphR` is not well-pointed: at `ℤ × ℕ → ℕ` the maps `η_{R f}` and
`R η_f` send `((0, 0), 1)` to `(((0, 0), 1), 1)` and `(((0, 0), 0), 1)`. -/
theorem not_wellPointed_graphR : ¬ graphR.WellPointed := fun h ↦ by
  have := types_congr_hom (congrArg CommaMorphism.left (h sndArrow))
    (((0 : ℤ), (0 : ℕ)), (1 : ℕ))
  exact (by decide : ((((0 : ℤ), (0 : ℕ)), (1 : ℕ)), (1 : ℕ)) ≠ (((0, 0), 0), 1)) this

/-- The copoint of `graphL` at `ℕ → ℤ`, as in (12.4.3): its top map is the identity and its
bottom map is `(n, z) ↦ z`. -/
theorem graphL_eps_app_inclArrow :
    (graphL.ε.app inclArrow).left = 𝟙 _ ∧
      ∀ (n : ℕ) (z : ℤ), (graphL.ε.app inclArrow).right (n, z) = z :=
  ⟨rfl, fun _ _ ↦ rfl⟩

/-- The copoint of `graphL` at `ℕ → ℤ` is not invertible: its bottom map `(n, z) ↦ z` identifies
`(0, 5)` with `(1, 5)`. -/
theorem not_isIso_graphL_eps_app : ¬ IsIso (graphL.ε.app inclArrow) := fun _ ↦ by
  have hinj := ((isIso_iff_bijective (graphL.ε.app inclArrow).right).1 inferInstance).1
  exact Nat.zero_ne_one (congrArg _root_.Prod.fst
    (@hinj ((0 : ℕ), (5 : ℤ)) ((1 : ℕ), (5 : ℤ)) rfl))

/-- No map of pointed endofunctors `Option ⟶ List` sends every option to `[]`: the clause `comm`
at `ℕ` forces `some 0 ↦ [0]`. -/
theorem not_exists_hom_option_list_nil :
    ¬ ∃ g : PointedEndofunctor.Hom optionPointed listPointed, ∀ X o, g.τ.app X o = [] :=
  fun ⟨g, hg⟩ ↦ by
    have h : g.τ.app ℕ (some (0 : ℕ)) = [0] := types_congr_hom (g.comm ℕ) (0 : ℕ)
    exact List.cons_ne_nil 0 [] ((hg ℕ (some 0)).symm.trans h).symm

/-- `optionToList` is the only map of pointed endofunctors `Option ⟶ List`: the clause `comm`
fixes `some x ↦ [x]`, and naturality at the empty type fixes `none ↦ []`. -/
theorem eq_optionToList (g : PointedEndofunctor.Hom optionPointed listPointed) :
    g = optionToList := by
  apply PointedEndofunctor.Hom.ext
  ext X o
  cases o with
  | none =>
    have hE : ∀ l : List Empty, l = [] := fun l ↦ match l with
      | [] => rfl
      | e :: _ => e.elim
    have h : g.τ.app X none = List.map Empty.elim (g.τ.app Empty none) :=
      types_congr_hom (g.τ.naturality (TypeCat.ofHom (Empty.elim : Empty → X))) none
    exact h.trans (by rw [hE (g.τ.app Empty none)]; rfl)
  | some x => exact types_congr_hom (g.comm X) x

/-- A map of arrows `φ` from `ℤ × ℕ → ℕ` to itself is compatible with the structure map of
`sndAlgebra` exactly when the first coordinate of its top map does not depend on the second. -/
theorem algebraHom_sndAlgebra_iff (φ : sndArrow ⟶ sndArrow) :
    graphFactorization.pointedR.map φ ≫ sndAlgebra.a = sndAlgebra.a ≫ φ ↔
      ∀ (z : ℤ) (n m : ℕ), _root_.Prod.fst (φ.left (z, n)) = _root_.Prod.fst (φ.left (z, m)) := by
  constructor
  · intro h z n m
    have h' := types_congr_hom (congrArg CommaMorphism.left h) ((z, n), m)
    exact (congrArg _root_.Prod.fst h' :)
  · intro h
    apply Comma.hom_ext
    · ext ⟨⟨z, n⟩, m⟩
      exact _root_.Prod.ext (h z n m) (types_congr_hom (Arrow.w φ) (z, m)).symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The inclusion `ℕ → ℤ` carries no algebra for `graphR`: the unit law forces the bottom map to
be the identity, and then the square would send `(0, -1)` to a natural number cast to `-1`. -/
theorem not_exists_graphR_algebra_inclArrow :
    ¬ ∃ a : graphR.obj inclArrow ⟶ inclArrow, graphR.η.app inclArrow ≫ a = 𝟙 _ :=
  fun ⟨a, ha⟩ ↦ by
    have hr : a.right = 𝟙 _ :=
      (Category.id_comp _).symm.trans (congrArg CommaMorphism.right ha)
    have h : (Nat.cast (a.left ((0 : ℕ), (-1 : ℤ))) : ℤ) = -1 :=
      (types_congr_hom (Arrow.w a) ((0 : ℕ), (-1 : ℤ))).trans (by rw [hr]; rfl)
    omega

/-- The projection `ℤ × ℕ → ℕ` carries no coalgebra for `graphL`: the counit law forces the top
map to be the identity, and then the bottom map would send `0` to both `((0, 0), 0)` and
`((1, 0), 0)`. -/
theorem not_exists_graphL_coalgebra_sndArrow :
    ¬ ∃ a : sndArrow ⟶ graphL.obj sndArrow, a ≫ graphL.ε.app sndArrow = 𝟙 _ :=
  fun ⟨a, ha⟩ ↦ by
    have hl : a.left = 𝟙 _ :=
      (Category.comp_id _).symm.trans (congrArg CommaMorphism.left ha)
    have h0 := types_congr_hom (Arrow.w a) ((0 : ℤ), (0 : ℕ))
    have h1 := types_congr_hom (Arrow.w a) ((1 : ℤ), (0 : ℕ))
    rw [hl] at h0 h1
    have h : (((0 : ℤ), (0 : ℕ)), (0 : ℕ)) = (((1 : ℤ), (0 : ℕ)), (0 : ℕ)) := h0.trans h1.symm
    exact absurd h (by decide)

/-- Lemma 12.4.7 at `inclCoalgebra` against `sndAlgebra`: every square `(u, v)` from `ℕ → ℤ` to
`ℤ × ℕ → ℕ` has the lift `t ∘ E(u, v) ∘ s`, namely `z ↦ ((u z.toNat).1, v z)`. -/
theorem exists_liftStruct_inclCoalgebra_sndAlgebra (sq : inclArrow ⟶ sndArrow) :
    ∃ l : Arrow.LiftStruct sq,
      l.l = inclCoalgebra.a.right ≫ graphFactorization.Z.map sq ≫ sndAlgebra.a.left := by
  refine ⟨⟨inclCoalgebra.a.right ≫ graphFactorization.Z.map sq ≫ sndAlgebra.a.left, ?_, ?_⟩,
    rfl⟩
  · ext n
    show ((sq.left (Int.toNat (Nat.cast (R := ℤ) n))).1, sq.right (Nat.cast (R := ℤ) n)) =
      sq.left n
    rw [Int.toNat_natCast]
    exact _root_.Prod.ext rfl (types_congr_hom (Arrow.w sq) n).symm
  · ext z
    rfl

/-- Lemma 12.4.4 at `sndAlgebra`: the top map `(z, n, m) ↦ (z, m)` of its structure map solves
the lifting problem `ε_f : L f ⟶ f` at `ℤ × ℕ → ℕ`. -/
theorem exists_liftStruct_sndAlgebra :
    ∃ l : Arrow.LiftStruct (graphL.ε.app sndArrow), l.l = sndAlgebra.a.left :=
  ⟨⟨sndAlgebra.a.left, by ext x; rfl, by ext x; rfl⟩, rfl⟩

/-- The quotient map of `optionStage` at `ℕ` identifies `none` with `some none`. -/
theorem optionStage_sigma_app_none :
    optionStage.σ.app ℕ none = optionStage.σ.app ℕ (some none) :=
  types_congr_hom (freeMonadStage_one_coequalizes optionPointed ℕ) none

/-- The quotient map of `optionStage` at `ℕ` is not injective: the correction step is not
trivial at the maybe functor. -/
theorem not_injective_optionStage_sigma_app : ¬ Function.Injective (optionStage.σ.app ℕ) :=
  fun h ↦ Option.some_ne_none _ (h optionStage_sigma_app_none).symm

/-- The quotient map of `optionStage` at `ℕ` does not collapse: it keeps `some (some 0)` and
`some (some 1)` apart, since the join `Option (Option ℕ) → Option ℕ` factors through it. -/
theorem optionStage_sigma_app_ne :
    optionStage.σ.app ℕ (some (some (0 : ℕ))) ≠ optionStage.σ.app ℕ (some (some (1 : ℕ))) :=
  fun h ↦ by
    obtain ⟨D, hD⟩ : ∃ D : optionStage.G ⟶ optionPointed.toFunctor,
        optionStage.σ ≫ D = (ofTypeMonad Option).μ :=
      ⟨coequalizer.desc (ofTypeMonad Option).μ (by ext X o; cases o <;> rfl),
        coequalizer.π_desc _ _⟩
    have h0 := types_congr_hom (NatTrans.congr_app hD ℕ) (some (some (0 : ℕ)))
    have h1 := types_congr_hom (NatTrans.congr_app hD ℕ) (some (some (1 : ℕ)))
    have h01 : (some 0 : Option ℕ) = some 1 :=
      h0.symm.trans ((congrArg (fun y ↦ D.app ℕ y) h).trans h1)
    exact absurd h01 (by decide)

end CategoryTheory.PointedEndofunctor.Sanity

