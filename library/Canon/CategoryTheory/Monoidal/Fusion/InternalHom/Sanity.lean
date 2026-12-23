import Canon.CategoryTheory.Monoidal.Fusion.InternalHom
import Canon.Lemmas.CategoryTheory.Bicategory.GaloisChainWhisker
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Tests for the internal endomorphism algebras of a 1-morphism

The file tests `rightInternalEnd f` and `leftInternalEnd f` (the source's `EndR(f)` and
`EndL(f)`) with their evaluations `rightInternalEnd.ev`, `leftInternalEnd.ev`, and the algebra
`Adjunction.monObjCompLeft` of an adjunction.  Composition is written in diagrammatic order, so
the source's `f^R ∘ f` is `f ≫ fR` and its `f ∘ f^L` is `fL ≫ f`.

* The evaluation `EndR(f) ≫ f ⟶ f` is universal among the 2-morphisms `a ≫ f ⟶ f`, and
  `f ≫ EndL(f) ⟶ f` among the 2-morphisms `f ≫ a ⟶ f`.
* The unit acts on `f` as the identity and the product as two evaluations, and the algebra
  structure is the only one with this property.  The object with its evaluation is determined
  up to a unique isomorphism, so the choice of the right adjoint functor does not matter.
* For an adjunction `f ⊣ fR`, `EndR(f)` is `f ≫ fR`: the evaluation is the counit, the unit is
  the unit of the adjunction and the product is the counit on the middle factor.  For `fL ⊣ f`,
  `EndL(f)` is `fL ≫ f` with the algebra structure `monObjCompLeft`, and the internal Hom
  functors are composition with the adjoint.
* `monObjCompLeft` has the unit of the adjunction as unit and the counit on the middle factor
  as product; in the bicategory of categories it is the monad of an adjunction of functors.
* On the ordered set `ℤ`, for the halving map `EndR` is `n ↦ 2 ⌊n / 2⌋ + 1` and `EndL` is the
  identity, and for the doubling map `EndR` is the identity and `EndL` is `n ↦ 2 ⌊(n + 1) / 2⌋`.
* Non-examples: the identity with the unitor is not `EndR` of the halving map, nor `EndL` of the
  doubling map; the composite in the other order of an adjunction need not carry an algebra
  structure; the constant map `0` of `ℕ` has no internal Hom functor on either side.
-/

namespace CategoryTheory.Bicategory.InternalHomSanity

open CategoryTheory Bicategory

open scoped MonObj

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {x y : B}

/-! ### The right internal endomorphism algebra -/

section RightEnd

variable (f : x ⟶ y) [(postcomp x f).IsLeftAdjoint]

/-- The universal property of the evaluation of `EndR(f)`: a 2-morphism `a ≫ f ⟶ f` is `g ▷ f`
followed by the evaluation, for exactly one 2-morphism `g : a ⟶ EndR(f)`. -/
theorem existsUnique_whiskerRight_comp_ev (a : x ⟶ x) (φ : a ≫ f ⟶ f) :
    ∃! g : a ⟶ (rightInternalEnd f).X, g ▷ f ≫ rightInternalEnd.ev f = φ := by
  let adj := CategoryTheory.Adjunction.ofIsLeftAdjoint (postcomp x f)
  refine ⟨adj.homEquiv a f φ, ?_, fun g hg => ?_⟩
  · exact (adj.homEquiv_counit (g := adj.homEquiv a f φ)).symm.trans
      ((adj.homEquiv a f).symm_apply_apply φ)
  · exact (adj.eq_homEquiv_apply φ g).2 ((adj.homEquiv_counit (g := g)).trans hg)

/-- Two 2-morphisms into `EndR(f)` with the same action on `f` are equal. -/
theorem hom_ext_of_whiskerRight_comp_ev {a : x ⟶ x} {g₁ g₂ : a ⟶ (rightInternalEnd f).X}
    (h : g₁ ▷ f ≫ rightInternalEnd.ev f = g₂ ▷ f ≫ rightInternalEnd.ev f) : g₁ = g₂ :=
  (existsUnique_whiskerRight_comp_ev f a _).unique h rfl

/-- The unit of `EndR(f)` acts on `f` as the identity. -/
theorem one_whiskerRight_comp_ev :
    η[(rightInternalEnd f).X] ▷ f ≫ rightInternalEnd.ev f = (λ_ f).hom := by
  let adj := CategoryTheory.Adjunction.ofIsLeftAdjoint (postcomp x f)
  exact (adj.homEquiv_counit (g := adj.homEquiv (𝟙 x) f (λ_ f).hom)).symm.trans
    ((adj.homEquiv (𝟙 x) f).symm_apply_apply _)

/-- The product of `EndR(f)` acts on `f` as two evaluations: `f` is a module over `EndR(f)`. -/
theorem mul_whiskerRight_comp_ev :
    μ[(rightInternalEnd f).X] ▷ f ≫ rightInternalEnd.ev f =
      (α_ (rightInternalEnd f).X (rightInternalEnd f).X f).hom ≫
        (rightInternalEnd f).X ◁ rightInternalEnd.ev f ≫ rightInternalEnd.ev f := by
  let adj := CategoryTheory.Adjunction.ofIsLeftAdjoint (postcomp x f)
  exact (adj.homEquiv_counit (g := adj.homEquiv _ f _)).symm.trans
    ((adj.homEquiv _ f).symm_apply_apply _)

/-- The algebra structure of `EndR(f)` is the only one whose product acts on `f` as two
evaluations. -/
theorem monObj_eq_of_mul_whiskerRight_comp_ev (m : MonObj (rightInternalEnd f).X)
    (hm : m.mul ▷ f ≫ rightInternalEnd.ev f =
      (α_ (rightInternalEnd f).X (rightInternalEnd f).X f).hom ≫
        (rightInternalEnd f).X ◁ rightInternalEnd.ev f ≫ rightInternalEnd.ev f) :
    m = (rightInternalEnd f).mon :=
  MonObj.ext _ _ (hom_ext_of_whiskerRight_comp_ev f (hm.trans (mul_whiskerRight_comp_ev f).symm))

/-- `EndR(f)` with its evaluation is determined up to a unique isomorphism by the universal
property, so the choice of a right adjoint of `g ↦ g ≫ f` does not matter: a 1-morphism `A`
with a 2-morphism `A ≫ f ⟶ f` through which every `a ≫ f ⟶ f` factors uniquely is isomorphic to
`EndR(f)`, by one isomorphism which respects the two evaluations. -/
theorem existsUnique_iso_of_universal (A : x ⟶ x) (act : A ≫ f ⟶ f)
    (h : ∀ (a : x ⟶ x) (φ : a ≫ f ⟶ f), ∃! g : a ⟶ A, g ▷ f ≫ act = φ) :
    ∃! e : A ≅ (rightInternalEnd f).X, e.hom ▷ f ≫ rightInternalEnd.ev f = act :=
  existsUnique_iso_of_universal_whiskerRight act (rightInternalEnd.ev f) h
    (existsUnique_whiskerRight_comp_ev f)

variable {f} in
/-- The source's description of `EndR(f)` for a 1-morphism `f` with a right adjoint `fR`: it is
`f ≫ fR` (the source's `f^R ∘ f`), its evaluation is the counit, its unit is the unit of the
adjunction, and its product is the counit applied to the middle factor of
`f ≫ (fR ≫ f) ≫ fR`. -/
theorem exists_iso_comp_rightAdjoint {fR : y ⟶ x} (adj : f ⊣ fR) :
    ∃ e : (rightInternalEnd f).X ≅ f ≫ fR,
      e.hom ▷ f ≫ (α_ f fR f).hom ≫ f ◁ adj.counit ≫ (ρ_ f).hom = rightInternalEnd.ev f ∧
      η[(rightInternalEnd f).X] ≫ e.hom = adj.unit ∧
      μ[(rightInternalEnd f).X] ≫ e.hom =
        (e.hom ▷ (rightInternalEnd f).X ≫ (f ≫ fR) ◁ e.hom) ≫ (α_ f fR (f ≫ fR)).hom ≫
          f ◁ (α_ fR f fR).inv ≫ f ◁ adj.counit ▷ fR ≫ f ◁ (λ_ fR).hom := by
  obtain ⟨e, he, -⟩ := existsUnique_iso_of_universal_whiskerRight (rightInternalEnd.ev f)
    ((α_ f fR f).hom ≫ f ◁ adj.counit ≫ (ρ_ f).hom) (existsUnique_whiskerRight_comp_ev f)
    (fun a φ => adj.existsUnique_whiskerRight_comp_counit φ)
  exact ⟨e, he, adj.comp_eq_unit_of_whiskerRight e.hom he (one_whiskerRight_comp_ev f),
    adj.comp_eq_counit_middle_of_whiskerRight e.hom he (mul_whiskerRight_comp_ev f)⟩

end RightEnd

/-- Given a right adjoint of `f`, the right internal Hom functors exist: composing on the right
with `f` is a left adjoint functor, for every source object `z`. -/
theorem isLeftAdjoint_postcomp_of_adjunction {f : x ⟶ y} {fR : y ⟶ x} (adj : f ⊣ fR) (z : B) :
    (postcomp z f).IsLeftAdjoint :=
  (adj.postcompAdj z).isLeftAdjoint

/-- A 1-morphism with a right adjoint `fR` has an `EndR`, with no further hypothesis: there is an
internal endomorphism algebra, and its underlying 1-morphism is `f ≫ fR`. -/
theorem exists_rightInternalEnd_of_adjunction {f : x ⟶ y} {fR : y ⟶ x} (adj : f ⊣ fR) :
    ∃ h : (postcomp x f).IsLeftAdjoint,
      Nonempty ((@rightInternalEnd _ _ _ _ f h).X ≅ f ≫ fR) := by
  have := isLeftAdjoint_postcomp_of_adjunction adj x
  obtain ⟨e, -⟩ := exists_iso_comp_rightAdjoint adj
  exact ⟨inferInstance, ⟨e⟩⟩

/-- The right internal Hom functor of a 1-morphism with a right adjoint `fR` is composition
with `fR`, naturally: the source's `Hom^R(f, g) ≅ f^R ∘ g`. -/
theorem nonempty_rightInternalHom_iso {f : x ⟶ y} {fR : y ⟶ x} (adj : f ⊣ fR) (z : B)
    [(postcomp z f).IsLeftAdjoint] : Nonempty (rightInternalHom f z ≅ postcomp z fR) :=
  ⟨(CategoryTheory.Adjunction.ofIsLeftAdjoint (postcomp z f)).rightAdjointUniq
    (adj.postcompAdj z)⟩

/-! ### The left internal endomorphism algebra -/

section LeftEnd

variable (f : x ⟶ y) [(precomp y f).IsLeftAdjoint]

/-- The universal property of the evaluation of `EndL(f)`: a 2-morphism `f ≫ a ⟶ f` is `f ◁ g`
followed by the evaluation, for exactly one 2-morphism `g : a ⟶ EndL(f)`. -/
theorem existsUnique_whiskerLeft_comp_ev (a : y ⟶ y) (φ : f ≫ a ⟶ f) :
    ∃! g : a ⟶ (leftInternalEnd f).X, f ◁ g ≫ leftInternalEnd.ev f = φ := by
  let adj := CategoryTheory.Adjunction.ofIsLeftAdjoint (precomp y f)
  refine ⟨adj.homEquiv a f φ, ?_, fun g hg => ?_⟩
  · exact (adj.homEquiv_counit (g := adj.homEquiv a f φ)).symm.trans
      ((adj.homEquiv a f).symm_apply_apply φ)
  · exact (adj.eq_homEquiv_apply φ g).2 ((adj.homEquiv_counit (g := g)).trans hg)

/-- Two 2-morphisms into `EndL(f)` with the same action on `f` are equal. -/
theorem hom_ext_of_whiskerLeft_comp_ev {a : y ⟶ y} {g₁ g₂ : a ⟶ (leftInternalEnd f).X}
    (h : f ◁ g₁ ≫ leftInternalEnd.ev f = f ◁ g₂ ≫ leftInternalEnd.ev f) : g₁ = g₂ :=
  (existsUnique_whiskerLeft_comp_ev f a _).unique h rfl

/-- The unit of `EndL(f)` acts on `f` as the identity. -/
theorem whiskerLeft_one_comp_ev :
    f ◁ η[(leftInternalEnd f).X] ≫ leftInternalEnd.ev f = (ρ_ f).hom := by
  let adj := CategoryTheory.Adjunction.ofIsLeftAdjoint (precomp y f)
  exact (adj.homEquiv_counit (g := adj.homEquiv (𝟙 y) f (ρ_ f).hom)).symm.trans
    ((adj.homEquiv (𝟙 y) f).symm_apply_apply _)

/-- The product of `EndL(f)` acts on `f` as two evaluations. -/
theorem whiskerLeft_mul_comp_ev :
    f ◁ μ[(leftInternalEnd f).X] ≫ leftInternalEnd.ev f =
      (α_ f (leftInternalEnd f).X (leftInternalEnd f).X).inv ≫
        leftInternalEnd.ev f ▷ (leftInternalEnd f).X ≫ leftInternalEnd.ev f := by
  let adj := CategoryTheory.Adjunction.ofIsLeftAdjoint (precomp y f)
  exact (adj.homEquiv_counit (g := adj.homEquiv _ f _)).symm.trans
    ((adj.homEquiv _ f).symm_apply_apply _)

/-- The algebra structure of `EndL(f)` is the only one whose product acts on `f` as two
evaluations. -/
theorem monObj_eq_of_whiskerLeft_mul_comp_ev (m : MonObj (leftInternalEnd f).X)
    (hm : f ◁ m.mul ≫ leftInternalEnd.ev f =
      (α_ f (leftInternalEnd f).X (leftInternalEnd f).X).inv ≫
        leftInternalEnd.ev f ▷ (leftInternalEnd f).X ≫ leftInternalEnd.ev f) :
    m = (leftInternalEnd f).mon :=
  MonObj.ext _ _ (hom_ext_of_whiskerLeft_comp_ev f (hm.trans (whiskerLeft_mul_comp_ev f).symm))

/-- `EndL(f)` with its evaluation is determined up to a unique isomorphism by the universal
property, so the choice of a right adjoint of `h ↦ f ≫ h` does not matter. -/
theorem existsUnique_iso_of_universal_left (A : y ⟶ y) (act : f ≫ A ⟶ f)
    (h : ∀ (a : y ⟶ y) (φ : f ≫ a ⟶ f), ∃! g : a ⟶ A, f ◁ g ≫ act = φ) :
    ∃! e : A ≅ (leftInternalEnd f).X, f ◁ e.hom ≫ leftInternalEnd.ev f = act :=
  existsUnique_iso_of_universal_whiskerLeft act (leftInternalEnd.ev f) h
    (existsUnique_whiskerLeft_comp_ev f)

variable {f} in
/-- The source's description of `EndL(f)` for a 1-morphism `f` with a left adjoint `fL`: it is
`fL ≫ f` (the source's `f ∘ f^L`) with the algebra structure `monObjCompLeft` of the
adjunction, and its evaluation is the counit. -/
theorem exists_iso_leftAdjoint_comp {fL : y ⟶ x} (adj : fL ⊣ f) :
    ∃ e : (leftInternalEnd f).X ≅ fL ≫ f,
      f ◁ e.hom ≫ (α_ f fL f).inv ≫ adj.counit ▷ f ≫ (λ_ f).hom = leftInternalEnd.ev f ∧
      η[(leftInternalEnd f).X] ≫ e.hom = adj.monObjCompLeft.one ∧
      μ[(leftInternalEnd f).X] ≫ e.hom =
        (e.hom ▷ (leftInternalEnd f).X ≫ (fL ≫ f) ◁ e.hom) ≫ adj.monObjCompLeft.mul := by
  obtain ⟨e, he, -⟩ := existsUnique_iso_of_universal_whiskerLeft (leftInternalEnd.ev f)
    ((α_ f fL f).inv ≫ adj.counit ▷ f ≫ (λ_ f).hom) (existsUnique_whiskerLeft_comp_ev f)
    (fun a φ => adj.existsUnique_whiskerLeft_comp_counit φ)
  exact ⟨e, he, adj.comp_eq_unit_of_whiskerLeft e.hom he (whiskerLeft_one_comp_ev f),
    adj.comp_eq_counit_middle_of_whiskerLeft e.hom he (whiskerLeft_mul_comp_ev f)⟩

end LeftEnd

/-- Given a left adjoint of `f`, the left internal Hom functors exist: composing on the left
with `f` is a left adjoint functor, for every target object `w`. -/
theorem isLeftAdjoint_precomp_of_adjunction {f : x ⟶ y} {fL : y ⟶ x} (adj : fL ⊣ f) (w : B) :
    (precomp w f).IsLeftAdjoint :=
  (adj.precompAdj w).isLeftAdjoint

/-- A 1-morphism with a left adjoint `fL` has an `EndL`, with no further hypothesis: there is an
internal endomorphism algebra, and its underlying 1-morphism is `fL ≫ f`. -/
theorem exists_leftInternalEnd_of_adjunction {f : x ⟶ y} {fL : y ⟶ x} (adj : fL ⊣ f) :
    ∃ h : (precomp y f).IsLeftAdjoint,
      Nonempty ((@leftInternalEnd _ _ _ _ f h).X ≅ fL ≫ f) := by
  have := (adj.precompAdj y).isLeftAdjoint
  obtain ⟨e, -⟩ := exists_iso_leftAdjoint_comp adj
  exact ⟨inferInstance, ⟨e⟩⟩

/-- The left internal Hom functor of a 1-morphism with a left adjoint `fL` is composition with
`fL`, naturally: the source's `Hom^L(f, h) ≅ h ∘ f^L`. -/
theorem nonempty_leftInternalHom_iso {f : x ⟶ y} {fL : y ⟶ x} (adj : fL ⊣ f) (w : B)
    [(precomp w f).IsLeftAdjoint] : Nonempty (leftInternalHom f w ≅ precomp w fL) :=
  ⟨(CategoryTheory.Adjunction.ofIsLeftAdjoint (precomp w f)).rightAdjointUniq
    (adj.precompAdj w)⟩

/-! ### The algebra of an adjunction -/

/-- The algebra structure on `fL ≫ f` of an adjunction `fL ⊣ f`: its unit is the unit of the
adjunction, and its product is the counit `f ≫ fL ⟶ 𝟙` applied to the middle factor, here
written as the action `(fL ≫ f) ≫ fL ⟶ fL` of the counit on `fL`, whiskered by `f`. -/
theorem monObjCompLeft_one_mul {f : x ⟶ y} {fL : y ⟶ x} (adj : fL ⊣ f) :
    adj.monObjCompLeft.one = adj.unit ∧
      adj.monObjCompLeft.mul =
        (α_ (fL ≫ f) fL f).inv ≫ ((α_ fL f fL).hom ≫ fL ◁ adj.counit ≫ (ρ_ fL).hom) ▷ f := by
  refine ⟨rfl, ?_⟩
  change (α_ fL f (fL ≫ f)).hom ≫ fL ◁ (α_ f fL f).inv ≫ fL ◁ adj.counit ▷ f ≫
    fL ◁ (λ_ f).hom = _
  bicategory

/-! ### In the bicategory of categories: the monad of an adjunction -/

section Cat

universe v₁ u₁

variable {C D : Type u₁} [Category.{v₁} C] [Category.{v₁} D] {F : C ⥤ D} {G : D ⥤ C}

/-- In the bicategory of categories the algebra of an adjunction `F ⊣ G` of functors is the
monad `G ∘ F`: the unit at `X` is the unit `X ⟶ G (F X)` of the adjunction, and the product at
`X` is `G (ε) : G (F (G (F X))) ⟶ G (F X)`, for the counit `ε` at `F X`. -/
theorem cat_monObjCompLeft_app (adj : F ⊣ G) (X : C) :
    adj.toCat.monObjCompLeft.one.toNatTrans.app X = adj.unit.app X ∧
      adj.toCat.monObjCompLeft.mul.toNatTrans.app X = G.map (adj.counit.app (F.obj X)) := by
  refine ⟨rfl, ?_⟩
  change 𝟙 (G.obj (F.obj (G.obj (F.obj X)))) ≫ 𝟙 (G.obj (F.obj (G.obj (F.obj X)))) ≫
    G.map (adj.counit.app (F.obj X)) ≫ 𝟙 (G.obj (F.obj X)) = _
  simp

/-- A value in a category that is not thin: for the adjunction of the product with `Bool` and
the maps out of `Bool`, the product of the algebra runs the two state changes one after the
other. -/
theorem monObjCompLeft_state_mul_apply (X : Type) :
    (Types.tensorProductAdjunction Bool).toCat.monObjCompLeft.mul.toNatTrans.app X =
      (coyoneda.obj (Opposite.op Bool)).map
        (↾fun p : MonoidalCategory.tensorObj Bool (Bool ⟶ MonoidalCategory.tensorObj Bool X) =>
          p.2 p.1) := by
  rw [(cat_monObjCompLeft_app (Types.tensorProductAdjunction Bool) X).2]
  rfl

end Cat

/-! ### Halving and doubling the integers -/

/-- For the halving map `n ↦ ⌊n / 2⌋` of the ordered set `ℤ`, whose right adjoint is
`n ↦ 2 n + 1`, the 1-cell `EndR` is `n ↦ 2 ⌊n / 2⌋ + 1`. -/
theorem objMap_rightInternalEnd_intHalf (n : ℤ) :
    Cat.objMap (rightInternalEnd (Cat.intHalf 0)).X n = 2 * (n / 2) + 1 := by
  obtain ⟨e, -⟩ := exists_iso_comp_rightAdjoint (Cat.intHalfAdjunction 0)
  have h : Cat.objMap (Cat.intHalf 0 ≫ Cat.intDouble (0 + 1)) n = 2 * ((n - 0) / 2) + (0 + 1) :=
    rfl
  rw [Cat.objMap_eq_of_iso e n, h]
  omega

/-- For the halving map of `ℤ`, whose left adjoint is `n ↦ 2 n`, the 1-cell `EndL` is the
identity. -/
theorem objMap_leftInternalEnd_intHalf (n : ℤ) :
    Cat.objMap (leftInternalEnd (Cat.intHalf 0)).X n = n := by
  obtain ⟨e, -⟩ := exists_iso_leftAdjoint_comp (Cat.intDoubleAdjunction 0)
  have h : Cat.objMap (Cat.intDouble 0 ≫ Cat.intHalf 0) n = (2 * n + 0 - 0) / 2 := rfl
  rw [Cat.objMap_eq_of_iso e n, h]
  omega

/-- For the doubling map `n ↦ 2 n` of `ℤ`, whose right adjoint is the halving map, the 1-cell
`EndR` is the identity. -/
theorem objMap_rightInternalEnd_intDouble (n : ℤ) :
    Cat.objMap (rightInternalEnd (Cat.intDouble 0)).X n = n := by
  obtain ⟨e, -⟩ := exists_iso_comp_rightAdjoint (Cat.intDoubleAdjunction 0)
  have h : Cat.objMap (Cat.intDouble 0 ≫ Cat.intHalf 0) n = (2 * n + 0 - 0) / 2 := rfl
  rw [Cat.objMap_eq_of_iso e n, h]
  omega

/-- For the doubling map of `ℤ`, whose left adjoint is `n ↦ ⌊(n + 1) / 2⌋`, the 1-cell `EndL`
is `n ↦ 2 ⌊(n + 1) / 2⌋`. -/
theorem objMap_leftInternalEnd_intDouble (n : ℤ) :
    Cat.objMap (leftInternalEnd (Cat.intDouble 0)).X n = 2 * ((n + 1) / 2) := by
  obtain ⟨e, -⟩ := exists_iso_leftAdjoint_comp (Cat.intHalfPredAdjunction 0)
  have h : Cat.objMap (Cat.intHalf (0 - 1) ≫ Cat.intDouble 0) n = 2 * ((n - (0 - 1)) / 2) + 0 :=
    rfl
  rw [Cat.objMap_eq_of_iso e n, h]
  omega

/-- The identity 1-cell with the unitor is not an internal endomorphism object of the halving
map: it is not `EndR` with its evaluation. -/
theorem not_exists_iso_id_rightInternalEnd_intHalf :
    ¬ ∃ e : 𝟙 (Cat.of ℤ) ≅ (rightInternalEnd (Cat.intHalf 0)).X,
      e.hom ▷ Cat.intHalf 0 ≫ rightInternalEnd.ev (Cat.intHalf 0) = (λ_ (Cat.intHalf 0)).hom := by
  rintro ⟨e, -⟩
  have h := Cat.objMap_eq_of_iso e 0
  rw [objMap_rightInternalEnd_intHalf] at h
  exact absurd h (by decide)

/-- The identity 1-cell with the unitor is not an internal endomorphism object of the doubling
map on the left: it is not `EndL` with its evaluation. -/
theorem not_exists_iso_id_leftInternalEnd_intDouble :
    ¬ ∃ e : 𝟙 (Cat.of ℤ) ≅ (leftInternalEnd (Cat.intDouble 0)).X,
      Cat.intDouble 0 ◁ e.hom ≫ leftInternalEnd.ev (Cat.intDouble 0) =
        (ρ_ (Cat.intDouble 0)).hom := by
  rintro ⟨e, -⟩
  have h := Cat.objMap_eq_of_iso e 1
  rw [objMap_leftInternalEnd_intDouble] at h
  exact absurd h (by decide)

/-- For an adjunction `fL ⊣ f` the composite in the other order need not be an algebra: for
`n ↦ 2 n` and the halving map it is `n ↦ 2 ⌊n / 2⌋`, which has no unit. -/
theorem isEmpty_monObj_intHalf_comp_intDouble :
    IsEmpty (MonObj (Cat.intHalf 0 ≫ Cat.intDouble 0)) := by
  refine ⟨fun m => ?_⟩
  have h : (1 : ℤ) ≤ 2 * ((1 - 0) / 2) + 0 := Cat.objMap_le_of_hom₂ m.one 1
  exact absurd h (by decide)

/-! ### 1-cells without internal Hom functors -/

/-- The constant map `0` of the ordered set `ℕ` has no right internal Hom functor: composing
on the right with it is not a left adjoint, so it has no `EndR`. -/
theorem not_isLeftAdjoint_postcomp_natConst :
    ¬ (postcomp (Cat.of ℕ) (Cat.natConst 0)).IsLeftAdjoint := by
  intro _
  let adj := CategoryTheory.Adjunction.ofIsLeftAdjoint (postcomp (Cat.of ℕ) (Cat.natConst 0))
  let R : Cat.of ℕ ⟶ Cat.of ℕ :=
    (postcomp (Cat.of ℕ) (Cat.natConst 0)).rightAdjoint.obj (Cat.natConst 0)
  let g : Cat.of ℕ ⟶ Cat.of ℕ := Cat.natConst (Cat.objMap R 0 + 1)
  let φ : g ≫ Cat.natConst 0 ⟶ Cat.natConst 0 := Cat.hom₂OfLE fun _ => le_rfl
  have h : Cat.objMap R 0 + 1 ≤ Cat.objMap R 0 :=
    Cat.objMap_le_of_hom₂ (adj.homEquiv g (Cat.natConst 0) φ) 0
  omega

/-- The constant map `0` of the ordered set `ℕ` has no left internal Hom functor: composing on
the left with it is not a left adjoint, so it has no `EndL`. -/
theorem not_isLeftAdjoint_precomp_natConst :
    ¬ (precomp (Cat.of ℕ) (Cat.natConst 0)).IsLeftAdjoint := by
  intro _
  let adj := CategoryTheory.Adjunction.ofIsLeftAdjoint (precomp (Cat.of ℕ) (Cat.natConst 0))
  let R : Cat.of ℕ ⟶ Cat.of ℕ :=
    (precomp (Cat.of ℕ) (Cat.natConst 0)).rightAdjoint.obj (Cat.natConst 0)
  let g : Cat.of ℕ ⟶ Cat.of ℕ := Cat.natStep (Cat.objMap R 1 + 1)
  let φ : Cat.natConst 0 ≫ g ⟶ Cat.natConst 0 := Cat.hom₂OfLE fun _ => le_rfl
  have h : Cat.objMap R 1 + 1 ≤ Cat.objMap R 1 :=
    Cat.objMap_le_of_hom₂ (adj.homEquiv g (Cat.natConst 0) φ) 1
  omega

end CategoryTheory.Bicategory.InternalHomSanity
