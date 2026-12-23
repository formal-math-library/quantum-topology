import Canon.CategoryTheory.Enriched.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Monoidal.Types.Basic

universe v u

namespace CategoryTheory.ClosedSymmetricAgreement

open MonoidalCategory MonoidalClosed

section General

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [SymmetricCategory V]
  [MonoidalClosed V]

/-- Agreement: in a symmetric monoidal `V` with Mathlib's (left) closed structure, each functor
`- ⊗ v` has the right adjoint `ihom v = V(v, -)`, by an adjunction whose hom-bijection sends
`g : u ⊗ v ⟶ w` to the curry of `v ⊗ u ≅ u ⊗ v ⟶ w`.
Original citation: Riehl, Categorical Homotopy Theory, Definition 3.3.6.
See more: Hovey, Shipley, Smith, Symmetric spectra, arXiv:math/9801077, Definition 1.1.1.
Catalogue: ht-def-closed-symmetric-monoidal-category. -/
theorem exists_tensorRight_adjunction (v : V) :
    ∃ adj : tensorRight v ⊣ ihom v, ∀ (u w : V) (g : u ⊗ v ⟶ w),
      adj.homEquiv u w g = curry ((β_ v u).hom ≫ g) := by
  let iso : tensorLeft v ≅ tensorRight v :=
    NatIso.ofComponents (fun u => β_ v u) fun f =>
      BraidedCategory.braiding_naturality_right v f
  refine ⟨(ihom.adjunction v).ofNatIsoLeft iso, fun u w g => ?_⟩
  rw [Adjunction.homEquiv_ofNatIsoLeft_apply]
  rfl

/-- Agreement (the tensor-hom isomorphism): the map
`V(u ⊗ v, w) ⟶ V(u, V(v, w))`, `g ↦ curry (β ≫ g)`, is a bijection, natural in `u`
(precomposition), in `w` (postcomposition) and in `v` (contravariantly, through Mathlib's
`pre`, the action of the internal hom on maps in its first variable).
Original citation: Riehl, Categorical Homotopy Theory, Definition 3.3.6.
See more: Hovey, Shipley, Smith, Symmetric spectra, arXiv:math/9801077, Definition 1.1.1.
Catalogue: ht-def-closed-symmetric-monoidal-category. -/
theorem tensorHom_bijective_natural :
    (∀ u v w : V, Function.Bijective fun g : u ⊗ v ⟶ w => curry ((β_ v u).hom ≫ g)) ∧
    (∀ (u u' v w : V) (f : u' ⟶ u) (g : u ⊗ v ⟶ w),
      curry ((β_ v u').hom ≫ f ▷ v ≫ g) = f ≫ curry ((β_ v u).hom ≫ g)) ∧
    (∀ (u v w w' : V) (g : u ⊗ v ⟶ w) (h : w ⟶ w'),
      curry ((β_ v u).hom ≫ g ≫ h) = curry ((β_ v u).hom ≫ g) ≫ (ihom v).map h) ∧
    (∀ (u v v' w : V) (k : v' ⟶ v) (g : u ⊗ v ⟶ w),
      curry ((β_ v' u).hom ≫ u ◁ k ≫ g) = curry ((β_ v u).hom ≫ g) ≫ (pre k).app w) := by
  refine ⟨fun u v w => ⟨fun g g' h => ?_, fun h => ⟨(β_ u v).hom ≫ uncurry h, ?_⟩⟩,
    fun u u' v w f g => ?_, fun u v w w' g h => ?_, fun u v v' w k g => ?_⟩
  · have := congrArg ((β_ u v).hom ≫ ·) (curry_injective h)
    simpa using this
  · simp
  · rw [← curry_natural_left, ← BraidedCategory.braiding_naturality_right_assoc]
  · rw [← Category.assoc, curry_natural_right]
  · rw [curry_pre_app, ← BraidedCategory.braiding_naturality_left_assoc]

/-- Agreement: the internal homs assemble into a bifunctor in a unique way. For `k : v' ⟶ v`,
any family of maps `V(v, w) ⟶ V(v', w)` that makes that bijection natural in `v` is
Mathlib's `pre k` (the action of `internalHom` on `k`).
Original citation: Riehl, Categorical Homotopy Theory, Definition 3.3.6.
See more: Hovey, Shipley, Smith, Symmetric spectra, arXiv:math/9801077, Definition 1.1.1.
Catalogue: ht-def-closed-symmetric-monoidal-category. -/
theorem pre_unique {v v' : V} (k : v' ⟶ v) (φ : ∀ w : V, (ihom v).obj w ⟶ (ihom v').obj w)
    (hφ : ∀ (u w : V) (g : u ⊗ v ⟶ w),
      curry ((β_ v' u).hom ≫ u ◁ k ≫ g) = curry ((β_ v u).hom ≫ g) ≫ φ w)
    (w : V) : φ w = (pre k).app w := by
  have h₁ := hφ ((ihom v).obj w) w ((β_ _ v).hom ≫ (ihom.ev v).app w)
  have h₂ := tensorHom_bijective_natural.2.2.2 ((ihom v).obj w) v v' w k
    ((β_ _ v).hom ≫ (ihom.ev v).app w)
  rw [SymmetricCategory.symmetry_assoc, ← uncurry_id_eq_ev, curry_uncurry,
    Category.id_comp] at h₁ h₂
  exact h₁.symm.trans h₂

/-- Agreement (the composition law): Mathlib's composition
`V(u,v) ⊗ V(v,w) ⟶ V(u,w)` of the self-enrichment is the symmetry followed by the usual
composition `V(v,w) ⊗ V(u,v) ⟶ V(u,w)`, the map adjunct under `- ⊗ u ⊣ V(u, -)` to
`V(v,w) ⊗ V(u,v) ⊗ u ⟶ V(v,w) ⊗ v ⟶ w`, whose two arrows are the counits `β ≫ ev` of the
adjunctions `- ⊗ u ⊣ V(u, -)` and `- ⊗ v ⊣ V(v, -)`.
Original citation: Riehl, Categorical Homotopy Theory, Definition 3.3.6.
See more: Hovey, Shipley, Smith, Symmetric spectra, arXiv:math/9801077, Definition 1.1.1.
Catalogue: ht-def-closed-symmetric-monoidal-category. -/
theorem eComp_eq_braiding_comp (u v w : V) :
    eComp V u v w = (β_ _ _).hom ≫ curry ((β_ u _).hom ≫ (α_ _ _ _).hom ≫
      _ ◁ ((β_ _ u).hom ≫ (ihom.ev u).app v) ≫ (β_ _ v).hom ≫ (ihom.ev v).app w) := by
  have key : ∀ P Q : V, u ◁ (β_ P Q).hom ≫ (β_ u (Q ⊗ P)).hom ≫ (α_ Q P u).hom ≫
      Q ◁ (β_ P u).hom ≫ (β_ Q (u ⊗ P)).hom = (α_ u P Q).inv := fun P Q => by
    simp only [BraidedCategory.braiding_tensor_right_hom, Category.assoc]
    rw [SymmetricCategory.braiding_swap_eq_inv_braiding u P,
      SymmetricCategory.braiding_swap_eq_inv_braiding u Q,
      SymmetricCategory.braiding_swap_eq_inv_braiding P Q]
    simp
  rw [enrichedCategorySelf_comp, comp_eq, ← curry_natural_left]
  congr 1
  have hn := BraidedCategory.braiding_naturality_right_assoc ((ihom v).obj w)
    ((ihom.ev u).app v : u ⊗ (ihom u).obj v ⟶ v) ((ihom.ev v).app w)
  dsimp only [Functor.id_obj, Functor.comp_obj] at hn
  rw [compTranspose_eq, MonoidalCategory.whiskerLeft_comp_assoc, hn]
  erw [reassoc_of% (key ((ihom u).obj v) ((ihom v).obj w))]

/-- Agreement: Mathlib's identity `𝟙 ⟶ V(v, v)` of the self-enrichment is the usual one, the map
adjunct under `- ⊗ v ⊣ V(v, -)` to the unit isomorphism `𝟙 ⊗ v ≅ v`.
Original citation: Riehl, Categorical Homotopy Theory, Definition 3.3.6.
See more: Hovey, Shipley, Smith, Symmetric spectra, arXiv:math/9801077, Definition 1.1.1.
Catalogue: ht-def-closed-symmetric-monoidal-category. -/
theorem eId_eq_adjunct_leftUnitor (v : V) :
    eId V v = curry ((β_ v (𝟙_ V)).hom ≫ (λ_ v).hom) := by
  rw [enrichedCategorySelf_id, MonoidalClosed.id_eq, braiding_leftUnitor]

end General

section TypeTest

/-- Agreement (`Set`): Mathlib's monoidal structure on `Type u` is the cartesian one: the
unit is a point, the left unitor is the second projection, and the projections
`X ⊗ Y ⟶ X ⊗ * ≅ X` and `X ⊗ Y ⟶ * ⊗ Y ≅ Y` built from the unitors exhibit `X ⊗ Y` as the set
of pairs.
See more: Ours: check on `Type`; not claimed printed in Definition 3.3.6.
Catalogue: ht-def-closed-symmetric-monoidal-category. -/
theorem type_tensor_cartesian (X Y : Type u) :
    Nonempty (Unique (𝟙_ (Type u))) ∧
      (∀ (p : 𝟙_ (Type u)) (y : Y), (λ_ Y).hom ((p, y) : 𝟙_ (Type u) ⊗ Y) = y) ∧
      Function.Bijective fun p : X ⊗ Y =>
        ((X ◁ (↾fun _ => PUnit.unit : Y ⟶ 𝟙_ (Type u)) ≫ (ρ_ X).hom) p,
          ((↾fun _ => PUnit.unit : X ⟶ 𝟙_ (Type u)) ▷ Y ≫ (λ_ Y).hom) p) := by
  refine ⟨⟨inferInstanceAs (Unique PUnit)⟩, fun _ _ => rfl, fun p q h => ?_,
    fun z => ⟨(z.1, z.2), rfl⟩⟩
  simp only [types_comp_apply, Prod.mk.injEq] at h
  exact Prod.ext h.1 h.2

/-- Agreement: every braiding on Mathlib's monoidal structure of `Type u` is the
swap `(x, y) ↦ (y, x)`; in particular so is the symmetry that Mathlib finds on `Type u`.
See more: Ours: check on `Type`; not claimed printed in Definition 3.3.6.
Catalogue: ht-def-closed-symmetric-monoidal-category. -/
theorem type_braiding_eq_swap (B : BraidedCategory (Type u)) (X Y : Type u) (x : X) (y : Y) :
    (B.braiding X Y).hom ((x, y) : X ⊗ Y) = ((y, x) : Y ⊗ X) := by
  obtain rfl := Subsingleton.elim B BraidedCategory.ofCartesianMonoidalCategory
  rfl

/-- Agreement: the internal hom of `Type u`, read through Mathlib's evaluation
`X ⊗ V(X, Y) ⟶ Y`, is the set of all functions `X → Y`.
See more: Ours: check on `Type`; not claimed printed in Definition 3.3.6.
Catalogue: ht-def-closed-symmetric-monoidal-category. -/
theorem type_ihom_bijective_ev (X Y : Type u) :
    Function.Bijective fun φ : (ihom X).obj Y => fun x : X => (ihom.ev X).app Y (x, φ) :=
  ⟨fun _ _ h => ConcreteCategory.hom_ext _ _ fun x => congrFun h x,
    fun f => ⟨(↾f : X ⟶ Y), rfl⟩⟩

/-- Read through the evaluation, Mathlib's `curry` on `Type u` takes
its arguments in the order `curry f y x = f (x, y)`, and the source's bijection
`V(u × v, w) ≅ V(u, V(v, w))`, `g ↦ curry (β ≫ g)`, is currying `g ↦ fun a b => g (a, b)`.
See more: Ours: check on `Type`; not claimed printed in Definition 3.3.6.
Catalogue: ht-def-closed-symmetric-monoidal-category. -/
theorem type_curry_braiding (U W Z : Type u) (f : W ⊗ U ⟶ Z) (g : U ⊗ W ⟶ Z) (a : U)
    (b : W) :
    (ihom.ev W).app Z (b, curry f a) = f (b, a) ∧
      (ihom.ev W).app Z (b, curry ((β_ W U).hom ≫ g) a) = g (a, b) :=
  ⟨rfl, rfl⟩

/-- The composition of the self-enrichment of `Type u`, read through
the evaluation, is composition of functions, `(φ, ψ) ↦ ψ ∘ φ`, and the identity is `id`.
See more: Ours: check on `Type`; not claimed printed in Definition 3.3.6.
Catalogue: ht-def-closed-symmetric-monoidal-category. -/
theorem type_eComp_eId (X Y Z : Type u) (φ : (ihom X).obj Y) (ψ : (ihom Y).obj Z) (x : X) :
    (ihom.ev X).app Z (x, eComp (Type u) X Y Z (φ, ψ)) =
        (ihom.ev Y).app Z ((ihom.ev X).app Y (x, φ), ψ) ∧
      (ihom.ev X).app X (x, eId (Type u) X PUnit.unit) = x :=
  ⟨rfl, rfl⟩

end TypeTest

end CategoryTheory.ClosedSymmetricAgreement
