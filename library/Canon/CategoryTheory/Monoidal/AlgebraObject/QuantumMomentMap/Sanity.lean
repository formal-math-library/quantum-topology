import Canon.CategoryTheory.Monoidal.AlgebraObject.QuantumMomentMap
import Canon.CategoryTheory.Monoidal.AlgebraObject.CoendAlgebra.Sanity
import Canon.Lemmas.CoendAlgebra.CrossedCharacter
import Canon.Lemmas.CoendAlgebra.CrossedMoment
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction

/-!
# Tests for quantum moment maps

* In a rigid category `F` is `T (T^R 1)` on the presheaves on pairs, and a moment map is an
  algebra map with central adjunct there.
* All vector spaces, a free cocompletion: exactly one moment map to every algebra.
* The definition through the adjunction: maps out of `F` are the natural maps of elements
  `T^R 1 ⟶ T^R Z`, and a map of algebras is a moment map exactly when that map is central.
* The whole-object equation: in a closed category a map satisfies the component equations exactly
  when it satisfies the equation with any map `τ : A ⊗ F ⟶ F ⊗ A` that is the field goal on
  components.
* In a symmetric category the field goal is the braiding, so the condition is that the map be
  central; every algebra map to `A` that factors through the unit of `A` is then a moment map.
* Every algebra map to the unit algebra is a moment map.
* Vector spaces: for every algebra the unique algebra map `F = k ⟶ A` is a moment map.
* Crossed sets, a braided category that is not symmetric: the identity of `F` is a moment map for
  every group, the counit followed by the unit is an algebra map that is not one for `S₃`, and
  the empty relation satisfies the moment equation without being one.
-/

namespace QuantumMomentMapSanity

universe v u

open CategoryTheory MonoidalCategory BraidedCategory MonObj CrossedRel

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  (F : CoendAlgebra C) {A : C} [MonObj A] (μA : F.X ⟶ A)

/-- The equation of a moment map with a map on the whole of `A ⊗ F`. -/
theorem isQuantumMomentMap_iff_of_closed [MonoidalClosed C] (τ : A ⊗ F.X ⟶ F.X ⊗ A)
    (hτ : ∀ (X : C) [HasRightDual X], A ◁ F.ι X ≫ τ = fieldGoal A X ≫ F.ι X ▷ A) :
    F.IsQuantumMomentMap μA ↔ F.one ≫ μA = η[A] ∧ F.mul ≫ μA = (μA ⊗ₘ μA) ≫ μ[A] ∧
      A ◁ μA ≫ μ[A] = τ ≫ μA ▷ A ≫ μ[A] := by
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => ?_, fun h X _ => ?_⟩
  · apply MonoidalClosed.curry_injective
    refine CoendAlgebraSanity.hom_ext F fun X _ => ?_
    rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left]
    congr 1
    rw [← whiskerLeft_comp_assoc, h X, reassoc_of% hτ X, comp_whiskerRight_assoc]
  · rw [whiskerLeft_comp_assoc, h, reassoc_of% hτ X, comp_whiskerRight_assoc]

/-- Every algebra map to the unit algebra is a moment map. -/
theorem isQuantumMomentMap_unit (c : F.X ⟶ 𝟙_ C) (h₁ : F.one ≫ c = 𝟙 _)
    (h₂ : F.mul ≫ c = (c ⊗ₘ c) ≫ (λ_ (𝟙_ C)).hom) : F.IsQuantumMomentMap c := by
  refine ⟨h₁, h₂, fun X _ => ?_⟩
  change 𝟙_ C ◁ (F.ι X ≫ c) ≫ (λ_ _).hom = fieldGoal (𝟙_ C) X ≫ _ ≫ (λ_ _).hom
  rw [leftUnitor_naturality, unitors_equal, rightUnitor_naturality, fieldGoal,
    braiding_tensorUnit_left, braiding_inv_tensorUnit_right]
  monoidal

end General

section Adjunct

/-! The functor `T : a ⊠ b ↦ a ⊗ b` has right adjoint `T^R Z = ((a, b) ↦ Hom(a ⊗ b, Z))`.  An
algebra structure on `Z` multiplies two such elements through `T`, monoidal by `tensorμ`, and the
braiding of the pairs is that of the category in the first slot and its inverse in the second. -/

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  (F : CoendAlgebra C)

omit [BraidedCategory C] in
/-- An element of `T^R 1` at `(c, d)`, for dualisable `d`, is a map `c ⟶ d*` followed by the
evaluation, in one way only. -/
theorem existsUnique_transpose {c : C} (d : C) [HasRightDual d] (ψ : c ⊗ d ⟶ 𝟙_ C) :
    ∃! k : c ⟶ (dᘁ : C), k ▷ d ≫ ε_ d (dᘁ : C) = ψ := by
  let e := tensorRightHomEquiv c d (dᘁ : C) (𝟙_ C)
  have key : ∀ k : c ⟶ (dᘁ : C), e.symm (k ≫ (λ_ _).inv) = k ▷ d ≫ ε_ d (dᘁ : C) := fun k => by
    change (k ≫ (λ_ _).inv) ▷ d ≫ (α_ _ _ _).hom ≫ 𝟙_ C ◁ ε_ d (dᘁ : C) ≫ (ρ_ _).hom = _
    rw [← unitors_equal, leftUnitor_naturality]
    simp
  refine ⟨e ψ ≫ (λ_ _).hom, ?_, fun k hk => ?_⟩
  · simpa using (key (e ψ ≫ (λ_ _).hom)).symm
  · rw [← hk, ← key, Equiv.apply_symm_apply, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- A family of maps from the elements of `T^R 1` to the elements of `T^R Z`, natural in both
slots. -/
def IsNaturalElementMap {Z : C}
    (t : ∀ (c d : C) [HasRightDual d], (c ⊗ d ⟶ 𝟙_ C) → (c ⊗ d ⟶ Z)) : Prop :=
  (∀ {c c' : C} (d : C) [HasRightDual d] (f : c ⟶ c') (ψ : c' ⊗ d ⟶ 𝟙_ C),
    t c d (f ▷ d ≫ ψ) = f ▷ d ≫ t c' d ψ) ∧
  ∀ (c : C) {d d' : C} [HasRightDual d] [HasRightDual d'] (g : d ⟶ d') (ψ : c ⊗ d' ⟶ 𝟙_ C),
    t c d (c ◁ g ≫ ψ) = c ◁ g ≫ t c d' ψ

/-- The family `t` is the adjunct of `f : F ⟶ Z`: it has the value `ι ≫ f` on every evaluation. -/
def IsAdjunct {Z : C} (f : F.X ⟶ Z)
    (t : ∀ (c d : C) [HasRightDual d], (c ⊗ d ⟶ 𝟙_ C) → (c ⊗ d ⟶ Z)) : Prop :=
  IsNaturalElementMap t ∧
    ∀ (X : C) [HasRightDual X], t (Xᘁ : C) X (ε_ X (Xᘁ : C)) = F.ι X ≫ f

theorem IsAdjunct.apply {Z : C} {f : F.X ⟶ Z}
    {t : ∀ (c d : C) [HasRightDual d], (c ⊗ d ⟶ 𝟙_ C) → (c ⊗ d ⟶ Z)} (h : IsAdjunct F f t)
    {c : C} (d : C) [HasRightDual d] (k : c ⟶ (dᘁ : C)) :
    t c d (k ▷ d ≫ ε_ d (dᘁ : C)) = k ▷ d ≫ F.ι d ≫ f := by
  rw [h.1.1 d k, h.2 d]

/-- Every map out of `F` has exactly one adjunct on elements. -/
theorem existsUnique_adjunct {Z : C} (f : F.X ⟶ Z) : ∃! t, IsAdjunct F f t := by
  have hk := fun (c d : C) [HasRightDual d] (ψ : c ⊗ d ⟶ 𝟙_ C) => existsUnique_transpose d ψ
  let t : ∀ (c d : C) [HasRightDual d], (c ⊗ d ⟶ 𝟙_ C) → (c ⊗ d ⟶ Z) :=
    fun c d _ ψ => (hk c d ψ).choose ▷ d ≫ F.ι d ≫ f
  have eval : ∀ (c d : C) [HasRightDual d] (k : c ⟶ (dᘁ : C)),
      t c d (k ▷ d ≫ ε_ d (dᘁ : C)) = k ▷ d ≫ F.ι d ≫ f := fun c d _ k => by
    obtain ⟨k', -, hu⟩ := hk c d (k ▷ d ≫ ε_ d (dᘁ : C))
    have e₁ := hu _ (hk c d (k ▷ d ≫ ε_ d (dᘁ : C))).choose_spec.1
    have e₂ := hu k rfl
    exact congrArg (fun q => q ▷ d ≫ F.ι d ≫ f) (e₁.trans e₂.symm)
  refine ⟨t, ⟨⟨fun {c c'} d _ g ψ => ?_, fun c {d d'} _ _ g ψ => ?_⟩, fun X _ => ?_⟩,
    fun t' h => ?_⟩
  · obtain ⟨k, rfl, -⟩ := hk c' d ψ
    rw [← comp_whiskerRight_assoc, eval, eval, comp_whiskerRight_assoc]
  · obtain ⟨k, rfl, -⟩ := hk c d' ψ
    rw [whisker_exchange_assoc, ← rightAdjointMate_comp_evaluation, ← comp_whiskerRight_assoc,
      eval, eval, whisker_exchange_assoc, comp_whiskerRight_assoc,
      ← reassoc_of% F.dinatural d d' g]
  · simpa using eval (Xᘁ : C) X (𝟙 _)
  · funext c d _ ψ
    obtain ⟨k, rfl, -⟩ := hk c d ψ
    rw [h.apply, eval]

/-- The object `F` is `T (T^R 1)`: the maps out of it are the natural families of elements. -/
theorem existsUnique_of_isNaturalElementMap {Z : C}
    {t : ∀ (c d : C) [HasRightDual d], (c ⊗ d ⟶ 𝟙_ C) → (c ⊗ d ⟶ Z)}
    (ht : IsNaturalElementMap t) : ∃! f : F.X ⟶ Z, IsAdjunct F f t := by
  obtain ⟨f, hf, hu⟩ := F.universal Z (fun X _ => t (Xᘁ : C) X (ε_ X (Xᘁ : C)))
    fun V W _ _ g => by
      rw [← ht.1 V, ← ht.2 (Wᘁ : C) g, rightAdjointMate_comp_evaluation]
  exact ⟨f, ⟨ht, fun X _ => (hf X).symm⟩, fun f' hf' => hu f' fun X _ => (hf'.2 X).symm⟩

/-- The strand `Z` crosses `c` by the braiding and `d` by the inverse braiding. -/
def crossing (Z c d : C) : Z ⊗ (c ⊗ d) ⟶ (c ⊗ d) ⊗ Z :=
  (α_ Z c d).inv ≫ (β_ Z c).hom ▷ d ≫ (α_ c Z d).hom ≫ c ◁ (β_ d Z).inv ≫ (α_ c d Z).inv

theorem crossing_naturality_left {Z Z' : C} (p : Z ⟶ Z') (c d : C) :
    p ▷ (c ⊗ d) ≫ crossing Z' c d = crossing Z c d ≫ (c ⊗ d) ◁ p := by
  simp only [crossing, Category.assoc, associator_inv_naturality_left_assoc,
    ← comp_whiskerRight_assoc, BraidedCategory.braiding_naturality_left]
  simp only [comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc,
    ← whiskerLeft_comp_assoc, BraidedCategory.braiding_inv_naturality_left]
  simp

theorem crossing_naturality_right (Z : C) {c c' : C} (k : c ⟶ c') (d : C) :
    Z ◁ (k ▷ d) ≫ crossing Z c' d = crossing Z c d ≫ (k ▷ d) ▷ Z := by
  simp only [crossing, Category.assoc, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight_assoc, BraidedCategory.braiding_naturality_right]
  simp only [comp_whiskerRight, Category.assoc, associator_naturality_left_assoc,
    ← whisker_exchange_assoc]
  simp

/-- In `T (T^R Z)` the product of an element at `(a, b)` and one at `(c, d)`, braided in the pairs,
is the crossing of `a ⊗ b` past `(c, d)`. -/
theorem tensorμ_braidings_tensorδ (a b c d : C) :
    tensorμ a b c d ≫ ((β_ a c).hom ⊗ₘ (β_ d b).inv) ≫ tensorδ c d a b =
      crossing (a ⊗ b) c d := by
  simp only [tensorμ, tensorδ, crossing, BraidedCategory.braiding_tensor_left_hom,
    BraidedCategory.braiding_tensor_right_inv, MonoidalCategory.tensorHom_def,
    comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  monoidal

variable {A : C} [MonObj A] (μA : F.X ⟶ A)

/-- The definition of the source: a map of algebras is a quantum moment map exactly when its
adjunct `T^R 1 ⟶ T^R A` is central, element by element. -/
theorem isQuantumMomentMap_iff_adjunct_central
    {t : ∀ (c d : C) [HasRightDual d], (c ⊗ d ⟶ 𝟙_ C) → (c ⊗ d ⟶ A)} (ht : IsAdjunct F μA t) :
    F.IsQuantumMomentMap μA ↔ F.one ≫ μA = η[A] ∧ F.mul ≫ μA = (μA ⊗ₘ μA) ≫ μ[A] ∧
      ∀ (a b c d : C) [HasRightDual d] (φ : a ⊗ b ⟶ A) (ψ : c ⊗ d ⟶ 𝟙_ C),
        tensorδ a b c d ≫ (φ ⊗ₘ t c d ψ) ≫ μ[A] =
          ((β_ a c).hom ⊗ₘ (β_ d b).inv) ≫ tensorδ c d a b ≫ (t c d ψ ⊗ₘ φ) ≫ μ[A] := by
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h a b c d _ φ ψ => ?_,
    fun h X _ => ?_⟩
  · obtain ⟨k, rfl, -⟩ := existsUnique_transpose d ψ
    have : IsIso (tensorμ a b c d) := ⟨_, tensorμ_tensorδ a b c d, tensorδ_tensorμ a b c d⟩
    rw [ht.apply, ← cancel_epi (tensorμ a b c d), reassoc_of% tensorμ_tensorδ a b c d,
      reassoc_of% tensorμ_braidings_tensorδ a b c d, MonoidalCategory.tensorHom_def φ,
      MonoidalCategory.tensorHom_def' _ φ, whiskerLeft_comp, Category.assoc, Category.assoc,
      h d, show fieldGoal A d = crossing A (dᘁ : C) d from rfl,
      reassoc_of% crossing_naturality_right A k d,
      reassoc_of% crossing_naturality_left φ c d]
    simp only [comp_whiskerRight, Category.assoc]
  · let e : (A ⊗ 𝟙_ C) ≅ A := ρ_ A
    have h' := congrArg (tensorμ A (𝟙_ C) (Xᘁ : C) X ≫ ·)
      (h A (𝟙_ C) (Xᘁ : C) X e.hom (ε_ X (Xᘁ : C)))
    simp only [reassoc_of% tensorμ_tensorδ A (𝟙_ C) (Xᘁ : C) X,
      reassoc_of% tensorμ_braidings_tensorδ A (𝟙_ C) (Xᘁ : C) X, ht.2,
      MonoidalCategory.tensorHom_def e.hom, MonoidalCategory.tensorHom_def' _ e.hom,
      Category.assoc, ← reassoc_of% crossing_naturality_left e.hom (Xᘁ : C) X] at h'
    exact (cancel_epi (e.hom ▷ ((Xᘁ : C) ⊗ X))).1 h'

end Adjunct

section Presheaf

/-! On the presheaves on pairs of objects, the free cocompletion of `C × C`, the right adjoint of
the cocompleted `T` is the functor `Z ↦ ((a, b) ↦ Hom(a ⊗ b, Z))`. -/

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The value `T^R Z` of the right adjoint of the cocompleted tensor product: the presheaf
`(a, b) ↦ Hom(a ⊗ b, Z)`. -/
def rightAdjointT (Z : C) : (C × C)ᵒᵖ ⥤ Type v :=
  (tensor C).op ⋙ yoneda.obj Z

variable [BraidedCategory C] (F : CoendAlgebra C)

omit [BraidedCategory C] in
theorem natTrans_rightAdjointT_naturality {Z Z' : C} (θ : rightAdjointT Z ⟶ rightAdjointT Z')
    {p q : C × C} (g : p ⟶ q) (ψ : q.1 ⊗ q.2 ⟶ Z) :
    θ.app (Opposite.op p) ((g.1 ⊗ₘ g.2) ≫ ψ) =
      (g.1 ⊗ₘ g.2) ≫ θ.app (Opposite.op q) ψ :=
  ConcreteCategory.congr_hom (θ.naturality g.op) ψ

omit [BraidedCategory C] in
/-- The values of a map of presheaves `T^R 1 ⟶ T^R Z` are a natural family on elements. -/
theorem isNaturalElementMap_natTrans {Z : C} (θ : rightAdjointT (𝟙_ C) ⟶ rightAdjointT Z) :
    IsNaturalElementMap fun c d _ ψ => θ.app (Opposite.op ((c, d) : C × C)) ψ := by
  refine ⟨fun {c c'} d _ g ψ => ?_, fun c {d d'} _ _ g ψ => ?_⟩
  · have h := natTrans_rightAdjointT_naturality θ (p := ((c, d) : C × C)) (q := (c', d))
      (Prod.mkHom g (𝟙 d)) ψ
    rw [← tensorHom_id]
    exact h
  · have h := natTrans_rightAdjointT_naturality θ (p := ((c, d) : C × C)) (q := (c, d'))
      (Prod.mkHom (𝟙 c) g) ψ
    rw [← id_tensorHom]
    exact h

/-- `F = T (T^R 1)`: every map of presheaves `T^R 1 ⟶ T^R Z` has, on the evaluation of every `X`,
the value `ι_X ≫ f` for exactly one map `f : F ⟶ Z`. -/
theorem existsUnique_of_natTrans_rightAdjointT {Z : C}
    (θ : rightAdjointT (𝟙_ C) ⟶ rightAdjointT Z) :
    ∃! f : F.X ⟶ Z, ∀ (X : C) [HasRightDual X],
      θ.app (Opposite.op (((Xᘁ : C), X) : C × C)) (ε_ X (Xᘁ : C)) = F.ι X ≫ f := by
  obtain ⟨f, hf, hu⟩ :=
    existsUnique_of_isNaturalElementMap F (isNaturalElementMap_natTrans θ)
  exact ⟨f, hf.2, fun f' hf' => hu f' ⟨isNaturalElementMap_natTrans θ, hf'⟩⟩

/-- In a rigid category every map out of `F` has exactly one such map of presheaves: the two
collections of maps correspond bijectively. -/
theorem existsUnique_natTrans_rightAdjointT [RightRigidCategory C] {Z : C} (f : F.X ⟶ Z) :
    ∃! θ : rightAdjointT (𝟙_ C) ⟶ rightAdjointT Z, ∀ (X : C) [HasRightDual X],
      θ.app (Opposite.op (((Xᘁ : C), X) : C × C)) (ε_ X (Xᘁ : C)) = F.ι X ≫ f := by
  obtain ⟨t, ht, hu⟩ := existsUnique_adjunct F f
  have indep : ∀ (c d : C) (I I' : HasRightDual d) (ψ : c ⊗ d ⟶ 𝟙_ C),
      @t c d I ψ = @t c d I' ψ := fun c d I I' ψ => by
    simpa using @ht.1.2 c d d I I' (𝟙 d) ψ
  refine ⟨{ app := fun p => ↾fun ψ => t p.unop.1 p.unop.2 ψ, naturality := ?_ },
    fun X I => ?_, fun θ hθ => ?_⟩
  · intro p q g
    ext ψ
    have key : ∀ {a b a' b' : C} (g₁ : a' ⟶ a) (g₂ : b' ⟶ b) (φ : a ⊗ b ⟶ 𝟙_ C),
        t a' b' ((g₁ ⊗ₘ g₂) ≫ φ) = (g₁ ⊗ₘ g₂) ≫ t a b φ := fun g₁ g₂ φ => by
      rw [MonoidalCategory.tensorHom_def, Category.assoc, Category.assoc, ht.1.1, ht.1.2]
    exact key g.unop.1 g.unop.2 ψ
  · exact (indep (Xᘁ : C) X _ I _).trans (ht.2 X)
  · ext p ψ
    have h := hu (fun c d _ ψ => θ.app (Opposite.op ((c, d) : C × C)) ψ)
      ⟨isNaturalElementMap_natTrans θ, hθ⟩
    exact congrArg (fun t' => @t' p.unop.1 p.unop.2 (RightRigidCategory.rightDual _) ψ) h

/-- The definition of the source on presheaves: an algebra map is a quantum moment map exactly
when the corresponding map of presheaves `T^R 1 ⟶ T^R A` is central, elements being multiplied
by the product of `A` and pairs being braided by the braiding and the inverse braiding. -/
theorem isQuantumMomentMap_iff_rightAdjointT_central {A : C} [MonObj A] (μA : F.X ⟶ A)
    (θ : rightAdjointT (𝟙_ C) ⟶ rightAdjointT A)
    (hθ : ∀ (X : C) [HasRightDual X],
      θ.app (Opposite.op (((Xᘁ : C), X) : C × C)) (ε_ X (Xᘁ : C)) = F.ι X ≫ μA) :
    F.IsQuantumMomentMap μA ↔ F.one ≫ μA = η[A] ∧ F.mul ≫ μA = (μA ⊗ₘ μA) ≫ μ[A] ∧
      ∀ (a b c d : C) [HasRightDual d] (φ : a ⊗ b ⟶ A) (ψ : c ⊗ d ⟶ 𝟙_ C),
        tensorδ a b c d ≫ (φ ⊗ₘ θ.app (Opposite.op ((c, d) : C × C)) ψ) ≫ μ[A] =
          ((β_ a c).hom ⊗ₘ (β_ d b).inv) ≫ tensorδ c d a b ≫
            (θ.app (Opposite.op ((c, d) : C × C)) ψ ⊗ₘ φ) ≫ μ[A] :=
  isQuantumMomentMap_iff_adjunct_central F μA
    (t := fun c d _ ψ => θ.app (Opposite.op ((c, d) : C × C)) ψ)
    ⟨isNaturalElementMap_natTrans θ, hθ⟩

end Presheaf

section FreeCocompletion

/-! For a small category `C` the free cocompletion is the category of presheaves.  The cocompleted
tensor product `T` is the left Kan extension along the tensor product, and its right adjoint is
precomposition with it. -/

variable {C : Type u} [SmallCategory C] [MonoidalCategory C] [BraidedCategory C]

omit [BraidedCategory C] in
/-- The right adjoint of the cocompleted tensor product has the value `rightAdjointT Z` on the
presheaf of `Z`. -/
theorem whiskeringLeft_tensor_yoneda (Z : C) :
    ((Functor.whiskeringLeft _ _ (Type u)).obj (tensor C).op).obj (yoneda.obj Z) =
      rightAdjointT Z :=
  rfl

/-- The definition of the source in the free cocompletion: `F` is `T (T^R 1)`, having exactly its
maps to the objects of `C`, and an algebra map is a quantum moment map exactly when its adjunct
under `T ⊣ T^R` is central. -/
theorem exists_reflection_lan_rightAdjointT [RightRigidCategory C] (F : CoendAlgebra C) :
    ∃ u : (tensor C).op.lan.obj (rightAdjointT (𝟙_ C)) ⟶ yoneda.obj F.X,
      (∀ Z : C, Function.Bijective fun f : F.X ⟶ Z => u ≫ yoneda.map f) ∧
      ∀ (A : C) [MonObj A] (μA : F.X ⟶ A),
        let θ : rightAdjointT (𝟙_ C) ⟶ rightAdjointT A :=
          ((tensor C).op.lanAdjunction (Type u)).homEquiv _ _ (u ≫ yoneda.map μA)
        F.IsQuantumMomentMap μA ↔ F.one ≫ μA = η[A] ∧ F.mul ≫ μA = (μA ⊗ₘ μA) ≫ μ[A] ∧
          ∀ (a b c d : C) [HasRightDual d] (φ : a ⊗ b ⟶ A) (ψ : c ⊗ d ⟶ 𝟙_ C),
            tensorδ a b c d ≫ (φ ⊗ₘ θ.app (Opposite.op ((c, d) : C × C)) ψ) ≫ μ[A] =
              ((β_ a c).hom ⊗ₘ (β_ d b).inv) ≫ tensorδ c d a b ≫
                (θ.app (Opposite.op ((c, d) : C × C)) ψ ⊗ₘ φ) ≫ μ[A] := by
  let adj := (tensor C).op.lanAdjunction (Type u)
  obtain ⟨θ₀, h₀, -⟩ := existsUnique_natTrans_rightAdjointT F (𝟙 F.X)
  refine ⟨(adj.homEquiv _ _).symm θ₀, ?_⟩
  have value : ∀ {Z : C} (f : F.X ⟶ Z) (X : C) [HasRightDual X],
      (adj.homEquiv _ _ ((adj.homEquiv _ _).symm θ₀ ≫ yoneda.map f)).app
        (Opposite.op (((Xᘁ : C), X) : C × C)) (ε_ X (Xᘁ : C)) = F.ι X ≫ f := fun f X _ => by
    have e := (adj.homEquiv_naturality_right ((adj.homEquiv _ _).symm θ₀) (yoneda.map f)).trans
      (congrArg (· ≫ _) ((adj.homEquiv _ _).apply_symm_apply θ₀))
    rw [e]
    exact (congrArg (· ≫ f) (h₀ X)).trans (by rw [Category.comp_id])
  refine ⟨fun Z => ⟨fun f g hfg => ?_, fun q => ?_⟩, fun A _ μA => ?_⟩
  · obtain ⟨f₁, -, hu⟩ := existsUnique_of_natTrans_rightAdjointT F
      (adj.homEquiv _ (yoneda.obj Z) ((adj.homEquiv _ _).symm θ₀ ≫ yoneda.map f))
    exact (hu f fun X _ => value f X).trans
      (hu g fun X _ => by rw [show _ ≫ yoneda.map f = _ from hfg]; exact value g X).symm
  · obtain ⟨f, hf, -⟩ := existsUnique_of_natTrans_rightAdjointT F (adj.homEquiv _ (yoneda.obj Z) q)
    obtain ⟨θ, -, hu⟩ := existsUnique_natTrans_rightAdjointT F f
    exact ⟨f, (adj.homEquiv _ _).injective
      ((hu _ fun X _ => value f X).trans (hu _ hf).symm)⟩
  · exact isQuantumMomentMap_iff_rightAdjointT_central F μA _ (value μA)

end FreeCocompletion

section Symmetric

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- In a symmetric category the field goal is the braiding. -/
theorem fieldGoal_eq_braiding (Z X : C) [HasRightDual X] :
    fieldGoal Z X = (β_ Z (Xᘁ ⊗ X)).hom := by
  rw [fieldGoal, ← SymmetricCategory.braiding_swap_eq_inv_braiding, braiding_tensor_right_hom]

variable (F : CoendAlgebra C) {A : C} [MonObj A]

/-- In a symmetric category a moment map is an algebra map that is central. -/
theorem isQuantumMomentMap_iff_central (μA : F.X ⟶ A) :
    F.IsQuantumMomentMap μA ↔ F.one ≫ μA = η[A] ∧ F.mul ≫ μA = (μA ⊗ₘ μA) ≫ μ[A] ∧
      ∀ (X : C) [HasRightDual X],
        A ◁ (F.ι X ≫ μA) ≫ μ[A] = A ◁ (F.ι X ≫ μA) ≫ (β_ A A).hom ≫ μ[A] := by
  refine and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun X _ => ?_
  rw [fieldGoal_eq_braiding, ← braiding_naturality_right_assoc]

/-- An algebra map that factors through the unit of a symmetric category is a moment map. -/
theorem isQuantumMomentMap_comp_one (c : F.X ⟶ 𝟙_ C) (h₁ : F.one ≫ c = 𝟙 _)
    (h₂ : F.mul ≫ c = (c ⊗ₘ c) ≫ (λ_ (𝟙_ C)).hom) : F.IsQuantumMomentMap (c ≫ η[A]) := by
  refine (isQuantumMomentMap_iff_central F _).2 ⟨?_, ?_, fun X _ => ?_⟩
  · rw [← Category.assoc, h₁, Category.id_comp]
  · rw [← Category.assoc, h₂, Category.assoc, ← tensorHom_comp_tensorHom_assoc,
      ← leftUnitor_naturality, tensorHom_def' η η, Category.assoc, MonObj.one_mul, tensorHom_def,
      Category.assoc]
  · rw [← Category.assoc (F.ι X), whiskerLeft_comp, Category.assoc, Category.assoc,
      braiding_naturality_right_assoc, MonObj.one_mul, braiding_tensorUnit_right, MonObj.mul_one]
    monoidal

end Symmetric

/-- Vector spaces: every algebra has a moment map. -/
theorem exists_isQuantumMomentMap_FGModuleCat {k : Type u} [Field k]
    (A : FGModuleCat.{u} k) [MonObj A] :
    ∃ f, (CoendAlgebraSanity.coendAlgebraFGModuleCat k).IsQuantumMomentMap (A := A) f := by
  refine ⟨_, isQuantumMomentMap_comp_one (CoendAlgebraSanity.coendAlgebraFGModuleCat k) (𝟙 _) ?_ ?_⟩
  · change ((λ_ _).inv ≫ (ρ_ _).hom) ≫ 𝟙 _ = _
    monoidal
  · refine (Category.comp_id _).trans ?_
    change (λ_ (𝟙_ (FGModuleCat k))).hom = (𝟙 (𝟙_ (FGModuleCat k)) ⊗ₘ 𝟙 (𝟙_ _)) ≫ (λ_ _).hom
    rw [id_tensorHom_id, Category.id_comp]

/-- All vector spaces, the free cocompletion of the finite-dimensional ones: there `F = k` and
every algebra has exactly one moment map, the inclusion of the scalars. -/
theorem existsUnique_isQuantumMomentMap_moduleCat {k : Type u} [Field k]
    (A : ModuleCat.{u} k) [MonObj A] :
    ∃! f, (CoendAlgebraSanity.coendAlgebraModuleCat k).IsQuantumMomentMap (A := A) f := by
  have hone : (CoendAlgebraSanity.coendAlgebraModuleCat k).one = 𝟙 _ := by
    change (λ_ (𝟙_ (ModuleCat.{u} k))).inv ≫ (ρ_ _).hom = 𝟙 _
    monoidal
  refine ⟨η[A], ?_, fun f hf => ?_⟩
  · have h := isQuantumMomentMap_comp_one (A := A)
      (CoendAlgebraSanity.coendAlgebraModuleCat k) (𝟙 _)
      ((Category.comp_id _).trans hone) ?_
    · exact (Category.id_comp (η[A] : 𝟙_ (ModuleCat.{u} k) ⟶ A)) ▸ h
    · refine (Category.comp_id _).trans ?_
      change (λ_ (𝟙_ (ModuleCat.{u} k))).hom =
        (𝟙 (𝟙_ (ModuleCat k)) ⊗ₘ 𝟙 (𝟙_ _)) ≫ (λ_ _).hom
      rw [id_tensorHom_id, Category.id_comp]
  · have h := hf.1
    rw [hone] at h
    exact (Category.id_comp f).symm.trans h

/-- The algebra of the coend of crossed sets. -/
abbrev crossedMonObj (G : Type) [Group G] : MonObj (coend G) where
  one := coendOne
  mul := coendMul
  one_mul := coendOne_mul
  mul_one := coendMul_one
  mul_assoc := coendMul_assoc

attribute [local instance] crossedMonObj

variable (G : Type) [Group G]

/-- The identity of the coend algebra of crossed sets is a moment map. -/
theorem isQuantumMomentMap_id :
    (MomentMapModels.crossedCoend G).IsQuantumMomentMap (A := coend G) (𝟙 _) := by
  refine ⟨Category.comp_id _, ?_, fun V _ => ?_⟩
  · change coendMul ≫ 𝟙 (coend G) = (𝟙 (coend G) ⊗ₘ 𝟙 (coend G)) ≫ coendMul
    rw [id_tensorHom_id, Category.id_comp, Category.comp_id]
  · change coend G ◁ (coendι V ≫ 𝟙 (coend G)) ≫ coendMul =
      fieldGoal (coend G) V ≫ (coendι V ≫ 𝟙 (coend G)) ▷ coend G ≫ coendMul
    rw [Category.comp_id]
    exact whiskerLeft_coendι_coendMul V

/-- The empty relation satisfies the moment equation and is no moment map. -/
theorem not_isQuantumMomentMap_empty :
    let z : coend G ⟶ coend G :=
      (⟨fun _ _ => False, fun h => h.elim, fun _ _ _ h => h.elim⟩ : Hom (coend G) (coend G))
    (∀ (V : CrossedRel G) [HasRightDual V],
        coend G ◁ (coendι V ≫ z) ≫ coendMul =
          fieldGoal (coend G) V ≫ (coendι V ≫ z) ▷ coend G ≫ coendMul) ∧
      ¬ (MomentMapModels.crossedCoend G).IsQuantumMomentMap (A := coend G) z := by
  refine ⟨fun V _ => hom_ext fun p q => ⟨?_, ?_⟩, fun h => ?_⟩
  · rintro ⟨_, ⟨-, _, -, h⟩, -⟩
    exact h.elim
  · rintro ⟨_, -, _, ⟨⟨_, -, h⟩, -⟩, -⟩
    exact h.elim
  · have h1 : Hom.rel (coendOne (G := G)) PUnit.unit ⟨1, 1⟩ := rfl
    rw [show coendOne (G := G) = _ from h.1.symm] at h1
    obtain ⟨_, -, h2⟩ := h1
    exact h2

/-- The map to the unit that picks the points over `1` sends the unit to the unit and does not
respect the product: the product of two such points with different second components is empty. So
it is no moment map. -/
theorem not_isQuantumMomentMap_baseOne (G : Type) [Group G] [Nontrivial G] :
    let c : coend G ⟶ 𝟙_ (CrossedRel G) :=
      (⟨fun p _ => p.base = 1, fun {p _} h => by
          change p.base⁻¹ * p.move * p.base * p.move⁻¹ = 1
          rw [h]; group,
        fun g p _ h => by
          change g * p.base * g⁻¹ = 1
          rw [h]; group⟩ : Hom (coend G) (𝟙_ (CrossedRel G)))
    coendOne ≫ c = 𝟙 _ ∧ ¬ (MomentMapModels.crossedCoend G).IsQuantumMomentMap c := by
  refine ⟨hom_ext fun _ _ => ⟨fun _ => rfl, fun _ => ⟨⟨1, 1⟩, rfl, rfl⟩⟩, fun h => ?_⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have e := congrArg (fun φ => Hom.rel φ
    (((⟨1, 1⟩ : CoendPt G), (⟨1, g⟩ : CoendPt G)) : CoendPt G × CoendPt G) PUnit.unit) h.2.1
  simp only [eq_iff_iff] at e
  obtain ⟨y, hy, -⟩ := e.2 ⟨(PUnit.unit, PUnit.unit), ⟨rfl, rfl⟩, rfl⟩
  have := ((rel_coendMul _ _ _).1 hy).1
  simp [CoendPt.twist] at this
  exact hg this

/-- For `S₃` the counit followed by the unit is an algebra map and is no moment map. -/
theorem not_isQuantumMomentMap_coendCounit :
    (coendOne ≫ coendCounit (G := Equiv.Perm (Fin 3)) ≫ coendOne = coendOne ∧
      coendMul ≫ coendCounit ≫ coendOne =
        ((coendCounit ≫ coendOne) ⊗ₘ (coendCounit ≫ coendOne)) ≫
          coendMul (G := Equiv.Perm (Fin 3))) ∧
      ¬ (MomentMapModels.crossedCoend (Equiv.Perm (Fin 3))).IsQuantumMomentMap
        (A := coend (Equiv.Perm (Fin 3))) (coendCounit ≫ coendOne) := by
  refine ⟨⟨?_, ?_⟩, fun h => ?_⟩
  · rw [← Category.assoc, coendOne_coendCounit, Category.id_comp]
  · rw [← Category.assoc, coendMul_coendCounit, Category.assoc, ← tensorHom_comp_tensorHom_assoc,
      ← leftUnitor_naturality, tensorHom_def' coendOne coendOne, Category.assoc, coendOne_mul,
      tensorHom_def, Category.assoc]
  · let p : CoendPt (Equiv.Perm (Fin 3)) := ⟨Equiv.swap 0 1, Equiv.swap 1 2⟩
    have e := congrArg (fun φ => Hom.rel φ
      ((p, ((1 : Equiv.Perm (Fin 3)), (1 : Equiv.Perm (Fin 3)))) :
        CoendPt (Equiv.Perm (Fin 3)) × (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3))) p)
      (h.2.2 (orbit 1))
    have hl : ∃ y : CoendPt (Equiv.Perm (Fin 3)) × CoendPt (Equiv.Perm (Fin 3)),
        (p = y.1 ∧ ∃ x, Hom.rel (coendι (orbit (1 : Equiv.Perm (Fin 3))))
            (((1 : Equiv.Perm (Fin 3)), (1 : Equiv.Perm (Fin 3))) :
              Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3)) x ∧
          Hom.rel (coendCounit ≫ coendOne) x y.2) ∧ Hom.rel coendMul y p := by
      refine ⟨(p, ⟨(1 : Equiv.Perm (Fin 3)), p.move * p.twist⟩), ⟨rfl, ⟨1, 1⟩, (rel_coendι_orbit 1 1 _).2 rfl,
        PUnit.unit, rfl, rfl⟩, (rel_coendMul _ _ _).2 ⟨rfl, ?_⟩⟩
      refine CoendPt.ext ?_ rfl
      change p.base = p.base * p.twist * 1 * p.twist⁻¹
      group
    simp only [eq_iff_iff] at e
    obtain ⟨y, hy, z, ⟨⟨x, ⟨v, hv, hb, hm⟩, u, hc, -⟩, -⟩, -⟩ := e.1 hl
    simp only [fieldGoal, rel_comp, rel_whiskerLeft, rel_whiskerRight, rel_associator_hom,
      rel_associator_inv, rel_braiding_hom, rel_braiding_inv, exists_tensor, exists_eq_left',
      and_assoc, exists_and_left] at hy
    subst hy
    have hx : x.move = 1 := hc
    rw [hx, one_smul] at hm
    have hv' : p.twist * 1 = v := hv
    have : p.twist = 1 := by rw [← _root_.mul_one p.twist, hv']; exact hm.symm
    exact absurd this (by decide)

end QuantumMomentMapSanity
