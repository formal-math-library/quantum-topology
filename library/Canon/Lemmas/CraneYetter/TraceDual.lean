/-
Dual vectors for the trace, and the closed network of scalar coupons on one object.
-/
import Canon.Lemmas.CraneYetter.Unit

/-!
# Dual vectors for the trace and networks of scalar coupons

Let `θ` be an automorphism of the identity functor of a braided linear category with duals
whose unit object has the scalars as endomorphisms, and write `tr f` for the scalar of the
trace of an endomorphism `f`.

* `CraneYetter.dite_existsUnique_choose_eq`: a value chosen by unique existence is the one
  element with the property.
* `CraneYetter.endScalar_ribbonTrace_smul`, `CraneYetter.endScalar_ribbonTrace_add`,
  `CraneYetter.endScalar_ribbonTrace_sum`: the scalar trace is linear.
* `CraneYetter.forall_trace_comp_eq_iff_of_unique`: on an object `X` with the scalars as
  endomorphisms and non-zero dimension `d`, the one endomorphism `g` with `tr (b ≫ g) = 1`,
  for a basis vector `b = x • 𝟙`, is `(x d)⁻¹ • 𝟙`.
* `CraneYetter.endScalar_ribbonTrace_comp_ne_one_of_dim_eq_zero`: if the dimension is zero there is
  none.
* `CraneYetter.network_smul_id_of_obj`, `CraneYetter.networkMirror_smul_id_of_obj`: the
  closed network of a 4-simplex, and its mirror image, with one object `U` on all strands
  and scalar multiples of the identity of `U ⊗ U` on the coupons: the product of the
  scalars times the dimension of `U ⊗ U ⊗ U`.
* `CraneYetter.finsum_finprod_comp_eq_pow`: the sum over all labellings of a finite set of
  the products of a weight of the labels is a power of the sum of the weights.
-/

namespace CraneYetter

open CategoryTheory MonoidalCategory TensorCat fifteenJ

universe w v u

/-- A value chosen by unique existence, with a default when nothing or more than one thing
has the property, is the one element with the property. -/
theorem dite_existsUnique_choose_eq {α : Type*} [Zero α] {P : α → Prop} {a₀ : α}
    [Decidable (∃! a, P a)] (h : ∀ a, P a ↔ a = a₀) :
    (if hP : ∃! a, P a then hP.choose else 0) = a₀ := by
  have hP : ∃! a, P a := ⟨a₀, (h a₀).2 rfl, fun a ha => (h a).1 ha⟩
  rw [dif_pos hP]
  exact (h _).1 hP.choose_spec.1

/-- A value chosen by unique existence is the default when nothing has the property. -/
theorem dite_existsUnique_choose_eq_zero {α : Type*} [Zero α] {P : α → Prop}
    [Decidable (∃! a, P a)] (h : ∀ a, ¬ P a) :
    (if hP : ∃! a, P a then hP.choose else 0) = 0 :=
  dif_neg fun hP => h _ hP.choose_spec.1

/-- The sum over all labellings of a finite set `F` by a finite set `I` of the products of a
weight of the labels is the sum of the weights to the power of the number of elements of
`F`. -/
theorem finsum_finprod_comp_eq_pow {F I R : Type*} [Finite F] [Finite I] [CommSemiring R]
    (d : I → R) : ∑ᶠ l : F → I, ∏ᶠ f, d (l f) = (∑ᶠ a, d a) ^ Nat.card F := by
  classical
  have := Fintype.ofFinite F
  have := Fintype.ofFinite I
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card,
    ← Finset.card_univ, ← Finset.prod_const, Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Finset.sum_congr rfl fun l _ => finprod_eq_prod_of_fintype _

/-- A complex on finitely many ordered vertices has finitely many ordered triangles. -/
theorem finite_ordTriangle_of_finite {V : Type*} [LinearOrder V] [Finite V]
    (K : PreAbstractSimplicialComplex V) : Finite K.OrdTriangle :=
  Finite.of_injective (fun t : K.OrdTriangle => t.1) fun _ _ h => Subtype.ext h

/-- A complex on finitely many ordered vertices has finitely many ordered tetrahedra. -/
theorem finite_ordTetrahedron_of_finite {V : Type*} [LinearOrder V] [Finite V]
    (K : PreAbstractSimplicialComplex V) : Finite K.OrdTetrahedron :=
  Finite.of_injective (fun t : K.OrdTetrahedron => t.1) fun _ _ h => Subtype.ext h

/-- A complex without ordered tetrahedra has no ordered 4-simplex. -/
theorem isEmpty_ordFourSimplex_of_isEmpty_ordTetrahedron {V : Type*} [LinearOrder V]
    {K : PreAbstractSimplicialComplex V} [IsEmpty K.OrdTetrahedron] : IsEmpty K.OrdFourSimplex :=
  ⟨fun ξ => isEmptyElim ξ.face0⟩

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

section Trace

variable (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) (θ : 𝟭 C ≅ 𝟭 C)

include hunit

/-- The scalar of the trace of a multiple is the multiple of the scalar of the trace. -/
theorem endScalar_ribbonTrace_smul {X : C} (a : k) (f : X ⟶ X) :
    endScalar k (ribbonTrace θ (a • f)) = a * endScalar k (ribbonTrace θ f) := by
  rw [ribbonTrace_smul, endScalar_smul hunit]

omit [MonoidalLinear k C] in
/-- The scalar of the trace of a sum is the sum of the scalars of the traces. -/
theorem endScalar_ribbonTrace_add {X : C} (f g : X ⟶ X) :
    endScalar k (ribbonTrace θ (f + g)) =
      endScalar k (ribbonTrace θ f) + endScalar k (ribbonTrace θ g) := by
  rw [ribbonTrace_add, endScalar_add hunit]

omit [MonoidalLinear k C] in
/-- The scalar of the trace of a finite sum is the sum of the scalars of the traces. -/
theorem endScalar_ribbonTrace_sum {X : C} {J : Type*} (s : Finset J) (f : J → (X ⟶ X)) :
    endScalar k (ribbonTrace θ (∑ j ∈ s, f j)) = ∑ j ∈ s, endScalar k (ribbonTrace θ (f j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, ribbonTrace_zero, endScalar_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, endScalar_ribbonTrace_add hunit, ih]

/-- The scalar of the trace of the composite of two scalar multiples of the identity of an
object with the scalars as endomorphisms: the product of the two scalars and the dimension. -/
theorem endScalar_ribbonTrace_comp_of_bijective {X : C}
    (hX : Function.Bijective (algebraMap k (End X))) (f g : X ⟶ X) :
    endScalar k (ribbonTrace θ (f ≫ g)) =
      endScalar k f * endScalar k g * ribbonScalarDim k θ X := by
  conv_lhs => rw [← endScalar_smul_id_eq hX f, ← endScalar_smul_id_eq hX g,
    Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul]
  rw [endScalar_ribbonTrace_smul hunit]
  rfl

/-- Dual vector on an object with scalar endomorphisms. Let the endomorphisms of `X` be the
scalars, let its dimension `d` be non-zero and let `b` be a basis of its endomorphisms, with
one member `b = x • 𝟙`. An endomorphism `g` satisfies `tr (b ≫ g) = 1` exactly when
`g = (x d)⁻¹ • 𝟙`. -/
theorem forall_trace_comp_eq_iff_of_unique {X : C}
    (hX : Function.Bijective (algebraMap k (End X))) {ι : Type*} [Unique ι]
    (b : Module.Basis ι k (X ⟶ X)) (hd : ribbonScalarDim k θ X ≠ 0) (i : ι)
    [dec : ∀ j, Decidable (j = i)] (g : X ⟶ X) :
    (∀ j, endScalar k (ribbonTrace θ (b j ≫ g)) = if j = i then 1 else 0) ↔
      g = (endScalar k (b default) * ribbonScalarDim k θ X)⁻¹ • 𝟙 X := by
  have hx : endScalar k (b default) ≠ 0 := fun h0 =>
    b.ne_zero default ((endScalar_eq_zero_iff hX _).1 h0)
  have hi : i = default := Subsingleton.elim _ _
  subst hi
  constructor
  · intro h
    have h1 := h default
    rw [if_pos rfl, endScalar_ribbonTrace_comp_of_bijective hunit θ hX] at h1
    rw [← endScalar_smul_id_eq hX g]
    congr 1
    field_simp
    rw [← h1]
    ring
  · rintro rfl j
    obtain rfl : j = default := Subsingleton.elim _ _
    rw [if_pos rfl, endScalar_ribbonTrace_comp_of_bijective hunit θ hX,
      endScalar_smul_id k (id_ne_zero_of_bijective_algebraMap hX)]
    field_simp

/-- No dual vector on an object of dimension zero. If the endomorphisms of `X` are the
scalars and its dimension is zero, no endomorphism `g` has `tr (f ≫ g) = 1`, whatever the
endomorphism `f`. -/
theorem endScalar_ribbonTrace_comp_ne_one_of_dim_eq_zero {X : C}
    (hX : Function.Bijective (algebraMap k (End X))) (hd : ribbonScalarDim k θ X = 0)
    (f g : X ⟶ X) : endScalar k (ribbonTrace θ (f ≫ g)) ≠ 1 := by
  rw [endScalar_ribbonTrace_comp_of_bijective hunit θ hX, hd, mul_zero]
  exact zero_ne_one

end Trace

section Network

/-- The closed network of a 4-simplex with one object `U` on its ten strands and scalar
multiples of the identity of `U ⊗ U` on its five coupons, the last two being the left mates
of the morphisms of dual objects: the product of the five scalars times the dimension of
`U ⊗ U ⊗ U`. -/
theorem network_smul_id_of_obj (θ : 𝟭 C ≅ 𝟭 C) (U : C) (a₄ a₂ a₀ a₃ a₁ : k)
    (d₃ d₁ : (U ⊗ U)ᘁ ⟶ (U ⊗ U)ᘁ)
    (h₃ : (ᘁd₃ : U ⊗ U ⟶ U ⊗ U) = a₃ • 𝟙 (U ⊗ U))
    (h₁ : (ᘁd₁ : U ⊗ U ⟶ U ⊗ U) = a₁ • 𝟙 (U ⊗ U)) :
    network θ (a₄ • 𝟙 (U ⊗ U)) (a₂ • 𝟙 (U ⊗ U)) (a₀ • 𝟙 (U ⊗ U)) d₃ d₁ =
      (a₄ * a₂ * a₀ * a₃ * a₁) • ribbonDim θ (U ⊗ U ⊗ U) := by
  unfold network ribbonDim
  rw [h₃, h₁]
  simp only [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
    Linear.smul_comp, Linear.comp_smul, ribbonTrace_smul, smul_smul]
  congr 1
  · ring
  · congr 1
    simp

/-- The mirror image of the closed network of a 4-simplex with one object `U` on its ten
strands and scalar multiples of the identity of `U ⊗ U` on its five coupons, the last three
being the left mates of the morphisms of dual objects, for a ribbon structure: the product
of the five scalars times the dimension of `U ⊗ U ⊗ U`. -/
theorem networkMirror_smul_id_of_obj {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) (U : C)
    (a₁ a₃ a₀ a₂ a₄ : k) (d₀ d₂ d₄ : (U ⊗ U)ᘁ ⟶ (U ⊗ U)ᘁ)
    (h₀ : (ᘁd₀ : U ⊗ U ⟶ U ⊗ U) = a₀ • 𝟙 (U ⊗ U))
    (h₂ : (ᘁd₂ : U ⊗ U ⟶ U ⊗ U) = a₂ • 𝟙 (U ⊗ U))
    (h₄ : (ᘁd₄ : U ⊗ U ⟶ U ⊗ U) = a₄ • 𝟙 (U ⊗ U)) :
    networkMirror θ (a₁ • 𝟙 (U ⊗ U)) (a₃ • 𝟙 (U ⊗ U)) d₀ d₂ d₄ =
      (a₁ * a₃ * a₀ * a₂ * a₄) • ribbonDim θ (U ⊗ U ⊗ U) := by
  rw [networkMirror_eq θ hθ]
  unfold ribbonDim
  rw [h₀, h₂, h₄]
  simp only [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
    Linear.smul_comp, Linear.comp_smul, ribbonTrace_smul, smul_smul]
  congr 1
  · ring
  · congr 1
    simp

end Network

end CraneYetter
