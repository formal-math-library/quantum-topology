/-
The generalised 15j symbol when every label carries the unit object.
-/
import Canon.CraneYetter.FifteenJ
import Canon.Lemmas.CategoryTheory.AdjointMate
import Canon.Lemmas.CraneYetter.Balance
import Canon.Lemmas.CraneYetter.Network
import Canon.Lemmas.TensorCat.RibbonScalarDim
import Canon.Lemmas.TensorCat.SplittingFamily

/-!
# The 15j symbol of unit labels

When every label carries the unit object, whose endomorphisms are the scalars, the inward
dumbbell of a tetrahedron and the left mate of the outward one are inverse scalars, and for
a ribbon structure the 15j symbol of a 4-simplex is the product of the scalars of its five
dumbbells and of the dimension of the unit object. Over an oriented triangulation the
scalars of the dumbbells cancel in the product of the 15j symbols of all 4-simplices.

* `CraneYetter.splitting_eq_inv`: the splitting of a basis vector that is an isomorphism, in
  a basis with at most one member, is its inverse.
* `CraneYetter.leftAdjointMate_outward`: the morphism whose dual is the outward dumbbell of
  a tetrahedron, a basis vector followed by a splitting, between two inverse braidings.
* `CraneYetter.fifteenJ_eq_symbol`: for a ribbon structure of a semisimple category the 15j
  symbol is the scalar of the network when the sign of the 4-simplex is `1`, and of the
  mirror image otherwise.
* `CraneYetter.inward_comp_outward`, `CraneYetter.outward_comp_inward`: the inward dumbbell
  of a tetrahedron and the left mate of the outward one are then inverse to each other.
* `CraneYetter.finprod_symbol_unit`, `CraneYetter.finprod_fifteenJ_unit`: the product of the
  15j symbols of unit labels over an oriented triangulation is `1`.
-/

namespace CraneYetter

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex fifteenJ

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

section Splitting

omit [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- The splitting of a basis vector that is an isomorphism, in a basis with at most one
member, is its inverse. -/
theorem splitting_eq_inv {X S : C} {ι : Type*} [Subsingleton ι] (b : Module.Basis ι k (X ⟶ S))
    (i : ι) [IsIso (b i)] : splitting k b i = inv (b i) := by
  have key : ∀ s : S ⟶ X,
      (∀ j, s ≫ b j = @ite _ (j = i) (Classical.propDecidable _) (𝟙 S) 0) ↔ s = inv (b i) := by
    intro s
    constructor
    · intro hs
      have h1 := hs i
      rw [if_pos rfl] at h1
      exact IsIso.eq_inv_of_inv_hom_id h1
    · rintro rfl j
      obtain rfl := Subsingleton.elim j i
      rw [if_pos rfl, IsIso.inv_hom_id]
  unfold splitting
  split_ifs with h
  · exact (key _).1 h.choose_spec.1
  · exact absurd ⟨inv (b i), (key _).2 rfl, fun s hs => (key s).1 hs⟩ h

end Splitting

section Symbol

variable {k} {θ : 𝟭 C ≅ 𝟭 C} {I : Type*} (S : I → C) {ι : I → I → I → Type*}
  (B : ∀ a b c : I, Module.Basis (ι a b c) k (S a ⊗ S b ⟶ S c))
  {X : Type*} [TopologicalSpace X] {T : TriangulationB X}

/-- For a ribbon structure of a semisimple category the 15j symbol of a 4-simplex of an
oriented triangulation is the scalar of its network when its sign is `1`, and of the mirror
image otherwise. -/
theorem fifteenJ_eq_symbol [IsSemisimple C] (hθ : IsRibbon θ) (o : T.Orientation 4)
    (c : Colouring T.complex.toPreAbstractSimplicialComplex I ι)
    (ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex) :
    fifteenJ k θ S B o c ξ =
      fifteenJ.symbol k θ S B c ξ
        (∃ s : T.Simplex 4, (∀ i, s.vertex i = ξ.toFun i) ∧ o.sign s = 1) := by
  unfold fifteenJ
  rw [if_pos ⟨‹IsSemisimple C›, hθ⟩]

end Symbol

section Dumbbell

variable {I : Type*} (S : I → C) {ι : I → I → I → Type*}
  (B : ∀ a b c : I, Module.Basis (ι a b c) k (S a ⊗ S b ⟶ S c))
  {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V} (c : Colouring K I ι)

/-- The left mate of the outward dumbbell of a tetrahedron, the morphism whose dual it is:
the inverse of the braiding of the objects of the faces `{b, c, d}` and `{a, b, d}`,
followed by the basis vector `plus τ`, by the splitting of the basis vector `minus τ` and by
the inverse of the braiding of the objects of the faces `{a, b, c}` and `{a, c, d}`. -/
theorem leftAdjointMate_outward (τ : K.OrdTetrahedron) :
    (ᘁ(outward k S B c τ) :
        S (c.face τ.face2) ⊗ S (c.face τ.face0) ⟶ S (c.face τ.face3) ⊗ S (c.face τ.face1)) =
      ((β_ (S (c.face τ.face0)) (S (c.face τ.face2))).inv ≫ B _ _ _ (c.plus τ) ≫
          splitting k (B _ _ _) (c.minus τ)) ≫
        (β_ (S (c.face τ.face3)) (S (c.face τ.face1))).inv := by
  unfold outward
  rw [← comp_rightAdjointMate, ← comp_rightAdjointMate, ← comp_rightAdjointMate,
    leftAdjointMate_rightAdjointMate]
  simp only [Category.assoc]

variable [∀ a b c, Subsingleton (ι a b c)]
  (hB : ∀ (a b c : I) (i : ι a b c), IsIso (B a b c i))

include hB

/-- When the basis vectors are isomorphisms, the inward dumbbell of a tetrahedron followed by
the left mate of the outward one is the identity. -/
theorem inward_comp_outward (τ : K.OrdTetrahedron) :
    inward k S B c τ ≫ (ᘁ(outward k S B c τ)) = 𝟙 _ := by
  have := hB _ _ _ (c.plus τ)
  have := hB _ _ _ (c.minus τ)
  rw [leftAdjointMate_outward]
  unfold inward
  rw [splitting_eq_inv, splitting_eq_inv]
  simp

/-- When the basis vectors are isomorphisms, the left mate of the outward dumbbell of a
tetrahedron followed by the inward one is the identity. -/
theorem outward_comp_inward (τ : K.OrdTetrahedron) :
    (ᘁ(outward k S B c τ)) ≫ inward k S B c τ = 𝟙 _ := by
  have := hB _ _ _ (c.plus τ)
  have := hB _ _ _ (c.minus τ)
  rw [leftAdjointMate_outward]
  unfold inward
  rw [splitting_eq_inv, splitting_eq_inv]
  simp

end Dumbbell

section Unit

omit [BraidedCategory C] [RightRigidCategory C] in
/-- When the endomorphisms of the unit object are the scalars, a non-zero morphism
`𝟙 ⊗ 𝟙 ⟶ 𝟙` is an isomorphism. -/
theorem isIso_of_ne_zero_unit (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))
    {f : 𝟙_ C ⊗ 𝟙_ C ⟶ 𝟙_ C} (hf : f ≠ 0) : IsIso f := by
  obtain ⟨a, ha⟩ := exists_smul_id_eq hunit ((λ_ (𝟙_ C)).inv ≫ f)
  have hfa : f = a • (λ_ (𝟙_ C)).hom := by
    have h1 : f = (λ_ (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).inv ≫ f := by simp
    rw [h1, ← ha, Linear.comp_smul, Category.comp_id]
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hf (by rw [hfa, zero_smul])
  refine ⟨⟨a⁻¹ • (λ_ (𝟙_ C)).inv, ?_, ?_⟩⟩
  · rw [hfa, Linear.smul_comp, Linear.comp_smul, smul_smul, mul_inv_cancel₀ ha0, one_smul,
      Iso.hom_inv_id]
  · rw [hfa, Linear.smul_comp, Linear.comp_smul, smul_smul, inv_mul_cancel₀ ha0, one_smul,
      Iso.inv_hom_id]

variable {I : Type*} {ι : I → I → I → Type*} [∀ a b c, Subsingleton (ι a b c)]
  (B : ∀ a b c : I, Module.Basis (ι a b c) k (𝟙_ C ⊗ 𝟙_ C ⟶ 𝟙_ C))
  {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V} (c : Colouring K I ι)
  (hunit : Function.Bijective (algebraMap k (End (𝟙_ C))))

include hunit

/-- The inward dumbbell of unit labels is not zero. -/
theorem inward_unit_ne_zero (τ : K.OrdTetrahedron) :
    endScalar k (inward k (fun _ : I => 𝟙_ C) B c τ) ≠ 0 := by
  have h2 : Function.Bijective (algebraMap k (End (𝟙_ C ⊗ 𝟙_ C))) :=
    bijective_algebraMap_end_of_iso hunit (λ_ (𝟙_ C)).symm
  intro h0
  have h1 := inward_comp_outward k (fun _ : I => 𝟙_ C) B c
    (fun a b c' i => isIso_of_ne_zero_unit k hunit ((B a b c').ne_zero i)) τ
  rw [(endScalar_eq_zero_iff h2 _).1 h0, Limits.zero_comp] at h1
  exact id_ne_zero_of_bijective_algebraMap h2 h1.symm

/-- The scalar of the inward dumbbell of a tetrahedron with unit labels, a unit of the
field. -/
noncomputable def unitRatio (τ : K.OrdTetrahedron) : kˣ :=
  Units.mk0 (endScalar k (inward k (fun _ : I => 𝟙_ C) B c τ)) (inward_unit_ne_zero k B c hunit τ)

/-- The inward dumbbell of unit labels is a scalar multiple of the identity. -/
theorem inward_unit (τ : K.OrdTetrahedron) :
    inward k (fun _ : I => 𝟙_ C) B c τ = (unitRatio k B c hunit τ : k) • 𝟙 (𝟙_ C ⊗ 𝟙_ C) :=
  (endScalar_smul_id_eq (bijective_algebraMap_end_of_iso hunit (λ_ (𝟙_ C)).symm) _).symm

/-- The left mate of the outward dumbbell of unit labels is the inverse scalar multiple of
the identity. -/
theorem outward_unit (τ : K.OrdTetrahedron) :
    (ᘁ(outward k (fun _ : I => 𝟙_ C) B c τ) : 𝟙_ C ⊗ 𝟙_ C ⟶ 𝟙_ C ⊗ 𝟙_ C) =
      (((unitRatio k B c hunit τ)⁻¹ : kˣ) : k) • 𝟙 (𝟙_ C ⊗ 𝟙_ C) := by
  have h1 := inward_comp_outward k (fun _ : I => 𝟙_ C) B c
    (fun a b c' i => isIso_of_ne_zero_unit k hunit ((B a b c').ne_zero i)) τ
  rw [inward_unit k B c hunit, Linear.smul_comp, Category.id_comp] at h1
  have h2 := congrArg (fun f => (((unitRatio k B c hunit τ)⁻¹ : kˣ) : k) • f) h1
  simp only [smul_smul, Units.inv_mul, one_smul] at h2
  exact h2

omit hunit

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The closed network of scalar multiples of identities of unit objects, the last two being
the left mates of the morphisms of dual objects. -/
theorem network_smul_id (θ : 𝟭 C ≅ 𝟭 C) (a₄ a₂ a₀ a₃ a₁ : k)
    (d₃ d₁ : (𝟙_ C ⊗ 𝟙_ C)ᘁ ⟶ (𝟙_ C ⊗ 𝟙_ C)ᘁ)
    (h₃ : (ᘁd₃ : 𝟙_ C ⊗ 𝟙_ C ⟶ 𝟙_ C ⊗ 𝟙_ C) = a₃ • 𝟙 (𝟙_ C ⊗ 𝟙_ C))
    (h₁ : (ᘁd₁ : 𝟙_ C ⊗ 𝟙_ C ⟶ 𝟙_ C ⊗ 𝟙_ C) = a₁ • 𝟙 (𝟙_ C ⊗ 𝟙_ C)) :
    network θ (a₄ • 𝟙 (𝟙_ C ⊗ 𝟙_ C)) (a₂ • 𝟙 (𝟙_ C ⊗ 𝟙_ C)) (a₀ • 𝟙 (𝟙_ C ⊗ 𝟙_ C)) d₃ d₁ =
      (a₄ * a₂ * a₀ * a₃ * a₁) • ribbonDim θ (𝟙_ C ⊗ 𝟙_ C ⊗ 𝟙_ C) := by
  have hβ : (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 (𝟙_ C ⊗ 𝟙_ C) := by
    rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]
  have hβ' : (β_ (𝟙_ C) (𝟙_ C)).inv = 𝟙 (𝟙_ C ⊗ 𝟙_ C) := by
    rw [← cancel_epi (β_ (𝟙_ C) (𝟙_ C)).hom, Iso.hom_inv_id, hβ, Category.comp_id]
  unfold network ribbonDim
  rw [h₃, h₁, hβ, hβ']
  simp only [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
    Linear.smul_comp, Linear.comp_smul, ribbonTrace_smul, smul_smul]
  congr 1
  · ring
  · congr 1
    simp

/-- The mirror image of the closed network of scalar multiples of identities of unit
objects, the last three being the left mates of the morphisms of dual objects, for a ribbon
structure. -/
theorem networkMirror_smul_id {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) (a₁ a₃ a₀ a₂ a₄ : k)
    (d₀ d₂ d₄ : (𝟙_ C ⊗ 𝟙_ C)ᘁ ⟶ (𝟙_ C ⊗ 𝟙_ C)ᘁ)
    (h₀ : (ᘁd₀ : 𝟙_ C ⊗ 𝟙_ C ⟶ 𝟙_ C ⊗ 𝟙_ C) = a₀ • 𝟙 (𝟙_ C ⊗ 𝟙_ C))
    (h₂ : (ᘁd₂ : 𝟙_ C ⊗ 𝟙_ C ⟶ 𝟙_ C ⊗ 𝟙_ C) = a₂ • 𝟙 (𝟙_ C ⊗ 𝟙_ C))
    (h₄ : (ᘁd₄ : 𝟙_ C ⊗ 𝟙_ C ⟶ 𝟙_ C ⊗ 𝟙_ C) = a₄ • 𝟙 (𝟙_ C ⊗ 𝟙_ C)) :
    networkMirror θ (a₁ • 𝟙 (𝟙_ C ⊗ 𝟙_ C)) (a₃ • 𝟙 (𝟙_ C ⊗ 𝟙_ C)) d₀ d₂ d₄ =
      (a₁ * a₃ * a₀ * a₂ * a₄) • ribbonDim θ (𝟙_ C ⊗ 𝟙_ C ⊗ 𝟙_ C) := by
  have hβ : (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 (𝟙_ C ⊗ 𝟙_ C) := by
    rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]
  have hβ' : (β_ (𝟙_ C) (𝟙_ C)).inv = 𝟙 (𝟙_ C ⊗ 𝟙_ C) := by
    rw [← cancel_epi (β_ (𝟙_ C) (𝟙_ C)).hom, Iso.hom_inv_id, hβ, Category.comp_id]
  rw [networkMirror_eq θ hθ]
  unfold ribbonDim
  rw [h₀, h₂, h₄, hβ, hβ']
  simp only [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
    Linear.smul_comp, Linear.comp_smul, ribbonTrace_smul, smul_smul]
  congr 1
  · ring
  · congr 1
    simp

include hunit

open Classical in
/-- The 15j symbol of unit labels, for a ribbon structure: the product of the scalars of the
dumbbells of the five tetrahedra, those of the first, third and fifth inverted when the
4-simplex is not positive and those of the second and fourth when it is, times the dimension
of the unit object. -/
theorem fifteenJ_unit {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) (ξ : K.OrdFourSimplex)
    (positive : Prop) :
    fifteenJ.symbol k θ (fun _ : I => 𝟙_ C) B c ξ positive =
      ((if positive then
          unitRatio k B c hunit ξ.face4 * unitRatio k B c hunit ξ.face2 *
            unitRatio k B c hunit ξ.face0 * (unitRatio k B c hunit ξ.face3)⁻¹ *
            (unitRatio k B c hunit ξ.face1)⁻¹
        else (unitRatio k B c hunit ξ.face4 * unitRatio k B c hunit ξ.face2 *
            unitRatio k B c hunit ξ.face0 * (unitRatio k B c hunit ξ.face3)⁻¹ *
            (unitRatio k B c hunit ξ.face1)⁻¹)⁻¹ : kˣ) : k) *
        ribbonScalarDim k θ (𝟙_ C) := by
  have hdim : endScalar k (ribbonDim θ (𝟙_ C ⊗ 𝟙_ C ⊗ 𝟙_ C)) = ribbonScalarDim k θ (𝟙_ C) :=
    ribbonScalarDim_eq_of_iso k θ ((λ_ (𝟙_ C ⊗ 𝟙_ C)) ≪≫ λ_ (𝟙_ C))
  unfold fifteenJ.symbol
  split_ifs with h
  · rw [inward_unit k B c hunit, inward_unit k B c hunit, inward_unit k B c hunit,
      network_smul_id k θ _ _ _ _ _ _ _ (outward_unit k B c hunit _)
        (outward_unit k B c hunit _), endScalar_smul hunit, hdim]
    push_cast
    ring
  · rw [inward_unit k B c hunit, inward_unit k B c hunit,
      networkMirror_smul_id k hθ _ _ _ _ _ _ _ _ (outward_unit k B c hunit _)
        (outward_unit k B c hunit _) (outward_unit k B c hunit _), endScalar_smul hunit, hdim]
    push_cast
    simp only [mul_inv, inv_inv]
    ring

/-- Over an oriented triangulation of dimension four, with `P` the set of the 4-simplices of
sign `1`, the product of the symbols of unit labels, taken as positive on `P`, is, for a
ribbon structure, the dimension of the unit object to the power of the number of
4-simplices: the scalars of the dumbbells cancel. -/
theorem finprod_symbol_unit {X : Type*} [TopologicalSpace X] {T : TriangulationB X}
    (oT : T.Orientation 4) (P : Set T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex)
    (hP : ∀ ξ, ξ ∈ P ↔ ∃ s : T.Simplex 4, (∀ i, s.vertex i = ξ.toFun i) ∧ oT.sign s = 1)
    (c : Colouring T.complex.toPreAbstractSimplicialComplex I ι) {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : IsRibbon θ) :
    ∏ᶠ ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
        fifteenJ.symbol k θ (fun _ : I => 𝟙_ C) B c ξ (ξ ∈ P) =
      ribbonScalarDim k θ (𝟙_ C) ^
        Nat.card T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex := by
  have : Finite T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex :=
    Finite.of_equiv _ ordFourSimplexEquiv
  simp_rw [fifteenJ_unit k B c hunit hθ]
  have h := congrArg (Units.coeHom k) (finprod_dumbbell_eq_one oT P hP (unitRatio k B c hunit))
  rw [MonoidHom.map_finprod _ (Set.toFinite _), map_one] at h
  rw [finprod_mul_distrib (Set.toFinite _) (Set.toFinite _), finprod_const_eq_pow_card]
  change (∏ᶠ ξ, Units.coeHom k _) * _ = _
  rw [h, one_mul]

/-- Over an oriented triangulation of dimension four the product of the 15j symbols of unit
labels, for a ribbon structure of a semisimple category, is the dimension of the unit object
to the power of the number of 4-simplices. -/
theorem finprod_fifteenJ_unit [IsSemisimple C] {X : Type*} [TopologicalSpace X]
    {T : TriangulationB X}
    (oT : T.Orientation 4) (c : Colouring T.complex.toPreAbstractSimplicialComplex I ι)
    {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) :
    ∏ᶠ ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
        fifteenJ k θ (fun _ : I => 𝟙_ C) B oT c ξ =
      ribbonScalarDim k θ (𝟙_ C) ^
        Nat.card T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex := by
  simp_rw [fifteenJ_eq_symbol _ B hθ]
  exact finprod_symbol_unit k B hunit oT
    {ξ | ∃ s : T.Simplex 4, (∀ i, s.vertex i = ξ.toFun i) ∧ oT.sign s = 1} (fun _ => Iff.rfl) c hθ

end Unit

end CraneYetter
