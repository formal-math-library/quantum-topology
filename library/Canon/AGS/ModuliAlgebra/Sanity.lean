import Canon.AGS.ModuliAlgebra
import Canon.AGS.Monodromy.Sanity
import Canon.Hopf.FDRep.RibbonTwist
import Canon.Lemmas.AGS.BoundaryAlgebra
import Canon.Lemmas.AGS.RibbonRoot
import Canon.Lemmas.AGS.TriangularAlgebra
import Canon.Lemmas.DefectTQFT.AGS.ClassMonodromy
import Canon.Lemmas.DefectTQFT.AGS.InvolutiveStrand
import Canon.Lemmas.DefectTQFT.AGS.KirbyIntegral
import Canon.Lemmas.DefectTQFT.AGS.LoopElementNaturality
import Canon.Lemmas.FurtherTheory.AGS.FlatHolonomy
import Canon.Lemmas.FurtherTheory.AGS.MarkedOrder
import Canon.Lemmas.FurtherTheory.AGS.ModuliStar
import Canon.Lemmas.Hopf.Drinfeld
import Canon.Lemmas.Hopf.FDRepDrinfeld
import Canon.Lemmas.Hopf.UnitRMatrix
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.AlgebraOverModels
import Canon.Lemmas.TensorCat.ModularRep
import Canon.Lemmas.TensorCat.ModularityCriterion
import Canon.Lemmas.TensorCat.NormalisedModularRelation
import Canon.Lemmas.TensorCat.RibbonDual
import Canon.Lemmas.TensorCat.VecG.GaussSum
import Canon.Lemmas.TensorCat.VecG.Modular
import Canon.Lemmas.TensorCat.VecG.UnitaryModularModels
import Canon.TensorCat.Modular.Sanity
import Mathlib.Algebra.CharP.Algebra
import Mathlib.CategoryTheory.Monoidal.Conv
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Tests for quantum characters and moduli algebras

* In crossed sets the q-trace is the sum of the diagonal entries; an invariant element is stable
  under the group, and the product of invariant elements is that of their points; for rational
  matrices it is that of matrices, in their order.
* The q-trace is cyclic, and that of the unit matrix is the dimension, the same for an object and
  its dual.  For the representations of a ribbon Hopf algebra it is the trace of `M g` with
  `g = u⁻¹ v`, for a group the ordinary trace.
* The quantum character of a contractible loop is the dimension, and for the loop around the cilium
  it is the same for every root `κ`.
* The quantum characters of the loop with the matrices of a class `x` have the values
  `s_{x b} / d(x)`; these are the operators by which the quantum characters of the loop act on `x`,
  `-1` for the semion.
* The quantum characters of the two loops of a torus do not commute: at the semion they anticommute.
* The projection on trivial holonomy of a contractible loop is the unit: for the semion category,
  the representations of `S₃` and the super vector spaces.  The projection `χ^a` at the unit class
  is `χ⁰`; it picks the class `a` out of the characters of a class, for `ℤ/3` and for the semion of
  dimension `-1`, and for characters with the fusion rules the projections are orthogonal.
* The matrices of the loops and of the loop around the cilium are natural, so the projections may
  be formed with any representatives of the simple objects.
* On every surface the quantum characters of the loop around the cilium and of the loops around the
  marked points are central and obey the fusion rules, and the projections `χ^a` are central
  orthogonal idempotents with sum `1`.  An element is fixed by `χ^a` when the characters have on it
  the values of `a`, and by `χ⁰` of the cilium when the holonomy is trivial on it.  In a unitary
  category `(c^a)^* = c^ā` for the `*` of the graph algebra, and the projections are self-adjoint.
  The S-matrix has the properties that the source lists.
* The part of the invariant elements cut out by a projection is unique; by `0` it is the zero
  ring, by the unit it is not; with a projection that is not central there is none.
* The moduli algebra is the algebra of operators on the states, the morphisms from the unit object
  to `F^g ⊗ K_m ⊗ ⋯ ⊗ K₁`: their number is a fusion coefficient for the sphere with three marked
  points and that of the simple objects for the torus.  The sphere with one marked point has the
  zero ring unless the label is the unit class, and then it has not.
* Without modularity there is no moduli algebra: for the group of order `2` in characteristic `2`.
* In a unitary modular category the moduli algebra has the `*` of the graph algebra: conjugate
  transposition of the complex matrices whose size is the number of states.  On the sphere it is
  complex conjugation, not the identity.  The semion category is an example.
-/

namespace AGS.ModuliAlgebraSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj TensorCat
open CategoryTheory.CrossedRel
open TensorCat.Pointed groupCohomology
open DefectTQFT (characterProjection)
open FurtherTheory.AGS

attribute [local instance 2000] IsMultitensor.toIsLocallyFinite IsMultifusion.toIsMultitensor

universe w v u

section Crossed

variable {G : Type} [Group G]

/-- In crossed sets the q-trace sums the diagonal entries of the matrix. -/
theorem rel_quantumTrace {A : CrossedRel G} (M : Monodromy A) (V : CrossedRel G) (q : A.α) :
    Hom.rel (quantumTrace (MonodromySanity.degTwist G) M V) PUnit.unit q ↔
      ∃ v : V.α, Hom.rel (M V) ((v, v) : V.α × V.α) q := by
  have hd : ∀ x : V.α, V.deg (V.deg x • x) = V.deg x := fun x => by
    rw [V.deg_smul, mul_inv_cancel_right]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨⟨x, y⟩, hxy, ⟨x', y'⟩, ⟨hx, hy⟩, hβ⟩, h⟩
    obtain rfl : x = y := hxy
    obtain rfl : x = y' := hy
    have hx' : V.deg x • x = x' := hx
    subst hx'
    have hβ' : ((V.deg (V.deg x • x) • x : V.α), (V.deg x • x : V.α)) = (a, b) := hβ
    rw [hd, Prod.mk.injEq] at hβ'
    obtain ⟨rfl, rfl⟩ := hβ'
    exact ⟨V.deg x • x, h⟩
  · rintro ⟨v, h⟩
    have he : V.deg ((V.deg v)⁻¹ • v) = V.deg v := by
      rw [V.deg_smul, inv_inv, inv_mul_cancel, _root_.one_mul]
    refine ⟨(v, v), ⟨((V.deg v)⁻¹ • v, (V.deg v)⁻¹ • v), rfl, (v, (V.deg v)⁻¹ • v), ⟨?_, rfl⟩, ?_⟩,
      h⟩
    · show V.deg ((V.deg v)⁻¹ • v) • (V.deg v)⁻¹ • v = v
      rw [he, smul_inv_smul]
    · show (V.deg v • (V.deg v)⁻¹ • v, v) = (v, v)
      rw [smul_inv_smul]

/-- The product of two invariant elements in crossed sets is the product of their points. -/
theorem rel_invariantMul {A : CrossedRel G} [MonObj A] (x y : 𝟙_ (CrossedRel G) ⟶ A) (q : A.α) :
    Hom.rel (invariantMul x y) PUnit.unit q ↔
      ∃ a b : A.α, Hom.rel x PUnit.unit a ∧ Hom.rel y PUnit.unit b ∧
        Hom.rel μ[A] ((a, b) : A.α × A.α) q := by
  constructor
  · rintro ⟨⟨_, _⟩, -, ⟨a, b⟩, ⟨h₁, h₂⟩, h⟩
    exact ⟨a, b, h₁, h₂, h⟩
  · rintro ⟨a, b, h₁, h₂, h⟩
    exact ⟨(PUnit.unit, PUnit.unit), rfl, (a, b), ⟨h₁, h₂⟩, h⟩

/-- An invariant element takes with every point its translates by the group. -/
theorem rel_invariant {A : CrossedRel G} (x : 𝟙_ (CrossedRel G) ⟶ A) {a : A.α}
    (h : Hom.rel x PUnit.unit a) (g : G) : Hom.rel x PUnit.unit (g • a) :=
  smul_rel x g h

/-- A single point that the group moves is no invariant element: in the free crossed set of degree
`1` of a non-trivial group. -/
theorem not_exists_single_invariant [Nontrivial G] (a : G) :
    ¬ ∃ x : 𝟙_ (CrossedRel G) ⟶ orbit (1 : G), ∀ b : G, Hom.rel x PUnit.unit b ↔ b = a := by
  rintro ⟨x, hx⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact hg (mul_eq_right.1 ((hx (g * a)).1 (smul_rel x g ((hx a).2 rfl))))

end Crossed

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} [MonObj A]

/-- The unit is neutral for the product of invariant elements. -/
theorem invariantMul_one (x : 𝟙_ C ⟶ A) :
    invariantMul η[A] x = x ∧ invariantMul x η[A] = x := by
  constructor
  · rw [invariantMul, MonoidalCategory.tensorHom_def', Category.assoc, MonObj.one_mul,
      leftUnitor_naturality, Iso.inv_hom_id_assoc]
  · rw [invariantMul, MonoidalCategory.tensorHom_def, Category.assoc, MonObj.mul_one,
      rightUnitor_naturality, unitors_inv_equal, Iso.inv_hom_id_assoc]

/-- The product of invariant elements is associative, so with `invariantMul_one` and
`invariantMul_sum_smul` the invariant elements form an algebra. -/
theorem invariantMul_assoc (x y z : 𝟙_ C ⟶ A) :
    invariantMul (invariantMul x y) z = invariantMul x (invariantMul y z) := by
  have h1 : (invariantMul x y ⊗ₘ z) = (λ_ (𝟙_ C)).inv ▷ 𝟙_ C ≫ ((x ⊗ₘ y) ⊗ₘ z) ≫ μ[A] ▷ A := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    simp [invariantMul]
  have h2 : (x ⊗ₘ invariantMul y z) = 𝟙_ C ◁ (λ_ (𝟙_ C)).inv ≫ (x ⊗ₘ (y ⊗ₘ z)) ≫ A ◁ μ[A] := by
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    simp [invariantMul]
  conv_lhs => rw [invariantMul, h1]
  conv_rhs => rw [invariantMul, h2]
  simp only [Category.assoc, MonObj.mul_assoc]
  rw [associator_naturality_assoc]
  monoidal

attribute [local instance] ComonObj.instTensorUnit in
/-- The product of invariant elements is that of Mathlib's convolution monoid on the morphisms from
the unit object to the algebra. -/
theorem conv_mul_eq (x y : Conv (𝟙_ C) A) : x * y = invariantMul x y := by
  refine Eq.trans ?_ (congrArg ((λ_ (𝟙_ C)).inv ≫ · ≫ μ[A])
    (MonoidalCategory.tensorHom_def (x : 𝟙_ C ⟶ A) (y : 𝟙_ C ⟶ A)).symm)
  rw [Conv.mul_eq, Category.assoc]
  rfl

/-- An algebra map carries products of invariant elements to products. -/
theorem invariantMul_comp {B : C} [MonObj B] (φ : A ⟶ B) (h : (φ ⊗ₘ φ) ≫ μ[B] = μ[A] ≫ φ)
    (x y : 𝟙_ C ⟶ A) : invariantMul (x ≫ φ) (y ≫ φ) = invariantMul x y ≫ φ := by
  rw [invariantMul, invariantMul, ← tensorHom_comp_tensorHom, Category.assoc, h]
  simp only [Category.assoc]

variable [BraidedCategory C] [RightRigidCategory C]

/-- The q-trace of the unit matrix is the dimension. -/
theorem quantumTrace_one (θ : 𝟭 C ≅ 𝟭 C) (V : C) :
    quantumTrace θ (1 : Monodromy A) V = (ribbonDim θ V : 𝟙_ C ⟶ 𝟙_ C) ≫ η[A] := by
  rw [ribbonDim, ribbonTrace_eq_braiding_comp_evaluation, Category.id_comp]
  show (η_ V (Vᘁ : C) ≫ _ ≫ _) ≫ (ε_ V (Vᘁ : C) ≫ η[A]) = _
  simp only [Category.assoc]

/-- With a ribbon twist it is the same for an object and its dual. -/
theorem quantumTrace_one_rightDual {θ : 𝟭 C ≅ 𝟭 C} (h : IsRibbon θ) (V : C) :
    quantumTrace θ (1 : Monodromy A) (Vᘁ : C) = quantumTrace θ (1 : Monodromy A) V := by
  rw [quantumTrace_one, quantumTrace_one, ribbonDim_rightDual h]

omit [MonObj A] in
/-- **The q-trace is cyclic**: the two products of a matrix `N`, with rows in `W` and columns in
`V`, and a morphism `f` from `W` to `V` have the same q-trace. -/
theorem quantumTrace_comm (θ : 𝟭 C ≅ 𝟭 C) {V W : C} (f : W ⟶ V) (N : (Wᘁ : C) ⊗ V ⟶ A)
    {M M' : Monodromy A} (hM : M V = rightAdjointMate f ▷ V ≫ N)
    (hM' : M' W = (Wᘁ : C) ◁ f ≫ N) : quantumTrace θ M V = quantumTrace θ M' W := by
  have h : η_ W (Wᘁ : C) ≫ f ▷ (Wᘁ : C) = η_ V (Vᘁ : C) ≫ V ◁ rightAdjointMate f :=
    (coevaluation_comp_rightAdjointMate f).symm
  have h1 : (β_ W (Wᘁ : C)).hom ≫ (Wᘁ : C) ◁ f = f ▷ (Wᘁ : C) ≫ (β_ V (Wᘁ : C)).hom :=
    (BraidedCategory.braiding_naturality_left f _).symm
  have h2 : (β_ V (Vᘁ : C)).hom ≫ rightAdjointMate f ▷ V =
      V ◁ rightAdjointMate f ≫ (β_ V (Wᘁ : C)).hom :=
    (BraidedCategory.braiding_naturality_right V _).symm
  have h3 : θ.hom.app W ▷ (Wᘁ : C) ≫ f ▷ (Wᘁ : C) = f ▷ (Wᘁ : C) ≫ θ.hom.app V ▷ (Wᘁ : C) := by
    rw [← comp_whiskerRight, ← comp_whiskerRight]
    exact congrArg (· ▷ (Wᘁ : C)) (θ.hom.naturality f).symm
  have h4 : θ.hom.app V ▷ (Vᘁ : C) ≫ V ◁ rightAdjointMate f =
      V ◁ rightAdjointMate f ≫ θ.hom.app V ▷ (Wᘁ : C) := (whisker_exchange _ _).symm
  rw [quantumTrace, quantumTrace, hM, hM']
  simp only [Category.assoc]
  rw [reassoc_of% h2, reassoc_of% h1, reassoc_of% h4, reassoc_of% h3, reassoc_of% h]

omit [MonObj A] in
/-- It does not change when the matrix is conjugated by an automorphism of `V`. -/
theorem quantumTrace_conj (θ : 𝟭 C ≅ 𝟭 C) {V : C} (f : V ≅ V) {M M' : Monodromy A}
    (h : M' V = rightAdjointMate f.inv ▷ V ≫ (Vᘁ : C) ◁ f.hom ≫ M V) :
    quantumTrace θ M' V = quantumTrace θ M V := by
  have e : (Vᘁ : C) ◁ f.inv ≫ (Vᘁ : C) ◁ f.hom = 𝟙 _ := by
    rw [← whiskerLeft_comp, f.inv_hom_id, whiskerLeft_id]
  exact quantumTrace_comm θ f.inv _ h ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ M V) e).trans (Category.id_comp _))).symm

/-- The quantum character of a contractible loop, of monodromy `κ⁻¹`, is the dimension for the
twist `κ⁻²`. -/
theorem quantumCharacter_trivial {κ θ : 𝟭 C ≅ 𝟭 C} (hκ : κ ≪≫ κ = θ.symm) (V : C) :
    quantumCharacter κ (Monodromy.scale κ (-1) (1 : Monodromy A)) V =
      (ribbonDim θ V : 𝟙_ C ⟶ 𝟙_ C) ≫ η[A] := by
  rw [quantumCharacter_eq_quantumTrace hκ, Monodromy.scale_scale, add_neg_cancel,
    Monodromy.scale_zero, quantumTrace_one]

/-- The quantum characters of the loop around the cilium are the same for every root `κ` of the
inverse twist. -/
theorem quantumCharacter_root {κ κ' θ : 𝟭 C ≅ 𝟭 C} (hκ : κ ≪≫ κ = θ.symm)
    (hκ' : κ' ≪≫ κ' = θ.symm) (F : BraidedCategory.CoendAlgebra C)
    [∀ X : C, (tensorLeft X).IsLeftAdjoint] {g : ℕ} {M M' : Monodromy (graphAlgebra F g).X}
    (hM : IsBoundaryMonodromy κ F g 0 M) (hM' : IsBoundaryMonodromy κ' F g 0 M') (V : C) :
    quantumCharacter κ M V = quantumCharacter κ' M' V := by
  obtain ⟨-, a, b, ha, hb, h⟩ := (isBoundaryMonodromy_unmarked_iff F hκ g M).1 hM
  obtain ⟨-, a', b', ha', hb', h'⟩ := (isBoundaryMonodromy_unmarked_iff F hκ' g M').1 hM'
  obtain rfl : a = a' := funext fun i => Units.ext ((ha i).trans (ha' i).symm)
  obtain rfl : b = b' := funext fun i => Units.ext ((hb i).trans (hb' i).symm)
  rw [quantumCharacter_eq_quantumTrace hκ, quantumCharacter_eq_quantumTrace hκ', quantumTrace,
    quantumTrace, h V, h' V]

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] (θ : 𝟭 C ≅ 𝟭 C)

omit [MonObj A] in
/-- The q-trace of a scalar matrix is the dimension times its entry. -/
theorem quantumTrace_scalarFamily [IsFusion k C] (x : 𝟙_ C ⟶ A) (V : C) :
    quantumTrace θ (scalarFamily x) V = ribbonScalarDim k θ V • x := by
  have e : quantumTrace θ (scalarFamily x) V = (ribbonDim θ V : 𝟙_ C ⟶ 𝟙_ C) ≫ x := by
    rw [ribbonDim, ribbonTrace_eq_braiding_comp_evaluation, Category.id_comp]
    show (η_ V (Vᘁ : C) ≫ _ ≫ _) ≫ (ε_ V (Vᘁ : C) ≫ x) = _
    simp only [Category.assoc]
  rw [e, ← ModularSanity.ribbonScalarDim_smul_id_unit k θ IsFusion.unit_end, Linear.smul_comp,
    Category.id_comp]

omit [MonObj A] in
/-- For a pre-modular category of non-zero dimension the weighted sum of the q-traces of the
matrices `ε_V ≫ x` is `x`. -/
theorem traceProjection_evaluation (h : IsPremodular k θ) (hD : premodularDim k θ ≠ 0)
    (x : 𝟙_ C ⟶ A) :
    traceProjection k θ (show Monodromy A from fun V => ε_ V (Vᘁ : C) ≫ x) = x := by
  have := h.1
  have : Finite (TensorCat.SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (TensorCat.SimpleClass C)
  have e : ∀ a : TensorCat.SimpleClass C, ribbonScalarDim k θ a.out •
      quantumTrace θ (show Monodromy A from fun V => ε_ V (Vᘁ : C) ≫ x) a.out =
        (ribbonScalarDim k θ a.out ^ 2) • x := fun a => by
    rw [pow_two, ← smul_smul]
    exact congrArg _ (quantumTrace_scalarFamily k θ x a.out)
  rw [traceProjection, finsum_congr e, finsum_eq_sum_of_fintype, ← Finset.sum_smul,
    ← ModularSanity.premodularDim_eq_sum k θ h, smul_smul, inv_mul_cancel₀ hD, one_smul]

/-- The projection on trivial holonomy of a contractible loop is the unit. -/
theorem flatnessProjection_trivial {κ : 𝟭 C ≅ 𝟭 C} (hκ : κ ≪≫ κ = θ.symm) (h : IsPremodular k θ)
    (hD : premodularDim k θ ≠ 0) :
    flatnessProjection k κ (Monodromy.scale κ (-1) (1 : Monodromy A)) = η[A] := by
  rw [flatnessProjection_eq_traceProjection k hκ, Monodromy.scale_scale, add_neg_cancel,
    Monodromy.scale_zero]
  exact traceProjection_evaluation k θ h hD η[A]

omit [BraidedCategory C] [RightRigidCategory C] in
/-- Two algebras cut out by one projection are isomorphic. -/
theorem nonempty_algEquiv {p : 𝟙_ C ⟶ A} {R S : Type*} [Ring R] [Algebra k R] [Ring S]
    [Algebra k S] (hR : IsCornerAlgebra k p R) (hS : IsCornerAlgebra k p S) :
    Nonempty (R ≃ₐ[k] S) := by
  obtain ⟨-, -, e, he⟩ := hR
  obtain ⟨-, -, f, hf⟩ := hS
  exact ⟨(exists_algEquiv_of_isCornerMap he hf).choose⟩

omit [BraidedCategory C] [RightRigidCategory C] [MonObj A] in
/-- Cut out by the unit of the algebra `𝟙` is the field. -/
theorem isCornerAlgebra_unit [IsFusion k C] :
    IsCornerAlgebra k (η[𝟙_ C] : 𝟙_ C ⟶ 𝟙_ C) k := by
  have hmul : ∀ x y : 𝟙_ C ⟶ 𝟙_ C, invariantMul x y = x ≫ y := fun x y => by
    show (λ_ (𝟙_ C)).inv ≫ (x ⊗ₘ y) ≫ (λ_ (𝟙_ C)).hom = x ≫ y
    rw [MonoidalCategory.tensorHom_def, Category.assoc, leftUnitor_naturality, unitors_equal,
      rightUnitor_naturality_assoc, unitors_inv_equal, Iso.inv_hom_id_assoc]
  have hη : η[𝟙_ C] = 𝟙 (𝟙_ C) := rfl
  let f : k →ₗ[k] (𝟙_ C ⟶ 𝟙_ C) :=
    { toFun := fun a => a • 𝟙 _
      map_add' := fun a b => add_smul a b _
      map_smul' := fun a b => mul_smul a b _ }
  have hf : Function.Bijective f := by
    have := (IsFusion.unit_end (k := k) (C := C))
    exact this
  let e := LinearEquiv.ofBijective f hf
  refine ⟨?_, fun x => ?_, e.symm.toLinearMap, e.symm.surjective, fun x y => ?_, ?_, fun x => ?_⟩
  · rw [hmul, hη, Category.comp_id]
  · rw [hmul, hmul, hη, Category.id_comp, Category.comp_id]
  · obtain ⟨a, rfl⟩ := e.surjective x
    obtain ⟨b, rfl⟩ := e.surjective y
    apply e.injective
    rw [LinearEquiv.coe_coe, e.apply_symm_apply, e.symm_apply_apply, e.symm_apply_apply, hmul]
    show (a • 𝟙 _) ≫ (b • 𝟙 _) = (a * b) • 𝟙 (𝟙_ C)
    rw [Linear.smul_comp, Category.id_comp, smul_smul]
  · apply e.injective
    rw [LinearEquiv.coe_coe, e.apply_symm_apply, hη]
    exact (one_smul k _).symm
  · rw [hmul, hη, Category.id_comp]
    exact LinearEquiv.map_eq_zero_iff e.symm

omit [BraidedCategory C] [RightRigidCategory C] [MonObj A] in
/-- It is not the plane. -/
theorem not_isCornerAlgebra_unit_plane [IsFusion k C] :
    ¬ IsCornerAlgebra k (η[𝟙_ C] : 𝟙_ C ⟶ 𝟙_ C) (k × k) := fun h => by
  obtain ⟨e⟩ := nonempty_algEquiv k (isCornerAlgebra_unit k) h
  have := e.toLinearEquiv.finrank_eq
  rw [Module.finrank_self, Module.finrank_prod, Module.finrank_self] at this
  exact absurd this (by norm_num)

variable [MonoidalPreadditive C]

omit [BraidedCategory C] [RightRigidCategory C] in
/-- Cut out by `0` is the zero ring. -/
theorem isCornerAlgebra_zero : IsCornerAlgebra k (0 : 𝟙_ C ⟶ A) PUnit := by
  have hl : ∀ x : 𝟙_ C ⟶ A, invariantMul (0 : 𝟙_ C ⟶ A) x = 0 := fun x => by
    rw [invariantMul, MonoidalPreadditive.zero_tensor, zero_comp, comp_zero]
  have hr : ∀ x : 𝟙_ C ⟶ A, invariantMul x (0 : 𝟙_ C ⟶ A) = 0 := fun x => by
    rw [invariantMul, MonoidalPreadditive.tensor_zero, zero_comp, comp_zero]
  exact ⟨hl 0, fun x => (hl x).trans (hr x).symm, 0, fun y => ⟨0, rfl⟩, fun x y => rfl, rfl,
    fun x => iff_of_true rfl (hl x)⟩

omit [BraidedCategory C] [RightRigidCategory C] [MonoidalPreadditive C] in
/-- Cut out by the unit it is not the zero ring, unless the unit vanishes. -/
theorem not_isCornerAlgebra_one (hη : η[A] ≠ 0) :
    ¬ IsCornerAlgebra k (η[A] : 𝟙_ C ⟶ A) PUnit := by
  rintro ⟨-, -, e, -, -, -, he⟩
  have h := (he η[A]).1 rfl
  rw [(invariantMul_one _).1] at h
  exact hη h

end General

section Projections

open DefectTQFT (smul_smul_finsum_sPairing_dual sum_sPairing_dual_mul_sMatrix)

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {A : C}

/-- At the unit class the projection is the projection on trivial holonomy. -/
theorem characterProjection_unit [IsAlgClosed k] [IsFusion k C] (h : IsRibbon θ) (M : Monodromy A) :
    characterProjection k θ M (SimpleClass.unit k C) = traceProjection k θ M := by
  have e : ∀ b : TensorCat.SimpleClass C,
      endScalar k (sPairing θ (SimpleClass.unit k C).out ((b.out)ᘁ : C)) =
        ribbonScalarDim k θ b.out := fun b => by
    obtain ⟨i⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
    obtain ⟨j⟩ := SimpleClass.nonempty_dual_out_iso k b ((b.out)ᘁ : C)
    rw [sPairing_congr θ (Iso.refl _) j.symm, ← ModularSanity.ribbonScalarDim_dual k θ
      ⟨inferInstance, h⟩ b]
    exact sMatrix_unit_left k θ (SimpleClass.dual k b)
  rw [characterProjection, traceProjection, ribbonScalarDim_unit_out k θ h.1, one_smul]
  simp only [e]

/-- **The projection on trivial holonomy is the member `χ⁰` of the family `χ^a`.** -/
theorem flatnessProjection_eq_characterProjection [IsAlgClosed k] [IsFusion k C] {κ : 𝟭 C ≅ 𝟭 C}
    (h : IsRibbon (κ ≪≫ κ).symm) (M : Monodromy A) :
    flatnessProjection k κ M = characterProjection k (κ ≪≫ κ).symm (Monodromy.scale κ 1 M)
      (SimpleClass.unit k C) :=
  (characterProjection_unit k h _).symm

variable [IsAlgClosed k] [Fintype (TensorCat.SimpleClass C)]

/-- **The projection reads off a class.** If the characters of `M` are those of the class `x`,
the projection at `a` is `u` for `a = x` and `0` otherwise. -/
theorem characterProjection_of_character [DecidableEq (TensorCat.SimpleClass C)]
    (h : IsModular k θ) (M : Monodromy A) (x : TensorCat.SimpleClass C) (u : 𝟙_ C ⟶ A)
    (hM : ∀ b : TensorCat.SimpleClass C,
      quantumTrace θ M b.out = (sMatrix k θ x b / ribbonScalarDim k θ x.out) • u)
    (a : TensorCat.SimpleClass C) :
    characterProjection k θ M a = if a = x then u else 0 := by
  rw [characterProjection]
  simp only [hM]
  exact smul_smul_finsum_sPairing_dual h a x u

/-- In a modular category the projections add up to the character of the unit object. -/
theorem sum_characterProjection [IsFusion k C]
    (h : IsModular k θ) (M : Monodromy A) :
    ∑ a : TensorCat.SimpleClass C, characterProjection k θ M a =
      quantumTrace θ M (SimpleClass.unit k C).out := by
  classical
  have hD : premodularDim k θ ≠ 0 := (h.isUnit_premodularDim k).ne_zero
  have hs : ∀ b : TensorCat.SimpleClass C, ∑ a : TensorCat.SimpleClass C,
      ribbonScalarDim k θ a.out * endScalar k (sPairing θ a.out ((b.out)ᘁ : C)) =
        if b = SimpleClass.unit k C then premodularDim k θ else 0 := fun b => by
    obtain ⟨j⟩ := SimpleClass.nonempty_dual_out_iso k b ((b.out)ᘁ : C)
    simp only [fun a : TensorCat.SimpleClass C =>
      show endScalar k (sPairing θ a.out ((b.out)ᘁ : C)) =
          sMatrix k θ a (SimpleClass.dual k b) by rw [sMatrix, sPairing_congr θ (Iso.refl _) j],
      h.1.2.sum_ribbonScalarDim_mul_sMatrix k (h.isUnit_det_sMatrix k)]
    refine if_congr ⟨fun e => ?_, fun e => ?_⟩ rfl rfl
    · rw [← SimpleClass.dual_dual k b, e, SimpleClass.dual_unit]
    · rw [e, SimpleClass.dual_unit]
  simp only [characterProjection, finsum_eq_sum_of_fintype, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← Finset.mul_sum, hs]
  rw [Finset.sum_eq_single (SimpleClass.unit k C) (fun b _ hb => by simp [if_neg hb])
    fun hx => absurd (Finset.mem_univ _) hx, if_pos rfl, inv_mul_cancel₀ hD, one_smul]

omit [BraidedCategory C] [RightRigidCategory C] [IsAlgClosed k]
  [Fintype (TensorCat.SimpleClass C)] in
/-- The product of invariant elements is bilinear. -/
theorem invariantMul_sum_smul [MonoidalPreadditive C] [MonoidalLinear k C] [MonObj A] {ι : Type*}
    [Fintype ι] (f g : ι → k) (u v : ι → (𝟙_ C ⟶ A)) :
    invariantMul (∑ i, f i • u i) (∑ j, g j • v j) =
      ∑ i, ∑ j, (f i * g j) • invariantMul (u i) (v j) := by
  simp only [invariantMul, MonoidalCategory.tensorHom_def, sum_whiskerRight, whiskerLeft_sum,
    MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Preadditive.sum_comp,
    Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [_root_.mul_comm]

/-- The characters are recovered from the projections. -/
theorem quantumTrace_eq_sum [IsFusion k C] (h : IsModular k θ) (M : Monodromy A)
    (b : TensorCat.SimpleClass C) :
    quantumTrace θ M b.out = ∑ x : TensorCat.SimpleClass C,
      (sMatrix k θ x b / ribbonScalarDim k θ x.out) • characterProjection k θ M x := by
  classical
  have hD : premodularDim k θ ≠ 0 := (h.isUnit_premodularDim k).ne_zero
  have ho : ∀ b' : TensorCat.SimpleClass C, ∑ x : TensorCat.SimpleClass C,
      sMatrix k θ x b * endScalar k (sPairing θ x.out ((b'.out)ᘁ : C)) =
        if b' = b then premodularDim k θ else 0 := fun b' => by
    rw [← sum_sPairing_dual_mul_sMatrix h b' b]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_comm, sMatrix_symm k θ b x]
    congr 1
    have hs := h.1.2.dualSMatrix_symm k (θ := θ) x b'
    simp only [dualSMatrix_apply] at hs
    rw [sPairing_symm θ x.out ((b'.out)ᘁ : C), sPairing_symm θ b'.out ((x.out)ᘁ : C)]
    exact hs.symm
  simp only [characterProjection, finsum_eq_sum_of_fintype, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have e : ∀ x b' : TensorCat.SimpleClass C,
      sMatrix k θ x b / ribbonScalarDim k θ x.out * ((premodularDim k θ)⁻¹ *
        (ribbonScalarDim k θ x.out * endScalar k (sPairing θ x.out ((b'.out)ᘁ : C)))) =
      (premodularDim k θ)⁻¹ *
        (sMatrix k θ x b * endScalar k (sPairing θ x.out ((b'.out)ᘁ : C))) := fun x b' => by
    have := ribbonScalarDim_ne_zero k θ x.out
    field_simp
  simp only [e, ← Finset.mul_sum, ho]
  rw [Finset.sum_eq_single b (fun b' _ hb => by simp [if_neg hb])
    fun hx => absurd (Finset.mem_univ _) hx, if_pos rfl, inv_mul_cancel₀ hD, one_smul]

variable [DecidableEq (TensorCat.SimpleClass C)]

/-- If the characters of `M` multiply by the fusion rules, the projections are orthogonal
idempotents. -/
theorem invariantMul_characterProjection [MonoidalPreadditive C] [MonoidalLinear k C]
    [IsFusion k C] [MonObj A] (h : IsModular k θ) (M : Monodromy A)
    (hM : ∀ b b' : TensorCat.SimpleClass C,
      invariantMul (quantumTrace θ M b.out) (quantumTrace θ M b'.out) =
        ∑ w : TensorCat.SimpleClass C,
          (fusionCoeff k b.out b'.out w.out : k) • quantumTrace θ M w.out)
    (a a' : TensorCat.SimpleClass C) :
    invariantMul (characterProjection k θ M a) (characterProjection k θ M a') =
      if a = a' then characterProjection k θ M a else 0 := by
  have hv : ∀ b b' : TensorCat.SimpleClass C,
      invariantMul (quantumTrace θ M b.out) (quantumTrace θ M b'.out) =
        ∑ x : TensorCat.SimpleClass C, (sMatrix k θ x b / ribbonScalarDim k θ x.out *
          (sMatrix k θ x b' / ribbonScalarDim k θ x.out)) • characterProjection k θ M x := by
    intro b b'
    rw [hM b b']
    simp only [quantumTrace_eq_sum k h M, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    refine Finset.sum_congr rfl fun x _ => congrArg (· • _) ?_
    have := ribbonScalarDim_ne_zero k θ x.out
    rw [div_mul_div_comm, sMatrix_mul_sMatrix k θ h.1.2.1 x b b']
    simp only [mul_div, ← Finset.sum_div]
    field_simp
  have ha : ∀ a x : TensorCat.SimpleClass C, ∑ b : TensorCat.SimpleClass C,
      (premodularDim k θ)⁻¹ * (ribbonScalarDim k θ a.out *
        endScalar k (sPairing θ a.out ((b.out)ᘁ : C))) *
          (sMatrix k θ x b / ribbonScalarDim k θ x.out) = if a = x then 1 else 0 := by
    intro a x
    simp only [_root_.mul_assoc, ← Finset.mul_sum, mul_div, ← Finset.sum_div,
      sum_sPairing_dual_mul_sMatrix h a x]
    have := ribbonScalarDim_ne_zero k θ x.out
    have hD : premodularDim k θ ≠ 0 := (h.isUnit_premodularDim k).ne_zero
    split_ifs with e
    · subst e; field_simp
    · simp
  have hc : ∀ c : TensorCat.SimpleClass C, characterProjection k θ M c =
      ∑ b : TensorCat.SimpleClass C, ((premodularDim k θ)⁻¹ * (ribbonScalarDim k θ c.out *
        endScalar k (sPairing θ c.out ((b.out)ᘁ : C)))) • quantumTrace θ M b.out := fun c => by
    simp only [characterProjection, finsum_eq_sum_of_fintype, Finset.smul_sum, smul_smul]
  set P := characterProjection k θ M with hP
  rw [hc a, hc a', invariantMul_sum_smul]
  trans ∑ x : TensorCat.SimpleClass C,
      ((if a = x then (1 : k) else 0) * if a' = x then (1 : k) else 0) • P x
  · simp only [← ha, Finset.sum_mul_sum, Finset.sum_smul, hv, Finset.smul_sum, smul_smul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun b' _ => ?_
    congr 1
    ring
  · by_cases e : a = a'
    · subst e
      simp [ite_smul, hc]
    · rw [if_neg e]
      exact Finset.sum_eq_zero fun x _ => by
        by_cases e' : a = x
        · subst e'; simp [Ne.symm e]
        · simp [e']

end Projections

section Representatives

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {κ : 𝟭 C ≅ 𝟭 C}
  (F : BraidedCategory.CoendAlgebra C) [∀ X : C, (tensorLeft X).IsLeftAdjoint]

/-- **The choice of simple objects is harmless**: the projection on trivial holonomy of the loop
around the cilium may be formed with any objects `s a` of the simple classes `a`. -/
theorem flatnessProjection_representatives {g m : ℕ} {M : Monodromy (graphAlgebra F g m).X}
    (hM : IsBoundaryMonodromy κ F g m M) (s : TensorCat.SimpleClass C → C)
    (hs : ∀ a, Nonempty (s a ≅ a.out)) :
    flatnessProjection k κ M = (premodularDim k (κ ≪≫ κ).symm)⁻¹ •
      ∑ᶠ a, ribbonScalarDim k (κ ≪≫ κ).symm (s a) • quantumCharacter κ M (s a) :=
  (isNatural_boundaryMonodromy F hM).flatnessProjection_eq k κ s hs

/-- So may the projections `χ^a` of a loop. -/
theorem characterProjection_representatives {n : ℕ} (P : GluingPattern n) (i : Fin n)
    (s : TensorCat.SimpleClass C → C) (hs : ∀ a, Nonempty (s a ≅ a.out))
    (a : TensorCat.SimpleClass C) :
    characterProjection k (κ ≪≫ κ).symm (Monodromy.scale κ 1 (loopMonodromy κ P F i)) a =
      (premodularDim k (κ ≪≫ κ).symm)⁻¹ • ribbonScalarDim k (κ ≪≫ κ).symm (s a) •
        ∑ᶠ b, endScalar k (sPairing (κ ≪≫ κ).symm (s a) ((s b)ᘁ : C)) •
          quantumCharacter κ (loopMonodromy κ P F i) (s b) :=
  ((isNatural_loopMonodromy F κ P i).scale κ 1).characterProjection_eq k _ s hs a

end Representatives

section Closed

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [HasFiniteBiproducts C]
  [Fintype (TensorCat.SimpleClass C)] {θ κ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ)
  (F : BraidedCategory.CoendAlgebra C) [∀ X : C, (tensorLeft X).IsLeftAdjoint]

include h in
/-- **The quantum characters of a surface are central and obey the fusion rules**: those of the loop
around the cilium and those of the loop around each marked point. -/
theorem quantumCharacter_surface (hκ : κ ≪≫ κ = θ.symm) {g m : ℕ}
    {M N : Monodromy (graphAlgebra F g m).X} (hM : IsBoundaryMonodromy κ F g m M)
    (hN : N = M ∨ ∃ j, N = loopMonodromy κ (graphPattern g m) F (Fin.natAdd (2 * g) j))
    (a b : TensorCat.SimpleClass C) :
    invariantMul (quantumCharacter κ N a.out) (quantumCharacter κ N b.out) =
        ∑ c : TensorCat.SimpleClass C, (fusionCoeff k a.out b.out c.out : k) •
          quantumCharacter κ N c.out ∧
      quantumCharacter κ N (SimpleClass.unit k C).out = η[(graphAlgebra F g m).X] ∧
      ∀ x, invariantMul (quantumCharacter κ N a.out) x =
        invariantMul x (quantumCharacter κ N a.out) := by
  obtain ⟨act, ha⟩ := exists_markedAction h F g m
  have h0 : ∀ x : TensorCat.SimpleClass C,
      sMatrix k θ x (SimpleClass.unit k C) / ribbonScalarDim k θ x.out = 1 := fun x => by
    rw [sMatrix_symm, sMatrix_unit_left, div_self (ribbonScalarDim_ne_zero k θ x.out)]
  have h1 : ∀ K, labelOperator k act K η[(graphAlgebra F g m).X] = 𝟙 _ := fun K => by
    show (λ_ _).inv ≫ η[(graphAlgebra F g m).X] ▷ _ ≫ act _ = _
    rw [ha.one_comp, Iso.inv_hom_id]
  rcases hN with rfl | ⟨j, rfl⟩
  · refine ⟨ha.bijective_labelOperator.1 (funext fun K => ?_),
      ha.bijective_labelOperator.1 (funext fun K => ?_), ha.central_boundary hκ hM _⟩
    · show labelOperator k act K _ = labelOperator k act K _
      simp only [ha.labelOperator_mul, map_sum, map_smul, ha.labelOperator_boundary hκ hM]
      exact loop_comp_loop h.1.2.1 a b _
    · show labelOperator k act K _ = labelOperator k act K _
      rw [ha.labelOperator_boundary hκ hM, h1]
      obtain ⟨D⟩ := nonempty_decomposition_out k (C := C) (labelSpace F g K)
      simp only [loopAround_eq_sum (k := k) h.1.2.1 D, h0, one_smul]
      exact D.total
  · have hq : ∀ c : TensorCat.SimpleClass C, quantumCharacter κ
        (loopMonodromy κ (graphPattern g m) F (Fin.natAdd (2 * g) j)) c.out =
          quantumTrace θ (generator (graphPattern g m) F (Fin.natAdd (2 * g) j)) c.out := by
      intro c
      rw [quantumCharacter_eq_quantumTrace hκ, MonodromySanity.scale_loopMonodromy hM.1]
    have hm : ∀ K (c : TensorCat.SimpleClass C), labelOperator k act K (quantumTrace θ
      (generator (graphPattern g m) F (Fin.natAdd (2 * g) j)) c.out) = _ := ha.marked j
    simp only [hq]
    refine ⟨ha.bijective_labelOperator.1 (funext fun K => ?_),
      ha.bijective_labelOperator.1 (funext fun K => ?_), ha.central_marked j a⟩
    · show labelOperator k act K _ = labelOperator k act K _
      simp only [ha.labelOperator_mul, map_sum, map_smul, hm, Linear.comp_smul,
        Category.comp_id, smul_smul, ← Finset.sum_smul]
      congr 1
      have hd := ribbonScalarDim_ne_zero k θ (K j).out
      have e := sMatrix_mul_sMatrix k θ h.1.2.1 (K j) a b
      simp only [div_eq_mul_inv, ← _root_.mul_assoc, ← Finset.sum_mul]
      field_simp
      rw [← e, _root_.mul_comm]
    · show labelOperator k act K _ = labelOperator k act K _
      rw [hm, h1, h0, one_smul]

include h in
/-- **The projections `χ^a` of a surface are central orthogonal idempotents with sum `1`**: those of
the loop around the cilium and those of the loop around each marked point. -/
theorem characterProjection_surface [DecidableEq (TensorCat.SimpleClass C)]
    (hκ : κ ≪≫ κ = θ.symm) {g m : ℕ}
    {M N : Monodromy (graphAlgebra F g m).X} (hM : IsBoundaryMonodromy κ F g m M)
    (hN : N = M ∨ ∃ j, N = loopMonodromy κ (graphPattern g m) F (Fin.natAdd (2 * g) j))
    {χ : TensorCat.SimpleClass C → (𝟙_ C ⟶ (graphAlgebra F g m).X)}
    (hχ : ∀ a, χ a = characterProjection k θ (Monodromy.scale κ 1 N) a) :
    (∀ a b, invariantMul (χ a) (χ b) = if a = b then χ a else 0) ∧
      ∑ a, χ a = η[(graphAlgebra F g m).X] ∧
      ∀ a x, invariantMul (χ a) x = invariantMul x (χ a) := by
  obtain rfl := funext hχ
  have hq := quantumCharacter_surface h F hκ hM hN
  simp only [quantumCharacter_eq_quantumTrace hκ] at hq
  refine ⟨invariantMul_characterProjection k h _ fun a b => (hq a b).1,
    (sum_characterProjection k h _).trans (hq (SimpleClass.unit k C) (SimpleClass.unit k C)).2.1,
    fun a x => ?_⟩
  have hx := fun b => (hq b b).2.2 x
  simp only [characterProjection, finsum_eq_sum_of_fintype, invariantMul,
    MonoidalCategory.tensorHom_def, sum_whiskerRight, whiskerLeft_sum,
    MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Preadditive.sum_comp,
    Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul] at hx ⊢
  simp only [hx]

include h in
/-- **The projection `χ^a` imposes the relations `Φ^a`**: it fixes an invariant element `x` exactly
when the quantum characters `c^b` of the loop have on `x` the values `s_{a b} / d(a)`. -/
theorem characterProjection_relations (hκ : κ ≪≫ κ = θ.symm) {g m : ℕ}
    {M N : Monodromy (graphAlgebra F g m).X} (hM : IsBoundaryMonodromy κ F g m M)
    (hN : N = M ∨ ∃ j, N = loopMonodromy κ (graphPattern g m) F (Fin.natAdd (2 * g) j))
    (a : TensorCat.SimpleClass C) (x : 𝟙_ C ⟶ (graphAlgebra F g m).X) :
    invariantMul x (characterProjection k θ (Monodromy.scale κ 1 N) a) = x ↔
      ∀ b : TensorCat.SimpleClass C, invariantMul x (quantumCharacter κ N b.out) =
        (sMatrix k θ a b / ribbonScalarDim k θ a.out) • x := by
  classical
  have ho := (characterProjection_surface h F hκ hM hN fun _ => rfl).1
  simp only [quantumCharacter_eq_quantumTrace hκ]
  refine ⟨fun e b => ?_, fun e => ?_⟩
  · have hl := isLinearMap_invariantMul k (characterProjection k θ (Monodromy.scale κ 1 N) a)
    have hc : invariantMul (characterProjection k θ (Monodromy.scale κ 1 N) a)
        (quantumTrace θ (Monodromy.scale κ 1 N) b.out) =
          (sMatrix k θ a b / ribbonScalarDim k θ a.out) •
            characterProjection k θ (Monodromy.scale κ 1 N) a := by
      rw [quantumTrace_eq_sum k h, ← IsLinearMap.mk'_apply hl, map_sum]
      simp only [map_smul, IsLinearMap.mk'_apply, ho, smul_ite, smul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
    rw [← e, invariantMul_assoc, hc, (isLinearMap_invariantMul k x).map_smul]
  · rw [← characterProjection_scalarFamily_mul, characterProjection_of_character k h _ a x
      (fun b => (quantumTrace_scalarFamily_mul θ x _ b.out).trans (e b)), if_pos rfl]

include h in
/-- **The flat part.** The projection on trivial holonomy of the loop around the cilium is a central
idempotent.  It fixes an invariant element `x` exactly when the quantum characters of the loop have
on `x` the dimensions as values, and exactly when the holonomy is trivial on `x`:
`x M^V = κ_V⁻¹ x e^V` for every object `V`. -/
theorem flatnessProjection_boundary (hκ : κ ≪≫ κ = θ.symm) {g m : ℕ}
    {M : Monodromy (graphAlgebra F g m).X} (hM : IsBoundaryMonodromy κ F g m M) :
    invariantMul (flatnessProjection k κ M) (flatnessProjection k κ M) =
        flatnessProjection k κ M ∧
      (∀ x, invariantMul (flatnessProjection k κ M) x =
        invariantMul x (flatnessProjection k κ M)) ∧
      ∀ (x : 𝟙_ C ⟶ (graphAlgebra F g m).X) (X : Monodromy (graphAlgebra F g m).X),
        (∀ V, X V = ε_ V (Vᘁ : C) ≫ x) → List.TFAE [
          invariantMul x (flatnessProjection k κ M) = x,
          ∀ a : TensorCat.SimpleClass C,
            invariantMul x (quantumCharacter κ M a.out) = ribbonScalarDim k θ a.out • x,
          X * M = Monodromy.scale κ (-1) X] := by
  classical
  obtain ⟨act, hact⟩ := exists_markedAction h F g m
  have e := scalarFamily_mul h (fun _ => hact.mul_comp _) hact.faithful (Monodromy.scale κ 1 M)
    fun K : Fin m → TensorCat.SimpleClass C => hact.boundary hκ hM fun j => (K j).out
  obtain ⟨ho, -, hc⟩ := characterProjection_surface h F hκ hM (.inl rfl) fun _ => rfl
  rw [flatnessProjection_eq_traceProjection k hκ, ← characterProjection_unit k h.1.2] at *
  refine ⟨(ho _ _).trans (if_pos rfl), hc _, fun x X hX => ?_⟩
  obtain rfl : X = scalarFamily x := funext hX
  have h1 := characterProjection_relations h F hκ hM (.inl rfl) (SimpleClass.unit k C) x
  simp only [sMatrix_unit_left, ribbonScalarDim_unit_out k θ h.1.2.1, div_one] at h1
  tfae_have 1 ↔ 2 := h1
  tfae_have 1 → 3 := fun hx => by
    have e' := congrArg (Monodromy.scale κ (-1)) (congrArg (scalarFamily x * ·) e)
    beta_reduce at e'
    rwa [← _root_.mul_assoc, ← scalarFamily_invariantMul, hx, ← Monodromy.mul_scale_one κ 1 M,
      ← _root_.mul_assoc, Monodromy.mul_scale_one, Monodromy.scale_scale, neg_add_cancel,
      Monodromy.scale_zero] at e'
  tfae_have 3 → 2 := fun hx b => by
    rw [quantumCharacter_eq_quantumTrace hκ, ← quantumTrace_scalarFamily_mul,
      ← Monodromy.mul_scale_one κ 1 M, ← _root_.mul_assoc, hx, Monodromy.mul_scale_one,
      Monodromy.scale_scale, add_neg_cancel, Monodromy.scale_zero, quantumTrace_scalarFamily k]
  tfae_finish

section Torus

open DefectTQFT

include h in
/-- **The quantum characters of the two loops of a torus need not commute**: at an object `s` with
`s ⊗ s ≅ 𝟙` and double braiding `m` their two products differ by the factor `m`, and they are not
`0`. -/
theorem quantumCharacter_torus (hκ : κ ≪≫ κ = θ.symm) {s : C} (e : s ⊗ s ≅ 𝟙_ C) {m : k}
    (hm : (β_ s s).hom ≫ (β_ s s).hom = m • 𝟙 (s ⊗ s)) {c : Fin 2 → (𝟙_ C ⟶ (graphAlgebra F 1).X)}
    (hc : ∀ i, c i = quantumCharacter κ (loopMonodromy κ (graphPattern 1 0) F i) s) :
    invariantMul (c 1) (c 0) = m • invariantMul (c 0) (c 1) ∧ invariantMul (c 0) (c 1) ≠ 0 := by
  obtain ⟨q, hq⟩ := exists_biproduct_iso_coend k F
  obtain ⟨φ, hφ⟩ := exists_handleFamily F (t := fun V => θ.hom.app V ≫ θ.hom.app V)
    (coevaluation_comp_twist_sq h.1.2)
    (fun loop ω hloop hω => bijective_linkPairing h F q hq loop ω hloop hω) 1
  obtain ⟨act, hact, hone, hfaith, hgen⟩ := exists_loopAction F hφ
  have hT := isLinearMap_invariantOperator (k := k) act
  have hop : ∀ i, invariantOperator act (c i) = strandTrace θ s (φ i s) := fun i => by
    rw [hc, quantumCharacter_eq_quantumTrace hκ,
      MonodromySanity.scale_loopMonodromy (by rw [hκ, Iso.symm_symm_eq]; exact h.1.2)]
    exact invariantOperator_quantumTrace_strandTrace (hgen i) s
  have hsm : ∀ f : s ⊗ GluingPattern.tensorPow F.X 1 ⟶ s ⊗ GluingPattern.tensorPow F.X 1,
      strandTrace θ s (m • f) = m • strandTrace θ s f := fun f => by
    simp [strandTrace, BraidedCategory.dualEval_eq]
  have hx : s ◁ φ 0 s ≫ BraidedCategory.conjLeft s (φ 1 s) =
      BraidedCategory.conjLeft s (φ 1 s) ≫ s ◁ (m • φ 0 s) := by
    have := hφ.exchange 0 1 (by norm_num) (by norm_num) s s
    simp only [hm] at this
    simpa using this
  have hx' := congrArg (closeInner θ s) hx
  rw [closeInner_comp_conjLeft, closeInner_conjLeft_comp, closeInner_whiskerLeft,
    closeInner_whiskerLeft] at hx'
  have hAB := strandTrace_intertwine (θ := θ) (h := m • φ 1 s) (h' := φ 1 s)
    (strandTrace θ s (φ 0 s)) (by rw [hx', hsm]; simp)
  rw [hsm] at hAB
  have := (hφ.action 0 (by norm_num)).isIso s
  have := (hφ.action 1 (by norm_num)).isIso s
  have := isIso_strandTrace (θ := θ) e (φ 0 s)
  have := isIso_strandTrace (θ := θ) e (φ 1 s)
  refine ⟨hfaith.bijective_invariantOperator.1 ?_, fun h0 => ?_⟩
  · rw [hT.map_smul, invariantOperator_invariantMul act hact,
      invariantOperator_invariantMul act hact, hop, hop]
    exact hAB.trans (Linear.smul_comp _ _ _ _ _ _)
  · have h1 := (invariantOperator_invariantMul act hact (c 0) (c 1)).symm.trans (congrArg _ h0)
    rw [hT.map_zero, hop, hop] at h1
    have h2 : 𝟙 (GluingPattern.tensorPow F.X 1) = 0 := by
      rw [← cancel_epi (strandTrace θ s (φ 1 s) ≫ strandTrace θ s (φ 0 s))]
      exact (Category.comp_id _).trans (h1.trans comp_zero.symm)
    obtain ⟨v, hv⟩ := exists_unit_hom_coend_ne_zero (k := k) F
    refine hv ((cancel_mono (λ_ F.X).inv).1 ?_)
    have h3 := congrArg ((v ≫ (λ_ F.X).inv) ≫ ·) h2
    exact (Category.comp_id _).symm.trans (h3.trans (comp_zero.trans zero_comp.symm))

end Torus

end Closed

section Star

open DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [IsFusion ℂ C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] [HasFiniteBiproducts C] [Fintype (TensorCat.SimpleClass C)]
  {θ κ : 𝟭 C ≅ 𝟭 C} (h : IsModular ℂ θ) (F : BraidedCategory.CoendAlgebra C)
  [∀ X : C, (tensorLeft X).IsLeftAdjoint]

omit F in
include h in
/-- **The quantum characters at dual classes are adjoint and the projections are self-adjoint**, for
every loop of the graph and for the loop around the cilium, in a unitary modular category. -/
theorem star_loop [DaggerCategory C] [IsUnitaryBraidedFusion C] (hκ : κ ≪≫ κ = θ.symm)
    {F : BraidedCategory.CoendAlgebra C} {g m : ℕ}
    {s : ∀ X Y : C, (X ⟶ Y ⊗ (graphAlgebra F g m).X) → (Y ⟶ X ⊗ (graphAlgebra F g m).X)}
    (hs : IsGraphStar κ F g m s) {M : Monodromy (graphAlgebra F g m).X}
    (hM : IsBoundaryMonodromy κ F g m M ∨ ∃ i, M = loopMonodromy κ (graphPattern g m) F i)
    {t : (𝟙_ C ⟶ (graphAlgebra F g m).X) → (𝟙_ C ⟶ (graphAlgebra F g m).X)}
    (ht : ∀ x, t x = s _ _ (x ≫ (λ_ _).inv) ≫ (λ_ _).hom) :
    (∀ a : TensorCat.SimpleClass C,
      t (quantumCharacter κ M a.out) = quantumCharacter κ M (SimpleClass.dual ℂ a).out) ∧
      (∀ a : TensorCat.SimpleClass C, t (characterProjection ℂ θ (Monodromy.scale κ 1 M) a) =
        characterProjection ℂ θ (Monodromy.scale κ 1 M) a) ∧
      t (flatnessProjection ℂ κ M) = flatnessProjection ℂ κ M := by
  obtain rfl : θ = (κ ≪≫ κ).symm := by rw [hκ, Iso.symm_symm_eq]
  have hT : IsStarOperation ℂ t := funext ht ▸ isStarOperation_of_isGraphStar hs
  have hq := fun a => (ht _).trans (star_quantumCharacter h hs hM a)
  exact ⟨hq, star_characterProjection h.1 _ hT.1 hT.2.1 hq,
    star_traceProjection h.1 _ hT.1 hT.2.1 hq⟩

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [HasFiniteBiproducts C]
  [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
include h in
/-- The S-matrix of the projections has the properties that the source lists: it is symmetric, its
row of the unit class are the dimensions, `S S^*` is `1` and `S²` the conjugation of classes after
dividing by `D²`, and it diagonalises the fusion rules. -/
theorem sMatrix_identities [DecidableEq (TensorCat.SimpleClass C)]
    (a b : TensorCat.SimpleClass C) :
    sMatrix ℂ θ a b = sMatrix ℂ θ b a ∧
      sMatrix ℂ θ (SimpleClass.unit ℂ C) b = ribbonScalarDim ℂ θ b.out ∧
      (∑ c, sMatrix ℂ θ a c * star (sMatrix ℂ θ b c) =
        if a = b then premodularDim ℂ θ else 0) ∧
      (∑ c, sMatrix ℂ θ a c * sMatrix ℂ θ c b =
        if SimpleClass.dual ℂ a = b then premodularDim ℂ θ else 0) ∧
      ∀ c, ∑ w, (fusionCoeff ℂ a.out b.out w.out : ℂ) * sMatrix ℂ θ w c =
        sMatrix ℂ θ a c * sMatrix ℂ θ b c / ribbonScalarDim ℂ θ c.out := by
  have hp : ∀ a b : TensorCat.SimpleClass C, endScalar ℂ (sPairing θ a.out ((b.out)ᘁ : C)) =
      sMatrix ℂ θ a (SimpleClass.dual ℂ b) := fun a b => by
    obtain ⟨j⟩ := SimpleClass.nonempty_dual_out_iso ℂ b ((b.out)ᘁ : C)
    rw [sMatrix, sPairing_congr θ (Iso.refl _) j]
  have ho := fun a b => DefectTQFT.sum_sPairing_dual_mul_sMatrix h a b
  simp only [hp] at ho
  refine ⟨sMatrix_symm ℂ θ a b, sMatrix_unit_left ℂ θ b, ?_, ?_, fun c => ?_⟩
  · rw [← if_congr (eq_comm (a := b)) rfl rfl, ← ho b a]
    exact Finset.sum_congr rfl fun c _ => by
      rw [show star (sMatrix ℂ θ b c) = _ from h.1.conj_sMatrix b c, _root_.mul_comm]
  · rw [← ho (SimpleClass.dual ℂ a) b]
    exact Finset.sum_congr rfl fun c _ => by
      rw [ModularSanity.sMatrix_dual_dual ℂ θ h.1, sMatrix_symm ℂ θ c b]
  · rw [eq_div_iff (ribbonScalarDim_ne_zero ℂ θ c.out), sMatrix_symm ℂ θ a c,
      sMatrix_symm ℂ θ b c, sMatrix_mul_sMatrix ℂ θ h.1.2.1 c a b, _root_.mul_comm]
    exact congrArg _ (Finset.sum_congr rfl fun w _ => by rw [sMatrix_symm ℂ θ w c])

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [HasFiniteBiproducts C]
  [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
include h in
/-- **The projections in the normalisation of the source.** In a modular category over `ℂ` there is
a matrix `S`, the pairing divided by `D > 0`, with `χ^a = D⁻¹ d(a) ∑ S_{a b} c(b̄)` for every
monodromy and with the properties that the source lists: it is symmetric and unitary, its row of the
unit class are the dimensions divided by `D`, its square is the conjugation of classes, and it
diagonalises the fusion rules. -/
theorem exists_sMatrix [DecidableEq (TensorCat.SimpleClass C)] :
    ∃ N : ℝ, 0 < N ∧ (N : ℂ) ^ 2 = (premodularDim ℂ θ)⁻¹ ∧
      ∃ S : TensorCat.SimpleClass C → TensorCat.SimpleClass C → ℂ,
        (∀ {A : C} (M : Monodromy A) (a : TensorCat.SimpleClass C), characterProjection ℂ θ M a =
          (N * ribbonScalarDim ℂ θ a.out) •
            ∑ b, S a b • quantumTrace θ M (SimpleClass.dual ℂ b).out) ∧
        (∀ a b, S a b = N * sMatrix ℂ θ a b) ∧
        (∀ a b, S a b = S b a) ∧
        (∀ b, S (SimpleClass.unit ℂ C) b = N * ribbonScalarDim ℂ θ b.out) ∧
        (∀ a b, ∑ c, S a c * star (S b c) = if a = b then 1 else 0) ∧
        (∀ a b, ∑ c, S a c * S c b = if SimpleClass.dual ℂ a = b then 1 else 0) ∧
        ∀ a b c : TensorCat.SimpleClass C,
          ∑ w : TensorCat.SimpleClass C, (fusionCoeff ℂ a.out b.out w.out : ℂ) * S w c =
          S a c * S b c / (N * ribbonScalarDim ℂ θ c.out) := by
  obtain ⟨hD, hD'⟩ := h.1.exists_pos_sqrt_premodularDim
  generalize Real.sqrt (premodularDim ℂ θ).re = D at hD hD'
  have hN : ((D⁻¹ : ℝ) : ℂ) * (D⁻¹ : ℝ) = (premodularDim ℂ θ)⁻¹ := by
    rw [← hD', ← sq, Complex.ofReal_inv, inv_pow]
  have h0 : premodularDim ℂ θ ≠ 0 := by
    rw [← hD']
    exact pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hD.ne')
  have hs := sMatrix_identities h
  obtain ⟨S, hS⟩ : ∃ S : TensorCat.SimpleClass C → TensorCat.SimpleClass C → ℂ,
    ∀ a b, S a b = (D⁻¹ : ℝ) * sMatrix ℂ θ a b := ⟨_, fun _ _ => rfl⟩
  have hpos := inv_pos.2 hD
  generalize D⁻¹ = N at hN hS hpos
  have hr : star (N : ℂ) = N := Complex.conj_ofReal N
  have hd : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hpos.ne'
  refine ⟨N, hpos, (sq _).trans hN, S, fun M a => ?_, hS, fun a b => ?_, fun b => ?_,
    fun a b => ?_, fun a b => ?_, fun a b c => ?_⟩
  · have hp : ∀ b : TensorCat.SimpleClass C, endScalar ℂ (sPairing θ a.out ((b.out)ᘁ : C)) =
        sMatrix ℂ θ a (SimpleClass.dual ℂ b) := fun b => by
      obtain ⟨j⟩ := SimpleClass.nonempty_dual_out_iso ℂ b ((b.out)ᘁ : C)
      rw [sMatrix, sPairing_congr θ (Iso.refl _) j]
    simp only [characterProjection, finsum_eq_sum_of_fintype, hp, ← hN, hS, smul_smul,
      Finset.smul_sum]
    refine Fintype.sum_equiv (SimpleClass.dual_involutive ℂ).toPerm _ _ fun b => ?_
    show _ = _ • quantumTrace θ M (SimpleClass.dual ℂ (SimpleClass.dual ℂ b)).out
    rw [SimpleClass.dual_involutive ℂ b]
    congr 1
    show _ = _ * (_ * sMatrix ℂ θ a (SimpleClass.dual ℂ b))
    ring
  · rw [hS, hS, (hs a b).1]
  · rw [hS, (hs b b).2.1]
  · simp only [hS, star_mul', hr, mul_mul_mul_comm (N : ℂ), hN, ← Finset.mul_sum, (hs a b).2.2.1]
    split_ifs <;> simp [h0]
  · simp only [hS, mul_mul_mul_comm (N : ℂ), hN, ← Finset.mul_sum, (hs a b).2.2.2.1]
    split_ifs <;> simp [h0]
  · simp only [hS, mul_left_comm _ (N : ℂ), ← Finset.mul_sum, (hs a b).2.2.2.2 c]
    field_simp

end Star

section Examples

open DefectTQFT

/-- The q-traces of the scalar matrices of a class are its characters. -/
theorem quantumTrace_classMonodromy {k : Type w} [Field k] [IsAlgClosed k] {C : Type u}
    [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    [Preadditive C] [Linear k C] [IsFusion k C] {θ : 𝟭 C ≅ 𝟭 C}
    (x b : TensorCat.SimpleClass C) :
    quantumTrace θ (classMonodromy (k := k) θ x) b.out =
      (sMatrix k θ x b / ribbonScalarDim k θ x.out) • 𝟙 (𝟙_ C) :=
  closure_classMonodromy x b

/-- **The values at a class**: the quantum characters of the monodromy of a loop with the matrices
of the class `x` are `s_{x b} / d(x)`, for a twist `θ` with root `κ`. -/
theorem quantumCharacter_classMonodromy {k : Type w} [Field k] [IsAlgClosed k] {C : Type u}
    [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    [Preadditive C] [Linear k C] [IsFusion k C] {κ θ : 𝟭 C ≅ 𝟭 C} (hκ : κ ≪≫ κ = θ.symm)
    (x b : TensorCat.SimpleClass C) :
    quantumCharacter κ (Monodromy.scale κ (-1) (classMonodromy (k := k) θ x)) b.out =
      (sMatrix k θ x b / ribbonScalarDim k θ x.out) • 𝟙 (𝟙_ C) := by
  rw [quantumCharacter_eq_quantumTrace hκ, Monodromy.scale_scale, add_neg_cancel,
    Monodromy.scale_zero, quantumTrace_classMonodromy]

/-- In the category of `ℤ/3` the projection at the class `1` of the class `1` is `1`, not `0`. -/
theorem characterProjection_cube :
    characterProjection ℂ (VecG.twist cubeCocycle)
        (classMonodromy (k := ℂ) (VecG.twist cubeCocycle) cubeClass) cubeClass =
      𝟙 (𝟙_ (VecG ℂ (mulAbelianCocycles₃.toCocycle cubeCocycle))) := by
  classical
  have := isModular_cube.1.1
  have : Finite (TensorCat.SimpleClass (VecG ℂ (mulAbelianCocycles₃.toCocycle cubeCocycle))) :=
    isModular_cube.2.1
  have := Fintype.ofFinite (TensorCat.SimpleClass
      (VecG ℂ (mulAbelianCocycles₃.toCocycle cubeCocycle)))
  rw [characterProjection_of_character ℂ isModular_cube _ cubeClass _
    (fun b => quantumTrace_classMonodromy cubeClass b), if_pos rfl]

/-- For the semion of dimension `-1` the projection at the semion of its class is `1`, not
`-1`. -/
theorem characterProjection_signedSemion :
    characterProjection ℂ signedTwist
        (classMonodromy (k := ℂ) signedTwist (VecG.semionClass VecG.genTwo))
        (VecG.semionClass VecG.genTwo) =
      𝟙 (𝟙_ (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion))) := by
  classical
  have := VecG.fintypeSemionClass
  have := isModular_signedSemion.1.1
  rw [characterProjection_of_character ℂ isModular_signedSemion _ _ _
    (fun b => quantumTrace_classMonodromy _ b), if_pos rfl]

/-- In the semion category, of dimension `2`, there is a root `κ`, and the projection on trivial
holonomy of a contractible loop is the unit. -/
theorem flatnessProjection_semion :
    ∃ κ : 𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle ModularSanity.semionCocycle)) ≅ 𝟭 _,
      κ ≪≫ κ = (VecG.twist ModularSanity.semionCocycle).symm ∧
        flatnessProjection ℂ κ (Monodromy.scale κ (-1) (1 : Monodromy (𝟙_ (VecG ℂ
          (mulAbelianCocycles₃.toCocycle ModularSanity.semionCocycle))))) = η[𝟙_ _] := by
  have := ModularSanity.isModular_semion.1.1
  obtain ⟨κ, hκ⟩ :=
    exists_sqrt_natIso ℂ (VecG.twist ModularSanity.semionCocycle (k := ℂ)).symm
  exact ⟨κ, hκ, flatnessProjection_trivial ℂ _ hκ ModularSanity.isModular_semion.1
    (by rw [ModularSanity.premodularDim_semion]; norm_num)⟩

/-- For the representations of the symmetric group `S₃`, where the dimensions are not all `1`. -/
theorem flatnessProjection_repS₃ :
    flatnessProjection ℂ (Iso.refl (𝟭 (FDRep ℂ (Equiv.Perm (Fin 3)))))
      (Monodromy.scale (Iso.refl _) (-1) (1 : Monodromy (𝟙_ (FDRep ℂ (Equiv.Perm (Fin 3)))))) =
        η[𝟙_ _] := by
  obtain ⟨h, hd⟩ := ModularSanity.premodularDim_fdRep ℂ (Equiv.Perm (Fin 3))
  exact flatnessProjection_trivial ℂ (Iso.refl _) (by ext; simp) h
    (by rw [hd, Nat.cast_ne_zero]; exact Nat.card_pos.ne')

/-- The rational super vector spaces. -/
abbrev SVecQ := VecG ℚ (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle ℚ))

theorem sVec_symm (g h : Multiplicative (ZMod 2)) :
    (VecG.sVecCocycle ℚ).1.2 g h * (VecG.sVecCocycle ℚ).1.2 h g = 1 := by
  rw [VecG.sVecCocycle_braid, VecG.sVecCocycle_braid, mul_comm h.toAdd, ← sq]
  unfold VecG.zsign
  split_ifs <;> simp

/-- In super vector spaces with the trivial `κ` the projection on trivial holonomy of a
contractible loop is the unit: the simple objects have dimensions `1` and `-1`. -/
theorem flatnessProjection_sVec :
    flatnessProjection ℚ (Iso.refl (𝟭 SVecQ)) (1 : Monodromy (𝟙_ SVecQ)) = η[𝟙_ SVecQ] := by
  have h := flatnessProjection_trivial (A := 𝟙_ SVecQ) ℚ (Iso.refl _)
    (κ := Iso.refl (𝟭 SVecQ)) (by ext; simp) (VecG.isPremodular_refl _ sVec_symm)
    (by rw [VecG.premodularDim_refl _ sVec_symm]; norm_num)
  rwa [show Monodromy.scale (Iso.refl (𝟭 SVecQ)) (-1) (1 : Monodromy (𝟙_ SVecQ)) = 1 from
    funext fun V => by
      show (_ : SVecQ) ◁ ((show Aut V from (1 : Aut V)) ^ (-1 : ℤ)).hom ≫ _ = _
      rw [one_zpow]
      show (_ : SVecQ) ◁ 𝟙 _ ≫ _ = _
      rw [MonoidalCategory.whiskerLeft_id]
      exact Category.id_comp _] at h

end Examples

section Hopf

open TensorProduct Hopf

variable {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H} {v : H}

/-- With the twist of a ribbon element `v` the cup of the q-trace is the action of `g = u⁻¹ v`,
where `u` is the Drinfeld element of the R-matrix. -/
theorem dualTensorHom_cup (hv : IsRibbonElement k R v) (V : Hopf.FDRep k H) :
    dualTensorHom k V.V V.V ((TensorProduct.comm k V.V (Module.Dual k V.V))
      (extTensorRep V.ρ (dualRep V.ρ) R ((V.ρ (Ring.inverse v)).rTensor (Module.Dual k V.V)
        (_root_.coevaluation k V.V 1)))) =
      V.ρ (Ring.inverse (drinfeldElement k R) * v) := by
  have key : ∀ T : H ⊗[k] H, dualTensorHom k V.V V.V ((TensorProduct.comm k V.V (Module.Dual k V.V))
      (extTensorRep V.ρ (dualRep V.ρ) T ((V.ρ (Ring.inverse v)).rTensor (Module.Dual k V.V)
        (_root_.coevaluation k V.V 1)))) =
      V.ρ (LinearMap.mul' k H ((HopfAlgebra.antipode k).lTensor H T) * Ring.inverse v) := by
    intro T
    induction T using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, add_mul]
    | tmul a b =>
      refine LinearMap.ext fun y => ?_
      let β := Module.Basis.ofVectorSpace k V.V
      have h1 : V.ρ (HopfAlgebra.antipode k b) y =
          ∑ i, β.coord i (V.ρ (HopfAlgebra.antipode k b) y) • β i := (β.sum_repr _).symm
      simp only [coevaluation_apply_one, map_sum, LinearMap.rTensor_tmul, extTensorRep_tmul,
        TensorProduct.map_tmul, TensorProduct.comm_tmul, LinearMap.sum_apply, dualTensorHom_apply,
        LinearMap.lTensor_tmul, LinearMap.mul'_apply]
      rw [_root_.mul_assoc, ← hv.inverse_central, map_mul, map_mul, Module.End.mul_apply,
        Module.End.mul_apply, h1, map_sum, map_sum]
      simp only [map_smul]
      rfl
  have hS : LinearMap.mul' k H ((HopfAlgebra.antipode k).lTensor H R) =
      HopfAlgebra.antipode k (drinfeldElement k R) := by
    have h2 : ∀ T : H ⊗[k] H, HopfAlgebra.antipode k (drinfeldElement k T) =
        LinearMap.mul' k H ((HopfAlgebra.antipode k).lTensor H
          (TensorProduct.map (HopfAlgebra.antipode k) (HopfAlgebra.antipode k) T)) := by
      intro T
      induction T using TensorProduct.induction_on with
      | zero => simp [drinfeldElement_eq]
      | add x y hx hy => simp only [drinfeldElement_eq, map_add] at hx hy ⊢; rw [hx, hy]
      | tmul a b => simp [drinfeldElement_eq, HopfAlgebra.antipode_mul_antidistrib]
    rw [h2, hv.toIsUniversalRMatrix.map_antipode]
  have hu := hv.toIsUniversalRMatrix.isUnit_drinfeldElement
  have h3 : HopfAlgebra.antipode k (drinfeldElement k R) =
      Ring.inverse (drinfeldElement k R) * (v * v) := by
    rw [hv.sq, ← _root_.mul_assoc, Ring.inverse_mul_cancel _ hu, _root_.one_mul]
  rw [key, hS, h3, _root_.mul_assoc, _root_.mul_assoc, Ring.mul_inverse_cancel _ hv.isUnit_ribbon,
    _root_.mul_one]

/-- **The q-trace of a ribbon Hopf algebra**: in its representations, with the twist of the ribbon
element `v`, the q-trace of a matrix `M` is `tr(M g)` for `g = u⁻¹ v`, with `u` the Drinfeld element
of the R-matrix. -/
theorem quantumTrace_ribbonHopf (hv : IsRibbonElement k R v) {A V : Hopf.FDRep k H} {ι : Type*}
    [Fintype ι] (b : Module.Basis ι k V.V) (M : Monodromy A) :
    (@quantumTrace _ _ _ (FDRep.ribbonBraiding hv) _ (FDRep.ribbonTwist hv).1 A M V).1 (1 : k) =
      ∑ i, (M V).1 (b.coord i ⊗ₜ V.ρ (Ring.inverse (drinfeldElement k R) * v) (b i)) := by
  classical
  rw [← map_sum]
  refine congrArg (M V).1 ((dualTensorHomEquiv k V.V V.V).injective ?_)
  refine (dualTensorHom_cup hv V).trans (b.ext fun j => ?_)
  have h : ∀ i, b.coord i (b j) • V.ρ (Ring.inverse (drinfeldElement k R) * v) (b i) =
      if i = j then V.ρ (Ring.inverse (drinfeldElement k R) * v) (b i) else 0 := fun i => by
    rw [b.coord_apply, b.repr_self, Finsupp.single_apply, ite_smul, one_smul, zero_smul]
    exact if_congr eq_comm rfl rfl
  change _ = dualTensorHom k V.V V.V (∑ i, b.coord i ⊗ₜ _) (b j)
  rw [map_sum, LinearMap.sum_apply]
  refine Eq.trans ?_ (Finset.sum_congr rfl fun i _ => (h i).symm)
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ j)]

/-- For an endomorphism `X` of a representation it is the trace of `X g`. -/
theorem quantumTrace_end (hv : IsRibbonElement k R v) {V : Hopf.FDRep k H} (X : V ⟶ V)
    (M : Monodromy (𝟙_ (Hopf.FDRep k H))) (hM : M V = (Vᘁ : Hopf.FDRep k H) ◁ X ≫ ε_ V Vᘁ) :
    (@quantumTrace _ _ _ (FDRep.ribbonBraiding hv) _ (FDRep.ribbonTwist hv).1 _ M V).1 (1 : k) =
      LinearMap.trace k V.V (X.1 ∘ₗ V.ρ (Ring.inverse (drinfeldElement k R) * v)) := by
  rw [quantumTrace_ribbonHopf hv (Module.finBasis k V.V), hM,
    LinearMap.trace_eq_matrix_trace k (Module.finBasis k V.V), Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  rfl

/-- Where the coproduct is cocommutative, as for a group, `1` is a ribbon element for the R-matrix
`1`, and the q-trace of an endomorphism is its ordinary trace. -/
theorem quantumTrace_cocomm [Coalgebra.IsCocomm k H] :
    ∃ hv : IsRibbonElement k (1 : H ⊗[k] H) 1, ∀ {V : Hopf.FDRep k H} (X : V ⟶ V)
      (M : Monodromy (𝟙_ (Hopf.FDRep k H))), M V = (Vᘁ : Hopf.FDRep k H) ◁ X ≫ ε_ V Vᘁ →
        (@quantumTrace _ _ _ (FDRep.ribbonBraiding hv) _ (FDRep.ribbonTwist hv).1 _ M V).1 (1 : k) =
          LinearMap.trace k V.V X.1 := by
  refine ⟨isRibbonElement_one_iff.2 { isUniversalRMatrix_one_iff.2 (Coalgebra.comm_comul k) with
    flip_mul := ?_ }, fun {V} X M hM => ?_⟩
  · rw [_root_.mul_one, Algebra.TensorProduct.one_def, TensorProduct.comm_tmul]
  · rw [quantumTrace_end _ X M hM, drinfeldElement_one_tmul_one, Ring.inverse_one, _root_.mul_one,
      map_one]
    rfl

end Hopf

section Matrices

open AlgebraOverModels

attribute [local instance] FGModuleCat.matrixFrobenius

/-- The invariant element of a rational matrix. -/
noncomputable def matrixElt (M : Matrix (Fin 2) (Fin 2) ℚ) :
    𝟙_ (FGModuleCat.{0} ℚ) ⟶ matricesObj :=
  FGModuleCat.ofHom (LinearMap.toSpanSingleton ℚ _ M)

/-- The product of invariant elements of the matrices is the product of matrices. -/
theorem invariantMul_matrices (M N : Matrix (Fin 2) (Fin 2) ℚ) :
    invariantMul (matrixElt M) (matrixElt N) = matrixElt (M * N) := by
  refine FGModuleCat.hom_ext (LinearMap.ext_ring ?_)
  change ((1 : ℚ) • M) * ((1 : ℚ) • N) = (1 : ℚ) • (M * N)
  simp only [one_smul]

/-- The matrix of an invariant element of the matrices. -/
noncomputable def toMatrix :
    (𝟙_ (FGModuleCat.{0} ℚ) ⟶ matricesObj) →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ where
  toFun x := x.hom.hom (1 : ℚ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem toMatrix_matrixElt (M : Matrix (Fin 2) (Fin 2) ℚ) : toMatrix (matrixElt M) = M :=
  one_smul ℚ M

theorem matrixElt_toMatrix (x : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ matricesObj) :
    matrixElt (toMatrix x) = x :=
  FGModuleCat.hom_ext (LinearMap.ext_ring (one_smul ℚ _))

theorem toMatrix_invariantMul (x y : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ matricesObj) :
    toMatrix (invariantMul x y) = toMatrix x * toMatrix y := by
  conv_lhs => rw [← matrixElt_toMatrix x, ← matrixElt_toMatrix y, invariantMul_matrices,
    toMatrix_matrixElt]

/-- The unit of the algebra of matrices cuts out the matrices. -/
theorem isCornerAlgebra_matrices :
    IsCornerAlgebra ℚ (η[matricesObj] : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ matricesObj)
      (Matrix (Fin 2) (Fin 2) ℚ) := by
  have h1 : toMatrix η[matricesObj] = 1 := map_one (algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ))
  have hinj : Function.Injective toMatrix := fun x y h => by
    rw [← matrixElt_toMatrix x, h, matrixElt_toMatrix]
  exact ⟨(invariantMul_one _).1, fun x => (invariantMul_one x).1.trans (invariantMul_one x).2.symm,
    toMatrix, fun M => ⟨_, toMatrix_matrixElt M⟩, toMatrix_invariantMul, h1, fun x => by
      rw [(invariantMul_one x).1]
      exact map_eq_zero_iff toMatrix hinj⟩

end Matrices

section Triangular

open AGS.Triangular

attribute [local instance] upperMon

/-- Centrality matters: in the upper triangular matrices nothing is cut out by `E₂₂`, which does
not commute with `E₁₂`. -/
theorem not_isCornerAlgebra_triangular : ¬ IsCornerAlgebra ℚ (element corner) ℚ := by
  rintro ⟨-, hc, -⟩
  have h := hc (element nilpotent)
  rw [invariantMul, element_mul, invariantMul, element_mul, corner_mul_nilpotent,
    nilpotent_mul_corner] at h
  exact nilpotent_ne_zero (element_injective h).symm

end Triangular

section Sphere

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [HasFiniteBiproducts C]
  [Fintype (TensorCat.SimpleClass C)] {θ κ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ)
  (F : BraidedCategory.CoendAlgebra C) [∀ X : C, (tensorLeft X).IsLeftAdjoint]

omit [Fintype (TensorCat.SimpleClass C)] [HasFiniteBiproducts C] in
/-- The quantum characters `c^J` of the monodromy `κ⁻¹ ι` of the loop algebra take the values
`s^{IJ}/d^I` in the representation `I`, where the matrices of the algebra act by the double
braidings. -/
theorem invariantOperator_quantumCharacter_loop (hθ : IsTwist θ) (hκ : κ ≪≫ κ = θ.symm)
    (x : TensorCat.SimpleClass C) :
    ∃ act : F.X ⊗ x.out ⟶ x.out,
      (∀ V : C, matrixOperator act (F.ι V) = (β_ V x.out).hom ≫ (β_ x.out V).hom) ∧
        ∀ b : TensorCat.SimpleClass C,
          invariantOperator act (quantumCharacter κ
              (Monodromy.scale κ (-1) (fun V => F.ι V)) b.out) =
            (sMatrix k θ x b / ribbonScalarDim k θ x.out) • 𝟙 x.out := by
  obtain ⟨loop, ω, hloop, -⟩ := exists_loopPairing F
  have hM : ∀ V : C, matrixOperator (loop x.out) (F.ι V) =
      (β_ V x.out).hom ≫ (β_ x.out V).hom :=
    fun V => matrixOperator_eq _ _ (hloop V x.out)
  refine ⟨loop x.out, hM, fun b => ?_⟩
  erw [quantumCharacter_eq_quantumTrace hκ, Monodromy.scale_scale, add_neg_cancel,
    Monodromy.scale_zero, invariantOperator_quantumTrace θ (loop x.out) (fun V => F.ι V) b.out
      (hM b.out)]
  exact loopAround_simple hθ x b

include h in
/-- On the sphere with one marked point the two projections are taken at the same loop: their
product is `χ⁰` for the unit label and `0` for every other. -/
theorem markedProjection_sphere (hκ : κ ≪≫ κ = θ.symm) (a : TensorCat.SimpleClass C)
    [DecidableEq (TensorCat.SimpleClass C)] {M : Monodromy (graphAlgebra F 0 1).X}
    (hM : IsBoundaryMonodromy κ F 0 1 M) :
    markedProjection k κ F 0 (fun _ : Fin 1 => a) M =
      if SimpleClass.unit k C = a then
        traceProjection k θ (generator (graphPattern 0 1) F 0) else 0 := by
  have ho := (characterProjection_surface (N := loopMonodromy κ (graphPattern 0 1) F 0)
    (χ := characterProjection k θ (generator (graphPattern 0 1) F 0)) h F hκ hM (.inr ⟨0, rfl⟩)
      fun a => by rw [MonodromySanity.scale_loopMonodromy hM.1]).1
  obtain ⟨hr, _, _, -, -, rfl⟩ := hM
  have hfl : flatnessProjection k κ (Monodromy.scale κ ((4 * (0 : ℕ) + (1 : ℕ) : ℤ) - 1)
      (loopMonodromy κ (graphPattern 0 1) F 0)) =
        traceProjection k θ (generator (graphPattern 0 1) F 0) := by
    rw [flatnessProjection_eq_traceProjection k hκ, Monodromy.scale_scale,
      loopMonodromy_eq_scale hr, Monodromy.scale_scale]
    norm_num [Monodromy.scale_zero]
  have hm : Monodromy.scale κ 1 (loopMonodromy κ (graphPattern 0 1) F 0) =
      generator (graphPattern 0 1) F 0 := MonodromySanity.scale_loopMonodromy hr _ _
  simp only [markedProjection, List.finRange_succ, List.finRange_zero, List.map_nil,
    List.map_cons, List.prod_nil, List.prod_cons, Units.val_one, _root_.one_mul,
    _root_.mul_one, List.foldl_cons, List.foldl_nil]
  erw [hfl, hm]
  rw [hκ, Iso.symm_symm_eq, ← characterProjection_unit k h.1.2]
  exact ho _ _

include h in
/-- **A sphere with one charged point has no states**: its moduli algebra is the zero ring. -/
theorem isModuliAlgebra_sphere_charged (hκ : κ ≪≫ κ = θ.symm) {a : TensorCat.SimpleClass C}
    (ha : SimpleClass.unit k C ≠ a) :
    IsModuliAlgebra k κ F 0 (fun _ : Fin 1 => a) PUnit := by
  classical
  have hr : IsRibbon (κ ≪≫ κ).symm := by rw [hκ, Iso.symm_symm_eq]; exact h.1.2
  obtain ⟨M, hM⟩ : ∃ M, IsBoundaryMonodromy κ F 0 1 M :=
    ⟨_, hr, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, rfl⟩
  refine isModuliAlgebra_iff_isCornerAlgebra.2
    ⟨by rw [hκ, Iso.symm_symm_eq]; exact h, M, hM, ?_⟩
  have e : markedProjection k κ F 0 (fun _ : Fin 1 => a) M = 0 :=
    (markedProjection_sphere h F hκ a hM).trans (if_neg ha)
  rw [e]
  exact isCornerAlgebra_zero k

include h in
/-- With the unit label it is not the zero ring. -/
theorem not_isModuliAlgebra_sphere_neutral (hκ : κ ≪≫ κ = θ.symm) :
    ¬ IsModuliAlgebra k κ F 0 (fun _ : Fin 1 => SimpleClass.unit k C) PUnit := by
  classical
  rintro ⟨-, M, hM, ⟨hp, -, e, -, -, -, he⟩, -⟩
  have e₀ : markedProjection k κ F 0 (fun _ : Fin 1 => SimpleClass.unit k C) M =
      traceProjection k θ (generator (graphPattern 0 1) F 0) :=
    (markedProjection_sphere h F hκ _ hM).trans (if_pos rfl)
  rw [e₀] at hp he
  have h0 := (he (traceProjection k θ (generator (graphPattern 0 1) F 0))).1 rfl
  rw [hp] at h0
  obtain ⟨ε', hε⟩ := DefectTQFT.exists_counit F
  let ψ : (graphAlgebra F 0 1).X ⟶ 𝟙_ C := (λ_ F.X).hom ≫ ε'
  have hψ : ∀ V : C, generator (graphPattern 0 1) F 0 V ≫ ψ = ε_ V (Vᘁ : C) := fun V => by
    refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (F.ι V ≫ ·) ?_) (hε V))
    show ((λ_ F.X).inv ≫ GluingPattern.tensorPowUnit F.one 0 ▷ F.X) ≫ (λ_ F.X).hom ≫ ε' = ε'
    exact (by rw [id_whiskerRight]; simp :
      ((λ_ F.X).inv ≫ 𝟙 (𝟙_ C) ▷ F.X) ≫ (λ_ F.X).hom ≫ ε' = ε')
  have h1 : traceProjection k θ (generator (graphPattern 0 1) F 0) ≫ ψ = 𝟙 (𝟙_ C) := by
    refine Eq.trans ?_ (traceProjection_evaluation k θ h.1
      (h.isUnit_premodularDim k).ne_zero (𝟙 (𝟙_ C)))
    simp only [traceProjection, finsum_eq_sum_of_fintype, Linear.smul_comp,
      Preadditive.sum_comp]
    refine congrArg (fun y : 𝟙_ C ⟶ 𝟙_ C => (premodularDim k θ)⁻¹ • y) (Finset.sum_congr rfl
      fun x _ => congrArg (fun y : 𝟙_ C ⟶ 𝟙_ C => ribbonScalarDim k θ x.out • y) ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hψ _)).trans ?_)
    exact congrArg (_ ≫ ·) (Category.comp_id _).symm
  rw [h0, zero_comp] at h1
  exact id_ne_zero_of_injective_algebraMap (IsFusion.unit_end (k := k) (C := C)).1 h1.symm

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
include h in
/-- **In genus `0` without marked points the moduli algebra is the field**, and not the plane. -/
theorem isModuliAlgebra_genus_zero (hκ : κ ≪≫ κ = θ.symm) :
    IsModuliAlgebra k κ F 0 Fin.elim0 (Module.End k k) ∧
      ¬ IsModuliAlgebra k κ F 0 Fin.elim0 (k × k) := by
  let f : k →ₗ[k] (𝟙_ C ⟶ 𝟙_ C) := Algebra.linearMap k (End (𝟙_ C))
  obtain ⟨M, hM, -, -, -, hA⟩ := exists_boundary_moduliAlgebra h hκ F 0
    (LinearEquiv.ofBijective f (IsFusion.unit_end (k := k) (C := C))).symm
  refine ⟨hA, fun hB => ?_⟩
  obtain ⟨-, M₁, h₁, hA, -⟩ := hA
  obtain ⟨-, M₂, h₂, hB, -⟩ := hB
  obtain rfl := MonodromySanity.isBoundaryMonodromy_unique h₁ h₂
  obtain ⟨e⟩ := nonempty_algEquiv k hA hB
  have := e.toLinearEquiv.finrank_eq
  rw [Module.finrank_linearMap, Module.finrank_self, Module.finrank_prod,
    Module.finrank_self] at this
  exact absurd this (by norm_num)

end Sphere

section Algebra

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {κ : 𝟭 C ≅ 𝟭 C}
  {F : BraidedCategory.CoendAlgebra C} [∀ X : C, (tensorLeft X).IsLeftAdjoint] {g m : ℕ}
  {K : Fin m → TensorCat.SimpleClass C} {𝔸 : Type*} [Semiring 𝔸] [Algebra k 𝔸]

/-- **The part that is cut out always inherits the `*`**: the algebra alone decides whether it is
the moduli algebra. -/
theorem isModuliAlgebra_iff_algebra : IsModuliAlgebra k κ F g K 𝔸 ↔
    IsModular k (κ ≪≫ κ).symm ∧ ∃ M : Monodromy (graphAlgebra F g m).X,
      IsBoundaryMonodromy κ F g m M ∧
        IsCornerAlgebra k (markedProjection k κ F g K M) 𝔸 :=
  isModuliAlgebra_iff_isCornerAlgebra

end Algebra

section States

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [HasFiniteBiproducts C]
  [Fintype (TensorCat.SimpleClass C)] {θ κ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ)
  (F : BraidedCategory.CoendAlgebra C) [∀ X : C, (tensorLeft X).IsLeftAdjoint]

include h in
/-- **The moduli algebra is the algebra of operators on the states**, the morphisms from the unit
object to `F^g ⊗ K₁ ⊗ ⋯ ⊗ K_m`. -/
theorem isModuliAlgebra_iff_states (hκ : κ ≪≫ κ = θ.symm) {g m : ℕ}
    (K : Fin m → TensorCat.SimpleClass C) {𝔸 : Type*} [Ring 𝔸] [Algebra k 𝔸] :
    IsModuliAlgebra k κ F g K 𝔸 ↔
      Nonempty (Module.End k (𝟙_ C ⟶ labelSpace F g K) ≃ₐ[k] 𝔸) :=
  isModuliAlgebra_iff h F hκ K

include h in
/-- On the sphere with three marked points there are as many states as the fusion rules say, and on
the torus as many as there are classes of simple objects: the moduli algebra is that of the
matrices of this size. -/
theorem isModuliAlgebra_matrix (hκ : κ ≪≫ κ = θ.symm) (a b c : TensorCat.SimpleClass C) (n : ℕ) :
    (IsModuliAlgebra k κ F 0 ![a, b, c] (Matrix (Fin n) (Fin n) k) ↔
        fusionCoeff k a.out b.out (SimpleClass.dual k c).out = n) ∧
      (IsModuliAlgebra k κ F 1 Fin.elim0 (Matrix (Fin n) (Fin n) k) ↔
        Fintype.card (TensorCat.SimpleClass C) = n) := by
  rw [isModuliAlgebra_matrix_iff h F hκ, isModuliAlgebra_matrix_iff h F hκ,
    ← finrank_labelSpace_sphere (k := k) F, ← finrank_labelSpace_torus (k := k) F]
  exact ⟨Iff.rfl, Iff.rfl⟩

include h in
/-- **The order of the marked points does not matter**: the moduli algebra stays the same when the
labels are permuted, so when the marked points are counted from the other end of the vertex. -/
theorem isModuliAlgebra_perm (hκ : κ ≪≫ κ = θ.symm) {g m : ℕ} (K : Fin m → TensorCat.SimpleClass C)
    (σ : Equiv.Perm (Fin m)) {𝔸 : Type*} [Ring 𝔸] [Algebra k 𝔸] :
    IsModuliAlgebra k κ F g (K ∘ σ) 𝔸 ↔ IsModuliAlgebra k κ F g K 𝔸 :=
  isModuliAlgebra_comp_perm h F hκ K σ

end States

section StarAlgebra

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion ℂ C]
  [IsUnitaryBraidedFusion C] [∀ X : C, (tensorLeft X).IsLeftAdjoint] {κ : 𝟭 C ≅ 𝟭 C}
  {F : BraidedCategory.CoendAlgebra C} {g m : ℕ} {K : Fin m → TensorCat.SimpleClass C}

/-- **The moduli algebra of a unitary modular category is a `*`-algebra**, with the `*` of the graph
algebra, and the quantum characters of the loops at dual classes are adjoint in it. -/
theorem exists_star_moduliAlgebra {𝔸 : Type*} [Semiring 𝔸] [Algebra ℂ 𝔸]
    (h : IsModuliAlgebra ℂ κ F g K 𝔸) :
    ∃ (_ : StarRing 𝔸) (M : Monodromy (graphAlgebra F g m).X)
      (e : (𝟙_ C ⟶ (graphAlgebra F g m).X) →ₗ[ℂ] 𝔸) (s : _), IsBoundaryMonodromy κ F g m M ∧
        IsCornerMap ℂ (markedProjection ℂ κ F g K M) e ∧ IsGraphStar κ F g m s ∧
          (∀ x, e (invariantStar s x) = star (e x)) ∧ ∀ i (a : TensorCat.SimpleClass C),
            star (e (quantumCharacter κ (loopMonodromy κ (graphPattern g m) F i) a.out)) =
              e (quantumCharacter κ (loopMonodromy κ (graphPattern g m) F i)
                (SimpleClass.dual ℂ a).out) := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have := IsLocallyFinite.hasFiniteBiproducts ℂ C
  have : Finite (TensorCat.SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  have := Fintype.ofFinite (TensorCat.SimpleClass C)
  obtain ⟨t, M, e, s, hM, he, hs, hes⟩ := exists_star_of_isModuliAlgebra h
  exact ⟨t, M, e, s, hM, he, hs, hes, fun i a => (hes _).symm.trans
    (congrArg e (star_quantumCharacter h.isModular hs (.inr ⟨i, rfl⟩) a))⟩

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C] [HasFiniteBiproducts C]
  [Fintype (TensorCat.SimpleClass C)]

/-- **The `*` of the moduli algebra is conjugate transposition** of the complex matrices whose size
is the number of states: every projection `e` onto the moduli algebra carries the `*` of the graph
algebra to it. -/
theorem conjTranspose_moduliAlgebra {𝔸 : Type*} [Ring 𝔸] [Algebra ℂ 𝔸]
    (h : IsModuliAlgebra ℂ κ F g K 𝔸) {n : ℕ}
    (hn : Module.finrank ℂ (𝟙_ C ⟶ labelSpace F g K) = n)
    {M : Monodromy (graphAlgebra F g m).X} (hM : IsBoundaryMonodromy κ F g m M)
    {e : (𝟙_ C ⟶ (graphAlgebra F g m).X) →ₗ[ℂ] 𝔸}
    (he : IsCornerMap ℂ (markedProjection ℂ κ F g K M) e)
    {s : ∀ X Y : C, (X ⟶ Y ⊗ (graphAlgebra F g m).X) → (Y ⟶ X ⊗ (graphAlgebra F g m).X)}
    (hs : IsGraphStar κ F g m s) :
    ∃ φ : 𝔸 ≃ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ,
      ∀ x, φ (e (invariantStar s x)) = (φ (e x)).conjTranspose := by
  obtain ⟨M', hM', -, hstar⟩ := h.exists_monodromy
  obtain rfl := MonodromySanity.isBoundaryMonodromy_unique hM hM'
  obtain ⟨-, t, ⟨-, ht⟩, -⟩ := hstar e he _ _ (RingEquiv.refl ℂ) (fun _ _ _ _ => rfl)
    ⟨inferInstance, inferInstance⟩
  obtain ⟨φ, hφ⟩ := exists_algEquiv_star h.isModular (Iso.symm_symm_eq _).symm hM he hs (ht s hs) hn
  exact ⟨φ, fun x => (congrArg φ (ht s hs x)).trans (hφ _)⟩

/-- On the sphere without marked points it is complex conjugation. -/
theorem star_sphere (h : IsModuliAlgebra ℂ κ F 0 Fin.elim0 ℂ)
    {M : Monodromy (graphAlgebra F 0).X} (hM : IsBoundaryMonodromy κ F 0 0 M)
    {e : (𝟙_ C ⟶ (graphAlgebra F 0).X) →ₗ[ℂ] ℂ}
    (he : IsCornerMap ℂ (markedProjection ℂ κ F 0 Fin.elim0 M) e)
    {s : ∀ X Y : C, (X ⟶ Y ⊗ (graphAlgebra F 0).X) → (Y ⟶ X ⊗ (graphAlgebra F 0).X)}
    (hs : IsGraphStar κ F 0 0 s) (x : 𝟙_ C ⟶ (graphAlgebra F 0).X) :
    e (invariantStar s x) = ⟨(e x).re, -(e x).im⟩ := by
  let b : ℂ ≃ₗ[ℂ] (𝟙_ C ⟶ 𝟙_ C) := LinearEquiv.ofBijective (Algebra.linearMap ℂ (End (𝟙_ C)))
    (IsFusion.unit_end (k := ℂ) (C := C))
  obtain ⟨φ, hφ⟩ := conjTranspose_moduliAlgebra h
    (b.finrank_eq.symm.trans (Module.finrank_self ℂ)) hM he hs
  refine φ.injective ((hφ x).trans ?_)
  rw [show φ (e x) = algebraMap ℂ _ (e x) from φ.commutes _,
    show φ ⟨(e x).re, -(e x).im⟩ = algebraMap ℂ _ (star (e x)) from φ.commutes _]
  exact (algebraMap_star_comm (e x)).symm

end StarAlgebra

/-- **The moduli `*`-algebras of the semion category**: the complex numbers on the sphere, and the
`2 × 2` matrices on the torus. -/
theorem semion_star :
    ∃ (F : BraidedCategory.CoendAlgebra (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion)))
      (_ : ∀ X : VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion), (tensorLeft X).IsLeftAdjoint)
      (κ : 𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion)) ≅ 𝟭 _),
      IsModuliAlgebra ℂ κ F 0 Fin.elim0 ℂ ∧
        IsModuliAlgebra ℂ κ F 1 Fin.elim0 (Matrix (Fin 2) (Fin 2) ℂ) := by
  let D := VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion)
  have : IsFusion ℂ D := VecG.isFusion
  let _ := VecG.fintypeSemionClass
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := D)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := D)
  have hadj : ∀ X : D, (tensorLeft X).IsLeftAdjoint := fun X =>
    _root_.AGS.isLeftAdjoint_tensorLeft ℂ X
  obtain ⟨F⟩ := nonempty_coendAlgebra_of_isFusion (k := ℂ) (C := D)
  obtain ⟨κ, hκ⟩ := exists_sqrt_natIso ℂ (VecG.twist VecG.semion (k := ℂ)).symm
  have hc : Fintype.card (TensorCat.SimpleClass D) = 2 :=
    (Fintype.card_congr (VecG.simpleClassEquiv ℂ _)).symm.trans (by simp)
  let b : ℂ ≃ₗ[ℂ] (𝟙_ D ⟶ 𝟙_ D) := LinearEquiv.ofBijective (Algebra.linearMap ℂ (End (𝟙_ D)))
    (IsFusion.unit_end (k := ℂ) (C := D))
  refine ⟨F, hadj, κ, (isModuliAlgebra_iff VecG.isModular_semion F hκ Fin.elim0).2
    ⟨(b.conjAlgEquiv ℂ).symm.trans ?_⟩,
      (isModuliAlgebra_matrix_iff VecG.isModular_semion F hκ Fin.elim0).2
        ((finrank_labelSpace_torus F).trans hc)⟩
  exact ((AlgEquiv.toOpposite ℂ ℂ).trans (AlgEquiv.moduleEndSelf ℂ)).symm

/-- **The semion category has moduli algebras**: in genus `1` the endomorphisms of the invariant
vectors of the coend, and on the sphere with one point of the semion the zero ring. -/
theorem semion_moduliAlgebra :
    ∃ (F : BraidedCategory.CoendAlgebra
        (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion)))
      (_ : ∀ X : VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion), (tensorLeft X).IsLeftAdjoint)
      (κ : 𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion)) ≅ 𝟭 _),
      IsModuliAlgebra ℂ κ F 1 Fin.elim0
          (Module.End ℂ (𝟙_ _ ⟶ GluingPattern.tensorPow F.X 1)) ∧
        IsModuliAlgebra ℂ κ F 0 (fun _ : Fin 1 => VecG.semionClass VecG.genTwo) PUnit := by
  let D := VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion)
  have : IsFusion ℂ D := VecG.isFusion
  let _ := VecG.fintypeSemionClass
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := D)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := D)
  have hadj : ∀ X : D, (tensorLeft X).IsLeftAdjoint := fun X =>
    _root_.AGS.isLeftAdjoint_tensorLeft ℂ X
  obtain ⟨F⟩ := nonempty_coendAlgebra_of_isFusion (k := ℂ) (C := D)
  obtain ⟨κ, hκ⟩ := exists_sqrt_natIso ℂ (VecG.twist VecG.semion (k := ℂ)).symm
  refine ⟨F, hadj, κ, ?_, isModuliAlgebra_sphere_charged VecG.isModular_semion F hκ ?_⟩
  · obtain ⟨M, -, -, -, -, hA⟩ := exists_boundary_moduliAlgebra VecG.isModular_semion hκ F 1
      (LinearEquiv.refl ℂ (𝟙_ D ⟶ GluingPattern.tensorPow F.X 1))
    exact hA
  · intro e
    have ht := VecG.twistScalar_semionClass VecG.genTwo
    rw [if_pos rfl] at ht
    refine absurd (ht.symm.trans (Eq.trans (congrArg (fun a => twistScalar ℂ
      (VecG.twist VecG.semion) a.out) e.symm)
        (VecG.isModular_semion.1.2.1.twistScalar_unit_out ℂ))) ?_
    simp [Complex.ext_iff]

/-- The sphere with one point of the unit class has a state: for the semion its moduli algebra is
not the zero ring. -/
theorem not_isModuliAlgebra_semion_neutral :
    ∀ (F : BraidedCategory.CoendAlgebra
        (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion)))
      (_ : ∀ X : VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion), (tensorLeft X).IsLeftAdjoint)
      (κ : 𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion)) ≅ 𝟭 _),
      κ ≪≫ κ = (VecG.twist VecG.semion).symm →
        ¬ IsModuliAlgebra ℂ κ F 0 (fun _ : Fin 1 => SimpleClass.unit ℂ
          (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion))) PUnit.{1} := fun F _ κ hκ => by
  let D := VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion)
  have : IsFusion ℂ D := VecG.isFusion
  let _ := VecG.fintypeSemionClass
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := D)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := D)
  exact not_isModuliAlgebra_sphere_neutral VecG.isModular_semion F hκ

/-- In the semion category the quantum character `c^s` of the monodromy of the loop takes the
value `-1` in the representation `s`. -/
theorem quantumCharacter_semion :
    ∃ (F : BraidedCategory.CoendAlgebra
        (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion)))
      (κ : 𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion)) ≅ 𝟭 _)
      (act : F.X ⊗ (VecG.semionClass VecG.genTwo).out ⟶ (VecG.semionClass VecG.genTwo).out),
      κ ≪≫ κ = (VecG.twist VecG.semion).symm ∧
        invariantOperator act (quantumCharacter κ (Monodromy.scale κ (-1) (fun V => F.ι V))
            (VecG.semionClass VecG.genTwo).out) =
          (-1 : ℂ) • 𝟙 (VecG.semionClass VecG.genTwo).out := by
  let D := VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion)
  have : IsFusion ℂ D := VecG.isFusion
  let _ := VecG.fintypeSemionClass
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := D)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := D)
  have hadj : ∀ X : D, (tensorLeft X).IsLeftAdjoint := fun X =>
    _root_.AGS.isLeftAdjoint_tensorLeft ℂ X
  obtain ⟨F⟩ := nonempty_coendAlgebra_of_isFusion (k := ℂ) (C := D)
  obtain ⟨κ, hκ⟩ := exists_sqrt_natIso ℂ (VecG.twist VecG.semion (k := ℂ)).symm
  obtain ⟨act, -, hval⟩ := invariantOperator_quantumCharacter_loop (k := ℂ) F
    VecG.isModular_semion.1.2.1 hκ (VecG.semionClass VecG.genTwo)
  refine ⟨F, κ, act, hκ, ?_⟩
  have hd : ribbonScalarDim ℂ (VecG.twist VecG.semion) (VecG.semionClass VecG.genTwo).out = 1 :=
    VecG.ribbonScalarDim_twist_out _ _
  have hs : sMatrix ℂ (VecG.twist VecG.semion) (VecG.semionClass VecG.genTwo)
      (VecG.semionClass VecG.genTwo) = -1 := by
    rw [VecG.semionClass, VecG.sMatrix_twist, VecG.semion_braid, if_pos ⟨rfl, rfl⟩,
      ← Units.val_mul]
    simp [VecG.imagUnit]
  rw [hval, hd, hs, div_one]

/-- In the semion category the quantum characters of the two loops of the torus anticommute and do
not commute: unlike those of the loop around the cilium they are not central. -/
theorem quantumCharacter_torus_semion :
    ∃ (F : BraidedCategory.CoendAlgebra
        (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion)))
      (_ : ∀ X : VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion), (tensorLeft X).IsLeftAdjoint)
      (κ : 𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion)) ≅ 𝟭 _)
      (c : Fin 2 → (𝟙_ _ ⟶ (graphAlgebra F 1).X)),
      κ ≪≫ κ = (VecG.twist VecG.semion).symm ∧
        (∀ i, c i = quantumCharacter κ (loopMonodromy κ (graphPattern 1 0) F i)
          (VecG.single ℂ (mulAbelianCocycles₃.toCocycle VecG.semion) VecG.genTwo)) ∧
        invariantMul (c 1) (c 0) = -invariantMul (c 0) (c 1) ∧
        invariantMul (c 1) (c 0) ≠ invariantMul (c 0) (c 1) := by
  let D := VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.semion)
  have : IsFusion ℂ D := VecG.isFusion
  let _ := VecG.fintypeSemionClass
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := D)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := D)
  have hadj : ∀ X : D, (tensorLeft X).IsLeftAdjoint := fun X =>
    _root_.AGS.isLeftAdjoint_tensorLeft ℂ X
  obtain ⟨F⟩ := nonempty_coendAlgebra_of_isFusion (k := ℂ) (C := D)
  obtain ⟨κ, hκ⟩ := exists_sqrt_natIso ℂ (VecG.twist VecG.semion (k := ℂ)).symm
  let s := VecG.single ℂ (mulAbelianCocycles₃.toCocycle VecG.semion) VecG.genTwo
  have hm : (β_ s s).hom ≫ (β_ s s).hom = (-1 : ℂ) • 𝟙 (s ⊗ s) := by
    rw [VecG.double_braiding_single, VecG.semion_braid, if_pos ⟨rfl, rfl⟩]
    simp [s, VecG.imagUnit]
  obtain ⟨h1, h2⟩ := quantumCharacter_torus VecG.isModular_semion F hκ (s := s)
    (VecG.singleTensorIso VecG.genTwo VecG.genTwo ≪≫
      eqToIso (congrArg (VecG.single ℂ _) VecG.genTwo_mul_genTwo :)) hm fun _ => rfl
  refine ⟨F, hadj, κ, _, hκ, fun _ => rfl, h1.trans (neg_one_smul ℂ _), fun h3 => h2 ?_⟩
  have h4 := sub_eq_zero.2 (h3.symm.trans h1)
  refine (smul_eq_zero.1 ((sub_smul (1 : ℂ) (-1) _).trans ?_)).resolve_left (by norm_num)
  rwa [one_smul]

/-- In characteristic `2` the graded vector spaces of two degrees with trivial associator and
braiding have no moduli algebra, not even the zero ring: they are no modular category. -/
theorem not_isModuliAlgebra_char_two :
    ∀ (F : BraidedCategory.CoendAlgebra (VecG (AlgebraicClosure (ZMod 2))
        (mulAbelianCocycles₃.toCocycle
          (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) (AlgebraicClosure (ZMod 2))ˣ))))
      (_ : ∀ X : VecG (AlgebraicClosure (ZMod 2)) (mulAbelianCocycles₃.toCocycle
        (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) (AlgebraicClosure (ZMod 2))ˣ)),
          (tensorLeft X).IsLeftAdjoint)
      (κ : 𝟭 (VecG (AlgebraicClosure (ZMod 2)) (mulAbelianCocycles₃.toCocycle
        (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) (AlgebraicClosure (ZMod 2))ˣ))) ≅ 𝟭 _),
      κ ≪≫ κ = (VecG.twist
        (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) (AlgebraicClosure (ZMod 2))ˣ)).symm →
      ¬ IsModuliAlgebra (AlgebraicClosure (ZMod 2)) κ F 0 Fin.elim0 PUnit.{1} :=
  fun _ _ κ hκ h => by
  have h1 := h.1
  rw [hκ, Iso.symm_symm_eq] at h1
  exact absurd
    ((VecG.isModular_twist_iff _).1 h1 (Multiplicative.ofAdd 1) fun _ => _root_.one_mul 1)
    (by decide)

end AGS.ModuliAlgebraSanity
