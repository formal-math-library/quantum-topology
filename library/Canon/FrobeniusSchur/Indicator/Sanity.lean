import Canon.FrobeniusSchur.Indicator
import Canon.Lemmas.BraidRep.Basic
import Canon.Lemmas.FrobeniusSchur.GenRotation
import Canon.Lemmas.FrobeniusSchur.Pointed
import Canon.Lemmas.FrobeniusSchur.Rotation
import Canon.Lemmas.Pivotal.Turn
import Canon.Lemmas.Semisimple.Fusion
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.Lemmas.TensorCat.PivotalTrace
import Canon.Lemmas.TensorCat.PointedCharacter
import Canon.Lemmas.TensorCat.PointedExamples
import Canon.Lemmas.TensorCat.PointedFunctor
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.Lemmas.TensorCat.SimpleDual
import Canon.Lemmas.TensorCat.SphericalExamples
import Canon.Lemmas.TensorCat.SymmetricModular
import Canon.Lemmas.TensorCat.VecFinrank
import Canon.Lemmas.TensorCat.VecG.FusionRules
import Canon.Lemmas.TensorCat.VecG.Modular
import Canon.Lemmas.TensorCat.VecRibbon
import Canon.TensorCat.TwistPivotal
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Tests for Frobenius–Schur indicators and the Frobenius–Schur exponent

General properties of the rotation (naturality, invariance of the indicators under
isomorphism, `ν_1(V) = dim Hom(𝟙, V)`, the `n`-th power of the rotation of `Hom(𝟙, V^{⊗n})` is
the identity, so that `ν_n(V)` is a sum of `dim Hom(𝟙, V^{⊗n})` roots of unity of order dividing
`n`); the theorem of Frobenius and Schur for a simple object `V` of a pivotal
multitensor category over an algebraically closed field, `ν_2(V) = 0` when `V` is not isomorphic
to its dual and `ν_2(V) = ±1` when it is, and then the transpose of a morphism `Vᘁ ⟶ V` is
`ν_2(V)` times the morphism; the exponent in terms of representatives of the classes
of simple objects and scalar dimensions, when the endomorphisms of the unit object are the
scalars; and the values in the pointed category of a bicharacter on an abelian group `G` with
any pivotal structure: there `ν_n(x)` is the dimension of `x` when `n • x = 0` and `ν_n(x) = 0`
otherwise, and the Frobenius–Schur exponent is the exponent of the group `G`.  For a
finite-dimensional vector space `V`, `ν_n(V) = dim V` while `Hom(k, V^{⊗n})` has dimension
`(dim V)^n`.  For the pointed category of the bicharacter `ω^(xy)` on `ℤ/3` over `ℂ`, the simple
objects of a modular category, the exponent is `3`, the order of the T-matrix.  For a character `χ`
of a finite abelian group `A` the indicator is `(1 / |A|) ∑_a χ(a^n)`, and over a field with enough
roots of unity, such as `ℂ`, the Frobenius–Schur exponent of the pointed category of the characters
of `A` is the exponent of `A`.  For every modular category over `ℂ`, with the pivotal structure of
its twist, the indicators of the simple objects are given by the formula of Bantay, Ng and
Schauenburg in terms of the fusion rules, the dimensions and the twists, and the exponent is the
order of the T-matrix `TensorCat.twistMatrix`, the diagonal matrix of the twists.  In the modular
category of graded vector spaces of an abelian 3-cocycle the formula reads
`ν_n(δ_g) = (1 / |G|) ∑_x (θ_{xg} / θ_x)^n`; in the semion category, where the associator is not
trivial, the non-trivial simple object has dimension `1`, `ν_2 = -1` and `ν_4 = 1`, and the
Frobenius–Schur exponent is `4`, while the group of simple objects has exponent `2`.
-/

namespace FrobeniusSchur

namespace Sanity

open CategoryTheory MonoidalCategory BraidRep

universe w v u

section General

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The zeroth rotation operator is the identity. -/
theorem rotation_zero (V : C) : rotation k V 0 = LinearMap.id := rfl

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The map `rotate` is the turn through the two-sided dual `Vᘁ` of `V`, with the pairing that
the pivotal structure gives. -/
theorem rotate_eq_turn {V W : C} (f : 𝟙_ C ⟶ V ⊗ W) :
    rotate f = @Pivotal.turn C _ _ V (Vᘁ : C) _ (PivotalCategoryB.leftDualPairing V) W f := by
  rw [rotate, Pivotal.turn, PivotalCategoryB.leftDualPairing_coevaluation, Category.assoc]
  rfl

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Rotation is natural in the second factor. -/
theorem rotate_comp_whiskerLeft {V W W' : C} (f : 𝟙_ C ⟶ V ⊗ W) (h : W ⟶ W') :
    rotate (f ≫ V ◁ h) = rotate f ≫ h ▷ V := by
  rw [rotate_eq_turn, rotate_eq_turn]
  exact @Pivotal.turn_comp_whiskerLeft C _ _ V (Vᘁ : C) _ (PivotalCategoryB.leftDualPairing V)
    W W' f h

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Rotation is natural in the first factor. -/
theorem rotate_comp_whiskerRight {V Y W : C} (f : 𝟙_ C ⟶ V ⊗ W) (g : V ⟶ Y) :
    rotate (f ≫ g ▷ W) = rotate f ≫ W ◁ g := by
  rw [rotate_eq_turn, rotate_eq_turn]
  exact @Pivotal.turn_comp_whiskerRight C _ _ V (Vᘁ : C) Y (Yᘁ : C) _
    (PivotalCategoryB.leftDualPairing V) _ (PivotalCategoryB.leftDualPairing Y) W f g
    (PivotalCategoryB.matesAgree g)

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Rotation is natural in both factors at once. -/
theorem rotate_comp_tensorHom {V Y W W' : C} (f : 𝟙_ C ⟶ V ⊗ W) (g : V ⟶ Y) (h : W ⟶ W') :
    rotate (f ≫ (g ⊗ₘ h)) = rotate f ≫ (h ⊗ₘ g) := by
  rw [tensorHom_def', ← Category.assoc, rotate_comp_whiskerRight, rotate_comp_whiskerLeft,
    Category.assoc, ← tensorHom_def]

omit [Preadditive C] [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- The reassociation `V^{⊗n} ⊗ V ≅ V ⊗ V^{⊗n}` is natural in `V`. -/
theorem tensorPowShift_naturality {V W : C} (g : V ⟶ W) (n : ℕ) :
    (tensorPowMap g n ⊗ₘ g) ≫ (tensorPowShift W n).hom =
      (tensorPowShift V n).hom ≫ (g ⊗ₘ tensorPowMap g n) := by
  induction n with
  | zero =>
    simp [tensorPowShift, tensorPowMap, tensorHom_def]
  | succ n ih =>
    calc
      _ = ((g ⊗ₘ tensorPowMap g n) ⊗ₘ g) ≫ (α_ W (tensorPow W n) W).hom ≫
            W ◁ (tensorPowShift W n).hom := rfl
      _ = (α_ V (tensorPow V n) V).hom ≫
            (g ⊗ₘ ((tensorPowMap g n ⊗ₘ g) ≫ (tensorPowShift W n).hom)) := by
        rw [associator_naturality_assoc, tensorHom_comp_whiskerLeft]
      _ = (α_ V (tensorPow V n) V).hom ≫ V ◁ (tensorPowShift V n).hom ≫
            (g ⊗ₘ (g ⊗ₘ tensorPowMap g n)) := by
        rw [ih, whiskerLeft_comp_tensorHom]
      _ = _ := by
        simp [tensorPowShift, tensorPowMap]

/-- Composition with the tensor power of an isomorphism `V ≅ W`, as a linear equivalence
`Hom(𝟙, V^{⊗n}) ≃ Hom(𝟙, W^{⊗n})`. -/
def homCongr {V W : C} (e : V ≅ W) (n : ℕ) :
    (𝟙_ C ⟶ tensorPow V n) ≃ₗ[k] (𝟙_ C ⟶ tensorPow W n) where
  toFun f := f ≫ (tensorPowCongr e n).hom
  invFun f := f ≫ (tensorPowCongr e n).inv
  map_add' _ _ := Preadditive.add_comp _ _ _ _ _ _
  map_smul' _ _ := Linear.smul_comp _ _ _ _ _ _
  left_inv f := by simp
  right_inv f := by simp

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Rotation followed by the reassociation commutes with the tensor powers of an
isomorphism. -/
theorem rotate_comp_tensorPowShift_conj {V W : C} (e : V ≅ W) (n : ℕ)
    (f : 𝟙_ C ⟶ W ⊗ tensorPow W n) :
    (rotate (f ≫ (e.inv ⊗ₘ (tensorPowCongr e n).inv)) ≫ (tensorPowShift V n).hom) ≫
        (e.hom ⊗ₘ (tensorPowCongr e n).hom) =
      rotate f ≫ (tensorPowShift W n).hom := by
  have hpow : ∀ m : ℕ, (tensorPowCongr e m).hom = tensorPowMap e.hom m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => simp [tensorPowCongr, tensorPowMap, ih]
  rw [rotate_comp_tensorHom, hpow, Category.assoc, Category.assoc,
    ← tensorPowShift_naturality, ← hpow, tensorHom_comp_tensorHom_assoc,
    Iso.inv_hom_id, Iso.inv_hom_id, id_tensorHom_id, Category.id_comp]

/-- The rotation operators of isomorphic objects are conjugate. -/
theorem rotation_conj {V W : C} (e : V ≅ W) (n : ℕ) :
    (homCongr k e n).conj (rotation k V n) = rotation k W n := by
  apply LinearMap.ext
  intro f
  rw [LinearEquiv.conj_apply_apply]
  cases n with
  | zero => exact (homCongr k e 0).apply_symm_apply f
  | succ n => exact rotate_comp_tensorPowShift_conj e n f

/-- Isomorphic objects have the same indicators. -/
theorem indicator_eq_of_iso {V W : C} (e : V ≅ W) (n : ℕ) :
    indicator k n V = indicator k n W := by
  rw [indicator, indicator, ← rotation_conj k e n, LinearMap.trace_conj']

omit [Preadditive C] [MonoidalPreadditive C] in
attribute [local instance] PivotalCategoryB.leftDualPairing in
/-- With nothing else left, rotating the only tensor factor does nothing: for
`f : 𝟙 ⟶ V ⊗ 𝟙` the rotation `rotate f : 𝟙 ⟶ 𝟙 ⊗ V` is `f` followed by the unitors. -/
theorem rotate_unit_right (V : C) (f : 𝟙_ C ⟶ V ⊗ 𝟙_ C) :
    rotate f = f ≫ (ρ_ V).hom ≫ (λ_ V).inv := by
  have hg : Pivotal.MatesAgree (𝟙_ C) (𝟙_ C) V (Vᘁ : C) (f ≫ (ρ_ V).hom) :=
    PivotalCategoryB.matesAgree_of_matesAgree_id PivotalCategoryB.matesAgree_id_unit
      (CenterInduction.matesAgree_id V (Vᘁ : C)) _
  have h2 := Pivotal.coevaluation_leftMate (𝟙_ C) (𝟙_ C) V (Vᘁ : C) (f ≫ (ρ_ V).hom)
  dsimp only [Pivotal.MatesAgree] at hg
  rw [← hg, PivotalCategoryB.leftDualPairing_coevaluation] at h2
  have hη : η_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).inv := rfl
  have hm : (ρ_ (Vᘁ : C)).inv ≫ (Vᘁ : C) ◁ f ≫ (α_ (Vᘁ : C) V (𝟙_ C)).inv ≫
      ε_ V (Vᘁ : C) ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom =
      Pivotal.rightMate (𝟙_ C) (𝟙_ C) V (Vᘁ : C) (f ≫ (ρ_ V).hom) := by
    dsimp only [Pivotal.rightMate]
    rw [hη]
    have hf : (ρ_ (𝟙_ C)).inv ≫ (f ≫ (ρ_ V).hom) ▷ 𝟙_ C = f := by
      rw [comp_whiskerRight, ← rightUnitor_inv_naturality_assoc]
      simp
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, hf]
  have e1 : (ρ_ (𝟙_ C)).inv ≫ (λ_ (𝟙_ C)).hom = 𝟙 _ := by
    rw [unitors_equal, Iso.inv_hom_id]
  unfold rotate
  rw [hm, ← Category.assoc, h2, hη]
  simp only [MonoidalCategory.whiskerLeft_comp, id_whiskerLeft, Category.assoc,
    Iso.inv_hom_id_assoc]
  rw [reassoc_of% e1]

/-- The rotation operator on `Hom(𝟙, V^{⊗1})` is the identity. -/
theorem rotation_one (V : C) : rotation k V 1 = LinearMap.id := by
  refine LinearMap.ext fun f => ?_
  have key : ∀ (g : 𝟙_ C ⟶ V ⊗ 𝟙_ C), rotate g ≫ (λ_ V).hom ≫ (ρ_ V).inv = g := by
    intro g
    rw [rotate_unit_right]
    simp
  exact key f

/-- The first Frobenius–Schur indicator is the dimension of the space of invariants of `V`:
`ν_1(V) = dim Hom(𝟙, V)`, and `0` when this space is not of finite dimension. -/
theorem indicator_one (V : C) : indicator k 1 V = (Module.finrank k (𝟙_ C ⟶ V) : k) := by
  rw [← (Linear.homCongr k (Iso.refl (𝟙_ C)) (ρ_ V)).finrank_eq]
  unfold indicator
  rw [rotation_one]
  by_cases hfin : Module.Finite k (𝟙_ C ⟶ tensorPow V 1)
  · exact LinearMap.trace_one k _
  · have h0 : Module.finrank k (𝟙_ C ⟶ V ⊗ 𝟙_ C) = 0 := Module.finrank_of_not_finite hfin
    rw [h0, Nat.cast_zero, LinearMap.trace, dif_neg, LinearMap.zero_apply]
    rintro ⟨s, ⟨b⟩⟩
    exact hfin (Module.Finite.of_basis b)

/-- Moving each of the `n` tensor factors once brings a morphism `𝟙 ⟶ V^{⊗n}` back to itself:
the `n`-th power of the rotation operator on `Hom(𝟙, V^{⊗n})` is the identity. -/
theorem rotation_pow_self (V : C) (n : ℕ) : rotation k V n ^ n = 1 := by
  cases n with
  | zero => rfl
  | succ n =>
    ext f
    have h' : (⇑(rotation k V (n + 1)) : (𝟙_ C ⟶ tensorPow V (n + 1)) → _) =
        genIndicator.rotate (𝟙_ (Center C)) V (n + 1) :=
      funext fun g => (genIndicator.rotate_unit_succ V n g).symm
    rw [Module.End.pow_apply, h']
    refine (genIndicator.iterate_rotate_eq_leftPartialTrace_comp (𝟙_ (Center C)) V (n + 1)
      f).trans ?_
    have key : @Pivotal.leftPartialTrace C _ _ (𝟙_ C) _
        (RightRigidCategory.rightDual (𝟙_ C)).exact (PivotalCategoryB.leftDualPairing (𝟙_ C))
        (𝟙_ C) (𝟙_ C) ((ρ_ (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).inv) = 𝟙 (𝟙_ C) := by
      have hd := PivotalCategoryB.dim_eq (𝟙_ C)
      rw [PivotalCategoryB.dim_unit] at hd
      dsimp only [Pivotal.leftPartialTrace]
      rw [unitors_inv_equal, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.id_comp,
        Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, ← hd, id_whiskerRight,
        Category.id_comp, unitors_equal, Iso.inv_hom_id]
    exact (congrArg (· ≫ f) key).trans (Category.id_comp f)

/-- The indicators are sums of roots of unity: over an algebraically closed field, when
`Hom(𝟙, V^{⊗n})` has finite dimension `d`, the indicator `ν_n(V)` is the sum of `d` elements of
`k` whose `n`-th powers are `1`, the eigenvalues of the rotation operator with multiplicities. -/
theorem indicator_eq_sum_of_pow_eq_one [IsAlgClosed k] (V : C) (n : ℕ)
    [Module.Finite k (𝟙_ C ⟶ tensorPow V n)] :
    ∃ s : Multiset k, Multiset.card s = Module.finrank k (𝟙_ C ⟶ tensorPow V n) ∧
      (∀ ζ ∈ s, ζ ^ n = 1) ∧ indicator k n V = s.sum := by
  refine ⟨(rotation k V n).charpoly.roots, ?_, fun ζ hζ => ?_, ?_⟩
  · rw [← LinearMap.charpoly_natDegree (rotation k V n)]
    exact IsAlgClosed.card_roots_eq_natDegree
  · have h1 : Module.End.HasEigenvalue (rotation k V n) ζ :=
      (Module.End.hasEigenvalue_iff_isRoot_charpoly _ ζ).mpr (Polynomial.isRoot_of_mem_roots hζ)
    obtain ⟨v, hv⟩ := h1.exists_hasEigenvector
    have h2 := hv.pow_apply n
    rw [rotation_pow_self, Module.End.one_apply] at h2
    by_contra hne
    have h3 : (ζ ^ n - 1) • v = 0 := by rw [sub_smul, ← h2, one_smul, sub_self]
    exact hv.2 ((smul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hne))
  · exact Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)

open TensorCat in
/-- For a simple object `V` of a pivotal multitensor category over an algebraically closed
field, the space `Hom(𝟙, V^{⊗2})` has the dimension of `Hom(Vᘁ, V)`, which is at most one, and
the rotation acts on it as multiplication by `ν_2(V)`. -/
theorem rotation_two_eq_indicator_smul [IsAlgClosed k] [IsMultitensor k C] (V : C) [Simple V] :
    Module.finrank k (𝟙_ C ⟶ tensorPow V 2) = Module.finrank k ((Vᘁ : C) ⟶ V) ∧
      Module.finrank k ((Vᘁ : C) ⟶ V) ≤ 1 ∧
      rotation k V 2 = indicator k 2 V • LinearMap.id := by
  have := IsLocallyFinite.hasKernels k C
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  have : Simple (Vᘁ : C) := IsMultitensor.simple_of_exactPairing k V (Vᘁ : C)
  have hrank : Module.finrank k (𝟙_ C ⟶ tensorPow V 2) = Module.finrank k ((Vᘁ : C) ⟶ V) := by
    change Module.finrank k (𝟙_ C ⟶ V ⊗ (V ⊗ 𝟙_ C)) = _
    rw [← (Semisimple.tensorLeftHomLinearEquiv (k := k) (𝟙_ C) V (Vᘁ : C)
      (V ⊗ 𝟙_ C)).finrank_eq]
    exact (Linear.homCongr k (ρ_ (Vᘁ : C)) (ρ_ V)).finrank_eq
  have hle := finrank_hom_simple_simple_le_one k (Vᘁ : C) V
  refine ⟨hrank, hle, ?_⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · have : Subsingleton (𝟙_ C ⟶ tensorPow V 2) := Module.finrank_zero_iff.mp (hrank.trans h0)
    exact Subsingleton.elim _ _
  · obtain ⟨v, hv, hspan⟩ := finrank_eq_one_iff'.mp (hrank.trans h1)
    obtain ⟨c, hc⟩ := hspan (rotation k V 2 v)
    have hE : rotation k V 2 = c • LinearMap.id := by
      ext w
      obtain ⟨d, rfl⟩ := hspan w
      rw [map_smul, ← hc, LinearMap.smul_apply, LinearMap.id_apply, smul_comm]
    have hν : indicator k 2 V = c := by
      rw [indicator, hE, map_smul, LinearMap.trace_id, hrank, h1, Nat.cast_one, smul_eq_mul,
        mul_one]
    rw [hν, hE]

open TensorCat in
/-- The theorem of Frobenius and Schur for a simple object `V` of a pivotal multitensor
category over an algebraically closed field: the second indicator `ν_2(V)` is `0` when `V` is
not isomorphic to its dual, and it is `1` or `-1` when `V` is isomorphic to its dual. -/
theorem indicator_two_of_simple [IsAlgClosed k] [IsMultitensor k C] (V : C) [Simple V] :
    (IsEmpty (V ≅ (Vᘁ : C)) ∧ indicator k 2 V = 0) ∨
      (Nonempty (V ≅ (Vᘁ : C)) ∧ (indicator k 2 V = 1 ∨ indicator k 2 V = -1)) := by
  have := IsLocallyFinite.hasKernels k C
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  have : Simple (Vᘁ : C) := IsMultitensor.simple_of_exactPairing k V (Vᘁ : C)
  obtain ⟨hrank, -, hE⟩ := rotation_two_eq_indicator_smul k V
  by_cases hiso : Nonempty (V ≅ (Vᘁ : C))
  · right
    refine ⟨hiso, ?_⟩
    have h1 : Module.finrank k (𝟙_ C ⟶ tensorPow V 2) = 1 := by
      rw [hrank]
      exact (finrank_hom_simple_simple_eq_one_iff k (Vᘁ : C) V).mpr ⟨hiso.some.symm⟩
    obtain ⟨v, hv, -⟩ := finrank_eq_one_iff'.mp h1
    have h2 := congrArg (fun E : Module.End k (𝟙_ C ⟶ tensorPow V 2) => E v)
      (rotation_pow_self k V 2)
    simp only [hE, pow_two, Module.End.mul_apply, LinearMap.smul_apply, LinearMap.id_apply,
      Module.End.one_apply, smul_smul] at h2
    refine mul_self_eq_one_iff.mp ?_
    by_contra hne
    have h3 : (indicator k 2 V * indicator k 2 V - 1) • v = 0 := by
      rw [sub_smul, h2, one_smul, sub_self]
    exact hv ((smul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hne))
  · left
    refine ⟨not_nonempty_iff.mp hiso, ?_⟩
    have h0 : Module.finrank k (𝟙_ C ⟶ tensorPow V 2) = 0 := by
      rw [hrank]
      exact (finrank_hom_simple_simple_eq_zero_iff k (Vᘁ : C) V).mpr ⟨fun e => hiso ⟨e.symm⟩⟩
    have : Subsingleton (𝟙_ C ⟶ tensorPow V 2) := Module.finrank_zero_iff.mp h0
    rw [indicator, Subsingleton.elim (rotation k V 2) 0, map_zero]

omit [Preadditive C] [MonoidalPreadditive C] [PivotalCategoryB C] in
/-- A morphism `g : Vᘁ ⟶ W` is recovered from the morphism `𝟙 ⟶ V ⊗ W` that it gives with the
coevaluation of `V`. -/
theorem mate_coevaluation_comp (V W : C) (g : (Vᘁ : C) ⟶ W) :
    (ρ_ (Vᘁ : C)).inv ≫ (Vᘁ : C) ◁ (η_ V (Vᘁ : C) ≫ V ◁ g) ≫ (α_ (Vᘁ : C) V W).inv ≫
      ε_ V (Vᘁ : C) ▷ W ≫ (λ_ W).hom = g := by
  calc
    _ = 𝟙 _ ⊗≫ (Vᘁ : C) ◁ η_ V (Vᘁ : C) ⊗≫
          (((Vᘁ : C) ⊗ V) ◁ g ≫ ε_ V (Vᘁ : C) ▷ W) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ ((Vᘁ : C) ◁ η_ V (Vᘁ : C) ⊗≫ ε_ V (Vᘁ : C) ▷ (Vᘁ : C)) ⊗≫ g := by
      rw [whisker_exchange]; monoidal
    _ = g := by
      rw [ExactPairing.coevaluation_evaluation'']; monoidal

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Rotating the morphism `𝟙 ⟶ V ⊗ W` that corresponds to `g : Vᘁ ⟶ W`: the result is the
coevaluation `𝟙 ⟶ Vᘁ ⊗ V` of the pivotal structure followed by `g` on the first factor. -/
theorem rotate_coevaluation_comp (V W : C) (g : (Vᘁ : C) ⟶ W) :
    rotate (η_ V (Vᘁ : C) ≫ V ◁ g) =
      η_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) ≫ (Vᘁ : C) ◁ (PivotalCategoryB.pivotalIso V).inv ≫ g ▷ V := by
  rw [rotate, mate_coevaluation_comp]

open TensorCat in
/-- The second indicator as the sign of a bilinear form: for a simple object `V` of a pivotal
multitensor category over an algebraically closed field and a morphism `g : Vᘁ ⟶ V`, the
transpose `gᘁ : Vᘁ ⟶ Vᘁᘁ` of `g`, brought back to `V` by the pivotal isomorphism, is
`ν_2(V) • g`: the morphisms `Vᘁ ⟶ V` are symmetric when `ν_2(V) = 1` and antisymmetric when
`ν_2(V) = -1`. -/
theorem rightAdjointMate_comp_pivotalIso_inv [IsAlgClosed k] [IsMultitensor k C] (V : C)
    [Simple V] (g : (Vᘁ : C) ⟶ V) :
    (gᘁ) ≫ (PivotalCategoryB.pivotalIso V).inv = indicator k 2 V • g := by
  -- the morphism `𝟙 ⟶ V ⊗ (V ⊗ 𝟙)` of a morphism `Vᘁ ⟶ V`
  let Φ : ((Vᘁ : C) ⟶ V) → (𝟙_ C ⟶ tensorPow V 2) := fun a =>
    η_ V (Vᘁ : C) ≫ V ◁ (a ≫ (ρ_ V).inv)
  have hΦ : Function.Injective Φ := by
    intro a b hab
    have h1 := mate_coevaluation_comp V (V ⊗ 𝟙_ C) (a ≫ (ρ_ V).inv)
    have h2 := mate_coevaluation_comp V (V ⊗ 𝟙_ C) (b ≫ (ρ_ V).inv)
    have hab' : η_ V (Vᘁ : C) ≫ V ◁ (a ≫ (ρ_ V).inv) = η_ V (Vᘁ : C) ≫ V ◁ (b ≫ (ρ_ V).inv) :=
      hab
    rw [hab', h2] at h1
    exact ((cancel_mono (ρ_ V).inv).mp h1).symm
  have key : (η_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) ≫ (Vᘁ : C) ◁ (PivotalCategoryB.pivotalIso V).inv ≫
        (g ≫ (ρ_ V).inv) ▷ V) ≫ (α_ V (𝟙_ C) V).hom ≫ V ◁ ((λ_ V).hom ≫ (ρ_ V).inv) =
      η_ V (Vᘁ : C) ≫ V ◁ (((gᘁ) ≫ (PivotalCategoryB.pivotalIso V).inv) ≫ (ρ_ V).inv) := by
    calc
      _ = η_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) ≫
            ((Vᘁ : C) ◁ (PivotalCategoryB.pivotalIso V).inv ≫ g ▷ V) ≫ V ◁ (ρ_ V).inv := by
        monoidal
      _ = η_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) ≫
            (g ▷ ((Vᘁ : C)ᘁ : C) ≫ V ◁ (PivotalCategoryB.pivotalIso V).inv) ≫
              V ◁ (ρ_ V).inv := by
        rw [whisker_exchange]
      _ = (η_ V (Vᘁ : C) ≫ V ◁ (gᘁ)) ≫ V ◁ (PivotalCategoryB.pivotalIso V).inv ≫
            V ◁ (ρ_ V).inv := by
        rw [coevaluation_comp_rightAdjointMate, Category.assoc, Category.assoc]
      _ = _ := by
        rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
          ← MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have hrot : rotation k V 2 (Φ g) = Φ ((gᘁ) ≫ (PivotalCategoryB.pivotalIso V).inv) :=
    (congrArg (· ≫ (α_ V (𝟙_ C) V).hom ≫ V ◁ ((λ_ V).hom ≫ (ρ_ V).inv))
      (rotate_coevaluation_comp V (V ⊗ 𝟙_ C) (g ≫ (ρ_ V).inv))).trans key
  obtain ⟨-, -, hE⟩ := rotation_two_eq_indicator_smul k V
  apply hΦ
  rw [← hrot, hE, LinearMap.smul_apply, LinearMap.id_apply]
  change _ = η_ V (Vᘁ : C) ≫ V ◁ ((indicator k 2 V • g) ≫ (ρ_ V).inv)
  rw [Linear.smul_comp, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]
  rfl

open TensorCat in
/-- When the endomorphisms of the unit object are the scalars, as in a fusion category, the
Frobenius–Schur exponent is the least positive integer `N` such that `ν_N(X_a) = d_a` for the
chosen representative `X_a` of every class `a` of simple objects, where `d_a` is the dimension
of `X_a` as a scalar; it is `0` if there is no such integer. -/
theorem exponent_eq_sInf_simpleClass (hU : Function.Bijective (algebraMap k (End (𝟙_ C)))) :
    exponent k C = sInf {N : ℕ | 0 < N ∧
      ∀ a : SimpleClass C, indicator k N a.out = PivotalCategoryB.scalarDim k a.out} := by
  have hdim : ∀ V : C, PivotalCategoryB.scalarDim k V • 𝟙 (𝟙_ C) = PivotalCategoryB.dim V :=
    fun V => endScalar_smul_id_eq hU (PivotalCategoryB.dim V)
  have hinj : ∀ a b : k, a • 𝟙 (𝟙_ C) = b • 𝟙 (𝟙_ C) → a = b := fun a b h => by
    have h1 := congrArg (endScalar k) h
    rwa [endScalar_smul_id k (id_ne_zero_of_bijective_algebraMap hU),
      endScalar_smul_id k (id_ne_zero_of_bijective_algebraMap hU)] at h1
  rw [exponent]
  congr 1
  ext N
  refine and_congr_right fun _ => ⟨fun h a => ?_, fun h V hV => ?_⟩
  · exact hinj _ _ ((h a.out inferInstance).trans (hdim a.out).symm)
  · obtain ⟨a, ⟨e⟩⟩ := SimpleClass.exists_nonempty_iso_out V hV
    rw [indicator_eq_of_iso k e N, h a, ← PivotalCategoryB.scalarDim_eq_of_iso k e, hdim]

end General

section Pointed

open TensorCat TensorCat.Pointed

variable {G : Type u} [AddCommGroup G] [DecidableEq G] {k : Type v} [Field k]
  {b : Bicharacter G k} [PivotalCategoryB (Pointed b)]

omit [DecidableEq G] in
/-- In the pointed category with any pivotal structure, rotating a morphism `𝟙 ⟶ x ⊗ y`
multiplies its scalar by the scalar of the inverse pivotal isomorphism of `x`. -/
theorem scalar_rotate {x y : Pointed b} (f : 𝟙_ (Pointed b) ⟶ x ⊗ y) :
    scalar (rotate f) = scalar (PivotalCategoryB.pivotalIso x).inv * scalar f := by
  simp [rotate]

omit [DecidableEq G] in
/-- The rotation operator on `Hom(𝟙, x^{⊗(n+1)})` multiplies scalars by the scalar of the
inverse pivotal isomorphism of `x`. -/
theorem scalar_rotation (x : Pointed b) (n : ℕ) (f : 𝟙_ (Pointed b) ⟶ tensorPow x (n + 1)) :
    scalar (rotation k x (n + 1) f) = scalar (PivotalCategoryB.pivotalIso x).inv * scalar f := by
  change scalar (rotate (V := x) (W := tensorPow x n) f ≫ (tensorPowShift x n).hom) = _
  rw [scalar_comp, scalar_tensorPowShift_hom, mul_one]
  exact scalar_rotate (x := x) (y := tensorPow x n) f

/-- The indicators of the pointed category with any pivotal structure: for `n ≥ 1`, `ν_n(x)` is
the scalar of the inverse pivotal isomorphism of `x`, which is the dimension of `x`, when
`n • deg x = 0`, and `ν_n(x) = 0` otherwise. For the pivotal structure whose isomorphisms have
scalar one this is the value `(1 / |A|) ∑_a χ(a^n)` of the indicator of a character `χ` of a
finite abelian group `A`. -/
theorem indicator_pointed (x : Pointed b) (n : ℕ) :
    indicator k (n + 1) x =
      if (n + 1) • x.deg = 0 then scalar (PivotalCategoryB.pivotalIso x).inv else 0 := by
  rw [indicator, trace_eq_of_scalar (rotation k x (n + 1))
    (scalar (PivotalCategoryB.pivotalIso x).inv) (scalar_rotation x n), deg_tensorPow]
  simp only [deg_tensorUnit, eq_comm]

/-- The zeroth indicator of an object of the pointed category is `1`. -/
theorem indicator_zero_pointed (x : Pointed b) : indicator k 0 x = 1 := by
  rw [indicator, trace_eq_of_scalar (rotation k x 0) (1 : k) (fun f => (one_mul _).symm)]
  exact if_pos rfl

/-- The second indicator of an object of the pointed category is `1`, `-1` or `0`; it is `0`
exactly when the object is not isomorphic to its dual. -/
theorem indicator_two_pointed (x : Pointed b) :
    (2 • x.deg = 0 ∧ (indicator k 2 x = 1 ∨ indicator k 2 x = -1)) ∨
      (2 • x.deg ≠ 0 ∧ indicator k 2 x = 0) := by
  rw [indicator_pointed x 1]
  by_cases h : 2 • x.deg = 0
  · left
    refine ⟨h, ?_⟩
    rw [if_pos h]
    have h1 := scalar_pivotalIso_tensor x x
    rw [scalar_pivotalIso_eq_of_hom
        (isoOfUnit (x := x ⊗ x) (y := 𝟙_ (Pointed b)) 1 (by simpa [two_nsmul] using h)).hom
        (by simp), scalar_pivotalIso_unit] at h1
    have h2 := scalar_pivotalIso_hom_mul_inv x
    generalize scalar (PivotalCategoryB.pivotalIso x).hom = p at h1 h2
    generalize scalar (PivotalCategoryB.pivotalIso x).inv = q at h2 ⊢
    have h3 : q * q = 1 := by
      calc q * q = p * p * (q * q) := by rw [← h1, one_mul]
        _ = p * q * (p * q) := by ring
        _ = 1 := by rw [h2, one_mul]
    exact mul_self_eq_one_iff.mp h3
  · right
    exact ⟨h, if_neg h⟩

/-- The Frobenius–Schur exponent of the pointed category of a bicharacter on `G`, for any
pivotal structure, is the exponent of the group `G`. -/
theorem exponent_pointed : exponent k (Pointed b) = AddMonoid.exponent G := by
  rw [exponent, AddMonoid.exponent_eq_sInf]
  congr 1
  ext N
  change (0 < N ∧ ∀ V : Pointed b, Simple V →
    indicator k N V • 𝟙 (𝟙_ (Pointed b)) = PivotalCategoryB.dim V) ↔ (0 < N ∧ ∀ g : G, N • g = 0)
  refine and_congr_right fun hN => ?_
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  constructor
  · intro h g
    have hg := h ⟨g⟩ inferInstance
    rw [indicator_pointed, dim_eq_smul] at hg
    by_contra hne
    rw [if_neg hne, zero_smul] at hg
    have := congrArg scalar hg
    simp at this
    exact scalar_pivotalIso_inv_ne_zero _ this.symm
  · intro h V _
    rw [indicator_pointed, dim_eq_smul, if_pos (h V.deg)]

end Pointed

section Examples

open TensorCat TensorCat.Pointed

variable (k : Type v) [Field k]

/-- The Frobenius–Schur exponent of the pointed category of the cyclic group `ℤ/m`, with the
pivotal structure whose isomorphisms have scalar one, is `m`. -/
theorem exponent_zmod (m : ℕ) :
    letI := pivotalOfCharacter (b := trivialBicharacter k (ZMod m)) (fun _ => 1)
      (fun _ _ => (mul_one 1).symm)
    exponent k (Pointed (trivialBicharacter k (ZMod m))) = m := by
  let _ := pivotalOfCharacter (b := trivialBicharacter k (ZMod m)) (fun _ => 1)
    (fun _ _ => (mul_one 1).symm)
  rw [exponent_pointed, ZMod.exponent]

/-- The Frobenius–Schur exponent of the pointed category of the infinite cyclic group is `0`:
no positive integer `N` has `ν_N(x)` equal to the dimension of `x` for all simple objects `x`. -/
theorem exponent_int :
    letI := pivotalOfCharacter (b := trivialBicharacter k ℤ) (fun _ => 1)
      (fun _ _ => (mul_one 1).symm)
    exponent k (Pointed (trivialBicharacter k ℤ)) = 0 := by
  let _ := pivotalOfCharacter (b := trivialBicharacter k ℤ) (fun _ => 1)
    (fun _ _ => (mul_one 1).symm)
  rw [exponent_pointed]
  exact AddMonoid.exponent_eq_zero_addOrder_zero (g := (1 : ℤ))
    (CharP.eq ℤ (CharP.addOrderOf_one ℤ) inferInstance)

/-- In the pointed category of `ℤ/2` with the pivotal structure whose isomorphisms have scalar
one, the non-trivial object `s` has `ν_1(s) = 0` and `ν_2(s) = 1`, and its dimension is `1`. -/
theorem indicator_zmod_two :
    letI := pivotalOfCharacter (b := trivialBicharacter k (ZMod 2)) (fun _ => 1)
      (fun _ _ => (mul_one 1).symm)
    indicator k 1 (⟨1⟩ : Pointed (trivialBicharacter k (ZMod 2))) = 0 ∧
      indicator k 2 (⟨1⟩ : Pointed (trivialBicharacter k (ZMod 2))) = 1 ∧
      PivotalCategoryB.dim (⟨1⟩ : Pointed (trivialBicharacter k (ZMod 2))) =
        𝟙 (𝟙_ (Pointed (trivialBicharacter k (ZMod 2)))) := by
  let _ := pivotalOfCharacter (b := trivialBicharacter k (ZMod 2)) (fun _ => 1)
    (fun _ _ => (mul_one 1).symm)
  refine ⟨?_, ?_, ?_⟩
  · rw [indicator_pointed, if_neg (show ¬ (0 + 1) • (1 : ZMod 2) = 0 by decide)]
  · rw [indicator_pointed, if_pos (show (1 + 1) • (1 : ZMod 2) = 0 by decide)]
    simp
  · rw [dim_eq_smul]
    simp

/-- In the pointed category of `ℤ/2` over `ℚ` with the pivotal structure of the character of
order two, the non-trivial object `s` has `ν_2(s) = -1`, and its dimension is `-1`. -/
theorem indicator_zmod_two_sign :
    letI := pivotalOfCharacter (b := trivialBicharacter ℚ (ZMod 2)) signCharacter
      signCharacter_add
    indicator ℚ 2 (⟨1⟩ : Pointed (trivialBicharacter ℚ (ZMod 2))) = -1 ∧
      PivotalCategoryB.dim (⟨1⟩ : Pointed (trivialBicharacter ℚ (ZMod 2))) =
        (-1 : ℚ) • 𝟙 (𝟙_ (Pointed (trivialBicharacter ℚ (ZMod 2)))) := by
  let _ := pivotalOfCharacter (b := trivialBicharacter ℚ (ZMod 2)) signCharacter
    signCharacter_add
  have h : ((signCharacter (1 : ZMod 2))⁻¹ : ℚˣ) = -1 := by
    rw [signCharacter_one, inv_neg_one]
  refine ⟨?_, ?_⟩
  · rw [indicator_pointed, if_pos (show (1 + 1) • (1 : ZMod 2) = 0 by decide),
      scalar_pivotalIso_inv, h]
    simp
  · rw [dim_eq_smul, scalar_pivotalIso_inv, h]
    simp

/-- In the pointed category of `ℤ/3` the objects other than the unit have vanishing second
indicator, which is not their dimension. -/
theorem indicator_two_zmod_three (x : ZMod 3) (hx : x ≠ 0) :
    letI := pivotalOfCharacter (b := trivialBicharacter k (ZMod 3)) (fun _ => 1)
      (fun _ _ => (mul_one 1).symm)
    indicator k 2 (⟨x⟩ : Pointed (trivialBicharacter k (ZMod 3))) = 0 ∧
      indicator k 2 (⟨x⟩ : Pointed (trivialBicharacter k (ZMod 3))) •
          𝟙 (𝟙_ (Pointed (trivialBicharacter k (ZMod 3)))) ≠
        PivotalCategoryB.dim (⟨x⟩ : Pointed (trivialBicharacter k (ZMod 3))) := by
  let _ := pivotalOfCharacter (b := trivialBicharacter k (ZMod 3)) (fun _ => 1)
    (fun _ _ => (mul_one 1).symm)
  have h2 : ¬ (1 + 1) • x = 0 := by
    revert x
    decide
  have h0 : indicator k 2 (⟨x⟩ : Pointed (trivialBicharacter k (ZMod 3))) = 0 := by
    rw [indicator_pointed, if_neg h2]
  refine ⟨h0, ?_⟩
  rw [h0, dim_eq_smul, zero_smul]
  intro h
  have := congrArg scalar h
  simp at this

/-- The pointed category of the bicharacter `ω^(xy)` on `ℤ/3` over `ℂ`, with the twist
`θ_x = ω^(x^2)` of its quadratic form: the simple objects of a modular category, with their
braiding and twist.  For the pivotal structure of the twist its Frobenius–Schur exponent is
`3`, and `3` is also the order of its T-matrix, the diagonal matrix of the twists of the simple
objects. -/
theorem exponent_eq_orderOf_twists_zmod_three :
    letI := twistPivotal
      (Pointed.quadraticTwist (Bicharacter.ofRootOfUnity 3 omega omega_pow_three))
      (Pointed.isRibbon_quadraticTwist (Bicharacter.ofRootOfUnity 3 omega omega_pow_three)).1
    exponent ℂ (Pointed (Bicharacter.ofRootOfUnity 3 omega omega_pow_three)) = 3 ∧
      orderOf (twistMatrix ℂ
        (Pointed.quadraticTwist (Bicharacter.ofRootOfUnity 3 omega omega_pow_three))) = 3 := by
  let _ := twistPivotal
    (Pointed.quadraticTwist (Bicharacter.ofRootOfUnity 3 omega omega_pow_three))
    (Pointed.isRibbon_quadraticTwist (Bicharacter.ofRootOfUnity 3 omega omega_pow_three)).1
  refine ⟨?_, ?_⟩
  · rw [exponent_pointed, ZMod.exponent]
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    apply orderOf_eq_prime
    · rw [twistMatrix_pow_eq_one_iff]
      intro a
      rw [Pointed.quadraticTwist, twistScalar_autOfUnits,
        Bicharacter.ofRootOfUnity_quadratic, ← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm,
        pow_mul, omega_pow_three, one_pow, Units.val_one]
    · intro h
      have h1 := congrFun (congrFun h (simpleClassEquiv.symm 1)) (simpleClassEquiv.symm 1)
      rw [twistMatrix_apply_self, Matrix.one_apply_eq, Pointed.quadraticTwist,
        twistScalar_autOfUnits, deg_out, Equiv.apply_symm_apply,
        (Bicharacter.ofRootOfUnity_three_quadratic omega omega_pow_three).2.1, omega_coe] at h1
      have h2 := congrArg Complex.re h1
      norm_num at h2

end Examples

section Quadratic

open TensorCat TensorCat.Pointed

variable {G : Type u} [AddCommGroup G] [DecidableEq G] {k : Type v} [Field k]
  (b : Bicharacter G k)

/-- The indicators of the pointed ribbon category of a bicharacter `b`, with the twist of the
quadratic form `b(x, x)` and the pivotal structure of this twist: `ν_n(x) = 1` when
`n • deg x = 0`, and `ν_n(x) = 0` otherwise (`n ≥ 1`). -/
theorem indicator_quadraticTwist (x : Pointed b) (n : ℕ) :
    letI := twistPivotal (Pointed.quadraticTwist b) (Pointed.isRibbon_quadraticTwist b).1
    indicator k (n + 1) x = if (n + 1) • x.deg = 0 then 1 else 0 := by
  let _ := twistPivotal (Pointed.quadraticTwist b) (Pointed.isRibbon_quadraticTwist b).1
  have h1 : scalar (PivotalCategoryB.pivotalIso x).inv = 1 := by
    have h2 := (Pointed.isRibbon_quadraticTwist b).dim_twistPivotal x
    rw [dim_eq_smul] at h2
    have h3 := Pointed.ribbonScalarDim_quadraticTwist b x
    rw [ribbonScalarDim, ← h2, endScalar_smul_id k (id_ne_zero _)] at h3
    exact h3
  rw [indicator_pointed, h1]

end Quadratic

section Characters

open TensorCat TensorCat.Pointed

variable (k : Type v) [Field k] (A : Type u) [CommGroup A] [Fintype A]

open Classical in
/-- The indicators of the characters of a finite abelian group `A`: in the pointed category of
the group of characters of `A`, with the pivotal structure whose isomorphisms have scalar one,
the object of a character `χ` has `ν_n(χ) = (1 / |A|) ∑_a χ(a^n)`, the formula of Frobenius and
Schur for the representation `χ` of `A` (`n ≥ 1`). -/
theorem card_mul_indicator_character (χ : A →* kˣ) (n : ℕ) :
    letI := pivotalOfCharacter (b := trivialBicharacter k (Additive (A →* kˣ))) (fun _ => 1)
      (fun _ _ => (mul_one 1).symm)
    (Fintype.card A : k) * indicator k (n + 1)
        (⟨Additive.ofMul χ⟩ : Pointed (trivialBicharacter k (Additive (A →* kˣ)))) =
      ∑ a : A, (χ (a ^ (n + 1)) : k) := by
  let _ := pivotalOfCharacter (b := trivialBicharacter k (Additive (A →* kˣ))) (fun _ => 1)
    (fun _ _ => (mul_one 1).symm)
  rw [indicator_pointed, scalar_pivotalIso_inv, inv_one, Units.val_one]
  have hsum : ∑ a : A, (χ (a ^ (n + 1)) : k) =
      ∑ a : A, ((Units.coeHom k).comp (χ ^ (n + 1))) a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [map_pow]
  rw [hsum]
  by_cases h : χ ^ (n + 1) = 1
  · rw [if_pos (by exact congrArg Additive.ofMul h), mul_one, h]
    simp
  · rw [if_neg (fun h' => h (by exact congrArg Additive.toMul h')), mul_zero]
    refine (sum_hom_units_eq_zero _ fun h' => h ?_).symm
    ext a
    have := congrArg (fun f : A →* k => f a) h'
    simpa using this

open Classical in
/-- The Frobenius–Schur exponent of the characters of a finite abelian group `A`: over a field
with enough roots of unity of order the exponent of `A`, the pointed category of the group of
characters of `A`, with the pivotal structure whose isomorphisms have scalar one, has
Frobenius–Schur exponent the exponent of `A`. -/
theorem exponent_character [HasEnoughRootsOfUnity k (Monoid.exponent A)] :
    letI := pivotalOfCharacter (b := trivialBicharacter k (Additive (A →* kˣ))) (fun _ => 1)
      (fun _ _ => (mul_one 1).symm)
    exponent k (Pointed (trivialBicharacter k (Additive (A →* kˣ)))) = Monoid.exponent A := by
  let _ := pivotalOfCharacter (b := trivialBicharacter k (Additive (A →* kˣ))) (fun _ => 1)
    (fun _ _ => (mul_one 1).symm)
  rw [exponent_pointed, AddMonoid.exponent_additive]
  exact Monoid.exponent_eq_of_mulEquiv
    (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity A k).some

open Classical in
/-- Over `ℂ` the Frobenius–Schur exponent of the pointed category of the characters of a finite
abelian group `A`, the one-dimensional representations of `A`, is the exponent of `A`. -/
theorem exponent_character_complex :
    letI := pivotalOfCharacter (b := trivialBicharacter ℂ (Additive (A →* ℂˣ))) (fun _ => 1)
      (fun _ _ => (mul_one 1).symm)
    exponent ℂ (Pointed (trivialBicharacter ℂ (Additive (A →* ℂˣ)))) = Monoid.exponent A :=
  exponent_character ℂ A

end Characters

section Modular

open TensorCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [RightRigidCategory C]
  [Fintype (SimpleClass C)]

/-- The formula of Bantay, Ng and Schauenburg, which Rowell and Wang take as the definition of
the indicators of the simple objects of a modular category: for the pivotal structure of the
twist `θ` and `n ≥ 1`,
`ν_n(X_c) = (1 / dim C) ∑_{x,y} N_{x,y}^c d_x d_y (θ_x / θ_y)^n`,
where `x` and `y` run through the classes of simple objects, `N_{x,y}^c` is the multiplicity of
`X_c` in `X_x ⊗ X_y`, the `d` are the dimensions and the `θ` the twists. -/
theorem indicator_eq_sum_of_isModular {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular ℂ θ) (c : SimpleClass C)
    (n : ℕ) :
    letI : PivotalCategoryB C := twistPivotal θ h.1.2.1
    indicator ℂ (n + 1) c.out =
      (premodularDim ℂ θ)⁻¹ * ∑ x : SimpleClass C, ∑ y : SimpleClass C,
        (fusionCoeff ℂ x.out y.out c.out : ℂ) *
          (ribbonScalarDim ℂ θ x.out * ribbonScalarDim ℂ θ y.out) *
            (twistScalar ℂ θ x.out / twistScalar ℂ θ y.out) ^ (n + 1) := by
  rw [← h.1.sum_fusionCoeff_twist_reindex ℂ (n + 1) c, ← premodularDim_mul_indicator ℂ h c.out n,
    inv_mul_cancel_left₀ (h.premodularDim_ne_zero ℂ)]

/-- In a modular category over `ℂ`, with the pivotal structure of its twist, `ν_n(V)` is the
dimension of `V` for all simple objects `V` exactly when the `n`-th powers of all twists are
`1` (`n ≥ 1`). -/
theorem indicator_eq_dim_iff_of_isModular {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular ℂ θ) (n : ℕ) :
    letI : PivotalCategoryB C := twistPivotal θ h.1.2.1
    (∀ V : C, Simple V → indicator ℂ (n + 1) V • 𝟙 (𝟙_ C) = PivotalCategoryB.dim V) ↔
      ∀ a : SimpleClass C, twistScalar ℂ θ a.out ^ (n + 1) = 1 :=
  indicator_smul_id_eq_dim_iff_twistScalar_pow_eq_one h n

/-- The Frobenius–Schur exponent of a modular category over `ℂ`, for the pivotal structure of
its twist, is the order of its T-matrix, the diagonal matrix of the twists of the simple
objects. -/
theorem exponent_eq_orderOf_of_isModular [DecidableEq (SimpleClass C)] {θ : 𝟭 C ≅ 𝟭 C}
    (h : IsModular ℂ θ) :
    letI : PivotalCategoryB C := twistPivotal θ h.1.2.1
    exponent ℂ C = orderOf (twistMatrix ℂ θ) :=
  exponent_eq_orderOf_diagonal_twistScalar h

end Modular

section Vec

open TensorCat

variable (k : Type u) [Field k] [IsAlgClosed k]

/-- Vector spaces: in the category of finite-dimensional vector spaces over an algebraically
closed field, with the pivotal structure of the trivial twist, `ν_n(V) = dim V` for every
`n ≥ 1`, while the space `Hom(k, V^{⊗n})` on which the rotation acts has dimension
`(dim V)^n`. -/
theorem indicator_fgModuleCat (V : FGModuleCat.{u} k) (n : ℕ) :
    letI := twistPivotal (Iso.refl (𝟭 (FGModuleCat.{u} k))) (fgModuleCat_isModular_refl k).1.2.1
    indicator k (n + 1) V = (Module.finrank k V : k) ∧
      Module.finrank k (𝟙_ (FGModuleCat.{u} k) ⟶ tensorPow V (n + 1)) =
        Module.finrank k V ^ (n + 1) := by
  let _ := fgModuleCatSimpleClassUnique k
  have hmod := fgModuleCat_isModular_refl k
  refine ⟨?_, ?_⟩
  · have h := premodularDim_mul_indicator k hmod V n
    have h1 : Module.finrank k (default : SimpleClass (FGModuleCat.{u} k)).out = 1 :=
      fgModuleCat_finrank_simpleClass_out k _
    have hd : ribbonScalarDim k (Iso.refl (𝟭 (FGModuleCat.{u} k)))
        (default : SimpleClass (FGModuleCat.{u} k)).out = 1 := by
      rw [ribbonScalarDim, fgModuleCat_endScalar_ribbonDim_refl, h1, Nat.cast_one]
    have ht : twistScalar k (Iso.refl (𝟭 (FGModuleCat.{u} k)))
        (default : SimpleClass (FGModuleCat.{u} k)).out = 1 :=
      fgModuleCat_endScalar_refl_app k _ (id_nonzero _)
    have hN : fusionCoeff k (default : SimpleClass (FGModuleCat.{u} k)).out V
        (default : SimpleClass (FGModuleCat.{u} k)).out = Module.finrank k V := by
      rw [fusionCoeff, fgModuleCat_finrank_hom, fgModuleCat_finrank_tensorObj, h1, one_mul,
        one_mul]
    have hD : premodularDim k (Iso.refl (𝟭 (FGModuleCat.{u} k))) = 1 := by
      rw [premodularDim, if_pos hmod.1, premodularDimAux, finsum_unique, hd, one_pow]
    rw [hD, one_mul] at h
    rw [h]
    simp only [Fintype.sum_unique]
    rw [hd, ht, hN, div_one, one_pow, one_mul, mul_one, mul_one]
  · have hpow : ∀ m : ℕ, Module.finrank k ↥(tensorPow V m : FGModuleCat.{u} k) =
        Module.finrank k V ^ m := by
      intro m
      induction m with
      | zero => exact fgModuleCat_finrank_tensorUnit
      | succ m ih =>
        exact (fgModuleCat_finrank_tensorObj V (tensorPow V m)).trans
          (by rw [ih, pow_succ, mul_comm])
    rw [fgModuleCat_finrank_hom, fgModuleCat_finrank_tensorUnit, one_mul, hpow]

end Vec

section VecG

open TensorCat groupCohomology groupCohomology.mulAbelianCocycles₃

variable {G : Type u} [CommGroup G] [Fintype G] [DecidableEq G] (ζ : mulAbelianCocycles₃ G ℂˣ)

/-- The indicators of graded vector spaces: in the modular category `Vec_G^(ω,c)` of an abelian
3-cocycle `(ω, c)` on a finite abelian group `G`, with the pivotal structure of the twist
`θ_g = c(g, g)`, the one-dimensional object `δ_g` has
`ν_n(δ_g) = (1 / |G|) ∑_x (θ_{xg} / θ_x)^n` for `n ≥ 1`. -/
theorem card_mul_indicator_vecG (hmod : IsModular ℂ (VecG.twist ζ)) (g : G) (n : ℕ) :
    letI := twistPivotal (VecG.twist ζ) (VecG.isRibbon_twist ζ).1
    (Fintype.card G : ℂ) * indicator ℂ (n + 1) (VecG.single ℂ (toCocycle ζ) g) =
      ∑ x : G, ((ζ.1.2 (x * g) (x * g) : ℂ) / (ζ.1.2 x x : ℂ)) ^ (n + 1) := by
  let _ := twistPivotal (VecG.twist ζ) (VecG.isRibbon_twist ζ).1
  let _ : Fintype (SimpleClass (VecG ℂ (toCocycle ζ))) :=
    Fintype.ofEquiv G (VecG.simpleClassEquiv ℂ (toCocycle ζ))
  have h := premodularDim_mul_indicator ℂ hmod (VecG.single ℂ (toCocycle ζ) g) n
  rw [VecG.premodularDim_twist, Nat.card_eq_fintype_card] at h
  rw [h, ← (VecG.simpleClassEquiv ℂ (toCocycle ζ)).sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← (VecG.simpleClassEquiv ℂ (toCocycle ζ)).sum_comp]
  have hN : ∀ y : G, fusionCoeff ℂ (VecG.simpleClassEquiv ℂ (toCocycle ζ) x).out
      (VecG.single ℂ (toCocycle ζ) g) (VecG.simpleClassEquiv ℂ (toCocycle ζ) y).out =
      if x * g = y then 1 else 0 := by
    intro y
    obtain ⟨ex⟩ := VecG.nonempty_out_simpleClassEquiv_iso ℂ (toCocycle ζ) x
    obtain ⟨ey⟩ := VecG.nonempty_out_simpleClassEquiv_iso ℂ (toCocycle ζ) y
    rw [fusionCoeff_congr ℂ ex (Iso.refl _) ey, VecG.fusionCoeff_single]
  simp only [hN, VecG.ribbonScalarDim_twist_out, VecG.twistScalar_twist_out, one_mul, mul_one]
  simp

section Cyclic

variable {n : ℕ} [NeZero n] (ξ : ℂˣ) (h₁ : ξ ^ (2 * n) = 1) (h₂ : ξ ^ (n * n) = 1)

/-- The Frobenius–Schur exponent of graded vector spaces of the cyclic group of order `n` with
the cyclic abelian 3-cocycle of `ξ`, when this category is modular, that is when `ξ ^ 2` has
order `n`: it is the order of `ξ`. -/
theorem exponent_vecG_cyclic (h : orderOf (ξ ^ 2) = n) :
    letI := twistPivotal (VecG.twist (cyclic ξ h₁ h₂)) (VecG.isRibbon_twist (cyclic ξ h₁ h₂)).1
    exponent ℂ (VecG ℂ (toCocycle (cyclic ξ h₁ h₂))) = orderOf ξ := by
  classical
  let _ : Fintype (SimpleClass (VecG ℂ (toCocycle (cyclic ξ h₁ h₂)))) :=
    Fintype.ofEquiv _ (VecG.simpleClassEquiv ℂ (toCocycle (cyclic ξ h₁ h₂)))
  rw [← VecG.orderOf_diagonal_twistScalar_twist_cyclic ξ h₁ h₂]
  exact exponent_eq_orderOf_diagonal_twistScalar
    ((VecG.isModular_twist_cyclic_iff ξ h₁ h₂).mpr h)

end Cyclic

end VecG

section Semion

open TensorCat groupCohomology groupCohomology.mulAbelianCocycles₃

/-- The imaginary unit, as a unit of the complex numbers. -/
noncomputable def imagUnit : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero

/-- The square of the imaginary unit is `-1`. -/
theorem imagUnit_sq : imagUnit ^ 2 = -1 := by
  apply Units.ext
  simp [imagUnit]

/-- The fourth power of the imaginary unit is `1`. -/
theorem imagUnit_pow_four : imagUnit ^ (2 * 2) = 1 := by
  rw [pow_mul, imagUnit_sq, neg_one_sq]

/-- The square of the imaginary unit is not `1`. -/
theorem imagUnit_sq_ne_one : imagUnit ^ 2 ≠ 1 := by
  rw [imagUnit_sq]
  intro h
  have h1 := congrArg (fun u : ℂˣ => (u : ℂ).re) h
  norm_num at h1

/-- The square of the imaginary unit has order two. -/
theorem orderOf_imagUnit_sq : orderOf (imagUnit ^ 2) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime (by rw [← pow_mul, imagUnit_pow_four]) imagUnit_sq_ne_one

/-- The imaginary unit has order four. -/
theorem orderOf_imagUnit : orderOf imagUnit = 4 := by
  have h := orderOf_eq_prime_pow (x := imagUnit) (p := 2) (n := 1)
    (by rw [pow_one]; exact imagUnit_sq_ne_one) imagUnit_pow_four
  simpa using h

/-- The semion: the cyclic abelian 3-cocycle of `i` on the group with two elements, with
associator `ω(1, 1, 1) = -1` and braiding `c(1, 1) = i`. -/
noncomputable abbrev semion : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) ℂˣ :=
  cyclic (n := 2) imagUnit imagUnit_pow_four imagUnit_pow_four

/-- The semion category, graded vector spaces of the group with two elements with the
associator and the braiding of the semion, is a modular category. -/
theorem isModular_semion : IsModular ℂ (VecG.twist semion) :=
  (VecG.isModular_twist_cyclic_iff imagUnit imagUnit_pow_four imagUnit_pow_four).mpr
    orderOf_imagUnit_sq

/-- The indicators of the non-trivial simple object `s` of the semion category, with the pivotal
structure of its twist: `ν_n(s) = (i^n + i^{-n}) / 2` for `n ≥ 1`. -/
theorem two_mul_indicator_semion (n : ℕ) :
    letI := twistPivotal (VecG.twist semion) (VecG.isRibbon_twist semion).1
    2 * indicator ℂ (n + 1) (VecG.single ℂ (toCocycle semion) (Multiplicative.ofAdd 1)) =
      Complex.I ^ (n + 1) + Complex.I⁻¹ ^ (n + 1) := by
  let _ := twistPivotal (VecG.twist semion) (VecG.isRibbon_twist semion).1
  have h := card_mul_indicator_vecG semion isModular_semion (Multiplicative.ofAdd 1) n
  have hc : ∀ a : Multiplicative (ZMod 2),
      (semion.1.2 a a : ℂˣ) = imagUnit ^ (a.toAdd.val * a.toAdd.val) := fun a => rfl
  have hsum : ∀ F : Multiplicative (ZMod 2) → ℂ,
      ∑ x, F x = F (Multiplicative.ofAdd 0) + F (Multiplicative.ofAdd 1) :=
    fun F => Fin.sum_univ_two F
  have h2 : (Fintype.card (Multiplicative (ZMod 2)) : ℂ) = 2 := by
    norm_num [Fintype.card_multiplicative, ZMod.card]
  have hi : ((imagUnit : ℂˣ) : ℂ) = Complex.I := rfl
  have e1 : (Multiplicative.ofAdd (0 : ZMod 2) * Multiplicative.ofAdd 1).toAdd.val = 1 := by
    decide
  have e2 : (Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1).toAdd.val = 0 := by
    decide
  have e3 : (Multiplicative.ofAdd (0 : ZMod 2)).toAdd.val = 0 := by decide
  have e4 : (Multiplicative.ofAdd (1 : ZMod 2)).toAdd.val = 1 := by decide
  rw [hsum, h2, hc, hc, hc, hc, e1, e2, e3, e4] at h
  simpa only [mul_one, mul_zero, pow_one, pow_zero, Units.val_one, hi, div_one, one_div]
    using h

/-- The semion is pseudo-real: in the semion category, with the pivotal structure of its
twist, the non-trivial simple object has dimension `1`, second Frobenius–Schur indicator `-1`
and fourth indicator `1`. -/
theorem indicator_semion :
    letI := twistPivotal (VecG.twist semion) (VecG.isRibbon_twist semion).1
    PivotalCategoryB.scalarDim ℂ
        (VecG.single ℂ (toCocycle semion) (Multiplicative.ofAdd 1)) = 1 ∧
      indicator ℂ 2 (VecG.single ℂ (toCocycle semion) (Multiplicative.ofAdd 1)) = -1 ∧
      indicator ℂ 4 (VecG.single ℂ (toCocycle semion) (Multiplicative.ofAdd 1)) = 1 := by
  let _ := twistPivotal (VecG.twist semion) (VecG.isRibbon_twist semion).1
  refine ⟨?_, ?_, ?_⟩
  · rw [PivotalCategoryB.scalarDim, (VecG.isRibbon_twist semion).dim_twistPivotal]
    exact VecG.ribbonScalarDim_twist_single semion _
  · refine mul_left_cancel₀ (two_ne_zero (α := ℂ)) ((two_mul_indicator_semion 1).trans ?_)
    rw [inv_pow, Complex.I_sq]
    norm_num
  · refine mul_left_cancel₀ (two_ne_zero (α := ℂ)) ((two_mul_indicator_semion 3).trans ?_)
    rw [inv_pow, Complex.I_pow_four]
    norm_num

/-- The Frobenius–Schur exponent of the semion category is `4`, the order of its T-matrix with
diagonal entries `1` and `i`, and not the exponent `2` of its group of simple objects. -/
theorem exponent_semion :
    letI := twistPivotal (VecG.twist semion) (VecG.isRibbon_twist semion).1
    exponent ℂ (VecG ℂ (toCocycle semion)) = 4 := by
  rw [← orderOf_imagUnit]
  exact exponent_vecG_cyclic imagUnit imagUnit_pow_four imagUnit_pow_four orderOf_imagUnit_sq

end Semion

end Sanity

end FrobeniusSchur
