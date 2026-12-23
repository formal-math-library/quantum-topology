import Canon.Algebra.Vertex.FieldTheory.Basic
import Canon.Lemmas.Vertex.CommutativeFields
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Data.ZMod.Basic

/-!
# Tests for vertex algebras and their homomorphisms

Two commutative vertex algebras are built: `ofAlgebra R S` (a commutative algebra, `T = 0`) and
`polyVA R` (the polynomial ring with `T = d/dX ≠ 0`). The homomorphisms between the first kind
are the algebra homomorphisms; the degree clause is tested on `R[X]` with its degree grading.
-/

noncomputable section

namespace VertexAlgebra.BasicSanity

open VertexOperator

variable {R : Type*} [CommRing R]

section OfAlgebra

variable (R) (S : Type*) [CommRing S] [Algebra R S]

/-- A commutative `R`-algebra `S` as a (commutative) vertex algebra: `|0⟩ = 1`, `T = 0`,
`Y(a, z) b = a b`. -/
def ofAlgebra : VertexAlgebra R S where
  vacuum := 1
  translation := 0
  Y := mulFieldₗ R S
  Y_vacuum n := by
    change (mulField R S 1)[[n]] = _
    rw [mulField_ncoeff]
    split_ifs
    · ext x; simp
    · rfl
  ncoeff_vacuum a n hn := by
    change ((mulField R S a)[[n]]) 1 = 0
    rw [mulField_ncoeff, if_neg (by omega)]; rfl
  ncoeff_neg_one_vacuum a := by
    change ((mulField R S a)[[-1]]) 1 = a
    rw [mulField_ncoeff, if_pos rfl]; simp
  translation_vacuum := rfl
  lie_translation a n := by
    change ⁅(0 : Module.End R S), (mulField R S a)[[n]]⁆ = -n • (mulField R S a)[[n - 1]]
    rw [Ring.lie_def, zero_mul, mul_zero, sub_zero, mulField_ncoeff]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [if_neg (by omega), smul_zero]
  locality a b := ⟨0, fun m n => by
    rw [Finset.sum_eq_zero]
    intro i _
    change _ • ⁅(mulField R S a)[[_]], (mulField R S b)[[_]]⁆ = 0
    rw [mulField_ncoeff, mulField_ncoeff]
    split_ifs
    · rw [Ring.lie_def, sub_eq_zero.2, smul_zero]
      ext x; simp [mul_left_comm]
    all_goals simp [Ring.lie_def]⟩

/-- Value: in the vertex algebra of a commutative algebra, `a₍₋₁₎ b = a b`. -/
theorem ofAlgebra_ncoeff_neg_one (a b : S) : (((ofAlgebra R S).Y a)[[-1]]) b = a * b := by
  change ((mulField R S a)[[-1]]) b = a * b
  rw [mulField_ncoeff, if_pos rfl]; rfl

/-- Value: in the vertex algebra of a commutative algebra, all other modes vanish. -/
theorem ofAlgebra_ncoeff_of_ne (a b : S) (n : ℤ) (hn : n ≠ -1) :
    (((ofAlgebra R S).Y a)[[n]]) b = 0 := by
  change ((mulField R S a)[[n]]) b = 0
  rw [mulField_ncoeff, if_neg hn]; rfl

/-- Inhabitation: `ℚ` is a vertex algebra with vacuum `1`. -/
theorem exists_vacuum_eq_one : ∃ B : VertexAlgebra ℚ ℚ, B.vacuum = 1 := ⟨ofAlgebra ℚ ℚ, rfl⟩

end OfAlgebra

section Poly

open Polynomial

variable (R)

/-- The polynomial ring with `T = d/dX` as a commutative vertex algebra: `|0⟩ = 1`,
`Y(a, z) b = (e^{z T} a) b`. Its translation operator is not zero. -/
def polyVA : VertexAlgebra R R[X] where
  vacuum := 1
  translation := derivative
  Y := derivFieldₗ R
  Y_vacuum n := by
    change (derivField R 1)[[n]] = _
    rw [derivField_ncoeff]
    rcases lt_trichotomy n (-1) with h | rfl | h
    · rw [if_pos h.le, if_neg h.ne, hasseDeriv_apply_one (-n - 1).toNat (by omega)]
      refine LinearMap.ext fun x => ?_; simp
    · refine LinearMap.ext fun x => ?_; simp
    · rw [if_neg (by omega), if_neg (by omega)]
  ncoeff_vacuum a n hn := by
    change ((derivField R a)[[n]]) 1 = 0
    rw [derivField_ncoeff, if_neg (by omega)]; rfl
  ncoeff_neg_one_vacuum a := by
    change ((derivField R a)[[-1]]) 1 = a
    rw [derivField_ncoeff, if_pos le_rfl]; simp
  translation_vacuum := derivative_one
  lie_translation a n := by
    change ⁅(derivative : Module.End R R[X]), (derivField R a)[[n]]⁆ =
      -n • (derivField R a)[[n - 1]]
    rw [derivField_ncoeff, derivField_ncoeff]
    by_cases hn : n ≤ -1
    · rw [if_pos hn, if_pos (by omega)]
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) - 1 := ⟨(-n - 1).toNat, by omega⟩
      have h1 : (-(-(k : ℤ) - 1) - 1).toNat = k := by omega
      have h2 : (-(-(k : ℤ) - 1 - 1) - 1).toNat = k + 1 := by omega
      rw [h1, h2]
      refine LinearMap.ext fun x => ?_
      rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
        LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, derivative_mul, add_sub_cancel_right,
        derivative_hasseDeriv, LinearMap.smul_apply, LinearMap.mulLeft_apply]
      have h3 : -(-(k : ℤ) - 1) = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [h3, natCast_zsmul, smul_mul_assoc]
    · rw [if_neg hn, Ring.lie_def, mul_zero, zero_mul, sub_zero]
      rcases eq_or_ne n 0 with rfl | h0
      · simp
      · rw [if_neg (by omega), smul_zero]
  locality a b := ⟨0, fun m n => by
    rw [Finset.sum_eq_zero]
    intro i _
    change _ • ⁅(derivField R a)[[_]], (derivField R b)[[_]]⁆ = 0
    rw [derivField_ncoeff, derivField_ncoeff]
    split_ifs
    · rw [Ring.lie_def, sub_eq_zero.2, smul_zero]
      refine LinearMap.ext fun x => ?_; simp [mul_left_comm]
    all_goals simp [Ring.lie_def]⟩

/-- Value: in `polyVA`, `a₍₋ₖ₋₁₎ b = (∂ᵏ a / k!) b`. -/
theorem polyVA_ncoeff_neg (a b : R[X]) (k : ℕ) :
    (((polyVA R).Y a)[[-(k : ℤ) - 1]]) b = hasseDeriv k a * b := by
  change ((derivField R a)[[-(k : ℤ) - 1]]) b = _
  rw [derivField_ncoeff, if_pos (by omega), show (-(-(k : ℤ) - 1) - 1).toNat = k by omega]
  rfl

/-- Value: in `polyVA`, the modes `a₍ₙ₎` with `n ≥ 0` vanish. -/
theorem polyVA_ncoeff_nonneg (a b : R[X]) (n : ℤ) (hn : 0 ≤ n) :
    (((polyVA R).Y a)[[n]]) b = 0 := by
  change ((derivField R a)[[n]]) b = 0
  rw [derivField_ncoeff, if_neg (by omega)]; rfl

/-- Value: the translation operator of `polyVA` is `d/dX`, with `T X = 1`, so `T ≠ 0`. -/
theorem polyVA_translation_X [Nontrivial R] :
    (polyVA R).translation X = 1 ∧ (polyVA R).translation ≠ 0 := by
  have h : (polyVA R).translation X = 1 := derivative_X
  exact ⟨h, fun h0 => one_ne_zero (α := R[X]) (by rw [← h, h0]; rfl)⟩

end Poly

section General

variable {V : Type*} [AddCommGroup V] [Module R V] (A : VertexAlgebra R V)

/-- Property: `T a = a₍₋₂₎ |0⟩`; the translation operator is determined by the fields. -/
theorem translation_apply (a : V) : A.translation a = ((A.Y a)[[-2]]) A.vacuum := by
  have h := LinearMap.congr_fun (A.lie_translation a (-1)) A.vacuum
  simpa [Ring.lie_def, A.ncoeff_neg_one_vacuum, A.translation_vacuum] using h

/-- Property (the vacuum axiom in its strong form `Y(a, z)|0⟩ = e^{zT} a`):
`k! · a₍₋ₖ₋₁₎ |0⟩ = Tᵏ a`. -/
theorem factorial_smul_ncoeff_vacuum (a : V) (k : ℕ) :
    k.factorial • ((A.Y a)[[-(k : ℤ) - 1]]) A.vacuum = (A.translation ^ k) a := by
  induction k with
  | zero => simp [A.ncoeff_neg_one_vacuum]
  | succ k ih =>
    have h := LinearMap.congr_fun (A.lie_translation a (-(k : ℤ) - 1)) A.vacuum
    rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
      A.translation_vacuum, map_zero, sub_zero] at h
    rw [pow_succ', Module.End.mul_apply, ← ih, map_nsmul, h, Nat.factorial_succ,
      show -(-(k : ℤ) - 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, LinearMap.smul_apply,
      natCast_zsmul, smul_smul, mul_comm,
      show -((k + 1 : ℕ) : ℤ) - 1 = -(k : ℤ) - 1 - 1 by push_cast; ring]

/-- Property: the state-field correspondence `a ↦ Y(a, z)` is injective. -/
theorem Y_injective : Function.Injective A.Y := fun a b h => by
  rw [← A.ncoeff_neg_one_vacuum a, ← A.ncoeff_neg_one_vacuum b, h]

/-- The same on `ℚ × ℚ`: every vertex algebra structure there has an injective state-field
correspondence. -/
theorem Y_injective_rat_prod (B : VertexAlgebra ℚ (ℚ × ℚ)) : Function.Injective B.Y :=
  Y_injective B

/-- Property: the vacuum of a vertex algebra on a nontrivial module is not zero. -/
theorem vacuum_ne_zero [Nontrivial V] : A.vacuum ≠ 0 := fun h => by
  obtain ⟨a, ha⟩ := exists_ne (0 : V)
  exact ha (by rw [← A.ncoeff_neg_one_vacuum a, h, map_zero])

/-- Exclusion: no vertex algebra on `ℚ` has vacuum `0`. -/
theorem not_exists_vacuum_eq_zero : ¬ ∃ B : VertexAlgebra ℚ ℚ, B.vacuum = 0 :=
  fun ⟨B, h⟩ => vacuum_ne_zero B h

/-- Property (locality in its simplest case): if the fields of a vertex algebra have no mode
other than `a₍₋₁₎`, then the product `a₍₋₁₎ b` is commutative. -/
theorem ncoeff_neg_one_comm (h : ∀ (a : V) (n : ℤ), n ≠ -1 → (A.Y a)[[n]] = 0) (a b : V) :
    ((A.Y a)[[-1]]) b = ((A.Y b)[[-1]]) a := by
  obtain ⟨N, hN⟩ := A.locality a b
  have key := hN (-1 - N) (-1)
  rw [Finset.sum_eq_single 0 (fun i _ hi => by
      rw [h b (-1 + i) (by omega), Ring.lie_def, mul_zero, zero_mul, sub_zero, smul_zero])
    (fun h0 => absurd (Finset.mem_range.2 (Nat.succ_pos N)) h0)] at key
  have h1 : (-1 - (N : ℤ) + N - ((0 : ℕ) : ℤ)) = -1 := by simp
  have h2 : (-1 + ((0 : ℕ) : ℤ)) = -1 := by simp
  rw [h1, h2, pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, one_smul] at key
  have key' := LinearMap.congr_fun key A.vacuum
  rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
    A.ncoeff_neg_one_vacuum, A.ncoeff_neg_one_vacuum, LinearMap.zero_apply, sub_eq_zero] at key'
  exact key'

/-- Exclusion (locality): the `2 × 2` matrices over `ℚ` with `Y(a, z) b = a b` are not a vertex
algebra, since the matrix product is not commutative. -/
theorem not_exists_matrix_mul :
    ¬ ∃ B : VertexAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ),
      ∀ (a b : Matrix (Fin 2) (Fin 2) ℚ) (n : ℤ),
        ((B.Y a)[[n]]) b = if n = -1 then a * b else 0 := by
  rintro ⟨B, hB⟩
  have h0 : ∀ (a : Matrix (Fin 2) (Fin 2) ℚ) (n : ℤ), n ≠ -1 → (B.Y a)[[n]] = 0 :=
    fun a n hn => LinearMap.ext fun b => by rw [hB, if_neg hn]; rfl
  have h := ncoeff_neg_one_comm B h0 !![0, 1; 0, 0] !![0, 0; 1, 0]
  rw [hB, hB, if_pos rfl, if_pos rfl] at h
  have h' := congrFun (congrFun h 0) 0
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h'

/-- Two vertex algebra structures with the same vacuum, translation and fields are equal. -/
private theorem ext' {A B : VertexAlgebra R V} (h1 : A.vacuum = B.vacuum)
    (h2 : A.translation = B.translation) (h3 : A.Y = B.Y) : A = B := by
  cases A; cases B
  simp only at h1 h2 h3
  subst h1 h2 h3
  rfl

/-- Property (the vacuum axiom `Y(|0⟩, z) = id`): on the one-dimensional space over the field
with two elements there is only one vertex algebra. The vacuum is the non-zero vector, `T`
kills it, and all the fields are multiples of `Y(|0⟩, z) = id`. -/
theorem eq_of_zmod_two (A B : VertexAlgebra (ZMod 2) (ZMod 2)) : A = B := by
  have hv : ∀ C : VertexAlgebra (ZMod 2) (ZMod 2), C.vacuum = 1 := fun C => by
    have h := vacuum_ne_zero C
    revert h
    generalize C.vacuum = v
    revert v
    decide
  have hT : ∀ C : VertexAlgebra (ZMod 2) (ZMod 2), C.translation = 0 := fun C =>
    LinearMap.ext_ring (by have h := C.translation_vacuum; rwa [hv C] at h)
  have hY : ∀ C : VertexAlgebra (ZMod 2) (ZMod 2), ∀ n : ℤ,
      (C.Y 1)[[n]] = if n = -1 then 1 else 0 := fun C n => by
    have h := C.Y_vacuum n
    rwa [hv C] at h
  exact ext' ((hv A).trans (hv B).symm) ((hT A).trans (hT B).symm)
    (LinearMap.ext_ring (ext_ncoeff fun n => (hY A n).trans (hY B n).symm))

end General

section Hom

variable {V W U : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [AddCommGroup U] [Module R U] {A : VertexAlgebra R V} {B : VertexAlgebra R W}
  {C : VertexAlgebra R U} {gA : A.Grading} {gB : B.Grading} {gC : C.Grading}

/-- The identity homomorphism, for any grading. -/
def homId (A : VertexAlgebra R V) (g : Option A.Grading) : A.Hom A (g.map fun x => (x, x)) where
  toLinearMap := LinearMap.id
  map_vacuum := rfl
  comp_translation := rfl
  map_ncoeff _ _ _ := rfl
  map_mem p hp _ _ h := by
    obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 hp
    exact h

/-- The composite of two graded homomorphisms. -/
def homComp (g : B.Hom C (some (gB, gC))) (f : A.Hom B (some (gA, gB))) :
    A.Hom C (some (gA, gC)) where
  toLinearMap := g.toLinearMap ∘ₗ f.toLinearMap
  map_vacuum := by rw [LinearMap.comp_apply, f.map_vacuum, g.map_vacuum]
  comp_translation := by
    rw [LinearMap.comp_assoc, f.comp_translation, ← LinearMap.comp_assoc, g.comp_translation,
      LinearMap.comp_assoc]
  map_ncoeff a b n := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, f.map_ncoeff,
      g.map_ncoeff]
  map_mem p hp n v h := by
    obtain rfl := Option.some.inj hp
    exact g.map_mem _ rfl n _ (f.map_mem _ rfl n v h)

/-- Property: the identity map is a homomorphism `A → A`, graded for any grading. -/
theorem exists_hom_id (A : VertexAlgebra R V) (g : Option A.Grading) :
    ∃ f : A.Hom A (g.map fun x => (x, x)), f.toLinearMap = LinearMap.id :=
  ⟨homId A g, rfl⟩

/-- Property: homomorphisms compose. -/
theorem exists_hom_comp (g : B.Hom C (some (gB, gC))) (f : A.Hom B (some (gA, gB))) :
    ∃ h : A.Hom C (some (gA, gC)), h.toLinearMap = g.toLinearMap ∘ₗ f.toLinearMap :=
  ⟨homComp g f, rfl⟩

/-- Property: clause (2) follows from (1) and (3): a linear map that preserves the vacuum and
all modes commutes with the translation operators, because `T a = a₍₋₂₎ |0⟩`. -/
theorem comp_translation_of_map_ncoeff (ρ : V →ₗ[R] W) (h1 : ρ A.vacuum = B.vacuum)
    (h3 : ∀ (a b : V) (n : ℤ), ρ (((A.Y a)[[n]]) b) = ((B.Y (ρ a))[[n]]) (ρ b)) :
    ρ ∘ₗ A.translation = B.translation ∘ₗ ρ := by
  refine LinearMap.ext fun a => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, translation_apply, translation_apply, h3, h1]

/-- The ungraded notion: without gradings the homomorphisms are exactly
the linear maps with `ρ |0⟩ = |0⟩'` and `ρ (a₍ₙ₎ b) = (ρ a)₍ₙ₎ (ρ b)`. -/
theorem exists_hom_iff (ρ : V →ₗ[R] W) : (∃ f : A.Hom B, f.toLinearMap = ρ) ↔
    ρ A.vacuum = B.vacuum ∧
      ∀ (a b : V) (n : ℤ), ρ (((A.Y a)[[n]]) b) = ((B.Y (ρ a))[[n]]) (ρ b) := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨f.map_vacuum, f.map_ncoeff⟩
  · rintro ⟨h1, h3⟩
    exact ⟨⟨ρ, h1, comp_translation_of_map_ncoeff ρ h1 h3, h3, fun _ h => nomatch h⟩,
      rfl⟩

/-- The graded notion: a homomorphism of graded vertex algebras is an (ungraded) homomorphism
that maps the piece of degree `n` into the piece of degree `n`, for all `n`. -/
theorem exists_graded_hom_iff (ρ : V →ₗ[R] W) :
    (∃ f : A.Hom B (some (gA, gB)), f.toLinearMap = ρ) ↔
      (∃ f : A.Hom B, f.toLinearMap = ρ) ∧ ∀ n : ℤ, ∀ v ∈ gA.piece n, ρ v ∈ gB.piece n := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨⟨⟨f.toLinearMap, f.map_vacuum, f.comp_translation, f.map_ncoeff,
      fun _ h => nomatch h⟩, rfl⟩, f.map_mem _ rfl⟩
  · rintro ⟨⟨f, rfl⟩, h⟩
    exact ⟨⟨f.toLinearMap, f.map_vacuum, f.comp_translation, f.map_ncoeff,
      fun p hp => by obtain rfl := Option.some.inj hp; exact h⟩, rfl⟩

/-- Property: a homomorphism commutes with translation on elements, `ρ (T a) = T' (ρ a)`. -/
theorem hom_translation_apply {o : Option (A.Grading × B.Grading)} (f : A.Hom B o) (a : V) :
    f.toLinearMap (A.translation a) = B.translation (f.toLinearMap a) :=
  LinearMap.congr_fun f.comp_translation a

/-- Exclusion: the zero map is not a homomorphism into a vertex algebra on a nontrivial
module. -/
theorem hom_ne_zero [Nontrivial W] {o : Option (A.Grading × B.Grading)} (f : A.Hom B o) : f.toLinearMap ≠ 0 := fun h =>
  vacuum_ne_zero B (by rw [← f.map_vacuum, h]; rfl)

open DirectSum in
/-- Homogeneity of degree `0`: a homomorphism of graded vertex algebras commutes with taking the
component of degree `n`. -/
theorem hom_decompose [Decomposition gA.piece] [Decomposition gB.piece]
    (f : A.Hom B (some (gA, gB))) (v : V) (n : ℤ) :
    f.toLinearMap (decompose gA.piece v n) = decompose gB.piece (f.toLinearMap v) n := by
  classical
  conv_rhs => rw [← sum_support_decompose gA.piece v]
  rw [map_sum, decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
  rw [Finset.sum_eq_single n]
  · rw [decompose_of_mem_same gB.piece (f.map_mem _ rfl n _ (decompose gA.piece v n).2)]
  · intro i _ hi
    rw [decompose_of_mem_ne gB.piece (f.map_mem _ rfl i _ (decompose gA.piece v i).2) hi]
  · intro hn
    rw [DFinsupp.notMem_support_iff] at hn
    rw [hn, ZeroMemClass.coe_zero, map_zero, decompose_zero, DirectSum.zero_apply,
      ZeroMemClass.coe_zero]

end Hom

section Examples

open Polynomial

variable (R) (S S' : Type*) [CommRing S] [Algebra R S] [CommRing S'] [Algebra R S']

/-- The homomorphisms between the vertex algebras of two commutative algebras are
exactly the algebra homomorphisms. -/
def algHomEquivHom : (S →ₐ[R] S') ≃ (ofAlgebra R S).Hom (ofAlgebra R S') where
  toFun φ :=
    { toLinearMap := φ.toLinearMap
      map_vacuum := map_one φ
      comp_translation := by
        change φ.toLinearMap ∘ₗ (0 : Module.End R S) = (0 : Module.End R S') ∘ₗ φ.toLinearMap
        rw [LinearMap.comp_zero, LinearMap.zero_comp]
      map_ncoeff := fun a b n => by
        rcases eq_or_ne n (-1) with rfl | hn
        · rw [ofAlgebra_ncoeff_neg_one, ofAlgebra_ncoeff_neg_one]
          exact map_mul φ a b
        · rw [ofAlgebra_ncoeff_of_ne R S a b n hn, ofAlgebra_ncoeff_of_ne R S' _ _ n hn,
            map_zero]
      map_mem := fun _ h => nomatch h }
  invFun f := AlgHom.ofLinearMap f.toLinearMap f.map_vacuum fun a b => by
    have h := f.map_ncoeff a b (-1)
    rwa [ofAlgebra_ncoeff_neg_one, ofAlgebra_ncoeff_neg_one] at h
  left_inv φ := by ext; rfl
  right_inv f := by cases f; rfl

/-- Example: the only homomorphism `ℚ → ℚ` of the unit vertex algebra is the identity. -/
theorem hom_rat_eq_id (f : (ofAlgebra ℚ ℚ).Hom (ofAlgebra ℚ ℚ)) :
    f.toLinearMap = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  have h := f.toLinearMap.map_smul x 1
  rw [smul_eq_mul, mul_one, show f.toLinearMap 1 = 1 from f.map_vacuum, smul_eq_mul,
    mul_one] at h
  exact h

/-- Example: the identity of the unit vertex algebra `ℚ` is a homomorphism. -/
theorem exists_hom_rat_id :
    ∃ f : (ofAlgebra ℚ ℚ).Hom (ofAlgebra ℚ ℚ), f.toLinearMap = LinearMap.id :=
  exists_hom_id _ none

/-- Non-example: multiplication by `2` on the unit vertex algebra `ℚ` is linear but is not
a homomorphism. -/
theorem not_exists_hom_two_smul :
    ¬ ∃ f : (ofAlgebra ℚ ℚ).Hom (ofAlgebra ℚ ℚ), f.toLinearMap = (2 : ℚ) • LinearMap.id := by
  rintro ⟨f, hf⟩
  have h := hom_rat_eq_id f
  rw [hf] at h
  have h1 := LinearMap.congr_fun h 1
  norm_num at h1

/-- Example with `T ≠ 0`: the constants `R → R[X]` are a homomorphism from the vertex algebra
of `R` (with `T = 0`) to `polyVA R` (with `T = d/dX`). -/
def constHom : (ofAlgebra R R).Hom (polyVA R) where
  toLinearMap := Algebra.linearMap R R[X]
  map_vacuum := map_one (algebraMap R R[X])
  comp_translation := by
    refine LinearMap.ext fun a => ?_
    change algebraMap R R[X] ((0 : Module.End R R) a) = derivative (algebraMap R R[X] a)
    rw [LinearMap.zero_apply, map_zero, algebraMap_eq, derivative_C]
  map_ncoeff := fun a b n => by
    change algebraMap R R[X] ((((ofAlgebra R R).Y a)[[n]]) b) =
      (((polyVA R).Y (algebraMap R R[X] a))[[n]]) (algebraMap R R[X] b)
    by_cases hn : n ≤ -1
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) - 1 := ⟨(-n - 1).toNat, by omega⟩
      rw [polyVA_ncoeff_neg]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [hasseDeriv_zero', show -((0 : ℕ) : ℤ) - 1 = -1 by norm_num,
          ofAlgebra_ncoeff_neg_one, map_mul]
      · rw [ofAlgebra_ncoeff_of_ne R R a b _ (by omega), map_zero, algebraMap_eq,
          hasseDeriv_C k a hk, zero_mul]
    · rw [polyVA_ncoeff_nonneg R _ _ n (by omega), ofAlgebra_ncoeff_of_ne R R a b n (by omega),
        map_zero]
  map_mem := fun _ h => nomatch h

/-- Value: `constHom` sends `c` to the constant polynomial `c`. -/
theorem constHom_apply (c : R) : (constHom R).toLinearMap c = Polynomial.C c := rfl

/-- Non-example with `T ≠ 0`: the algebra map `X ↦ X²` is a homomorphism of the vertex algebra
`ofAlgebra ℚ ℚ[X]` (where `T = 0`), but no homomorphism `polyVA ℚ → polyVA ℚ` sends `X` to
`X²`: it would give `1 = ρ (T X) = T (X²) = 2 X`. -/
theorem not_exists_polyVA_hom_X_sq :
    (∃ f : (ofAlgebra ℚ ℚ[X]).Hom (ofAlgebra ℚ ℚ[X]), f.toLinearMap X = X ^ 2) ∧
      ¬ ∃ f : (polyVA ℚ).Hom (polyVA ℚ), f.toLinearMap X = X ^ 2 := by
  refine ⟨⟨algHomEquivHom ℚ ℚ[X] ℚ[X] (aeval (X ^ 2)), aeval_X _⟩, ?_⟩
  rintro ⟨f, hf⟩
  have h := hom_translation_apply f X
  rw [hf] at h
  change f.toLinearMap (derivative X) = derivative (X ^ 2) at h
  rw [derivative_X, show f.toLinearMap 1 = 1 from f.map_vacuum, derivative_X_pow] at h
  have h0 := congrArg (fun p : ℚ[X] => p.coeff 0) h
  simp at h0

end Examples

section Graded

open Polynomial

variable (R)

/-- `ofAlgebra R R[X]` is graded by degree: the vacuum has degree `0` and `a₍ₖ₎ b` has degree
`deg a + deg b - k - 1` (only `k = -1`, the product, is not zero). -/
theorem ofAlgebra_poly_graded :
    (ofAlgebra R R[X]).vacuum ∈ degreePiece R 0 ∧
      ∀ (m n k : ℤ) (a b : R[X]), a ∈ degreePiece R m → b ∈ degreePiece R n →
        (((ofAlgebra R R[X]).Y a)[[k]]) b ∈ degreePiece R (m + n - k - 1) := by
  refine ⟨fun j hj => ?_, fun m n k a b ha hb => ?_⟩
  · change (1 : R[X]).coeff j = 0
    rw [coeff_one, if_neg (by rintro rfl; exact hj rfl)]
  rcases eq_or_ne k (-1) with rfl | hk
  · rw [ofAlgebra_ncoeff_neg_one, show m + n - -1 - 1 = m + n by ring]
    exact mul_mem_degreePiece R ha hb
  · rw [ofAlgebra_ncoeff_of_ne R R[X] a b k hk]
    exact Submodule.zero_mem _

/-- The degree pieces split `R[X]` into a direct sum. -/
theorem isInternal_degreePiece : DirectSum.IsInternal (degreePiece R) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨iSupIndep_def.2 fun n => Submodule.disjoint_def.2 fun p hp hp' => ?_,
    eq_top_iff.2 fun p _ => ?_⟩
  · ext k
    by_cases hk : (k : ℤ) = n
    · have hle : (⨆ (j : ℤ) (_ : j ≠ n), degreePiece R j) ≤ LinearMap.ker (lcoeff R k) :=
        iSup₂_le fun j hj q hq => hq k (by omega)
      simpa using hle hp'
    · simpa using hp k hk
  · induction p using Polynomial.induction_on' with
    | add p q hp hq => exact Submodule.add_mem _ (hp trivial) (hq trivial)
    | monomial k c =>
      exact Submodule.mem_iSup_of_mem (k : ℤ) fun j hj => by
        rw [coeff_monomial, if_neg (by rintro rfl; exact hj rfl)]

/-- `ofAlgebra R R[X]` with its degree grading is a graded vertex algebra. -/
def polyGrading : (ofAlgebra R R[X]).Grading where
  piece := degreePiece R
  isInternal := isInternal_degreePiece R
  vacuum_mem := (ofAlgebra_poly_graded R).1
  translation_mem _ _ _ := Submodule.zero_mem _
  ncoeff_mem k l n a b := (ofAlgebra_poly_graded R).2 k l n a b

/-- Example: the degree pieces grade `ofAlgebra ℚ ℚ[X]`. -/
theorem exists_grading_degree :
    ∃ g : (ofAlgebra ℚ ℚ[X]).Grading, g.piece = degreePiece ℚ :=
  ⟨polyGrading ℚ, rfl⟩

/-- The degree convention: in `polyVA` translation is `d/dX`, which must raise the degree by one,
so `Xᵏ` has degree `-k`, and this is a grading. -/
theorem exists_grading_neg_degree :
    ∃ g : (polyVA ℚ).Grading, ∀ n, g.piece n = degreePiece ℚ (-n) := by
  have hi : DirectSum.IsInternal fun n => degreePiece ℚ (-n) := by
    have h := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1
      (isInternal_degreePiece ℚ)
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    exact ⟨h.1.comp neg_injective, ((Equiv.neg ℤ).iSup_comp (g := degreePiece ℚ)).trans h.2⟩
  refine ⟨⟨fun n => degreePiece ℚ (-n), hi, fun j hj => ?_, fun k a ha j hj => ?_,
    fun k l n a b ha hb => ?_⟩, fun _ => rfl⟩
  · change (1 : ℚ[X]).coeff j = 0
    rw [coeff_one, if_neg (by omega)]
  · change (derivative a).coeff j = 0
    rw [coeff_derivative, ha (j + 1) (by omega), zero_mul]
  · by_cases hn : n ≤ -1
    · obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -(i : ℤ) - 1 := ⟨(-n - 1).toNat, by omega⟩
      rw [polyVA_ncoeff_neg]
      have hd : hasseDeriv i a ∈ degreePiece ℚ (-k - i) := fun j hj => by
        rw [hasseDeriv_coeff, ha (j + i) (by push_cast; omega), mul_zero]
      change _ ∈ degreePiece ℚ (-(k + l - (-(i : ℤ) - 1) - 1))
      rw [show -(k + l - (-(i : ℤ) - 1) - 1) = -k - i + -l by ring]
      exact mul_mem_degreePiece ℚ hd hb
    · rw [polyVA_ncoeff_nonneg ℚ a b n (by omega)]
      exact Submodule.zero_mem _

/-- Non-example: the degree pieces are not a grading of `polyVA ℚ`, as `d/dX` lowers degrees. -/
theorem not_exists_grading_degree_polyVA :
    ¬ ∃ g : (polyVA ℚ).Grading, g.piece = degreePiece ℚ := by
  rintro ⟨g, hg⟩
  have h := g.translation_mem 1 X (by rw [hg]; simpa using X_pow_mem_degreePiece ℚ 1)
  rw [hg] at h
  have h0 := h 0 (by norm_num)
  change (derivative (X : ℚ[X])).coeff 0 = 0 at h0
  simp at h0

/-- Non-example: taking everything in every degree is no grading, as the sum is not direct. -/
theorem not_exists_grading_top :
    ¬ ∃ g : (ofAlgebra ℚ ℚ).Grading, ∀ n, g.piece n = ⊤ := by
  rintro ⟨g, hg⟩
  have h := g.isInternal.submodule_iSupIndep.pairwiseDisjoint (zero_ne_one (α := ℤ))
  simp [Function.onFun, hg] at h

/-- Example of a graded homomorphism: the rescaling `X ↦ c X` of `R[X]`, for the degree
grading on both sides. -/
def scaleHom (c : R) :
    (ofAlgebra R R[X]).Hom (ofAlgebra R R[X]) (some (polyGrading R, polyGrading R)) where
  toLinearMap := (aeval (C c * X : R[X])).toLinearMap
  map_vacuum := map_one (aeval (C c * X : R[X]))
  comp_translation := (algHomEquivHom R R[X] R[X] (aeval (C c * X))).comp_translation
  map_ncoeff := (algHomEquivHom R R[X] R[X] (aeval (C c * X))).map_ncoeff
  map_mem := fun g hg n p hp => by
    obtain rfl := Option.some.inj hg
    intro k hk
    change (aeval (C c * X : R[X]) p).coeff k = 0
    rw [← comp_eq_aeval, comp_C_mul_X_coeff, hp k hk, zero_mul]

/-- Value: `scaleHom c` sends `X` to `c X`. -/
theorem scaleHom_X (c : R) : (scaleHom R c).toLinearMap X = C c * X := aeval_X _

/-- Example: a graded homomorphism of `ℚ[X]` with `X ↦ 2 X`. -/
theorem exists_graded_hom_two_X :
    ∃ (g : (ofAlgebra ℚ ℚ[X]).Grading)
      (f : (ofAlgebra ℚ ℚ[X]).Hom (ofAlgebra ℚ ℚ[X]) (some (g, g))),
      g.piece = degreePiece ℚ ∧ f.toLinearMap X = C 2 * X :=
  ⟨polyGrading ℚ, scaleHom ℚ 2, rfl, scaleHom_X ℚ 2⟩

/-- Non-example for the degree clause: the algebra map `X ↦ X²` is a homomorphism of the
(ungraded) vertex algebra `ofAlgebra ℚ ℚ[X]`, but no homomorphism that is graded for the degree
grading sends `X` to `X²`. -/
theorem not_exists_graded_hom_X_sq :
    (∃ f : (ofAlgebra ℚ ℚ[X]).Hom (ofAlgebra ℚ ℚ[X]), f.toLinearMap X = X ^ 2) ∧
      ¬ ∃ (g : (ofAlgebra ℚ ℚ[X]).Grading)
        (f : (ofAlgebra ℚ ℚ[X]).Hom (ofAlgebra ℚ ℚ[X]) (some (g, g))),
        g.piece = degreePiece ℚ ∧ f.toLinearMap X = X ^ 2 := by
  refine ⟨⟨algHomEquivHom ℚ ℚ[X] ℚ[X] (aeval (X ^ 2)), aeval_X _⟩, ?_⟩
  rintro ⟨g, f, hg, hf⟩
  have h' := f.map_mem _ rfl 1 X (by rw [hg]; simpa using X_pow_mem_degreePiece ℚ 1)
  rw [hg] at h'
  have h := h' 2 (by norm_num)
  rw [hf, coeff_X_pow, if_pos rfl] at h
  exact one_ne_zero h

end Graded

end VertexAlgebra.BasicSanity

end
