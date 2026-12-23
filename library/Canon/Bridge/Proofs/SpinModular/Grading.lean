import Canon.Other.Proofs.Lemmas.Category.Modular.Balancing
import Canon.Other.Proofs.Lemmas.Category.Modular.BraidingTrace
import Canon.Other.Proofs.Lemmas.Category.Modular.CharacterSymmetry
import Canon.Other.Proofs.Lemmas.Category.Pointed.Invertible
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Graded modular categories and their braiding classes

For a grading of the simple classes of a modular category by a finite abelian group `G`, every
character `χ` of `G` has exactly one class whose double braiding with a class of degree `g` is
`χ g`.  It is invertible, it depends multiplicatively on `χ`, and tensoring with it permutes
the simple classes.

## Main definitions

* `Canon.SpinModular.IsDegree k deg`: fusion adds degrees.
* `Canon.SpinModular.IsBraidingClass deg χ j`: the row of `j` in the S-matrix is given by `χ`.
* `Canon.SpinModular.shiftClass`: tensoring with an invertible class.

## Main results

* `Canon.SpinModular.existsUnique_isBraidingClass`
* `Canon.SpinModular.IsBraidingClass.nonempty_tensor_iso`
* `Canon.SpinModular.IsBraidingClass.braiding_comp_braiding`
* `Canon.SpinModular.IsBraidingClass.twistScalar_shiftClass`
* `Canon.SpinModular.sum_char_inv_mul_char`
* `Canon.SpinModular.sum_twist_qdim_sq_degree_eq_zero`
* `Canon.SpinModular.sum_twist_qdim_sq_eq_degree`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.SpinModular

universe w v u g

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [BraidedCategory C] [RibbonCategory C] [IsFusionCategory k C]
  [Finite (SimpleClass C)] {G : Type g} [AddCommGroup G]

open GrothendieckRing (basis dualClass)

variable (k) in
/-- The degrees of the simple classes add up under fusion. -/
def IsDegree (deg : SimpleClass C → G) : Prop :=
  ∀ s t u : SimpleClass C, multiplicity k (s.rep ⊗ t.rep) u ≠ 0 → deg u = deg s + deg t

/-- The row of the class `j` in the S-matrix is given by the character `χ` of the degrees: the
double braiding of `j` with a class of degree `g` is `χ g`. -/
def IsBraidingClass (deg : SimpleClass C → G) (χ : AddChar G k) (j : SimpleClass C) : Prop :=
  ∀ s : SimpleClass C, sMatrix k C j s = qdim k j.rep * (χ (deg s) * qdim k s.rep)

variable {deg : SimpleClass C → G} {χ ψ : AddChar G k} {j l m : SimpleClass C}

omit [Finite (SimpleClass C)] [BraidedCategory C] [RibbonCategory C] in
/-- The unit has degree zero. -/
theorem IsDegree.deg_unitClass (h : IsDegree k deg) : deg (unitClass k C) = 0 := by
  have h1 := h (unitClass k C) (unitClass k C) (unitClass k C) (by
    rw [multiplicity_unitClass, if_pos dualClass_unitClass_eq]; exact one_ne_zero)
  simpa using h1

omit [Finite (SimpleClass C)] [BraidedCategory C] [RibbonCategory C] in
/-- The dual class has the opposite degree. -/
theorem IsDegree.deg_dualClass (h : IsDegree k deg) (s : SimpleClass C) :
    deg (dualClass k s) = -deg s := by
  have h1 := h s (dualClass k s) (unitClass k C) (by
    rw [multiplicity_unitClass, if_pos rfl]; exact one_ne_zero)
  rw [h.deg_unitClass] at h1
  exact eq_neg_of_add_eq_zero_right h1.symm

omit [IsAlgClosed k] in
/-- The dimensions weighted by a character of the degrees follow the fusion rules. -/
theorem IsDegree.sum_multiplicity_mul (h : IsDegree k deg) (χ : AddChar G k)
    (s t : SimpleClass C) :
    ∑ u, (multiplicity k (s.rep ⊗ t.rep) u : k) * (χ (deg u) * qdim k u.rep) =
      (χ (deg s) * qdim k s.rep) * (χ (deg t) * qdim k t.rep) := by
  rw [mul_mul_mul_comm, ← AddChar.map_add_eq_mul, qdim_mul_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : multiplicity k (s.rep ⊗ t.rep) u = 0
  · simp [hu]
  · rw [h s t u hu]; ring

/-- A character of the degrees gives a character of the fusion rules. -/
theorem IsDegree.exists_ringHom (h : IsDegree k deg) (χ : AddChar G k) :
    ∃ f : GrothendieckRing k C →+* k, ∀ s, f (basis k C s) = χ (deg s) * qdim k s.rep := by
  let L : GrothendieckRing k C →ₗ[ℤ] k := (basis k C).constr ℤ fun s => χ (deg s) * qdim k s.rep
  have hL : ∀ s, L (basis k C s) = χ (deg s) * qdim k s.rep := fun s =>
    (basis k C).constr_basis ℤ _ _
  refine ⟨{ toFun := L
            map_one' := ?_
            map_mul' := ?_
            map_zero' := map_zero L
            map_add' := map_add L }, hL⟩
  · rw [← basis_unitClass_eq_one, hL, h.deg_unitClass, AddChar.map_zero_eq_one, qdim_unitClass,
      one_mul]
  · intro x y
    have key : ∀ s t, L (basis k C s * basis k C t) = L (basis k C s) * L (basis k C t) := by
      intro s t
      rw [basis_mul_basis_eq_sum, map_sum, hL, hL, ← h.sum_multiplicity_mul χ s t]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [map_zsmul, hL, zsmul_eq_mul, Int.cast_natCast]
    rw [← (basis k C).sum_repr x, ← (basis k C).sum_repr y]
    simp only [Finset.sum_mul, Finset.mul_sum, map_sum, smul_mul_smul_comm, map_zsmul, key]

section Existence

variable [CharZero k]

/-- **Braiding classes exist.** In a modular category every character of the grading group is
the row of exactly one simple class. -/
theorem existsUnique_isBraidingClass (hS : IsUnit (sMatrix k C)) (h : IsDegree k deg)
    (χ : AddChar G k) : ∃! j, IsBraidingClass deg χ j := by
  obtain ⟨f, hf⟩ := h.exists_ringHom χ
  have hinj : Function.Injective fun X : SimpleClass C => sMatrixChar (k := k) X :=
    fun X X' e => algebraicChar_injective hS (RingHom.ext fun a =>
      Subtype.ext (DFunLike.congr_fun e a))
  obtain ⟨j, hj⟩ := exists_eq_of_injective_ringHom (basis k C) hinj f
  refine ⟨j, fun s => ?_, fun j' hj' => hinj ?_⟩
  · have h1 := DFunLike.congr_fun hj (basis k C s)
    rw [sMatrixChar_basis, hf, div_eq_iff (qdim_simple_ne_zero j.rep)] at h1
    rw [h1, mul_comm]
  · refine RingHom.ext fun a => ?_
    rw [← (basis k C).sum_repr a, map_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_zsmul, map_zsmul, DFunLike.congr_fun hj (basis k C s), hf, sMatrixChar_basis, hj' s,
      mul_div_cancel_left₀ _ (qdim_simple_ne_zero j'.rep)]

end Existence

omit [IsAlgClosed k] [Finite (SimpleClass C)] in
/-- The class of the trivial character is the unit. -/
theorem isBraidingClass_one (deg : SimpleClass C → G) :
    IsBraidingClass deg (1 : AddChar G k) (unitClass k C) := fun s => by
  rw [sMatrix_unitClass_left, qdim_unitClass, AddChar.one_apply, one_mul, one_mul]

section Product

variable [CharZero k] (hS : IsUnit (sMatrix k C))

include hS

omit [CharZero k] in
/-- The product of two braiding classes is a multiple of that of the product. -/
theorem IsBraidingClass.multiplicity_tensor (hj : IsBraidingClass deg χ j)
    (hl : IsBraidingClass deg ψ l) (hm : IsBraidingClass deg (χ * ψ) m) (W : SimpleClass C) :
    (multiplicity k (j.rep ⊗ l.rep) W : k) =
      if W = m then qdim k j.rep * qdim k l.rep / qdim k m.rep else 0 := by
  classical
  have hS' : IsUnit (sMatrix k C).det := (Matrix.isUnit_iff_isUnit_det _).1 hS
  have hv : (fun W => (multiplicity k (j.rep ⊗ l.rep) W : k)) =
      Pi.single m (qdim k j.rep * qdim k l.rep / qdim k m.rep) := by
    refine Matrix.vecMul_injective_iff_isUnit.2 hS (funext fun Y => ?_)
    have hY : qdim k Y.rep ≠ 0 := qdim_simple_ne_zero Y.rep
    have hm0 : qdim k m.rep ≠ 0 := qdim_simple_ne_zero m.rep
    have h1 := sMatrix_mul_eq_sum (k := k) Y j l
    rw [sMatrix_comm Y j, sMatrix_comm Y l, hj Y, hl Y] at h1
    simp only [Matrix.vecMul, dotProduct, Pi.single_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hm Y, AddChar.mul_apply]
    refine mul_left_cancel₀ hY ?_
    rw [Finset.sum_congr rfl fun W _ => by rw [sMatrix_comm W Y], ← h1]
    field_simp
  rw [← Pi.single_apply, ← hv]

omit [CharZero k] in
/-- The squared dimension of the class of a character and of its inverse. -/
theorem IsBraidingClass.qdim_mul_eq_one_aux (hj : IsBraidingClass deg χ j)
    (hl : IsBraidingClass deg ψ l) (hχ : χ * ψ = 1) :
    l = dualClass k j ∧ qdim k j.rep * qdim k l.rep = 1 := by
  have h1 := hj.multiplicity_tensor hS hl (hχ ▸ isBraidingClass_one deg)
  have h2 := h1 (unitClass k C)
  rw [if_pos rfl, qdim_unitClass, div_one, multiplicity_unitClass] at h2
  by_cases h3 : dualClass k j = l
  · rw [if_pos h3, Nat.cast_one] at h2
    exact ⟨h3.symm, h2.symm⟩
  · rw [if_neg h3, Nat.cast_zero] at h2
    exact absurd h2.symm (mul_ne_zero (qdim_simple_ne_zero j.rep) (qdim_simple_ne_zero l.rep))

variable (h : IsDegree k deg)

include h

/-- A braiding class has dimension `1` or `-1`. -/
theorem IsBraidingClass.qdim_sq (hj : IsBraidingClass deg χ j) : qdim k j.rep ^ 2 = 1 := by
  obtain ⟨l, hl, -⟩ := existsUnique_isBraidingClass hS h χ⁻¹
  obtain ⟨rfl, h2⟩ := hj.qdim_mul_eq_one_aux hS hl (mul_inv_cancel χ)
  rwa [qdim_dualClass, ← sq] at h2

/-- The dimensions of braiding classes multiply. -/
theorem IsBraidingClass.qdim_mul (hj : IsBraidingClass deg χ j) (hl : IsBraidingClass deg ψ l)
    (hm : IsBraidingClass deg (χ * ψ) m) :
    qdim k j.rep * qdim k l.rep = qdim k m.rep ∧
      multiplicity k (j.rep ⊗ l.rep) m = 1 := by
  have h1 := hj.multiplicity_tensor hS hl hm m
  rw [if_pos rfl] at h1
  have h2 : ((multiplicity k (j.rep ⊗ l.rep) m : k)) ^ 2 = ((1 : ℕ) : k) := by
    rw [h1, div_pow, mul_pow, hj.qdim_sq hS h, hl.qdim_sq hS h, hm.qdim_sq hS h]
    simp
  rw [← Nat.cast_pow, Nat.cast_inj, pow_eq_one_iff] at h2
  replace h2 := h2.resolve_right two_ne_zero
  refine ⟨?_, h2⟩
  rw [h2, Nat.cast_one, eq_div_iff (qdim_simple_ne_zero m.rep), one_mul] at h1
  exact h1.symm

/-- **Braiding classes multiply as their characters.** -/
theorem IsBraidingClass.nonempty_tensor_iso (hj : IsBraidingClass deg χ j)
    (hl : IsBraidingClass deg ψ l) (hm : IsBraidingClass deg (χ * ψ) m) :
    Nonempty (j.rep ⊗ l.rep ≅ m.rep) := by
  classical
  have := IsMultifusionCategory.toIsSemisimpleCategory k (C := C)
  refine GrothendieckRing.nonempty_iso_of_classOf_eq k ((basis k C).ext_elem fun W => ?_)
  rw [GrothendieckRing.repr_classOf, GrothendieckRing.repr_classOf,
    multiplicity_simple k m.rep, SimpleClass.mk_rep]
  have h1 := hj.multiplicity_tensor hS hl hm W
  rw [(hj.qdim_mul hS h hl hm).1, div_self (qdim_simple_ne_zero m.rep)] at h1
  rcases eq_or_ne W m with rfl | hW
  · rw [if_pos rfl]
    exact_mod_cast (hj.qdim_mul hS h hl hm).2
  · rw [if_neg hW.symm]
    rw [if_neg hW, Nat.cast_eq_zero] at h1
    exact_mod_cast h1

/-- A braiding class is invertible. -/
theorem IsBraidingClass.isInvertibleObject (hj : IsBraidingClass deg χ j) :
    IsInvertibleObject j.rep := by
  obtain ⟨l, hl, -⟩ := existsUnique_isBraidingClass hS h χ⁻¹
  obtain ⟨e⟩ := nonempty_unitClass_iso (k := k) (C := C)
  obtain ⟨a⟩ := hj.nonempty_tensor_iso hS h hl
    (show IsBraidingClass deg (χ * χ⁻¹) (unitClass k C) from
      mul_inv_cancel χ ▸ isBraidingClass_one deg)
  exact ⟨l.rep, ⟨a ≪≫ e⟩, ⟨β_ l.rep j.rep ≪≫ a ≪≫ e⟩⟩

/-- The double braiding with a braiding class is the character of the degree. -/
theorem IsBraidingClass.braiding_comp_braiding (hj : IsBraidingClass deg χ j)
    (s : SimpleClass C) :
    (β_ j.rep s.rep).hom ≫ (β_ s.rep j.rep).hom = χ (deg s) • 𝟙 (j.rep ⊗ s.rep) := by
  have := (hj.isInvertibleObject hS h).simple_tensor s.rep
  refine monodromy_eq_smul j.rep s.rep (qdim_simple_ne_zero _) ?_
  rw [qdim_tensor]
  exact (hj s).trans (by ring)

omit h [CharZero k] hS in
/-- Tensoring with an invertible class, on the simple classes. -/
def shiftClass (hj : IsInvertibleObject j.rep) (s : SimpleClass C) : SimpleClass C :=
  haveI := hj.simple_tensor s.rep
  SimpleClass.mk (j.rep ⊗ s.rep)

omit h [CharZero k] hS [MonoidalPreadditive C] [RigidCategory C] [BraidedCategory C]
  [RibbonCategory C] [Finite (SimpleClass C)] in
/-- The representative of a shifted class. -/
theorem nonempty_shiftClass_iso (hj : IsInvertibleObject j.rep) (s : SimpleClass C) :
    Nonempty ((shiftClass hj s).rep ≅ j.rep ⊗ s.rep) :=
  haveI := hj.simple_tensor s.rep
  SimpleClass.rep_mk _

omit h [CharZero k] hS [MonoidalPreadditive C] [RigidCategory C] [BraidedCategory C]
  [RibbonCategory C] in
/-- Shifting by an invertible class permutes the simple classes. -/
theorem bijective_shiftClass (hj : IsInvertibleObject j.rep) :
    Function.Bijective (shiftClass hj) := by
  refine Finite.injective_iff_bijective.1 fun s t e => ?_
  obtain ⟨a⟩ := nonempty_shiftClass_iso hj s
  obtain ⟨b⟩ := nonempty_shiftClass_iso hj t
  obtain ⟨c⟩ := hj.nonempty_iso_of_tensor_iso
    (a.symm ≪≫ eqToIso (congrArg SimpleClass.rep e) ≪≫ b)
  rw [← SimpleClass.mk_rep s, ← SimpleClass.mk_rep t]
  exact SimpleClass.mk_eq_mk_iff.2 ⟨c⟩

omit h [CharZero k] [IsAlgClosed k] hS [Finite (SimpleClass C)] in
/-- The dimension of a shifted class. -/
theorem qdim_shiftClass (hj : IsInvertibleObject j.rep) (s : SimpleClass C) :
    qdim k (shiftClass hj s).rep = qdim k j.rep * qdim k s.rep := by
  rw [qdim_congr (nonempty_shiftClass_iso hj s).some, qdim_tensor]

omit h [CharZero k] [IsAlgClosed k] hS [BraidedCategory C] [RibbonCategory C]
  [Finite (SimpleClass C)] in
/-- The multiplicities of a product with an invertible class. -/
theorem multiplicity_invertible_tensor [DecidableEq (SimpleClass C)]
    (hj : IsInvertibleObject j.rep) (s u : SimpleClass C) :
    multiplicity k (j.rep ⊗ s.rep) u = if shiftClass hj s = u then 1 else 0 := by
  rw [← multiplicity_congr k (nonempty_shiftClass_iso hj s).some, multiplicity_simple,
    SimpleClass.mk_rep]
  split_ifs <;> rfl

omit [CharZero k] [IsAlgClosed k] hS [BraidedCategory C] [RibbonCategory C]
  [Finite (SimpleClass C)] in
/-- The degree of a shifted class. -/
theorem deg_shiftClass (hj : IsInvertibleObject j.rep) (s : SimpleClass C) :
    deg (shiftClass hj s) = deg j + deg s := by
  classical
  exact h j s _ (by rw [multiplicity_invertible_tensor hj, if_pos rfl]; exact one_ne_zero)

omit [CharZero k] hS h in
/-- **The twist of a shifted class.** -/
theorem IsBraidingClass.twistScalar_shiftClass (hj : IsBraidingClass deg χ j)
    (hi : IsInvertibleObject j.rep) (s : SimpleClass C) :
    twistScalar k (shiftClass hi s).rep =
      twistScalar k j.rep * twistScalar k s.rep * χ (deg s) := by
  classical
  have h1 := twist_mul_twist_mul_hopfLinkScalar (k := k) j.rep s.rep
  simp only [multiplicity_invertible_tensor hi, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h1
  rw [qdim_shiftClass, show hopfLinkScalar k j.rep s.rep = _ from hj s] at h1
  refine mul_right_cancel₀
    (mul_ne_zero (qdim_simple_ne_zero (k := k) j.rep) (qdim_simple_ne_zero (k := k) s.rep)) ?_
  linear_combination -h1

/-- The character of a class at the degree of another is the ratio of the twists. -/
theorem IsBraidingClass.twistScalar_mul (hj : IsBraidingClass deg χ j)
    (hl : IsBraidingClass deg ψ l) (hm : IsBraidingClass deg (χ * ψ) m) :
    twistScalar k m.rep = twistScalar k j.rep * twistScalar k l.rep * χ (deg l) := by
  rw [← hj.twistScalar_shiftClass (hj.isInvertibleObject hS h) l]
  obtain ⟨a⟩ := nonempty_shiftClass_iso (hj.isInvertibleObject hS h) l
  obtain ⟨b⟩ := hj.nonempty_tensor_iso hS h hl hm
  exact twistScalar_congr (b.symm ≪≫ a.symm)

end Product

section Complex

variable {C : Type u} [Category.{v} C]
  [Abelian C] [Linear ℂ C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [RigidCategory C] [BraidedCategory C] [RibbonCategory C] [IsFusionCategory ℂ C]
  [Finite (SimpleClass C)] [Finite G] {deg : SimpleClass C → G}

/-- In the bosonic case all braiding classes have degree zero. -/
theorem deg_eq_zero_of_forall_twistScalar_eq_one (hS : IsUnit (sMatrix ℂ C))
    (h : IsDegree ℂ deg) (J : AddChar G ℂ → SimpleClass C)
    (hJ : ∀ χ, IsBraidingClass deg χ (J χ)) (hθ : ∀ χ, twistScalar ℂ (J χ).rep = 1)
    (χ : AddChar G ℂ) : deg (J χ) = 0 := by
  refine AddChar.forall_apply_eq_zero.1 fun ψ => ?_
  have h1 := (hJ ψ).twistScalar_mul hS h (hJ χ) (hJ (ψ * χ))
  rw [hθ, hθ, hθ, one_mul, one_mul] at h1
  exact h1.symm

/-- Fourier inversion over the characters of the grading group. -/
theorem sum_char_inv_mul_char [Fintype (AddChar G ℂ)] [DecidableEq G] (g a : G) :
    ∑ χ : AddChar G ℂ, (χ g)⁻¹ * χ a = if a = g then (Nat.card G : ℂ) else 0 := by
  cases nonempty_fintype G
  have h1 : ∀ χ : AddChar G ℂ, (χ g)⁻¹ * χ a = χ (a - g) := fun χ => by
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, mul_comm]
  simp only [h1]
  rw [Nat.card_eq_fintype_card]
  have h2 := AddChar.sum_apply_eq_ite (a - g)
  simp only [sub_eq_zero] at h2
  refine Eq.trans ?_ h2
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext
  simp

open scoped Classical in
/-- **The twisted Gauss sum of a degree.** With braiding classes of degree zero and of twist
`χ c` only the degree `-c` contributes to the Gauss sums, either power of the twist. -/
theorem sum_twist_qdim_sq_degree_eq_zero (hS : IsUnit (sMatrix ℂ C)) (h : IsDegree ℂ deg)
    (J : AddChar G ℂ → SimpleClass C) (hJ : ∀ χ, IsBraidingClass deg χ (J χ)) (c : G)
    (hd : ∀ χ, deg (J χ) = 0) (hθ : ∀ χ, twistScalar ℂ (J χ).rep = χ c) {a : G}
    (ha : a + c ≠ 0) (z : ℤ) (hz : z = 1 ∨ z = -1) :
    ∑ s ∈ Finset.univ.filter (fun s => deg s = a),
      twistScalar ℂ s.rep ^ z * qdim ℂ s.rep ^ 2 = 0 := by
  obtain ⟨χ, hχ⟩ : ∃ χ : AddChar G ℂ, χ (a + c) ≠ 1 := by
    by_contra! hc
    exact ha (AddChar.forall_apply_eq_zero.1 hc)
  have hi := (hJ χ).isInvertibleObject hS h
  set S := ∑ s ∈ Finset.univ.filter (fun s => deg s = a),
    twistScalar ℂ s.rep ^ z * qdim ℂ s.rep ^ 2 with hSdef
  have key : (χ (a + c)) ^ z * S = S := by
    rw [hSdef, Finset.mul_sum]
    refine Finset.sum_bij (fun s _ => shiftClass hi s) (fun s hs => ?_)
      (fun s _ t _ e => (bijective_shiftClass hi).injective e) (fun t ht => ?_) fun s hs => ?_
    · simpa [deg_shiftClass h hi, hd] using hs
    · obtain ⟨s, rfl⟩ := (bijective_shiftClass hi).surjective t
      exact ⟨s, by simpa [deg_shiftClass h hi, hd] using ht, rfl⟩
    · rw [Finset.mem_filter] at hs
      rw [(hJ χ).twistScalar_shiftClass hi, hθ, hs.2, qdim_shiftClass, mul_pow,
        (hJ χ).qdim_sq hS h, one_mul, AddChar.map_add_eq_mul, mul_zpow, mul_zpow, mul_zpow]
      ring
  have hne : (χ (a + c)) ^ z ≠ 1 := by
    rcases hz with rfl | rfl <;> simpa using hχ
  by_contra hS0
  exact hne (mul_right_cancel₀ hS0 (key.trans (one_mul _).symm))

open scoped Classical in
/-- Only the degree `-c` contributes to either Gauss sum. -/
theorem sum_twist_qdim_sq_eq_degree (hS : IsUnit (sMatrix ℂ C)) (h : IsDegree ℂ deg)
    (J : AddChar G ℂ → SimpleClass C) (hJ : ∀ χ, IsBraidingClass deg χ (J χ)) (c : G)
    (hd : ∀ χ, deg (J χ) = 0) (hθ : ∀ χ, twistScalar ℂ (J χ).rep = χ c) (z : ℤ)
    (hz : z = 1 ∨ z = -1) :
    ∑ s : SimpleClass C, twistScalar ℂ s.rep ^ z * qdim ℂ s.rep ^ 2 =
      ∑ s ∈ Finset.univ.filter (fun s => deg s = -c),
        twistScalar ℂ s.rep ^ z * qdim ℂ s.rep ^ 2 := by
  cases nonempty_fintype G
  rw [← Finset.sum_fiberwise Finset.univ deg, Finset.sum_eq_single (-c) ?_ (by simp)]
  exact fun a _ ha => sum_twist_qdim_sq_degree_eq_zero hS h J hJ c hd hθ
    (fun h0 => ha (eq_neg_of_add_eq_zero_left h0)) z hz

end Complex

end Canon.SpinModular
