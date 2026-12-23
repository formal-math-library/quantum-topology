/-
The displacement of automorphisms of a free group in the third piece of its lower central series.
-/
import Canon.Lemmas.FiniteTypeFoundations.MoritaCore.BlockTwist
import Canon.Lemmas.GroupTheory.LowerCentralCommutator

/-!
# Third order displacements

In the quotient of the free group by the fourth term of its lower central series the triple
commutator of three words is a central element that is trilinear in their classes, antisymmetric
in the first two and satisfies the Jacobi identity.  Three times a combination of such values
vanishes when the bracket tensors cancel.  An automorphism trivial on the classes that moves each
word by such a value has an additive displacement, and that of a conjugate of the twist of a
single handle is the bracket of the two classes of the handle with the projection on them.

## Main results

* `FiniteTypeFoundations.MoritaCore.bracketValue_bracketTensor`: three times a bracket.
* `FiniteTypeFoundations.MoritaCore.hasThirdDisplacement_conj_blockTwist`: conjugates of twists.
-/

open Matrix
open scoped commutatorElement IsMulCommutative

noncomputable section

namespace FiniteTypeFoundations.MoritaCore

open Surface.Johnson (wordStabilizer genA genB)

variable {g : ℕ}

variable (g) in
/-- The free group modulo the fourth term of its lower central series. -/
abbrev ThirdQuotient : Type :=
  FreeGroup (Fin g ⊕ Fin g) ⧸ (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 3

variable (g) in
/-- The centre of that quotient, written additively. -/
abbrev ThirdValues : Type := Additive (Subgroup.center (ThirdQuotient g))

/-- The projection to the quotient. -/
abbrev thirdMk : FreeGroup (Fin g ⊕ Fin g) →* ThirdQuotient g := QuotientGroup.mk' _

/-- The third term is central in the quotient. -/
theorem thirdMk_mem_center {x : FreeGroup (Fin g ⊕ Fin g)}
    (hx : x ∈ (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 2) :
    thirdMk x ∈ Subgroup.center (ThirdQuotient g) := by
  refine Subgroup.mem_center_iff.2 fun y => ?_
  obtain ⟨z, rfl⟩ : ∃ z, thirdMk z = y := QuotientGroup.mk'_surjective _ y
  exact (Group.LowerCentralGraded.commute_mk (k := 3) (j := 0) hx (Subgroup.mem_top z)
    le_rfl).eq.symm

/-- The class of a triple commutator. -/
def tripleClass (x y z : FreeGroup (Fin g ⊕ Fin g)) : ThirdValues g :=
  Additive.ofMul ⟨thirdMk ⁅⁅x, y⁆, z⁆, thirdMk_mem_center
    (Subgroup.commutator_mem_commutator (Subgroup.commutator_mem_commutator (Subgroup.mem_top x)
      (Subgroup.mem_top y)) (Subgroup.mem_top z))⟩

/-- The element behind the class of a triple commutator. -/
@[simp] theorem coe_tripleClass (x y z : FreeGroup (Fin g ⊕ Fin g)) :
    ((tripleClass x y z).toMul : ThirdQuotient g) = thirdMk ⁅⁅x, y⁆, z⁆ := rfl

/-- A commutator in the second term. -/
theorem commutator_mem_one (x y : FreeGroup (Fin g ⊕ Fin g)) :
    ⁅x, y⁆ ∈ (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 1 :=
  Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)

/-- A product in the first entry of a bracket is additive up to the third term. -/
theorem thirdMk_commutator_mul {c c' k z : FreeGroup (Fin g ⊕ Fin g)}
    (hc : c ∈ (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 1)
    (hc' : c' ∈ (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 1)
    (hk : k ∈ (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 2) :
    thirdMk ⁅c * c' * k, z⁆ = thirdMk ⁅c, z⁆ * thirdMk ⁅c', z⁆ := by
  have hk1 := Subgroup.lowerCentralSeries_antitone _ (by omega : 1 ≤ 2) hk
  have hkz : thirdMk ⁅k, z⁆ = 1 := (QuotientGroup.eq_one_iff _).2
    (Subgroup.commutator_mem_commutator hk (Subgroup.mem_top z))
  rw [Group.LowerCentralGraded.mk_commutator_mul_left (i := 1) (j := 0) (mul_mem hc hc') hk1
      (Subgroup.mem_top z),
    Group.LowerCentralGraded.mk_commutator_mul_left (i := 1) (j := 0) hc hc' (Subgroup.mem_top z)]
  exact (congrArg _ hkz).trans (mul_one _)

/-- Additivity in the first entry. -/
theorem tripleClass_mul_left (x x' y z : FreeGroup (Fin g ⊕ Fin g)) :
    tripleClass (x * x') y z = tripleClass x y z + tripleClass x' y z := by
  obtain ⟨k, hk, e⟩ : ∃ k ∈ (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 2,
      ⁅x * x', y⁆ = ⁅x, y⁆ * ⁅x', y⁆ * k := by
    refine ⟨_, QuotientGroup.eq.1 ?_, (mul_inv_cancel_left _ _).symm⟩
    exact (Group.LowerCentralGraded.mk_commutator_mul_left (i := 0) (j := 0) (Subgroup.mem_top x)
      (Subgroup.mem_top x') (Subgroup.mem_top y)).symm
  apply Additive.toMul.injective
  apply Subtype.ext
  simp only [coe_tripleClass, toMul_add, Subgroup.coe_mul, e]
  exact thirdMk_commutator_mul (commutator_mem_one x y) (commutator_mem_one x' y) hk

/-- Additivity in the second entry. -/
theorem tripleClass_mul_middle (x y y' z : FreeGroup (Fin g ⊕ Fin g)) :
    tripleClass x (y * y') z = tripleClass x y z + tripleClass x y' z := by
  obtain ⟨k, hk, e⟩ : ∃ k ∈ (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 2,
      ⁅x, y * y'⁆ = ⁅x, y⁆ * ⁅x, y'⁆ * k := by
    refine ⟨_, QuotientGroup.eq.1 ?_, (mul_inv_cancel_left _ _).symm⟩
    exact (Group.LowerCentralGraded.mk_commutator_mul_right (i := 0) (j := 0) (Subgroup.mem_top x)
      (Subgroup.mem_top y) (Subgroup.mem_top y')).symm
  apply Additive.toMul.injective
  apply Subtype.ext
  simp only [coe_tripleClass, toMul_add, Subgroup.coe_mul, e]
  exact thirdMk_commutator_mul (commutator_mem_one x y) (commutator_mem_one x y') hk

/-- Additivity in the third entry. -/
theorem tripleClass_mul_right (x y z z' : FreeGroup (Fin g ⊕ Fin g)) :
    tripleClass x y (z * z') = tripleClass x y z + tripleClass x y z' := by
  apply Additive.toMul.injective
  apply Subtype.ext
  simp only [coe_tripleClass, toMul_add, Subgroup.coe_mul]
  exact Group.LowerCentralGraded.mk_commutator_mul_right (i := 1) (j := 0)
    (commutator_mem_one x y) (Subgroup.mem_top z) (Subgroup.mem_top z')

/-- Antisymmetry in the first two entries. -/
theorem tripleClass_swap (x y z : FreeGroup (Fin g ⊕ Fin g)) :
    tripleClass y x z = -tripleClass x y z := by
  have h := thirdMk_commutator_mul (z := z) (commutator_mem_one x y) (commutator_mem_one y x)
    (one_mem _)
  rw [← commutatorElement_inv x y, mul_inv_cancel, one_mul, commutatorElement_one_left, map_one,
    commutatorElement_inv] at h
  refine eq_neg_of_add_eq_zero_right (Additive.toMul.injective (Subtype.ext ?_))
  simpa using h.symm

/-- The Jacobi identity. -/
theorem tripleClass_jacobi (x y z : FreeGroup (Fin g ⊕ Fin g)) :
    tripleClass x y z + tripleClass y z x + tripleClass z x y = 0 := by
  apply Additive.toMul.injective
  apply Subtype.ext
  simp only [coe_tripleClass, toMul_add, Subgroup.coe_mul, toMul_zero, Subgroup.coe_one]
  rw [← map_mul, ← map_mul]
  exact (QuotientGroup.eq_one_iff _).2 (Group.LowerCentralGraded.mk_hallWitt (i := 0) (j := 0)
    (l := 0) (Subgroup.mem_top x) (Subgroup.mem_top y) (Subgroup.mem_top z))

/-- The value of a triple tensor. -/
def bracketValue :
    ((Fin g ⊕ Fin g) → (Fin g ⊕ Fin g) → (Fin g ⊕ Fin g) → ℤ) →+ ThirdValues g where
  toFun T := ∑ a, ∑ b, ∑ c, T a b c •
    tripleClass (FreeGroup.of a) (FreeGroup.of b) (FreeGroup.of c)
  map_zero' := by simp only [Pi.zero_apply, zero_zsmul, Finset.sum_const_zero]
  map_add' T T' := by simp only [Pi.add_apply, add_zsmul, Finset.sum_add_distrib]

/-- The product of three vectors as a tensor. -/
def vecTensor (u v w : Vec g) : (Fin g ⊕ Fin g) → (Fin g ⊕ Fin g) → (Fin g ⊕ Fin g) → ℤ :=
  fun a b c => u a * v b * w c

/-- The bracket tensor `[[u, v], w]` in the tensor algebra. -/
def bracketTensor (u v w : Vec g) : (Fin g ⊕ Fin g) → (Fin g ⊕ Fin g) → (Fin g ⊕ Fin g) → ℤ :=
  vecTensor u v w - vecTensor v u w - vecTensor w u v + vecTensor w v u

/-- **The class of a triple commutator in the classes of its entries.** -/
theorem tripleClass_eq (x y z : FreeGroup (Fin g ⊕ Fin g)) :
    tripleClass x y z = bracketValue (vecTensor (cl x) (cl y) (cl z)) := by
  rw [eq_sum_of_additive (fun x => tripleClass x y z) (fun a b => tripleClass_mul_left a b y z) x]
  simp only [bracketValue, vecTensor, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [eq_sum_of_additive (fun y => tripleClass (FreeGroup.of a) y z)
    (fun b b' => tripleClass_mul_middle _ b b' z) y, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [eq_sum_of_additive (fun z => tripleClass (FreeGroup.of a) (FreeGroup.of b) z)
    (fun c c' => tripleClass_mul_right _ _ c c') z, Finset.smul_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun c _ => by rw [smul_smul, smul_smul, mul_assoc]

/-- Every vector is a class. -/
theorem exists_cl_eq (v : Vec g) : ∃ x, cl x = v := by
  let V : AddSubgroup (Vec g) :=
    { carrier := Set.range cl
      zero_mem' := ⟨1, cl_one⟩
      add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x * y, cl_mul x y⟩
      neg_mem' := by rintro _ ⟨x, rfl⟩; exact ⟨x⁻¹, cl_inv x⟩ }
  rw [pi_eq_sum_univ' v]
  exact (sum_mem fun a _ => zsmul_mem (show Pi.single a 1 ∈ V from ⟨_, cl_of a⟩) _ :
    ∑ a, v a • Pi.single a (1 : ℤ) ∈ V)

/-- **Three times a bracket is the value of its tensor.** -/
theorem bracketValue_bracketTensor (u v w : Vec g) :
    bracketValue (bracketTensor u v w) = (3 : ℤ) • bracketValue (vecTensor u v w) := by
  obtain ⟨x, rfl⟩ := exists_cl_eq u
  obtain ⟨y, rfl⟩ := exists_cl_eq v
  obtain ⟨z, rfl⟩ := exists_cl_eq w
  simp only [bracketTensor, map_add, map_sub, ← tripleClass_eq]
  have h := tripleClass_jacobi x y z
  rw [tripleClass_swap x y z, tripleClass_swap y z x]
  linear_combination (norm := module) -h

/-- The bracket of two vectors with the third, additive in the latter. -/
def bracketHom (u v : Vec g) : Vec g →+ ThirdValues g :=
  bracketValue.comp
    { toFun := vecTensor u v
      map_zero' := by funext a b c; simp [vecTensor]
      map_add' := fun w w' => by funext a b c; simp [vecTensor, mul_add] }

/-- The value of that map. -/
theorem bracketHom_apply (u v w : Vec g) :
    bracketHom u v w = bracketValue (vecTensor u v w) := rfl

/-- The projection on the plane of two vectors. -/
def planeProj (u w : Vec g) : Vec g →+ Vec g where
  toFun v := omega v w • u - omega v u • w
  map_zero' := by simp
  map_add' v v' := by simp only [map_add, LinearMap.add_apply, add_smul]; abel

/-- The displacement of the twist of a plane. -/
def planeHom (u w : Vec g) : Vec g →+ ThirdValues g := (bracketHom u w).comp (planeProj u w)

/-- The automorphism is trivial on the classes and moves each word by the value of `δ` at its
class, modulo the fourth term of the lower central series. -/
def HasThirdDisplacement (α : Aut g) (δ : Vec g →+ ThirdValues g) : Prop :=
  ∀ x, cl (α x) = cl x ∧ thirdMk (α x) = (δ (cl x)).toMul * thirdMk x

/-- A central value commutes with the quotient. -/
theorem coe_values_comm (v : ThirdValues g) (q : ThirdQuotient g) :
    q * (v.toMul : ThirdQuotient g) = v.toMul * q :=
  Subgroup.mem_center_iff.1 v.toMul.2 q

/-- It is enough to look at the image of the generators under an automorphism. -/
theorem hasThirdDisplacement_of_forall {α : Aut g} {δ : Vec g →+ ThirdValues g} (q : Aut g)
    (h : ∀ a, cl (α (q (FreeGroup.of a))) = cl (q (FreeGroup.of a)) ∧
      thirdMk (α (q (FreeGroup.of a))) =
        (δ (cl (q (FreeGroup.of a)))).toMul * thirdMk (q (FreeGroup.of a))) :
    HasThirdDisplacement α δ := by
  intro x
  obtain ⟨x, rfl⟩ := q.surjective x
  induction x using FreeGroup.induction_on with
  | C1 =>
    refine ⟨by simp, ?_⟩
    simp only [map_one, cl_one, map_zero]
    exact (one_mul (1 : ThirdQuotient g)).symm
  | of a => exact h a
  | inv_of a ha =>
    refine ⟨by simp [map_inv, ha.1], ?_⟩
    rw [map_inv, map_inv, map_inv, map_inv, ha.2, _root_.mul_inv_rev, cl_inv, map_neg, toMul_neg,
      Subgroup.coe_inv, ← Subgroup.mem_center_iff.1
      (inv_mem (δ (cl (q (FreeGroup.of a)))).toMul.2) (thirdMk (q (FreeGroup.of a)))⁻¹]
  | mul x y hx hy =>
    refine ⟨by simp [map_mul, hx.1, hy.1], ?_⟩
    rw [map_mul, map_mul, map_mul, map_mul, hx.2, hy.2, cl_mul, map_add, toMul_add,
      Subgroup.coe_mul]
    simp only [mul_assoc]
    rw [← mul_assoc (thirdMk (q x)), coe_values_comm, mul_assoc]

namespace HasThirdDisplacement

variable {α β : Aut g} {δ δ' : Vec g →+ ThirdValues g}

/-- The unit. -/
theorem one : HasThirdDisplacement (1 : Aut g) 0 := fun x =>
  ⟨rfl, (one_mul (thirdMk x)).symm⟩

/-- A product. -/
theorem mul (hα : HasThirdDisplacement α δ) (hβ : HasThirdDisplacement β δ') :
    HasThirdDisplacement (α * β) (δ + δ') := fun x => by
  refine ⟨((hα (β x)).1).trans (hβ x).1, ?_⟩
  rw [MulAut.mul_apply, (hα (β x)).2, (hβ x).1, (hβ x).2, AddMonoidHom.add_apply, toMul_add,
    Subgroup.coe_mul, mul_assoc]

/-- An inverse. -/
theorem inv (hα : HasThirdDisplacement α δ) : HasThirdDisplacement α⁻¹ (-δ) := fun x => by
  obtain ⟨h1, h2⟩ := hα (α⁻¹ x)
  rw [MulAut.apply_inv_self] at h1 h2
  refine ⟨h1.symm, ?_⟩
  rw [h2, ← h1, AddMonoidHom.neg_apply, toMul_neg, Subgroup.coe_inv, inv_mul_cancel_left]

/-- A power. -/
theorem zpow (hα : HasThirdDisplacement α δ) (n : ℤ) :
    HasThirdDisplacement (α ^ n) (n • δ) := by
  induction n using Int.induction_on with
  | zero => simpa using one
  | succ n ih => rw [_root_.zpow_add_one, add_zsmul, one_zsmul]; exact ih.mul hα
  | pred n ih => rw [_root_.zpow_sub_one, sub_zsmul, one_zsmul]; exact ih.mul hα.inv

/-- A product of a list. -/
theorem list_prod {ι : Type*} (a : ι → Aut g) (d : ι → Vec g →+ ThirdValues g)
    (h : ∀ i, HasThirdDisplacement (a i) (d i)) :
    ∀ l : List ι, HasThirdDisplacement (l.map a).prod (l.map d).sum
  | [] => one
  | i :: l => by
    rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons]
    exact (h i).mul (list_prod a d h l)

/-- Trivial displacement is triviality on the quotient. -/
theorem mul_inv_mem (hα : HasThirdDisplacement α 0) (x : FreeGroup (Fin g ⊕ Fin g)) :
    α x * x⁻¹ ∈ (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 3 := by
  refine (QuotientGroup.eq_one_iff _).1 ?_
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
  exact mul_inv_eq_one.2 ((hα x).2.trans (one_mul _))

end HasThirdDisplacement

/-- A conjugation by a commutator moves a word by a triple commutator. -/
theorem thirdMk_conj (x y z : FreeGroup (Fin g ⊕ Fin g)) :
    cl (⁅x, y⁆ * z * ⁅x, y⁆⁻¹) = cl z ∧ thirdMk (⁅x, y⁆ * z * ⁅x, y⁆⁻¹) =
      (bracketValue (vecTensor (cl x) (cl y) (cl z))).toMul * thirdMk z := by
  refine ⟨by simp, ?_⟩
  rw [← tripleClass_eq, coe_tripleClass, ← map_mul]
  congr 1
  simp only [commutatorElement_def]
  group

/-- **The displacement of a conjugate of the twist of a single handle.** -/
theorem hasThirdDisplacement_conj_blockTwist (q : wordStabilizer g) (i : Fin g) :
    HasThirdDisplacement
      ((q * blockTwist (i : ℕ) 1 i.2 * q⁻¹ : wordStabilizer g) : Aut g)
      (planeHom (classMatrix (q : Aut g) *ᵥ Pi.single (.inl i) 1)
        (classMatrix (q : Aut g) *ᵥ Pi.single (.inr i) 1)) := by
  refine hasThirdDisplacement_of_forall (q : Aut g) fun a => ?_
  have e : ((q * blockTwist (i : ℕ) 1 i.2 * q⁻¹ : wordStabilizer g) : Aut g)
      ((q : Aut g) (FreeGroup.of a)) =
      (q : Aut g) (blockTwistAut g (i : ℕ) 1 (FreeGroup.of a)) := by
    simp [blockTwist, MulAut.mul_apply]
  rw [e, blockTwistAut_of, blockImages]
  by_cases ha : (i : ℕ) ≤ handle a ∧ handle a < i + 1
  · have hai : handle a = (i : ℕ) := by omega
    have hw : blockWord g (i : ℕ) 1 = ⁅genA i, genB i⁆ := by simp [handleWord]
    rw [if_pos ha, map_mul, map_mul, map_inv, hw, map_commutatorElement]
    obtain ⟨h1, h2⟩ := thirdMk_conj ((q : Aut g) (genA i)) ((q : Aut g) (genB i))
      ((q : Aut g) (FreeGroup.of a))
    refine ⟨h1, h2.trans ?_⟩
    simp only [planeHom, AddMonoidHom.comp_apply, bracketHom_apply, planeProj, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, cl_apply, cl_of, omega_mulVec]
    rcases a with j | j <;> obtain rfl : j = i := Fin.ext hai <;> simp
  · rw [if_neg ha]
    refine ⟨rfl, ?_⟩
    simp only [planeHom, AddMonoidHom.comp_apply, bracketHom_apply, planeProj, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, cl_apply, cl_of, omega_mulVec]
    have hne : ∀ j : Fin g, (a = .inl j ∨ a = .inr j) → j ≠ i := by
      rintro j hj rfl
      rcases hj with rfl | rfl <;> simp [handle] at ha
    rcases a with j | j
    · have := hne j (Or.inl rfl)
      simp [Ne.symm this, ← bracketHom_apply]
      exact (one_mul _).symm
    · have := hne j (Or.inr rfl)
      simp [Ne.symm this, ← bracketHom_apply]
      exact (one_mul _).symm

end FiniteTypeFoundations.MoritaCore
