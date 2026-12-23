import Canon.Bridge.Proofs.DrinfeldCategory.GroupMatch
import Canon.Bridge.Proofs.QuantumGroup.Hadic.Basic
import Canon.Lemmas.LinearAlgebraicGroup.SplitDatum
import Canon.Other.Proofs.Lemmas.Algebra.Lie.Serre.Lift
import Canon.Other.Proofs.QuantumGroup.NormalisedForm

/-!
# The root datum of a reductive group with a normalised form

For a reductive group with a maximal torus, a normalised invariant form and a base of the roots,
the Cartan integers and the square lengths of the simple roots give a Cartan datum of finite type,
the character lattice is the lattice of a root datum, the Chevalley generators give the
homomorphism of Serre's Lie algebra, and the form on the lattice is normalised.

## Main results

* `Bridge.FormalRep.exists_groupMatch`
-/

noncomputable section

open LinearAlgebraicGroup Lie.SplitReductive Finset

open scoped Matrix.Norms.L2Operator TensorProduct Topology

namespace Bridge.FormalRep

open Canon.SerreAlgebra (genE genF genH IsSerreFamily)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : Type} [Fintype n] [DecidableEq n] {G T : Subgroup (GL n ℂ)}
  {κ : LinearMap.BilinForm ℂ (lieAlgebra G)} {ι : Type} [Fintype ι] [DecidableEq ι]
  {α : ι → Module.Dual ℂ (lieSubalgebra G T)}
  {S : IsDatum (lieSubalgebra G T) κ (definingHom G)} (C : Chevalley S α) {P : GL n ℂ}
  (W : C.IsWeightFamily (torusWeight G T P))
  (hn : (lieSubalgebra G T).IsLongRootNormalized κ)

/-- The smallest Gram entry of the component of a simple root, that of a long root. -/
def longGram (i : ι) : ℤ :=
  Chevalley.gram W (C.exists_length_eq_two W hn i).choose (C.exists_length_eq_two W hn i).choose

omit [DecidableEq ι] in
/-- Simple roots that are linked have long roots of the same Gram entry. -/
theorem longGram_eq {i j : ι} (h : C.cartan i j ≠ 0) : longGram C W hn i = longGram C W hn j := by
  obtain ⟨hi, himin, -⟩ := (C.exists_length_eq_two W hn i).choose_spec
  obtain ⟨hj, hjmin, -⟩ := (C.exists_length_eq_two W hn j).choose_spec
  have hij : C.Linked i j := Relation.ReflTransGen.single h
  exact le_antisymm (himin _ (hij.trans hj)) (hjmin _ ((Chevalley.Linked.symm C hij).trans hi))

omit [DecidableEq ι] in
/-- The long Gram entry is positive. -/
theorem longGram_pos (i : ι) : 0 < longGram C W hn i :=
  Chevalley.gram_self_pos W _

omit [DecidableEq ι] in
/-- The square length of a simple root times its Gram entry is twice the long Gram entry. -/
theorem length_mul_gram_eq (i : ι) :
    (lieSubalgebra G T).dualForm κ (α i) (α i) * (Chevalley.gram W i i : ℂ) =
      2 * (longGram C W hn i : ℂ) := by
  obtain ⟨hl, -, h2⟩ := (C.exists_length_eq_two W hn i).choose_spec
  have hlen : ∀ b, C.Linked i b → (lieSubalgebra G T).dualForm κ (α i) (α i) *
      (Chevalley.gram W i i : ℂ) =
      (lieSubalgebra G T).dualForm κ (α b) (α b) * (Chevalley.gram W b b : ℂ) := fun b hb => by
    induction hb with
    | refl => rfl
    | tail _ hbc ih => exact ih.trans (Chevalley.length_mul_gram W hbc)
  rw [hlen _ hl, h2]
  rfl

/-- The symmetriser of the Cartan datum, as an integer. -/
def datumWeight (i : ι) : ℤ :=
  longGram C W hn i * Chevalley.symmetriser W i

/-- The symmetrised Cartan matrix is symmetric. -/
theorem datumWeight_mul_cartan (i j : ι) :
    datumWeight C W hn i * C.cartan i j = datumWeight C W hn j * C.cartan j i := by
  by_cases h : C.cartan i j = 0
  · rw [h, C.cartan_eq_zero_symm h, mul_zero, mul_zero]
  · rw [datumWeight, datumWeight, longGram_eq C W hn h, mul_assoc, mul_assoc,
      Chevalley.symmetriser_mul_cartan W]

/-- The symmetriser is positive. -/
theorem datumWeight_pos (i : ι) : 0 < datumWeight C W hn i :=
  mul_pos (longGram_pos C W hn i) (Chevalley.symmetriser_pos W i)

/-- The common symmetriser of the long roots. -/
def longWeight : ℕ :=
  (∏ l, Chevalley.gram W l l).toNat

/-- The Cartan datum of the base, with symmetrisers half the square lengths up to a factor. -/
def cartanDatum : Canon.CartanDatum ι where
  a i j := C.cartan i j
  d i := (datumWeight C W hn i).toNat
  d_pos i := Int.lt_toNat.2 (by exact_mod_cast datumWeight_pos C W hn i)
  a_self := C.cartan_self
  a_nonpos _ _ h := C.cartan_nonpos h
  symmetrizable i j := by
    rw [Int.toNat_of_nonneg (datumWeight_pos C W hn i).le,
      Int.toNat_of_nonneg (datumWeight_pos C W hn j).le]
    exact datumWeight_mul_cartan C W hn i j

/-- The symmetriser as a number. -/
theorem cast_d (i : ι) : ((cartanDatum C W hn).d i : ℤ) = datumWeight C W hn i :=
  Int.toNat_of_nonneg (datumWeight_pos C W hn i).le

omit [DecidableEq ι] in
/-- The common symmetriser as a number. -/
theorem cast_longWeight : (longWeight C W : ℤ) = ∏ l, Chevalley.gram W l l :=
  Int.toNat_of_nonneg (Finset.prod_pos fun l _ => Chevalley.gram_self_pos W l).le

/-- **The symmetriser is half the square length times the common symmetriser.** -/
theorem d_eq_length (i : ι) : ((cartanDatum C W hn).d i : ℂ) =
    (longWeight C W : ℂ) * ((lieSubalgebra G T).dualForm κ (α i) (α i) / 2) := by
  have hd : ((cartanDatum C W hn).d i : ℂ) = (datumWeight C W hn i : ℂ) := by
    exact_mod_cast cast_d C W hn i
  have hL : (longWeight C W : ℂ) =
      (Chevalley.symmetriser W i : ℂ) * (Chevalley.gram W i i : ℂ) := by
    have h := (cast_longWeight C W).trans (Chevalley.symmetriser_mul_gram W i).symm
    exact_mod_cast h
  rw [hd, hL, datumWeight, Int.cast_mul]
  linear_combination (-(Chevalley.symmetriser W i : ℂ) / 2) * length_mul_gram_eq C W hn i

/-- **The Cartan datum is of finite type.** -/
theorem isFiniteType_cartanDatum : (cartanDatum C W hn).IsFiniteType := by
  refine ⟨inferInstance, fun x hx => ?_⟩
  have e : (cartanDatum C W hn).form x x =
      ∑ i, ∑ j, longGram C W hn i * Chevalley.symmetriser W i * C.cartan i j * (x i * x j) := by
    conv_lhs => rw [← Finsupp.univ_sum_single x]
    simp only [map_sum, LinearMap.sum_apply, Canon.CartanDatum.form_single]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Canon.CartanDatum.dot, cast_d]
    simp only [datumWeight, cartanDatum]
    ring
  rw [e]
  exact Chevalley.posDef_mul W (longGram_pos C W hn) (fun i j h => longGram_eq C W hn h)
    fun h => hx (Finsupp.ext fun i => congrFun h i)

/-- The Chevalley generators are a Serre family. -/
theorem isSerreFamily : IsSerreFamily (Matrix.of (cartanDatum C W hn).a) (lieAlgebra G)
    (fun i => (C.h i : lieAlgebra G)) C.e C.f where
  lie_H_H i j := S.abelian (C.h i) (C.h j)
  lie_E_F_self i := (C.triple i).lie_e_f
  lie_E_F_ne _ _ hij := C.lie_e_f_ne hij
  lie_H_E i j := by
    rw [C.lie_h i (C.e_mem j), C.apply_h, Int.cast_smul_eq_zsmul]
    rfl
  lie_H_F i j := by
    rw [C.lie_h i (C.f_mem j), LinearMap.neg_apply, C.apply_h, neg_smul, Int.cast_smul_eq_zsmul]
    rfl
  serre_E i j := by
    rcases eq_or_ne i j with rfl | hij
    · rw [lie_self]
      exact Function.iterate_fixed (lie_zero _) _
    have h := C.serre_e hij
    have hn' := C.cartan_nonpos hij
    rw [show (1 - C.cartan i j).toNat = (-C.cartan i j).toNat + 1 by omega, pow_succ,
      Module.End.mul_apply, Module.End.pow_apply] at h
    exact h
  serre_F i j := by
    rcases eq_or_ne i j with rfl | hij
    · rw [lie_self]
      exact Function.iterate_fixed (lie_zero _) _
    have h := C.serre_f hij
    have hn' := C.cartan_nonpos hij
    rw [show (1 - C.cartan i j).toNat = (-C.cartan i j).toNat + 1 by omega, pow_succ,
      Module.End.mul_apply, Module.End.pow_apply] at h
    exact h

variable (hP : ∀ t ∈ T, ((P * t * P⁻¹ : GL n ℂ) : Matrix n n ℂ).IsDiag)
  (hT : IsClosed[zariskiTopology n ℂ] (T : Set (GL n ℂ)))

omit [DecidableEq ι] in
include hP hT in
/-- A character takes an integer value on a coroot. -/
theorem exists_int_apply_h_of_mem {l : Module.Dual ℂ (lieSubalgebra G T)}
    (hl : l ∈ characterLattice G T) (i : ι) : ∃ k : ℤ, l (C.h i) = k := by
  obtain ⟨k, rfl⟩ := exists_eq_sum_torusWeight G hP hT hl
  choose v hv using fun a => (isWeightFamily_torusWeight hP hT C).integral a i
  exact ⟨∑ a, k a * v a, by simp [LinearMap.sum_apply, ← hv]⟩

/-- The coroot on the character lattice. -/
def latticeCoroot (i : ι) : characterLattice G T →ₗ[ℤ] ℤ :=
  AddMonoidHom.toIntLinearMap
    (AddMonoidHom.mk' (fun l => (exists_int_apply_h_of_mem C hP hT l.2 i).choose) fun l l' => by
      apply Int.cast_injective (α := ℂ)
      rw [Int.cast_add, ← (exists_int_apply_h_of_mem C hP hT (l + l').2 i).choose_spec,
        ← (exists_int_apply_h_of_mem C hP hT l.2 i).choose_spec,
        ← (exists_int_apply_h_of_mem C hP hT l'.2 i).choose_spec]
      rfl)

omit [DecidableEq ι] in
/-- The value of a character on a coroot. -/
theorem apply_h_lattice (l : characterLattice G T) (i : ι) :
    (l : Module.Dual ℂ (lieSubalgebra G T)) (C.h i) = (latticeCoroot C hP hT i l : ℂ) :=
  (exists_int_apply_h_of_mem C hP hT l.2 i).choose_spec

/-- The root datum on the character lattice. -/
def rootDatum : Canon.RootDatum (cartanDatum C W hn) (characterLattice G T) where
  root i := ⟨α i, root_mem_characterLattice hP hT (C.e_mem i) (C.e_ne_zero i)⟩
  coroot := latticeCoroot C hP hT
  coroot_root i j := by
    apply Int.cast_injective (α := ℂ)
    rw [← apply_h_lattice C hP hT]
    exact C.apply_h i j

omit [Fintype n] [DecidableEq n] in
/-- The form on the lattice, as the restriction of a bilinear form. -/
def latticeForm {M : Type*} [AddCommGroup M] [Module ℂ M] (Λ : AddSubgroup M)
    (B : LinearMap.BilinForm ℂ M) : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℂ :=
  LinearMap.mk₂ ℤ (fun l m => B (l : M) (m : M))
    (fun l l' m => by simp) (fun c l m => by simp [map_zsmul])
    (fun l m m' => by simp) (fun c l m => by simp [map_zsmul])

omit [Fintype n] [DecidableEq n] in
/-- A form that pairs a vector `r` with every vector through a functional is invariant under the
reflection in `r`. -/
theorem apply_reflection_eq {Y : Type*} [AddCommGroup Y] (B : Y →ₗ[ℤ] Y →ₗ[ℤ] ℂ) {r : Y}
    {c : Y →ₗ[ℤ] ℤ} (hsymm : ∀ y, B y r = B r y) {L d : ℂ} (hL : L ≠ 0)
    (h : ∀ y, L * B r y = d * (c y : ℂ)) (hr : c r = 2) (x m : Y) :
    B (x - c x • r) (m - c m • r) = B x m := by
  simp only [map_sub, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply, hsymm, zsmul_eq_mul]
  have h3 := h r
  rw [hr] at h3
  push_cast at h3
  refine mul_left_cancel₀ hL ?_
  linear_combination (-(c m : ℂ)) * h x - (c x : ℂ) * h m + (c x : ℂ) * (c m : ℂ) * h3

section Pieces

include hP hT

omit [DecidableEq ι] in
/-- A simple root pairs with a character by half its square length times the coroot. -/
theorem dualForm_root_lattice (i : ι) (l : characterLattice G T) :
    (lieSubalgebra G T).dualForm κ (α i) (l : Module.Dual ℂ (lieSubalgebra G T)) =
      (lieSubalgebra G T).dualForm κ (α i) (α i) / 2 * (latticeCoroot C hP hT i l : ℂ) := by
  rw [← apply_h_lattice C hP hT, C.apply_h_eq, S.dualForm_comm (α i) _]
  field_simp [C.length_ne_zero i]

omit [DecidableEq ι] hP hT in
/-- The common symmetriser is not zero. -/
theorem longWeight_ne_zero : (longWeight C W : ℂ) ≠ 0 := by
  have h : (0 : ℤ) < ∏ l, Chevalley.gram W l l :=
    Finset.prod_pos fun l _ => Chevalley.gram_self_pos W l
  rw [← cast_longWeight C W] at h
  exact_mod_cast h.ne'

/-- The form on the lattice pairs a root with a character by the symmetrised coroot. -/
theorem longWeight_mul_form (i : ι) (l : characterLattice G T) :
    (longWeight C W : ℂ) * latticeForm (characterLattice G T) ((lieSubalgebra G T).dualForm κ)
        ((rootDatum C W hn hP hT).root i) l =
      ((cartanDatum C W hn).d i : ℂ) * ((rootDatum C W hn hP hT).coroot i l : ℂ) := by
  change (longWeight C W : ℂ) * (lieSubalgebra G T).dualForm κ (α i) _ =
    _ * (latticeCoroot C hP hT i l : ℂ)
  rw [dualForm_root_lattice C hP hT, d_eq_length C W hn]
  ring

/-- The reflections preserve the form on the lattice. -/
theorem latticeForm_reflection (i : ι) (l m : characterLattice G T) :
    latticeForm (characterLattice G T) ((lieSubalgebra G T).dualForm κ)
        ((rootDatum C W hn hP hT).reflection i l) ((rootDatum C W hn hP hT).reflection i m) =
      latticeForm (characterLattice G T) ((lieSubalgebra G T).dualForm κ) l m := by
  rw [Canon.RootDatum.reflection_apply, Canon.RootDatum.reflection_apply]
  refine apply_reflection_eq _ (fun y => S.dualForm_comm _ _) (longWeight_ne_zero C W)
    (longWeight_mul_form C W hn hP hT i) ?_ l m
  rw [(rootDatum C W hn hP hT).coroot_root, (cartanDatum C W hn).a_self]

omit [DecidableEq ι] [Fintype ι] in
include S in
/-- The form on the lattice is nondegenerate. -/
theorem latticeForm_injective (hTG : T ≤ G) : Function.Injective
    ((latticeForm (characterLattice G T) ((lieSubalgebra G T).dualForm κ)).liftBaseChange ℂ) := by
  set F := ((characterLattice G T).subtype.toIntLinearMap.liftBaseChange ℂ :
    ℂ ⊗[ℤ] characterLattice G T →ₗ[ℂ] Module.Dual ℂ (lieSubalgebra G T))
  set B := latticeForm (characterLattice G T) ((lieSubalgebra G T).dualForm κ) with hBdef
  have hval : ∀ z m, B.liftBaseChange ℂ z m =
      (lieSubalgebra G T).dualForm κ (F z) (m : Module.Dual ℂ _) := fun z m => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul c l => simp [F, hBdef, latticeForm]
    | add a b ha hb => simp [map_add, ha, hb]
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  refine injective_characterLattice_baseChange G hP hT hTG (?_ : F z = F 0)
  rw [map_zero]
  have hzero : ∀ l, (lieSubalgebra G T).dualForm κ (F z) l = 0 := fun l => by
    have hl : l ∈ Submodule.span ℂ (characterLattice G T : Set _) := by
      rw [span_characterLattice G hP hT]; trivial
    induction hl using Submodule.span_induction with
    | mem m hm =>
      rw [← hval z ⟨m, hm⟩, hz]
      rfl
    | zero => exact map_zero _
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | smul c a _ ha => rw [map_smul, ha, smul_zero]
  refine LinearMap.ext fun x => ?_
  have h := hzero ((κ.compl₁₂ ((lieSubalgebra G T).incl : lieSubalgebra G T →ₗ[ℂ] lieAlgebra G)
    ((lieSubalgebra G T).incl : lieSubalgebra G T →ₗ[ℂ] lieAlgebra G)) x)
  rw [S.dualForm_eq] at h
  exact (congrArg (F z)
    ((LinearEquiv.ofBijective _ S.bijective_restrict).symm_apply_apply x)).symm.trans h

/-- The form on the lattice is normalised. -/
theorem isNormalisedForm (hTG : T ≤ G) :
    (rootDatum C W hn hP hT).IsNormalisedForm (longWeight C W)
      (latticeForm (characterLattice G T) ((lieSubalgebra G T).dualForm κ)) := by
  refine ⟨fun l m => S.dualForm_comm _ _, latticeForm_injective (S := S) hP hT hTG, fun i => ?_,
    fun i => ?_, longWeight_mul_form C W hn hP hT⟩
  · have hle : Chevalley.symmetriser W i * longGram C W hn i ≤
        Chevalley.symmetriser W i * Chevalley.gram W i i := by
      refine mul_le_mul_of_nonneg_left ?_ (Chevalley.symmetriser_pos W i).le
      exact (C.exists_length_eq_two W hn i).choose_spec.2.1 i Relation.ReflTransGen.refl
    rw [Chevalley.symmetriser_mul_gram, ← cast_longWeight C W] at hle
    have := cast_d C W hn i
    rw [datumWeight, mul_comm] at this
    omega
  · obtain ⟨hl, -, h2⟩ := (C.exists_length_eq_two W hn i).choose_spec
    refine ⟨_, hl, ?_⟩
    have hd := d_eq_length C W hn (C.exists_length_eq_two W hn i).choose
    rw [h2, div_self (two_ne_zero' ℂ), mul_one] at hd
    exact_mod_cast hd

/-- The root datum and the form match the parameters of the quantum group. -/
theorem isRootMatch : Bridge.HadicWeight.IsRootMatch (characterLattice G T)
    ((lieSubalgebra G T).dualForm κ) α (rootDatum C W hn hP hT)
    (characterLattice G T).subtype ((longWeight C W : ℂ)⁻¹) (Equiv.refl ι) where
  injective := Subtype.val_injective
  range_eq := AddSubgroup.range_subtype _
  map_root _ := rfl
  pairing_root i l := by
    change ((lieSubalgebra G T).dualForm κ (l : Module.Dual ℂ (lieSubalgebra G T)) (α i) +
      (lieSubalgebra G T).dualForm κ (α i) (l : Module.Dual ℂ (lieSubalgebra G T))) / 2 =
      _ * _ * (latticeCoroot C hP hT i l : ℂ)
    rw [S.dualForm_comm (l : Module.Dual ℂ _) (α i), dualForm_root_lattice C hP hT,
      d_eq_length C W hn]
    field_simp [longWeight_ne_zero C W]
    ring
  ne_zero := inv_ne_zero (longWeight_ne_zero C W)

/-- The root datum matches the group. -/
theorem isGroupMatch (hTG : T ≤ G) (hnd : κ.Nondegenerate) (hsym : κ.IsSymm)
    (hinv : κ.lieInvariant (lieAlgebra G)) :
    IsGroupMatch G T κ (rootDatum C W hn hP hT)
      (latticeForm (characterLattice G T) ((lieSubalgebra G T).dualForm κ))
      (characterLattice G T).subtype
      (Canon.SerreAlgebra.lift (k := ℂ) (isSerreFamily C W hn)) := by
  have hΨ := Canon.SerreAlgebra.lift_gen (k := ℂ) (isSerreFamily C W hn)
  refine
    { reductive := ⟨isFiniteType_cartanDatum C W hn, free_characterLattice G hP hT,
        finite_characterLattice G hP hT⟩
      injective := Subtype.val_injective
      span_range := ?_
      genH_mem := fun i => by rw [(hΨ i).1]; exact (C.h i).2
      apply_genH := fun i l => ?_
      lie_genE := fun i x => ?_
      lie_genF := fun i x => ?_
      abelian := S.abelian
      exists_add := fun A => ?_
      bijective := ?_
      bijective_torus := S.bijective_restrict
      symm := hsym
      invariant := hinv
      form := fun _ _ => rfl
      form_reflection := latticeForm_reflection C W hn hP hT
      form_injective := latticeForm_injective (S := S) hP hT hTG }
  · rw [show Set.range (characterLattice G T).subtype =
      (characterLattice G T : Set (Module.Dual ℂ (lieSubalgebra G T))) from Subtype.range_coe]
    exact span_characterLattice G hP hT
  · refine Eq.trans ?_ (apply_h_lattice C hP hT l i)
    exact congrArg (l : Module.Dual ℂ (lieSubalgebra G T)) (Subtype.ext (hΨ i).1)
  · rw [(hΨ i).2.1]
    exact mem_rootVectors.1 (C.e_mem i) x
  · rw [(hΨ i).2.2, mem_rootVectors.1 (C.f_mem i) x, LinearMap.neg_apply, neg_smul]
    rfl
  · obtain ⟨b, hb, h, rfl⟩ := C.exists_add_eq W A
    have hle : LieSubalgebra.lieSpan ℂ (lieAlgebra G) (Set.range C.e ∪ Set.range C.f) ≤
        (Canon.SerreAlgebra.lift (k := ℂ) (isSerreFamily C W hn)).range :=
      LieSubalgebra.lieSpan_le.2 <| by
        rintro u (⟨i, rfl⟩ | ⟨i, rfl⟩)
        exacts [⟨_, (hΨ i).2.1⟩, ⟨_, (hΨ i).2.2⟩]
    obtain ⟨a, ha⟩ := hle hb
    exact ⟨a, h, by rw [← ha]; rfl⟩
  · have hi : Function.Injective κ :=
      (injective_iff_map_eq_zero κ).2 fun x hx => hnd.1 x fun y => by simp [hx]
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).1 hi⟩

end Pieces

omit hn hP hT W C S in
/-- **A reductive group with a normalised form and a base of its roots has a reductive root datum
on its character lattice, matched with the group, with a normalised form.** -/
theorem exists_groupMatch (hG : IsReductive G) (hT' : IsMaximalTorus G T) (hnd : κ.Nondegenerate)
    (hsym : κ.IsSymm) (hinv : κ.lieInvariant (lieAlgebra G))
    (hnorm : (lieSubalgebra G T).IsLongRootNormalized κ)
    (hα : (lieSubalgebra G T).IsRootBase α) :
    ∃ (D : Canon.CartanDatum ι) (R : Canon.RootDatum D (characterLattice G T)) (L : ℕ)
      (B : characterLattice G T →ₗ[ℤ] characterLattice G T →ₗ[ℤ] ℂ)
      (Ψ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra G),
      IsGroupMatch G T κ R B (characterLattice G T).subtype Ψ ∧ R.IsNormalisedForm L B ∧
        Bridge.HadicWeight.IsRootMatch (characterLattice G T)
          ((lieSubalgebra G T).dualForm κ) α R (characterLattice G T).subtype ((L : ℂ)⁻¹)
          (Equiv.refl ι) := by
  obtain ⟨P, hP⟩ := hT'.1.2.2
  have hT := hT'.1.1
  obtain ⟨C⟩ := nonempty_chevalley (hT'.isDatum hG hnd hsym hinv) hα
  have W := isWeightFamily_torusWeight hP hT C
  exact ⟨_, _, _, _, _, isGroupMatch C W hnorm hP hT hT'.2.1 hnd hsym hinv,
    isNormalisedForm C W hnorm hP hT hT'.2.1, isRootMatch C W hnorm hP hT⟩

end Bridge.FormalRep

end
