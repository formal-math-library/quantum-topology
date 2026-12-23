import Canon.Bridge.Proofs.DrinfeldCategory.RootDatum
import Canon.Lie.StandardRMatrix
import Canon.QuantumGroup.HadicWeightRep

/-!
# The root datum of a reductive group with an arbitrary invariant form

A connected reductive group with a maximal torus, any nondegenerate invariant symmetric form `κ`
on its Lie algebra, a base of the roots and Chevalley generators for it give a root datum of
finite type on the character lattice whose homomorphism of Serre's Lie algebra has the given
generators as values. Halved, the form of `κ` on the dual of the Cartan subalgebra is that of an
h-adic quantum group.

No normalisation of the lengths of the roots is asked: the symmetriser of the Cartan datum is the
integral one of the Gram matrix of the coroots, and the scalings of the quantum group are the
square lengths themselves.

## Main definitions

* `Bridge.FockRosly.cartanDatum`: the Cartan datum of finite type of a base.
* `Bridge.FockRosly.rootDatum`: the root datum on the character lattice.

## Main results

* `Bridge.FockRosly.exists_chevalley`: given Chevalley generators are those of a Chevalley system.
* `Bridge.FockRosly.isCartanForm_dualForm_two_smul`: the form of the quantum group.
* `Bridge.FockRosly.exists_setup`: the datum, matched with the group and with the quantum group.
-/

noncomputable section

open LinearAlgebraicGroup Lie.SplitReductive Finset QuantumGroup

open scoped Matrix.Norms.L2Operator TensorProduct Topology

namespace Bridge.FockRosly

open Canon.SerreAlgebra (genE genF genH IsSerreFamily)
open Bridge.FormalRep (latticeCoroot latticeForm)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : Type} [Fintype n] [DecidableEq n] {G T : Subgroup (GL n ℂ)}
  {κ : LinearMap.BilinForm ℂ (lieAlgebra G)} {ι : Type} [Fintype ι] [DecidableEq ι]
  {α : ι → Module.Dual ℂ (lieSubalgebra G T)}
  {S : IsDatum (lieSubalgebra G T) κ (definingHom G)}

omit [DecidableEq ι] in
/-- Chevalley generators of the simple roots are normalised by the form. -/
theorem exists_chevalley (S : IsDatum (lieSubalgebra G T) κ (definingHom G))
    (hα : (lieSubalgebra G T).IsRootBase α) {e f : ι → lieAlgebra G}
    (hef : (lieSubalgebra G T).IsChevalleyGenerators α e f) :
    ∃ C : Chevalley S α, C.e = e ∧ C.f = f := by
  have he : ∀ i, e i ∈ rootVectors (lieSubalgebra G T) (α i) := fun i =>
    mem_rootVectors.2 fun x => ((hef.2.1 i).2.2 x).1
  have hf : ∀ i, f i ∈ rootVectors (lieSubalgebra G T) (-α i) := fun i =>
    mem_rootVectors.2 fun x => by
      rw [((hef.2.1 i).2.2 x).2, LinearMap.neg_apply, neg_smul]
  have he0 : ∀ i, e i ≠ 0 := fun i h0 => (hef.2.1 i).2.1.h_ne_zero (by rw [h0, zero_lie])
  refine ⟨⟨hα, e, f, he, hf, he0, fun i => ?_⟩, rfl, rfl⟩
  have h2 := (hef.2.1 i).2.1.lie_h_e_nsmul
  rw [S.lie_eq (he i) (hf i), smul_lie, mem_rootVectors.1 (he i) (S.dualVec (α i)),
    ← S.dualForm_eq, smul_smul, ← Nat.cast_smul_eq_nsmul ℂ] at h2
  have h3 := smul_left_injective ℂ (he0 i) h2
  have hne : (lieSubalgebra G T).dualForm κ (α i) (α i) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h3
    exact two_ne_zero (by exact_mod_cast h3.symm)
  rw [eq_div_iff hne]
  exact_mod_cast h3

variable (C : Chevalley S α) {P : GL n ℂ} (W : C.IsWeightFamily (torusWeight G T P))

/-- The Cartan datum of a base, symmetrised by the Gram matrix of the coroots. -/
def cartanDatum : Canon.CartanDatum ι where
  a i j := C.cartan i j
  d i := (Chevalley.symmetriser W i).toNat
  d_pos i := Int.lt_toNat.2 (by exact_mod_cast Chevalley.symmetriser_pos W i)
  a_self := C.cartan_self
  a_nonpos _ _ h := C.cartan_nonpos h
  symmetrizable i j := by
    rw [Int.toNat_of_nonneg (Chevalley.symmetriser_pos W i).le,
      Int.toNat_of_nonneg (Chevalley.symmetriser_pos W j).le]
    exact Chevalley.symmetriser_mul_cartan W i j

/-- The symmetriser as a number. -/
theorem cast_d (i : ι) : ((cartanDatum C W).d i : ℤ) = Chevalley.symmetriser W i :=
  Int.toNat_of_nonneg (Chevalley.symmetriser_pos W i).le

/-- The Cartan datum of a base is of finite type. -/
theorem isFiniteType_cartanDatum : (cartanDatum C W).IsFiniteType := by
  refine ⟨inferInstance, fun x hx => ?_⟩
  have e : (cartanDatum C W).form x x =
      ∑ i, ∑ j, 1 * Chevalley.symmetriser W i * C.cartan i j * (x i * x j) := by
    conv_lhs => rw [← Finsupp.univ_sum_single x]
    simp only [map_sum, LinearMap.sum_apply, Canon.CartanDatum.form_single]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Canon.CartanDatum.dot, cast_d]
    simp only [cartanDatum]
    ring
  rw [e]
  exact Chevalley.posDef_mul W (fun _ => one_pos) (fun _ _ _ => rfl)
    fun h => hx (Finsupp.ext fun i => congrFun h i)

/-- The Chevalley generators are a Serre family. -/
theorem isSerreFamily : IsSerreFamily (Matrix.of (cartanDatum C W).a) (lieAlgebra G)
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

/-- The root datum on the character lattice. -/
def rootDatum : Canon.RootDatum (cartanDatum C W) (characterLattice G T) where
  root i := ⟨α i, root_mem_characterLattice hP hT (C.e_mem i) (C.e_ne_zero i)⟩
  coroot := latticeCoroot C hP hT
  coroot_root i j := by
    apply Int.cast_injective (α := ℂ)
    rw [← Bridge.FormalRep.apply_h_lattice C hP hT]
    exact C.apply_h i j

/-- The root datum matches the group. -/
theorem isGroupMatch (hTG : T ≤ G) (hnd : κ.Nondegenerate) (hsym : κ.IsSymm)
    (hinv : κ.lieInvariant (lieAlgebra G)) :
    Bridge.FormalRep.IsGroupMatch G T κ (rootDatum C W hP hT)
      (latticeForm (characterLattice G T) ((lieSubalgebra G T).dualForm κ))
      (characterLattice G T).subtype
      (Canon.SerreAlgebra.lift (k := ℂ) (isSerreFamily C W)) := by
  have hΨ := Canon.SerreAlgebra.lift_gen (k := ℂ) (isSerreFamily C W)
  refine
    { reductive := ⟨isFiniteType_cartanDatum C W, free_characterLattice G hP hT,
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
      form_reflection := fun i l m => ?_
      form_injective := Bridge.FormalRep.latticeForm_injective (S := S) hP hT hTG }
  · rw [show Set.range (characterLattice G T).subtype =
      (characterLattice G T : Set (Module.Dual ℂ (lieSubalgebra G T))) from Subtype.range_coe]
    exact span_characterLattice G hP hT
  · refine Eq.trans ?_ (Bridge.FormalRep.apply_h_lattice C hP hT l i)
    exact congrArg (l : Module.Dual ℂ (lieSubalgebra G T)) (Subtype.ext (hΨ i).1)
  · rw [(hΨ i).2.1]
    exact mem_rootVectors.1 (C.e_mem i) x
  · rw [(hΨ i).2.2, mem_rootVectors.1 (C.f_mem i) x, LinearMap.neg_apply, neg_smul]
    rfl
  · obtain ⟨b, hb, h, rfl⟩ := C.exists_add_eq W A
    have hle : LieSubalgebra.lieSpan ℂ (lieAlgebra G) (Set.range C.e ∪ Set.range C.f) ≤
        (Canon.SerreAlgebra.lift (k := ℂ) (isSerreFamily C W)).range :=
      LieSubalgebra.lieSpan_le.2 <| by
        rintro u (⟨i, rfl⟩ | ⟨i, rfl⟩)
        exacts [⟨_, (hΨ i).2.1⟩, ⟨_, (hΨ i).2.2⟩]
    obtain ⟨a, ha⟩ := hle hb
    exact ⟨a, h, by rw [← ha]; rfl⟩
  · have hi : Function.Injective κ :=
      (injective_iff_map_eq_zero κ).2 fun x hx => hnd.1 x fun y => by simp [hx]
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).1 hi⟩
  · rw [Canon.RootDatum.reflection_apply, Canon.RootDatum.reflection_apply]
    refine Bridge.FormalRep.apply_reflection_eq _ (fun y => S.dualForm_comm _ _)
      (L := (1 : ℂ)) (d := (lieSubalgebra G T).dualForm κ (α i) (α i) / 2) one_ne_zero
      (fun y => ?_) ?_ l m
    · rw [one_mul]
      exact Bridge.FormalRep.dualForm_root_lattice C hP hT i y
    · exact ((rootDatum C W hP hT).coroot_root i i).trans ((cartanDatum C W).a_self i)

include S in
/-- The form on the dual of the Cartan subalgebra of twice the invariant form is half that of the
form. -/
theorem dualForm_two_smul (l m : Module.Dual ℂ (lieSubalgebra G T)) :
    (lieSubalgebra G T).dualForm ((2 : ℂ) • κ) l m =
      (lieSubalgebra G T).dualForm κ l m / 2 := by
  have h2 : ((2 : ℂ) • κ).compl₁₂
      ((lieSubalgebra G T).incl : lieSubalgebra G T →ₗ[ℂ] lieAlgebra G)
      ((lieSubalgebra G T).incl : lieSubalgebra G T →ₗ[ℂ] lieAlgebra G) =
      (2 : ℂ) • κ.compl₁₂
        ((lieSubalgebra G T).incl : lieSubalgebra G T →ₗ[ℂ] lieAlgebra G)
        ((lieSubalgebra G T).incl : lieSubalgebra G T →ₗ[ℂ] lieAlgebra G) := rfl
  set β := κ.compl₁₂ ((lieSubalgebra G T).incl : lieSubalgebra G T →ₗ[ℂ] lieAlgebra G)
    ((lieSubalgebra G T).incl : lieSubalgebra G T →ₗ[ℂ] lieAlgebra G) with hβ
  have hbij : Function.Bijective β := S.bijective_restrict
  have hbij2 : Function.Bijective ((2 : ℂ) • β) := by
    refine ⟨fun x y hxy => hbij.1 (smul_right_injective _ (two_ne_zero' ℂ) hxy), fun f => ?_⟩
    obtain ⟨x, hx⟩ := hbij.2 ((2 : ℂ)⁻¹ • f)
    exact ⟨x, by rw [LinearMap.smul_apply, hx, smul_inv_smul₀ (two_ne_zero' ℂ)]⟩
  have hx : ∀ g, (LinearEquiv.ofBijective _ hbij2).symm g =
      (2 : ℂ)⁻¹ • (LinearEquiv.ofBijective _ hbij).symm g := fun g => by
    rw [LinearEquiv.symm_apply_eq]
    change g = ((2 : ℂ) • β) ((2 : ℂ)⁻¹ • (LinearEquiv.ofBijective _ hbij).symm g)
    rw [LinearMap.smul_apply, map_smul, smul_inv_smul₀ (two_ne_zero' ℂ)]
    exact ((LinearEquiv.ofBijective _ hbij).apply_symm_apply g).symm
  unfold LieSubalgebra.dualForm LinearMap.BilinForm.dualForm
  rw [dif_pos (by rw [h2]; exact hbij2), dif_pos hbij]
  simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_coe]
  have hl : ∀ g, (LinearEquiv.ofBijective
      (((2 : ℂ) • κ).compl₁₂
        ((lieSubalgebra G T).incl : lieSubalgebra G T →ₗ[ℂ] lieAlgebra G)
        ((lieSubalgebra G T).incl : lieSubalgebra G T →ₗ[ℂ] lieAlgebra G))
      (by rw [h2]; exact hbij2)).symm g = (2 : ℂ)⁻¹ • (LinearEquiv.ofBijective β hbij).symm g := hx
  rw [hl, hl]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, LieHom.coe_toLinearMap]
  ring_nf
  rfl

omit [DecidableEq ι] in
/-- The Cartan numbers of the quantum group are those of the datum. -/
theorem two_mul_dualForm_two_smul (i j : ι) :
    2 * (lieSubalgebra G T).dualForm ((2 : ℂ) • κ) (α i) (α j) =
      (lieSubalgebra G T).dualForm ((2 : ℂ) • κ) (α i) (α i) * (C.cartan i j : ℂ) := by
  rw [dualForm_two_smul (S := S), dualForm_two_smul (S := S), ← C.apply_h, C.apply_h_eq,
    S.dualForm_comm (α i) (α j)]
  field_simp [C.length_ne_zero i]

omit [DecidableEq ι] in
include C in
/-- **Half the form of an invariant form is the form of an h-adic quantum group.** -/
theorem isCartanForm_dualForm_two_smul :
    IsCartanForm ((lieSubalgebra G T).dualForm ((2 : ℂ) • κ)) α := by
  have hne : ∀ i, (lieSubalgebra G T).dualForm ((2 : ℂ) • κ) (α i) (α i) ≠ 0 := fun i => by
    rw [dualForm_two_smul (S := S)]
    exact div_ne_zero (C.length_ne_zero i) two_ne_zero
  exact
    { isSymm := ⟨fun l m => by
        simp only [dualForm_two_smul (S := S), S.dualForm_comm l m]⟩
      linearIndependent := C.isBase.2.2.1
      root_self_ne_zero := hne
      exists_coroot := fun i => exists_coroot_of_finiteDimensional _ (hne i)
      cartan_nonpos := fun i j hij => ⟨(-C.cartan i j).toNat, by
        have ha : ((-C.cartan i j).toNat : ℂ) = -(C.cartan i j : ℂ) := by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg (neg_nonneg.2 (C.cartan_nonpos hij)),
            Int.cast_neg]
        rw [two_mul_dualForm_two_smul C, ha, neg_neg, mul_div_cancel_left₀ _ (hne i)]⟩ }

/-- **The datum of the Fock–Rosly setting.** A reductive group with a maximal torus, an invariant
form, a base and Chevalley generators has a root datum of finite type on the character lattice,
matched with the group, whose generators are the given ones and whose Cartan numbers are those of
the quantum group of half the form. -/
theorem exists_setup (hG : IsReductive G) (hT' : IsMaximalTorus G T) (hnd : κ.Nondegenerate)
    (hsym : κ.IsSymm) (hinv : κ.lieInvariant (lieAlgebra G))
    (hα : (lieSubalgebra G T).IsRootBase α) {e f : ι → lieAlgebra G}
    (hef : (lieSubalgebra G T).IsChevalleyGenerators α e f) :
    IsCartanForm ((lieSubalgebra G T).dualForm ((2 : ℂ) • κ)) α ∧
      Fact (∀ i, α i ∈ characterLattice G T) ∧
      ∃ (D : Canon.CartanDatum ι) (R : Canon.RootDatum D (characterLattice G T))
        (B : characterLattice G T →ₗ[ℤ] characterLattice G T →ₗ[ℤ] ℂ)
        (Ψ : D.lieAlgebra ℂ →ₗ⁅ℂ⁆ lieAlgebra G),
        Bridge.FormalRep.IsGroupMatch G T κ R B (characterLattice G T).subtype Ψ ∧
          (∀ i, (R.root i : Module.Dual ℂ (lieSubalgebra G T)) = α i) ∧
          (∀ i, Ψ (genE ℂ (Matrix.of D.a) i) = e i ∧ Ψ (genF ℂ (Matrix.of D.a) i) = f i) ∧
          ∀ i j, 2 * (lieSubalgebra G T).dualForm ((2 : ℂ) • κ) (α i) (α j) =
            (lieSubalgebra G T).dualForm ((2 : ℂ) • κ) (α i) (α i) * (D.a i j : ℂ) := by
  obtain ⟨P, hP⟩ := hT'.1.2.2
  have hT := hT'.1.1
  obtain ⟨C, rfl, rfl⟩ := exists_chevalley (hT'.isDatum hG hnd hsym hinv) hα hef
  have W := isWeightFamily_torusWeight hP hT C
  exact ⟨isCartanForm_dualForm_two_smul C,
    ⟨fun i => root_mem_characterLattice hP hT (C.e_mem i) (C.e_ne_zero i)⟩,
    cartanDatum C W, rootDatum C W hP hT, _, _, isGroupMatch C W hP hT hT'.2.1 hnd hsym hinv,
    fun _ => rfl, fun i => ⟨(Canon.SerreAlgebra.lift_gen (k := ℂ) (isSerreFamily C W) i).2.1,
      (Canon.SerreAlgebra.lift_gen (k := ℂ) (isSerreFamily C W) i).2.2⟩,
    two_mul_dualForm_two_smul C⟩

end Bridge.FockRosly

end
