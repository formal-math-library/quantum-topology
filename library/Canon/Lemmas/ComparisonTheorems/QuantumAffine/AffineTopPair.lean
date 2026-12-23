import Canon.Lemmas.ComparisonTheorems.QuantumAffine.MixedRelations
import Canon.Lemmas.ComparisonTheorems.QuantumAffine.Modes.Injective
import Canon.Lemmas.QuantumGroup.CartanIndependent

/-!
# The brackets of modes of opposite degrees in the affine quantum group

The generators of the node zero of the affine quantum group, multiplied with the torus element of
the highest root, are a pair of top vectors.  So the preimages of the modes `±1` of the quantum loop
algebra have the brackets of the quantum affine algebra, with the torus element of the null root as
the central element.

## Main statements

* `ComparisonTheorems.QuantumAffine.topPair`: the pair of top vectors.
* `ComparisonTheorems.QuantumAffine.mixed_brackets_affine`: the brackets.
-/

open Module QuantumGroup QuantumAffine QuantumGroup.QuantumAffine FurtherNotions
open QuantumGroup.QuantumAffine.Loop hiding affineWeight
open Finsupp (single)

noncomputable section

namespace ComparisonTheorems.QuantumAffine

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The torus elements of a quantum group as units. -/
def torusUnit {I Λ k : Type*} [AddCommGroup Λ] [Field k] {D : CartanDatum I} (q : kˣ)
    (R : LatticeDatum D Λ) (μ : Λ) : (Uq k q R)ˣ :=
  ⟨Uq.K k q R μ, Uq.K k q R (-μ), Uq.K_mul_K_neg μ, Uq.K_neg_mul_K μ⟩

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  {hC : C.IsFiniteType} {hind : C.IsIndecomposable}

/-- The root lattice of the affine datum. -/
abbrev affineLattice (hC : C.IsFiniteType) (hind : C.IsIndecomposable) :=
  RootDatum.rootLattice (C.affineExtension hC hind)

/-- The torus elements past the Chevalley generators of the finite diagram. -/
theorem K_mul_some (μ : Option I →₀ ℤ) (i : I) :
    Uq.K ℂ q (affineLattice hC hind) μ * Uq.E ℂ q _ (some i) =
        ((qPow C q i ^ C.toWeight (C.finiteWeight μ) i : ℂˣ) : ℂ) •
          (Uq.E ℂ q _ (some i) * Uq.K ℂ q _ μ) ∧
      Uq.K ℂ q (affineLattice hC hind) μ * Uq.F ℂ q _ (some i) =
        (((qPow C q i ^ C.toWeight (C.finiteWeight μ) i)⁻¹ : ℂˣ) : ℂ) •
          (Uq.F ℂ q _ (some i) * Uq.K ℂ q _ μ) := by
  have h := (CartanDatum.rootLattice_affineExtension_pairing hC hind μ).1 i
  rw [Uq.K_mul_E, Uq.K_mul_F, h, qPow, ← zpow_natCast, ← zpow_mul, zpow_neg]
  exact ⟨rfl, rfl⟩

/-- The torus elements of the finite roots past the Chevalley generators of the node zero. -/
theorem K_single_mul_none (a : I) :
    Uq.K ℂ q (affineLattice hC hind) (single (some a) 1) * Uq.E ℂ q _ none =
        ((qPow C q a ^ (-C.toWeight C.highestRoot a) : ℂˣ) : ℂ) •
          (Uq.E ℂ q _ none * Uq.K ℂ q _ (single (some a) 1)) ∧
      Uq.K ℂ q (affineLattice hC hind) (single (some a) 1) * Uq.F ℂ q _ none =
        ((qPow C q a ^ C.toWeight C.highestRoot a : ℂˣ) : ℂ) •
          (Uq.F ℂ q _ none * Uq.K ℂ q _ (single (some a) 1)) := by
  have h := (CartanDatum.rootLattice_affineExtension_pairing hC hind (single (some a) 1)).2
  rw [CartanDatum.finiteWeight_single_some] at h
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at h
  rw [Uq.K_mul_E, Uq.K_mul_F, h, qPow, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_neg, neg_neg]
  exact ⟨rfl, rfl⟩

/-- The Chevalley generators of the finite diagram. -/
theorem chevalleyTriples_affine : ChevalleyTriples C (qPow C q)
    (fun i => torusUnit q (affineLattice hC hind) (single (some i) 1))
    (fun i => Uq.E ℂ q _ (some i)) (fun i => Uq.F ℂ q _ (some i)) where
  k_comm i j := Units.ext (by
    rw [Units.val_mul, Units.val_mul]
    exact Uq.K_comm _ _)
  e_mem j := mem_adWeight.2 fun i => by
    have h := (K_mul_some (hC := hC) (hind := hind) (q := q) (single (some i) 1) j).1
    rw [CartanDatum.finiteWeight_single_some, ChevalleyTriples.toWeight_single_apply,
      ← qPow_zpow_cartan] at h
    rw [ChevalleyTriples.toWeight_single_apply]
    exact h
  f_mem j := mem_adWeight.2 fun i => by
    have h := (K_mul_some (hC := hC) (hind := hind) (q := q) (single (some i) 1) j).2
    rw [CartanDatum.finiteWeight_single_some, ChevalleyTriples.toWeight_single_apply,
      ← qPow_zpow_cartan, ← zpow_neg] at h
    rw [C.toWeight_neg, Pi.neg_apply, ChevalleyTriples.toWeight_single_apply]
    exact h
  symm := qPow_zpow_cartan
  comm i j := by
    split_ifs with h
    · subst h
      exact Uq.E_mul_F_sub (some i)
    · rw [Uq.E_mul_F_comm (by simpa using h), sub_self]

/-- The torus elements of the multiples of the null root are central. -/
theorem commute_torusUnit {δ : Option I →₀ ℤ} (hδ : C.finiteWeight δ = 0)
    (a : Uq ℂ q (affineLattice hC hind)) :
    Commute (torusUnit q (affineLattice hC hind) δ : Uq ℂ q (affineLattice hC hind)) a := by
  have hp : ∀ o, (RootDatum.rootLattice (C.affineExtension hC hind)).pairing o δ = 0 := by
    obtain ⟨h1, h2⟩ := CartanDatum.rootLattice_affineExtension_pairing hC hind δ
    rintro (_ | i)
    · simp [h2, hδ]
    · simp [h1, hδ, C.toWeight_zero]
  induction a using Uq.induction_on with
  | algebraMap r => exact (Algebra.commutes r _).symm
  | E o => exact (Uq.K_mul_E δ o).trans (by rw [hp, zpow_zero, Units.val_one, one_smul]; rfl)
  | F o =>
    exact (Uq.K_mul_F δ o).trans (by rw [hp, neg_zero, zpow_zero, Units.val_one, one_smul]; rfl)
  | K μ => exact Uq.K_comm _ _
  | add a b ha hb => exact ha.add_right hb
  | mul a b ha hb => exact ha.mul_right hb

/-- The torus elements of words. -/
theorem prod_torusUnit (w : List I) :
    (w.map fun i => torusUnit q (affineLattice hC hind) (single (some i) 1)).prod =
      torusUnit q (affineLattice hC hind) (affineWeight fun i => (w.count i : ℤ)) := by
  induction w with
  | nil =>
    refine Units.ext (Uq.K_zero.symm.trans
      (congrArg (Uq.K ℂ q (affineLattice hC hind)) (Finsupp.ext fun o => ?_)))
    cases o <;> simp [affineWeight]
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons, ih]
    refine Units.ext ((Uq.K_mul_K _ _).trans
      (congrArg (Uq.K ℂ q (affineLattice hC hind)) (Finsupp.ext fun o => ?_)))
    cases o with
    | none => simp [affineWeight]
    | some a =>
      rcases eq_or_ne i a with rfl | h
      · simp [affineWeight, add_comm]
      · simp [affineWeight, h]

omit [DecidableEq I] in
/-- The null root. -/
theorem eq_of_finiteWeight_eq_zero {δ : Option I →₀ ℤ} (hδ0 : δ none = 1)
    (hδ : C.finiteWeight δ = 0) : δ = single none 1 + affineWeight C.highestRoot := by
  refine Finsupp.ext fun o => ?_
  cases o with
  | none => simp [affineWeight, hδ0]
  | some i =>
    have h := congrFun hδ i
    rw [CartanDatum.finiteWeight_apply, hδ0, one_mul, Pi.zero_apply, sub_eq_zero] at h
    simp [affineWeight, h]

variable (hC hind q) in
/-- **The pair of top vectors.** -/
theorem topPair {δ : Option I →₀ ℤ} (hδ0 : δ none = 1) (hδ : C.finiteWeight δ = 0) (d : ℂ) :
    TopPair C (qPow C q) (fun i => torusUnit q (affineLattice hC hind) (single (some i) 1))
      (fun i => Uq.E ℂ q _ (some i)) (fun i => Uq.F ℂ q _ (some i)) (torusUnit q _ δ)
      (torusUnit q _ (affineWeight C.highestRoot)) C.highestRoot
      (Uq.E ℂ q _ none * Uq.K ℂ q _ (affineWeight C.highestRoot))
      (d • (Uq.K ℂ q _ (-affineWeight C.highestRoot) * Uq.F ℂ q _ none)) := by
  set θ := affineWeight C.highestRoot with hθ
  have hfw : C.finiteWeight θ = C.highestRoot := finiteWeight_affineWeight _
  have hZ : Uq.E ℂ q (affineLattice hC hind) none * Uq.K ℂ q _ θ ∈ adWeight C (qPow C q)
      (fun i => torusUnit q (affineLattice hC hind) (single (some i) 1)) (-C.highestRoot) :=
    mem_adWeight.2 fun a => by
    rw [C.toWeight_neg, Pi.neg_apply]
    change Uq.K ℂ q (affineLattice hC hind) (single (some a) 1) * _ =
      _ • (_ * Uq.K ℂ q (affineLattice hC hind) (single (some a) 1))
    rw [← mul_assoc, (K_single_mul_none a).1, smul_mul_assoc, mul_assoc, mul_assoc, Uq.K_comm]
  have hB : d • (Uq.K ℂ q (affineLattice hC hind) (-θ) * Uq.F ℂ q _ none) ∈ adWeight C (qPow C q)
      (fun i => torusUnit q (affineLattice hC hind) (single (some i) 1)) C.highestRoot :=
    mem_adWeight.2 fun a => by
    change Uq.K ℂ q (affineLattice hC hind) (single (some a) 1) * _ =
      _ • (_ * Uq.K ℂ q (affineLattice hC hind) (single (some a) 1))
    rw [mul_smul_comm, ← mul_assoc, Uq.K_comm, mul_assoc, (K_single_mul_none a).2, mul_smul_comm,
      smul_comm, smul_mul_assoc, mul_assoc]
  refine
    { triples := chevalleyTriples_affine
      central := commute_torusUnit hδ
      left_mem := hZ
      right_mem := hB
      left_low := fun i => (adLower_eq_zero_iff hZ i _).2 ?_
      right_low := fun i => (adLower_inv_eq_zero_iff hB i _).2 ?_
      torus := fun w hw => ?_
      torus_e := fun i => ?_
      torus_f := fun i => ?_
      lie := ⟨d * (((q ^ (C.affineExtension hC hind).d none : ℂˣ) : ℂ) -
        ((q ^ (C.affineExtension hC hind).d none)⁻¹ : ℂˣ))⁻¹, ?_⟩ }
  · have h := (K_mul_some (hC := hC) (hind := hind) (q := q) θ i).2
    rw [hfw] at h
    rw [mul_assoc _ (Uq.K ℂ q (affineLattice hC hind) θ), h, mul_smul_comm, smul_smul,
      C.toWeight_neg, Pi.neg_apply, neg_neg, Units.mul_inv, one_smul, ← mul_assoc, ← mul_assoc,
      Uq.E_mul_F_comm (by simp)]
  · have h := (K_mul_some (hC := hC) (hind := hind) (q := q) (-θ) i).1
    rw [map_neg, hfw, C.toWeight_neg, Pi.neg_apply, zpow_neg] at h
    rw [smul_mul_assoc, mul_assoc _ (Uq.F ℂ q (affineLattice hC hind) none),
      ← Uq.E_mul_F_comm (by simp), ← mul_assoc, h, smul_mul_assoc, smul_comm d, smul_smul,
      Units.mul_inv, one_smul, mul_smul_comm, mul_assoc]
  · rw [prod_torusUnit, funext hw]
  · have h := (K_mul_some (hC := hC) (hind := hind) (q := q) θ i).1
    rwa [hfw] at h
  · have h := (K_mul_some (hC := hC) (hind := hind) (q := q) θ i).2
    rwa [hfw] at h
  · have hK : Uq.K ℂ q (affineLattice hC hind) (-θ) * (Uq.F ℂ q _ none * Uq.E ℂ q _ none) =
        Uq.F ℂ q _ none * Uq.E ℂ q _ none * Uq.K ℂ q _ (-θ) := by
      rw [← mul_assoc, Uq.K_mul_F, smul_mul_assoc, mul_assoc, Uq.K_mul_E, mul_smul_comm, smul_smul,
        zpow_neg, Units.inv_mul, one_smul, mul_assoc]
    have h1 : Uq.E ℂ q (affineLattice hC hind) none * Uq.K ℂ q _ θ *
        (Uq.K ℂ q _ (-θ) * Uq.F ℂ q _ none) = Uq.E ℂ q _ none * Uq.F ℂ q _ none := by
      rw [mul_assoc, ← mul_assoc (Uq.K ℂ q (affineLattice hC hind) θ), Uq.K_mul_K_neg, one_mul]
    have h2 : Uq.K ℂ q (affineLattice hC hind) (-θ) * Uq.F ℂ q _ none *
        (Uq.E ℂ q _ none * Uq.K ℂ q _ θ) = Uq.F ℂ q _ none * Uq.E ℂ q _ none := by
      rw [mul_assoc, ← mul_assoc (Uq.F ℂ q (affineLattice hC hind) none), ← mul_assoc, hK,
        mul_assoc, Uq.K_neg_mul_K, mul_one]
    rw [lie_smul, Ring.lie_def, h1, h2, Uq.E_mul_F_sub, smul_smul]
    have hδ' := eq_of_finiteWeight_eq_zero hδ0 hδ
    congr 2
    · refine Eq.trans ?_ (Uq.K_mul_K δ (-θ)).symm
      rw [hδ', add_neg_cancel_right]
      rfl
    · refine Eq.trans ?_ (Uq.K_mul_K (-δ) θ).symm
      rw [hδ', neg_add_rev, neg_add_cancel_comm]
      rfl

/-- The torus elements of a finite root and of the null root are independent. -/
theorem torusUnit_sub_mul_ne_zero {δ : Option I →₀ ℤ} (hδ0 : δ none = 1) (i : I) :
    ((torusUnit q (affineLattice hC hind) (single (some i) 1) : Uq ℂ q (affineLattice hC hind)) -
        ((torusUnit q (affineLattice hC hind) (single (some i) 1))⁻¹ :
          (Uq ℂ q (affineLattice hC hind))ˣ)) *
      ((torusUnit q (affineLattice hC hind) δ : Uq ℂ q (affineLattice hC hind)) -
        ((torusUnit q (affineLattice hC hind) δ)⁻¹ : (Uq ℂ q (affineLattice hC hind))ˣ)) ≠ 0 := by
  classical
  intro h
  set α : Option I →₀ ℤ := single (some i) 1 with hα
  have h0 : Finsupp.linearCombination ℂ (Uq.K ℂ q (affineLattice hC hind))
      (single (α + δ) 1 - single (α - δ) 1 - (single (-α + δ) 1 - single (-α - δ) 1)) = 0 := by
    simp only [map_sub, Finsupp.linearCombination_single, one_smul, sub_eq_add_neg _ δ]
    rw [← Uq.K_mul_K, ← Uq.K_mul_K, ← Uq.K_mul_K, ← Uq.K_mul_K, ← mul_sub, ← mul_sub, ← sub_mul]
    exact h
  have h1 := DFunLike.congr_fun (linearIndependent_iff.1
    (Uq.linearIndependent_K ℂ q (affineLattice hC hind)) _ h0) (α + δ)
  have hne1 : α - δ ≠ α + δ := fun e => by
    have := DFunLike.congr_fun e none
    simp [hα, hδ0] at this
  have hne2 : -α + δ ≠ α + δ := fun e => by
    have := DFunLike.congr_fun e (some i)
    simp [hα] at this
  have hne3 : -α - δ ≠ α + δ := fun e => by
    have := DFunLike.congr_fun e none
    simp [hα, hδ0] at this
  simp [hne1, hne2, hne3] at h1

variable (hq : ¬ IsOfFinOrder q) {l : List I} {j : I}
  {Ψ : Uq ℂ q (affineLattice hC hind) →ₐ[ℂ] QuantumLoop C q} (hΨ : IsAffineHom C q hC hind l j Ψ)
  {δ : Option I →₀ ℤ} (hδ0 : δ none = 1) (hδ : C.finiteWeight δ = 0)
  {X H Y G : I → Uq ℂ q (affineLattice hC hind)}
  (hX : ∀ i, X i ∈ partialAlgebra q hC hind Set.univ (Set.range some) ∧
    Ψ (X i) = Loop.xgen C q (-1) i 1)
  (hH : ∀ i, H i ∈ partialAlgebra q hC hind Set.univ (Set.range some) ∧
    Ψ (H i) = Loop.hgen C q i 1)
  (hY : ∀ i, Y i ∈ partialAlgebra q hC hind (Set.range some) Set.univ ∧
    Ψ (Y i) = Loop.xgen C q 1 i (-1))
  (hG : ∀ i, G i ∈ partialAlgebra q hC hind (Set.range some) Set.univ ∧
    Ψ (G i) = Loop.hgen C q i (-1))
include hq hΨ hδ0 hδ hX hH hY hG

/-- **The brackets of modes of opposite degrees** in the affine quantum group. -/
theorem mixed_brackets_affine :
    (∀ a i, Uq.K ℂ q (affineLattice hC hind) δ * ⁅H a, Y i⁆ =
      qInt (qPow C q a) (C.cartan a i) • Uq.E ℂ q _ (some i)) ∧
    (∀ a i, Uq.K ℂ q (affineLattice hC hind) (-δ) * ⁅G a, X i⁆ =
      -(qInt (qPow C q a) (C.cartan a i) • Uq.F ℂ q _ (some i))) ∧
    ∀ i, ⁅Y i, X i⁆ = ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ •
      (Uq.K ℂ q (affineLattice hC hind) (-δ) * Uq.K ℂ q _ (single (some i) 1) -
        Uq.K ℂ q _ δ * Uq.K ℂ q _ (-single (some i) 1)) := by
  obtain ⟨d, hd, hdF⟩ := hΨ.map_F_none
  have hP : ∀ y ∈ partialAlgebra q hC hind Set.univ (Set.range some), Ψ y = 0 → y = 0 :=
    fun y hy h => eq_of_map_eq hq hΨ (by simp) hy (zero_mem _) (by rw [h, map_zero])
  have hN : ∀ y ∈ partialAlgebra q hC hind (Set.range some) Set.univ, Ψ y = 0 → y = 0 :=
    fun y hy h => eq_of_map_eq hq hΨ (by simp) hy (zero_mem _) (by rw [h, map_zero])
  have hK : ∀ (S T : Set (Option I)) (μ : I → ℤ),
      Uq.K ℂ q (affineLattice hC hind) (affineWeight μ) ∈ partialAlgebra q hC hind S T :=
    fun S T μ => Algebra.subset_adjoin (Or.inr ⟨μ, rfl⟩)
  have hE : ∀ {S : Set (Option I)} (T : Set (Option I)) {o : Option I}, o ∈ S →
      Uq.E ℂ q (affineLattice hC hind) o ∈ partialAlgebra q hC hind S T := fun T o ho =>
    Algebra.subset_adjoin (Or.inl (Or.inl ⟨o, ho, rfl⟩))
  have hF : ∀ (S : Set (Option I)) {T : Set (Option I)} {o : Option I}, o ∈ T →
      Uq.F ℂ q (affineLattice hC hind) o ∈ partialAlgebra q hC hind S T := fun S T o ho =>
    Algebra.subset_adjoin (Or.inl (Or.inr ⟨o, ho, rfl⟩))
  have hneg : ∀ μ : I → ℤ, affineWeight (-μ) = -affineWeight μ := fun μ => by
    refine Finsupp.ext fun o => ?_
    cases o <;> simp [affineWeight]
  refine (topPair q hC hind hδ0 hδ d⁻¹).mixed_brackets (CategoryO.toLoop_cHalf_one C q) hC hind
    (not_isOfFinOrder_qPow hq) hΨ.path hΨ.map_E hΨ.map_F ?_ ?_ ?_ ?_
    (torusUnit_sub_mul_ne_zero hδ0) hP hN (mul_mem (hE _ (Set.mem_univ _)) (hK _ _ _))
    (Subalgebra.smul_mem _ (mul_mem (hneg C.highestRoot ▸ hK _ _ _) (hF _ (Set.mem_univ _))) _)
    (fun i => ⟨hE _ (Set.mem_univ _), hE _ ⟨i, rfl⟩⟩)
    (fun i => ⟨hF _ ⟨i, rfl⟩, hF _ (Set.mem_univ _)⟩) ?_ ?_
    ⟨hK _ _ _, hK _ _ _⟩ ?_ hX (fun i => ⟨(hH i).1, (hH i).2.trans (dif_neg one_ne_zero)⟩) hY
    fun i => ⟨(hG i).1, (hG i).2.trans (dif_neg (by decide))⟩
  · refine fun i => Units.ext ((hΨ.map_K _).trans ?_)
    rw [CartanDatum.finiteWeight_single_some, kWeight_single, zpow_one]
    rfl
  · exact (hΨ.map_K _).trans (by rw [hδ, kWeight_zero, Units.val_one, map_one])
  · rw [map_mul, hΨ.map_E_none, hΨ.map_K, finiteWeight_affineWeight, ← map_mul, kTheta_one,
      hΨ.path.2]
  · rw [map_smul, map_mul, hdF, hΨ.map_K, ← hneg, finiteWeight_affineWeight, mul_smul_comm,
      inv_smul_smul₀ hd, ← map_mul, kTheta_neg_one, hΨ.path.2]
  · intro i
    have h := fun S T => hK S T (Pi.single i 1)
    simp only [affineWeight_single] at h
    exact ⟨h _ _, h _ _⟩
  · intro i
    have h := fun S T => hK S T (Pi.single i (-1))
    simp only [affineWeight_single, Finsupp.single_neg] at h
    exact ⟨h _ _, h _ _⟩
  · have h := fun S T => hK S T (-C.highestRoot)
    simp only [hneg] at h
    exact ⟨h _ _, h _ _⟩

end ComparisonTheorems.QuantumAffine
