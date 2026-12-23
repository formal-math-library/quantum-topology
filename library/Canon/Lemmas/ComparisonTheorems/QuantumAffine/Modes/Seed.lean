/-
The seed of the relations of the quantum affine algebra inside the affine quantum group.
-/
import Canon.Lemmas.ComparisonTheorems.QuantumAffine.AffineTopPair
import Canon.Lemmas.ComparisonTheorems.QuantumAffine.Modes
import Canon.Lemmas.ComparisonTheorems.QuantumAffine.Modes.Half

/-!
# The seed inside the affine quantum group

Let `C` be indecomposable of finite type and `q` not a root of unity.  Let the affine quantum group
map to an algebra that contains a central square root of the image of `K_δ`.  The modes of
nonnegative degree and those of nonpositive degree, changed by powers of this root, form a seed of
the relations of the quantum affine algebra.

## Main statements

* `ComparisonTheorems.QuantumAffine.exists_chargedSeed`.
-/

open QuantumGroup QuantumGroup.QuantumAffine FurtherNotions
open QuantumGroup.QuantumAffine.Loop hiding affineWeight

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ComparisonTheorems.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  {hC : C.IsFiniteType} {hind : C.IsIndecomposable} (hq : ¬ IsOfFinOrder q) {l : List I} {j : I}
  {Ψ : Uq ℂ q (RootDatum.rootLattice (C.affineExtension hC hind)) →ₐ[ℂ] QuantumLoop C q}
  (hΨ : IsAffineHom C q hC hind l j Ψ)

include hq hΨ

/-- The mode `h_{a,1}` shifts `x^-_{i,0}`. -/
theorem lie_F_of_map {a i : I} {H X : Uq ℂ q (RootDatum.rootLattice (C.affineExtension hC hind))}
    (hH : H ∈ partialAlgebra q hC hind Set.univ (Set.range some)) (hHv : Ψ H = hgen C q a 1)
    (hX : X ∈ partialAlgebra q hC hind Set.univ (Set.range some)) (hXv : Ψ X = xgen C q (-1) i 1) :
    ⁅H, Uq.F ℂ q _ (some i)⁆ = -(qInt (qPow C q a) (C.cartan a i) • X) := by
  have hF : Uq.F ℂ q _ (some i) ∈ partialAlgebra q hC hind Set.univ (Set.range some) :=
    F_mem ⟨i, rfl⟩
  refine eq_of_map_eq hq hΨ (by simp) (sub_mem (mul_mem hH hF) (mul_mem hF hH))
    (neg_mem (Subalgebra.smul_mem _ hX _)) ?_
  rw [Ring.lie_def, map_neg, map_smul, map_sub, map_mul, map_mul, hHv, hXv, hΨ.map_F]
  refine (hgen_commutator_xgen (-1) a i 1 0).trans ?_
  simp [hCoeff]

/-- The mode `h_{a,-1}` shifts `x^+_{i,0}`. -/
theorem lie_E_of_map {a i : I} {H X : Uq ℂ q (RootDatum.rootLattice (C.affineExtension hC hind))}
    (hH : H ∈ partialAlgebra q hC hind (Set.range some) Set.univ) (hHv : Ψ H = hgen C q a (-1))
    (hX : X ∈ partialAlgebra q hC hind (Set.range some) Set.univ) (hXv : Ψ X = xgen C q 1 i (-1)) :
    ⁅H, Uq.E ℂ q _ (some i)⁆ = qInt (qPow C q a) (C.cartan a i) • X := by
  have hE : Uq.E ℂ q _ (some i) ∈ partialAlgebra q hC hind (Set.range some) Set.univ :=
    E_mem ⟨i, rfl⟩
  refine eq_of_map_eq hq hΨ (by simp) (sub_mem (mul_mem hH hE) (mul_mem hE hH))
    (Subalgebra.smul_mem _ hX _) ?_
  rw [Ring.lie_def, map_smul, map_sub, map_mul, map_mul, hHv, hXv, hΨ.map_E]
  refine (hgen_commutator_xgen 1 a i (-1) 0).trans ?_
  simp [hCoeff, qInt_neg, inv_neg]

variable {R B : Type*} [CommRing R] [Ring B] [Algebra ℂ B] [Algebra R B]

/-- **The seed inside the affine quantum group.** -/
theorem exists_chargedSeed
    (ι : Uq ℂ q (RootDatum.rootLattice (C.affineExtension hC hind)) →ₐ[ℂ] B) {G : ℤ → R}
    (hG0 : G 0 = 1) (hG : ∀ m n, G (m + n) = G m * G n)
    {δ : Option I →₀ ℤ} (hδ0 : δ none = 1) (hδ : C.finiteWeight δ = 0)
    (hGδ : algebraMap R B (G 2) = ι (Uq.K ℂ q _ δ)) {k : I → Bˣ}
    (hk : ∀ i, (k i : B) = ι (Uq.K ℂ q _ (Finsupp.single (some i) 1))) :
    ∃ x H, ChargedSeed C q G k x H ∧ (∀ i, x 1 i 0 = ι (Uq.E ℂ q _ (some i))) ∧
      (∀ i, x (-1) i 0 = ι (Uq.F ℂ q _ (some i))) ∧
      (∀ i, ∃ X ∈ partialAlgebra q hC hind Set.univ (Set.range some),
        Ψ X = xgen C q (-1) i 1 ∧ x (-1) i 1 = ι X) ∧
      ∀ i, ∃ Y ∈ partialAlgebra q hC hind (Set.range some) Set.univ,
        Ψ Y = xgen C q 1 i (-1) ∧ x 1 i (-1) = ι Y := by
  obtain ⟨β, hβK, hβE, hβ, hβP⟩ := exists_raisingModes hq hΨ
  obtain ⟨β', hβK', hβE', hβ', hβP'⟩ := exists_loweringModes hq hΨ
  obtain ⟨b, hb⟩ := β.toLinearMap.exists_extend (p := Subalgebra.toSubmodule (borel C q))
  obtain ⟨b', hb'⟩ := β'.toLinearMap.exists_extend (p := Subalgebra.toSubmodule (borel C q))
  have hbv : ∀ z : borel C q, b z = β z := LinearMap.congr_fun hb
  have hbv' : ∀ z : borel C q, b' z = β' z := LinearMap.congr_fun hb'
  set x : ℤˣ → I → ℤ → B := fun s i r =>
    if 0 < 2 * r + s then G ((1 + s) * r) • ι (b (xgen C q s i r))
    else G ((1 - s) * r) • ι (b' (xgen C q (-s) i (-r))) with hx
  set H : I → ℤ → B := fun i r => if 0 < r then G r • ι (b (hgen C q i r))
    else -(G r • ι (b' (hgen C q i (-r)))) with hH
  have hk' : ∀ i, ((k i)⁻¹ : Bˣ).val = ι (Uq.K ℂ q _ (-Finsupp.single (some i) 1)) := fun i => by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [hk, ← map_mul, Uq.K_mul_K_neg, map_one]
  have upper : ChargedHalf C q G k x H := by
    refine ChargedHalf.of_borelHom hC hind hq (ι.comp β) hG0 hG (fun i => ?_)
      (fun s i r h hr => ?_) fun i r h hr => ?_
    · rw [hk, AlgHom.comp_apply, ← kBorel_single, hβK, Units.val_one, one_smul, affineWeight_single]
    · rw [hx, AlgHom.comp_apply, ← hbv]
      exact if_pos hr
    · rw [hH, AlgHom.comp_apply, ← hbv]
      exact if_pos hr
  have lower : ChargedHalf C q (fun n => G (-n)) (fun i => (k i)⁻¹) (fun s i r => x (-s) i (-r))
      (fun i r => -H i (-r)) := by
    refine ChargedHalf.of_borelHom hC hind hq (ι.comp β') (by rw [neg_zero, hG0])
      (fun m n => by rw [neg_add, hG]) (fun i => ?_) (fun s i r h hr => ?_) fun i r h hr => ?_
    · rw [hk', AlgHom.comp_apply, ← kBorel_single, hβK', Units.val_one, one_smul, ← Pi.single_neg,
        affineWeight_single, Finsupp.single_neg]
    · rw [hx, AlgHom.comp_apply, ← hbv']
      simp only [Units.val_neg, neg_neg]
      rw [if_neg (by omega)]
      exact congrArg (fun n => G n • _) (by ring)
    · rw [hH, AlgHom.comp_apply, ← hbv']
      simp only [neg_neg]
      rw [if_neg (by omega), neg_neg]
  have mx : ∀ i, xgen C q (-1) i 1 ∈ borel C q := fun i =>
    xgen_mem_borel hC hind hq i (by norm_num)
  have mh : ∀ i, hgen C q i 1 ∈ borel C q := fun i => hgen_mem_borel hC hind hq i one_pos
  have hx0 : ∀ i, x 1 i 0 = ι (Uq.E ℂ q _ (some i)) := fun i => by
    rw [← hβE, ← hbv]
    simp [hx, hG0, xgen, Borel.e]
  have hx0' : ∀ i, x (-1) i 0 = ι (Uq.F ℂ q _ (some i)) := fun i => by
    rw [← hβE', ← hbv']
    simp [hx, hG0, xgen, Borel.e]
  have hX : ∀ i, x (-1) i 1 = ι (β ⟨_, mx i⟩) := fun i => by
    rw [hx, ← hbv]
    simp [hG0]
  have hY : ∀ i, x 1 i (-1) = ι (β' ⟨_, mx i⟩) := fun i => by
    rw [hx, ← hbv']
    simp [hG0]
  have hHp : ∀ i, H i 1 = G 1 • ι (β ⟨_, mh i⟩) := fun i => by
    rw [hH, ← hbv]
    simp
  have hHm : ∀ i, H i (-1) = G (-1) • ι (-β' ⟨_, mh i⟩) := fun i => by
    rw [hH, ← hbv']
    simp
  have hP : ∀ z, β z ∈ partialAlgebra q hC hind Set.univ (Set.range some) := fun z =>
    partialAlgebra_mono le_rfl (Set.empty_subset _) (hβP z)
  have hP' : ∀ z, β' z ∈ partialAlgebra q hC hind (Set.range some) Set.univ := fun z =>
    partialAlgebra_mono (Set.empty_subset _) le_rfl (hβP' z)
  have hYv : ∀ i, Ψ (β' ⟨_, mx i⟩) = xgen C q 1 i (-1) := fun i => by
    rw [hβ', flip_xgen, neg_neg]
  have hGv : ∀ i, Ψ (-β' ⟨_, mh i⟩) = hgen C q i (-1) := fun i => by
    rw [map_neg, hβ', flip_hgen, neg_neg]
  obtain ⟨m1, m2, m3⟩ := mixed_brackets_affine hq hΨ hδ0 hδ (fun i => ⟨hP ⟨_, mx i⟩, hβ _⟩)
    (fun i => ⟨hP ⟨_, mh i⟩, hβ _⟩) (fun i => ⟨hP' ⟨_, mx i⟩, hYv i⟩)
    fun i => ⟨neg_mem (hP' ⟨_, mh i⟩), hGv i⟩
  have hc : ∀ i j (t : ℤˣ), hCoeff C q i j t = qInt (qPow C q i) (C.cartan i j) := fun i j t => by
    rcases Int.units_eq_one_or t with rfl | rfl <;> simp [hCoeff, qInt_neg, inv_neg]
  have hcomm : ∀ (a : ℂ) (r : R) (y : B), a • r • y = r • a • y := fun a r y => by
    rw [Algebra.smul_def r, Algebra.smul_def r, mul_smul_comm]
  have hGG : ∀ (m n : ℤ) (y : B), G m • G n • y = G (m + n) • y := fun m n y => by
    rw [smul_smul, hG]
  have hlie : ∀ y z, ι ⁅y, z⁆ = ⁅ι y, ι z⁆ := fun y z => by
    rw [Ring.lie_def, Ring.lie_def, map_sub, map_mul, map_mul]
  have hδ1 : ∀ z, ι (Uq.K ℂ q _ δ * z) = G 2 • ι z := fun z => by
    rw [map_mul, ← hGδ, ← Algebra.smul_def]
  have hδ2 : ∀ z, ι (Uq.K ℂ q _ (-δ) * z) = G (-2) • ι z := fun z => by
    have h := hδ1 (Uq.K ℂ q _ (-δ) * z)
    rw [← mul_assoc, Uq.K_mul_K_neg, one_mul] at h
    rw [h, hGG, neg_add_cancel, hG0, one_smul]
  refine ⟨x, H, ⟨hG0, hG, fun i => by simp [hH], upper, lower, fun t s i j l hl => ?_,
    fun i => ?_, fun i => ?_, fun i j hij => ?_⟩, hx0, hx0', fun i => ⟨_, hP _, hβ _, hX i⟩,
    fun i => ⟨_, hP' _, hYv i, hY i⟩⟩
  · rw [hc]
    rcases Int.units_eq_one_or t with rfl | rfl <;> rcases Int.units_eq_one_or s with rfl | rfl
    · obtain rfl : l = -1 := by simp at hl; omega
      have h := congrArg ι (m1 i j)
      rw [hδ1, map_smul, hlie] at h
      simp only [Units.val_one, Int.cast_one, one_mul, add_neg_cancel]
      rw [hHp, hY, hx0, smul_lie, hcomm, ← h, hGG]
      norm_num
    · obtain rfl : l = 0 := by simpa using hl
      have h := congrArg ι (lie_F_of_map hq hΨ (a := i) (i := j) (hP ⟨_, mh i⟩) (hβ _)
        (hP ⟨_, mx j⟩) (hβ _))
      rw [hlie, map_neg, map_smul] at h
      simp only [Units.val_one, Units.val_neg, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
        add_zero, neg_neg]
      rw [hHp, hx0', hX, smul_lie, h, neg_smul, hcomm, smul_neg]
    · obtain rfl : l = 0 := by simpa using hl
      have h := congrArg ι (lie_E_of_map hq hΨ (a := i) (i := j) (neg_mem (hP' ⟨_, mh i⟩)) (hGv i)
        (hP' ⟨_, mx j⟩) (hYv j))
      rw [hlie, map_smul] at h
      simp only [Units.val_one, Units.val_neg, Int.cast_one, one_mul, add_zero]
      rw [hHm, hx0, hY, smul_lie, h, hcomm]
    · obtain rfl : l = 1 := by simp at hl; omega
      have h := congrArg ι (m2 i j)
      rw [hδ2, map_neg, map_smul, hlie] at h
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
        neg_add_cancel, neg_neg]
      rw [hHm, hX, hx0', smul_lie, neg_smul, hcomm, ← smul_neg, ← h, hGG]
      norm_num
  · rw [hx0, hx0', ← hlie, Ring.lie_def, Uq.E_mul_F_sub, map_smul, map_sub, hk, hk']
    rfl
  · rw [hX, hY, ← hlie, m3, map_smul, map_sub, hδ1, hδ2, hk, hk']
  · rw [hx0, hx0']
    exact Commute.map (Uq.E_mul_F_comm fun h => hij (Option.some_injective _ h)) ι

end ComparisonTheorems.QuantumAffine
