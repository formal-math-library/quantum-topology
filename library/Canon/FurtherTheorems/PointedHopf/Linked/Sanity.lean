/-
Tests for the Hopf algebras `U(D, λ)`.
-/
import Canon.Lemmas.FurtherNotions.MathlibLinks.ReductiveRootDatum
import Canon.Lemmas.QuantumGroup.HadicWeightRepInverse
import Canon.Lemmas.QuantumGroup.HopfAlgebra
import Canon.Lemmas.QuantumGroup.Positivity.Basis.Relabel
import Canon.Lemmas.QuantumGroup.RootLatticePresentation
import Canon.Lemmas.QuantumGroup.SerreTwisted
import Canon.Lemmas.RootSystem.FiniteTypeExamples
import Canon.Lemmas.RootSystem.SemisimpleCoprime
import Canon.Lemmas.RootSystem.SmallRank
import Canon.FurtherTheorems.PointedHopf.Linked
import Canon.RootSystem.Witnesses.SmallRank
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.RingTheory.HopfAlgebra.GroupLike

/-!
# Tests for `Canon.FurtherTheorems.PointedHopf.Linked`

The relations of `U(D, λ)` in terms of scalars, its coproduct, and the elements that do not vanish.
The quantum group `U_q(𝔤)` maps onto the Hopf algebra `U(D, λ)` of its datum, in which two copies
of the Cartan matrix are linked.
-/

noncomputable section

open QuantumGroup
open scoped TensorProduct

namespace FurtherTheorems.PointedHopf.LinkedSanity

open LinkedHopfAlgebra

variable {θ n : ℕ} {Γ k : Type*} [CommGroup Γ] [Field k]

section Relations

variable {D : FiniteCartanDatum θ Γ k} (lam : D.LinkingParameters)

/-! ### The Hopf algebra -/

/-- **The group consists of grouplike elements.** -/
theorem isGroupLikeElem_group (a : Γ) : IsGroupLikeElem k (group lam a) :=
  ⟨counitHom_group lam a, comulHom_group lam a⟩

/-- **The generators are skew primitive**, with the antipode `- g_i⁻¹ x_i`. -/
theorem comul_x (i : Fin θ) :
    Coalgebra.comul (R := k) (x lam i) = x lam i ⊗ₜ 1 + group lam (D.g i) ⊗ₜ x lam i ∧
      Coalgebra.counit (R := k) (x lam i) = 0 ∧
      HopfAlgebra.antipode k (x lam i) = -(group lam (D.g i)⁻¹ * x lam i) :=
  ⟨comulHom_x lam i, counitHom_x lam i, congrArg MulOpposite.unop (antipodeHom_x lam i)⟩

/-- **Linking relations without the group action**: `x_i x_j - χ_j(g_i) x_j x_i` is
`λ_ij (1 - g_i g_j)`, for `i < j` in different components. -/
theorem x_mul_x_sub {i j : Fin θ} (hij : i < j) (h : D.component i ≠ D.component j) :
    x lam i * x lam j - (D.χ j (D.g i) : k) • (x lam j * x lam i) =
      lam.scalar i j • (1 - group lam (D.g i * D.g j)) := by
  rw [← ad_x hij h, FiniteCartanDatum.ad, group_mul_x_mul_group, smul_mul_assoc]

/-- **Generators of vertices without edge commute** up to a scalar, in either order, if they are not
linked: in one component by a Serre relation, in different components by a linking relation. -/
theorem x_mul_x_of_cartan_eq_zero {i j : Fin θ} (h : D.cartan i j = 0) (hij : lam.scalar i j = 0)
    (hji : lam.scalar j i = 0) :
    x lam i * x lam j = (D.χ j (D.g i) : k) • (x lam j * x lam i) := by
  by_cases hc : D.component i = D.component j
  · have h1 := iterate_ad_eq_zero (lam := lam) (fun e => by simp [e, D.cartan_diag] at h) hc
    rw [CartanDatum.serreExp, h] at h1
    change D.ad (x lam) (group lam) i (x lam j) = 0 at h1
    rwa [FiniteCartanDatum.ad, group_mul_x_mul_group, smul_mul_assoc, sub_eq_zero] at h1
  rcases lt_trichotomy i j with hlt | rfl | hlt
  · rw [← sub_eq_zero, x_mul_x_sub lam hlt hc, hij, zero_smul]
  · exact (hc rfl).elim
  · have h1 := x_mul_x_sub lam hlt (Ne.symm hc)
    rw [hji, zero_smul, sub_eq_zero] at h1
    rw [h1, smul_smul, ← Units.val_mul, D.mul_eq_one hc, Units.val_one, one_smul]

/-- **Iterated braided commutators of two generators** are iterated `q`-commutators, with the
scalars `χ_i(g_i) ^ n χ_j(g_i)`. -/
theorem iterate_ad_eq_twAd (i j : Fin θ) (n : ℕ) :
    (D.ad (x lam) (group lam) i)^[n] (x lam j) =
      twAd (x lam i) (serreTwists (D.χ j (D.g i) : k) (D.χ i (D.g i) : k) n) (x lam j) := by
  have key : (D.ad (x lam) (group lam) i)^[n] (x lam j) =
      twAd (x lam i) (serreTwists (D.χ j (D.g i) : k) (D.χ i (D.g i) : k) n) (x lam j) ∧
    group lam (D.g i) * (D.ad (x lam) (group lam) i)^[n] (x lam j) * group lam (D.g i)⁻¹ =
      ((D.χ j (D.g i) : k) * (D.χ i (D.g i) : k) ^ n) •
        (D.ad (x lam) (group lam) i)^[n] (x lam j) := by
    induction n with
    | zero => simp [group_mul_x_mul_group]
    | succ n ih =>
      have hc (a b : LinkedHopfAlgebra lam) : group lam (D.g i) * (a * b) * group lam (D.g i)⁻¹ =
          group lam (D.g i) * a * group lam (D.g i)⁻¹ *
            (group lam (D.g i) * b * group lam (D.g i)⁻¹) := by
        simp only [mul_assoc]
        rw [← mul_assoc (group lam (D.g i)⁻¹) (group lam (D.g i)), ← map_mul, inv_mul_cancel,
          map_one, one_mul]
      rw [Function.iterate_succ_apply', FiniteCartanDatum.ad, ih.2, serreTwists_succ, twAd_cons,
        ← ih.1, smul_mul_assoc]
      refine ⟨rfl, ?_⟩
      rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, hc, hc, ih.2, group_mul_x_mul_group]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub]
      congr 2 <;> ring
  exact key.1

/-- **The Serre relation of a simple edge**, with `q_ij = χ_j(g_i)`:
`x_i² x_j - (1 + q_ii) q_ij x_i x_j x_i + q_ii q_ij² x_j x_i² = 0` if `a_ij = -1`. -/
theorem serre_of_cartan_eq_neg_one {i j : Fin θ} (h : D.cartan i j = -1) :
    x lam i ^ 2 * x lam j -
        ((1 + D.χ i (D.g i)) * D.χ j (D.g i) : k) • (x lam i * x lam j * x lam i) +
      (D.χ i (D.g i) * D.χ j (D.g i) ^ 2 : k) • (x lam j * x lam i ^ 2) = 0 := by
  have h1 := iterate_ad_eq_zero (lam := lam) (i := i) (j := j)
    (fun e => by rw [e, D.cartan_diag] at h; omega)
    (CartanDatum.component_eq_of_cartan_ne_zero (by rw [h]; decide))
  rw [iterate_ad_eq_twAd, CartanDatum.serreExp, h] at h1
  change twAd _ (serreTwists _ _ 2) _ = 0 at h1
  rw [← h1]
  simp only [serreTwists_succ, serreTwists_zero, twAd_cons, twAd_nil, mul_sub, sub_mul,
    smul_mul_assoc, mul_smul_comm, pow_two, mul_assoc, pow_zero, pow_one]
  module

/-- **Quantum Serre relations**: if `χ_i(g_i) = v ^ 2` and `χ_j(g_i) = v ^ a_ij`, as for quantum
groups, two generators that are not linked satisfy the Serre relation with Gaussian binomial
coefficients at `v`. -/
theorem qSerre_x_eq_zero {i j : Fin θ} (hij : i ≠ j) (hs : lam.scalar i j = 0)
    (hs' : lam.scalar j i = 0) {v : kˣ} (hi : D.χ i (D.g i) = v ^ 2)
    (hj : D.χ j (D.g i) = v ^ D.cartan i j) :
    qSerre k v (D.serreExp i j) (x lam i) (x lam j) = 0 := by
  have h1 : 1 - (D.serreExp i j : ℤ) = D.cartan i j := by
    have := D.cartan_nonpos i j hij
    rw [CartanDatum.serreExp, Int.toNat_of_nonneg (by omega), sub_sub_cancel]
  rw [qSerre_eq_twAd, h1, ← hj, zpow_ofNat, ← hi, ← iterate_ad_eq_twAd]
  by_cases h : D.component i = D.component j
  · exact iterate_ad_eq_zero hij h
  · have h0 := CartanDatum.cartan_eq_zero_of_component_ne h
    rw [CartanDatum.serreExp, h0]
    change D.ad (x lam) (group lam) i (x lam j) = 0
    rw [FiniteCartanDatum.ad, group_mul_x_mul_group, smul_mul_assoc,
      x_mul_x_of_cartan_eq_zero lam h0 hs hs', sub_self]

/-- **The group is linearly independent** if the linking parameters vanish. -/
theorem linearIndependent_group (h : lam.scalar = 0) : LinearIndependent k (group lam) := by
  let f : LinkedHopfAlgebra lam →ₐ[k] MonoidAlgebra k Γ :=
    lift 0 (MonoidAlgebra.of k Γ) (by simp)
      (fun i j _ _ => Function.iterate_fixed (by simp [FiniteCartanDatum.ad]) _)
      (by simp [FiniteCartanDatum.ad, h])
  refine LinearIndependent.of_comp f.toLinearMap ?_
  have h1 : f.toLinearMap ∘ group lam = MonoidAlgebra.of k Γ := funext fun a => by simp [f]
  rw [h1]
  exact (MonoidAlgebra.basis Γ k).linearIndependent

/-- Two characters as diagonal two by two matrices. -/
def diagonalHom (χ ψ : Γ →* kˣ) : Γ →* Matrix (Fin 2) (Fin 2) k where
  toFun a := Matrix.diagonal ![(χ a : k), ψ a]
  map_one' := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  map_mul' a b := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    ext c
    fin_cases c <;> simp

/-- **The generators are not zero** if the linking parameters vanish. -/
theorem x_ne_zero (h : lam.scalar = 0) (i : Fin θ) : x lam i ≠ 0 := by
  let y : Fin θ → Matrix (Fin 2) (Fin 2) k := Pi.single i (Matrix.single 0 1 1)
  have had (j m : Fin θ) (hjm : j ≠ m) : D.ad y (diagonalHom (D.χ i) 1) j (y m) = 0 := by
    rcases eq_or_ne m i with rfl | hm
    · simp [FiniteCartanDatum.ad, y, Pi.single_eq_of_ne hjm]
    · simp [FiniteCartanDatum.ad, y, Pi.single_eq_of_ne hm]
  let f : LinkedHopfAlgebra lam →ₐ[k] Matrix (Fin 2) (Fin 2) k :=
    lift y (diagonalHom (D.χ i) 1)
      (fun a j => by
        rcases eq_or_ne j i with rfl | hj
        · ext b c
          fin_cases b <;> fin_cases c <;> simp [diagonalHom, y, Matrix.single]
        · simp [y, Pi.single_eq_of_ne hj])
      (fun j m hjm _ => by
        obtain ⟨n, hn⟩ : ∃ n, D.serreExp j m = n + 1 := ⟨(-D.cartan j m).toNat, by
          have := D.cartan_nonpos j m hjm
          rw [CartanDatum.serreExp]
          omega⟩
        rw [hn, Function.iterate_succ_apply, had j m hjm]
        exact Function.iterate_fixed (by simp [FiniteCartanDatum.ad]) n)
      (fun j m hjm _ => by rw [had j m hjm.ne, h]; simp)
  intro h0
  have h1 := congrFun (congrFun (congrArg f h0) 0) 1
  simp [f, y] at h1

/-- **Without generators** the algebra is the group algebra. -/
theorem exists_algEquiv_monoidAlgebra {D : FiniteCartanDatum 0 Γ k} (lam : D.LinkingParameters) :
    ∃ e : LinkedHopfAlgebra lam ≃ₐ[k] MonoidAlgebra k Γ,
      ∀ a, e (group lam a) = MonoidAlgebra.of k Γ a :=
  ⟨.ofAlgHom (lift Fin.elim0 (MonoidAlgebra.of k Γ) (fun _ i => i.elim0) (fun i => i.elim0)
      fun i => i.elim0) (MonoidAlgebra.lift k _ Γ (group lam)) (by ext; simp)
      (hom_ext (fun i => i.elim0) (by simp)), by simp⟩

end Relations

open CartanDatum.Witness in
/-- **Linked generators need not commute**, not even up to a scalar: for the group `ℤ` with
`χ_1 = χ_2⁻¹` and `χ_1(1) = 4` there are linking parameters with `x_1 x_2 ≠ χ_2(g_1) x_2 x_1`. -/
theorem exists_linked :
    ∃ (D : FiniteCartanDatum 2 (Multiplicative ℤ) ℚ) (lam : D.LinkingParameters),
      D.component 0 ≠ D.component 1 ∧
        x lam 0 * x lam 1 ≠ (D.χ 1 (D.g 0) : ℚ) • (x lam 1 * x lam 0) := by
  let q : ℚˣ := Units.mk0 2 two_ne_zero
  have hA (i j : Fin 2) (h : i ≠ j) : typeA1A1.cartan i j = 0 := by
    fin_cases i <;> fin_cases j <;> first | rfl | exact (h rfl).elim
  let D : FiniteCartanDatum 2 (Multiplicative ℤ) ℚ :=
    { toCartanDatum := typeA1A1
      isSemisimple := ⟨CartanDatum.isFiniteType_of_fin_two _ (by decide), by decide⟩
      g := fun _ => .ofAdd 1
      χ := ![zpowersHom _ (q * q), zpowersHom _ (q * q)⁻¹]
      ne_one := fun i h => by
        have h1 := congrArg (fun u : ℚˣ => (u : ℚ)) h
        fin_cases i <;> simp [q] at h1 <;> norm_num at h1
      cartan_condition := fun i j => by
        fin_cases i <;> fin_cases j <;> simp [typeA1A1, pow_two] }
  have hc (i j : Fin 2) (h : D.component i = D.component j) : i = j :=
    congrArg (Quot.lift id fun i j h => by_contra fun hij => h (hA i j hij)) h
  let lam : D.LinkingParameters :=
    { scalar := Pi.single 0 (Pi.single 1 (-2 / 3))
      of_ne_zero := fun i j h => by
        obtain rfl : i = 0 := by_contra fun hi => h (by simp [Pi.single_eq_of_ne hi])
        obtain rfl : j = 1 := by_contra fun hj => h (by simp [Pi.single_eq_of_ne hj])
        exact ⟨by decide, fun h => absurd (hc 0 1 h) (by decide), by decide, by
          ext
          simp [D]⟩ }
  refine ⟨D, lam, fun h => absurd (hc 0 1 h) (by decide), fun h => ?_⟩
  let f : LinkedHopfAlgebra lam →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ :=
    lift ![!![0, 1; 0, 0], !![0, 0; 2, 0]] (diagonalHom (zpowersHom _ q) (zpowersHom _ q⁻¹))
      (fun a i => by
        ext b c
        fin_cases i <;> fin_cases b <;> fin_cases c <;>
          simp [diagonalHom, D, q, Matrix.mul_apply, mul_zpow]
        ring)
      (fun i j hij h => (hij (hc i j h)).elim)
      (fun i j hij _ => by
        obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
        ext b c
        fin_cases b <;> fin_cases c <;>
          simp [FiniteCartanDatum.ad, diagonalHom, D, lam, q, Matrix.mul_apply]
        all_goals norm_num)
  have h1 := congrFun (congrFun (congrArg f h) 0) 0
  simp [f, Matrix.mul_apply] at h1

/-! ### Quantum groups -/

section QuantumGroup

/-- Renaming the vertices keeps Cartan data semisimple. -/
theorem isSemisimple_comapDatum {I J : Type*} [Fintype I] [Fintype J] {C : CartanDatum I}
    (hC : C.IsSemisimple) (e : J ≃ I) : (PositivityRoute.comapDatum C e).IsSemisimple := by
  refine ⟨fun β hβ => ?_, fun S hS hc => ?_⟩
  · have h := hC.1 (β ∘ e.symm) fun h => hβ (funext fun j => by simpa using congrFun h (e j))
    simpa [CartanDatum.rootNorm, CartanDatum.form, CartanDatum.toWeight, CartanDatum.simpleRoot,
      PositivityRoute.comapDatum, Finset.sum_apply,
      ← e.sum_comp] using h
  · obtain ⟨i, hi, hd⟩ := hC.2 (S.map e.toEmbedding) hS.map fun i hi j hj h =>
      hc (e.symm i) (by simpa using hi) (e.symm j) (by simpa using hj)
        (by simpa [CartanDatum.IsLinked, PositivityRoute.comapDatum] using h)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
    exact ⟨j, hj, hd⟩

/-- **Coproducts of quantum groups.** A map of algebras from `U_q(𝔤)` to `U(D, λ)` that sends `E_i`
and `F_i K_i` to generators with the same group element, and `K_i` to that element, is compatible
with the coproducts, where the coproduct `E_i ⊗ K_i + 1 ⊗ E_i` of `U_q(𝔤)` is read in the opposite
order. -/
theorem comul_uq {C : CartanDatum (Fin n)} {q : kˣ} {D : FiniteCartanDatum θ Γ k}
    (lam : D.LinkingParameters) {e f : Fin n → Fin θ}
    (φ : Uq k q (RootDatum.rootLattice C) →ₐ[k] LinkedHopfAlgebra lam)
    (hφ : ∀ i, φ (Uq.E k q _ i) = x lam (e i) ∧
      φ (Uq.F k q _ i) = x lam (f i) * group lam (D.g (e i))⁻¹ ∧
      φ (Uq.K k q _ (Finsupp.single i 1)) = group lam (D.g (e i)))
    (hef : ∀ i, D.g (f i) = D.g (e i)) (u : Uq k q (RootDatum.rootLattice C)) :
    Coalgebra.comul (R := k) (φ u) = TensorProduct.map φ.toLinearMap φ.toLinearMap
      (TensorProduct.comm k _ _ (Coalgebra.comul (R := k) u)) := by
  have hr (i) : (RootDatum.rootLattice C).root i = Finsupp.single i 1 := rfl
  have hK (i) : φ (Uq.K k q _ (-Finsupp.single i 1)) = group lam (D.g (e i))⁻¹ := by
    have h1 := congrArg φ (Uq.K_neg_mul_K (k := k) (q := q) (R := RootDatum.rootLattice C)
      (Finsupp.single i 1))
    rw [map_mul, map_one, (hφ i).2.2] at h1
    exact left_inv_eq_right_inv h1 (by rw [← map_mul, mul_inv_cancel, map_one])
  have h1 : (comulHom lam).comp φ = (Algebra.TensorProduct.map φ φ).comp
      ((Algebra.TensorProduct.comm k _ _).toAlgHom.comp
        (Uq.comul k q (RootDatum.rootLattice C))) := by
    refine Uq.hom_ext_rootLattice (fun i => ?_) (fun i => ?_) fun i => ?_
    · simp [(hφ i).1, (hφ i).2.2, hr, add_comm]
    · have hg : group lam (D.g (f i)) * group lam (D.g (e i))⁻¹ = 1 := by
        rw [hef, ← map_mul, mul_inv_cancel, map_one]
      simp [(hφ i).2.1, hr, hK, add_mul, hg, add_comm]
    · simp [(hφ i).2.2]
  exact DFunLike.congr_fun h1 u

/-- The datum of a quantum group: two copies of its Cartan matrix, the second one with the inverse
characters. -/
def uqDatum (C : CartanDatum (Fin n)) (hC : C.IsSemisimple) (q : kˣ)
    (hq : ∀ i, q ^ (2 * C.d i) ≠ 1) (g : Fin n → Γ) (χ : Fin n → Γ →* kˣ)
    (h : ∀ i j, χ j (g i) = q ^ C.pairing i j) : FiniteCartanDatum (n + n) Γ k where
  toCartanDatum := PositivityRoute.comapDatum (CartanDatum.FiniteTypes.sum C C) finSumFinEquiv.symm
  isSemisimple := isSemisimple_comapDatum ⟨(CartanDatum.FiniteTypes.isFiniteType_sum_iff C C).2
    ⟨hC.1, hC.1⟩, (CartanDatum.FiniteTypes.isNormalized_sum_iff C C).2 ⟨hC.2, hC.2⟩⟩ _
  g := Sum.elim g g ∘ finSumFinEquiv.symm
  χ := Sum.elim χ χ⁻¹ ∘ finSumFinEquiv.symm
  ne_one i := by
    have hii (i) : χ i (g i) ≠ 1 := by
      rw [h, CartanDatum.pairing, C.cartan_diag, mul_comm]
      exact_mod_cast hq i
    change Sum.elim χ χ⁻¹ (finSumFinEquiv.symm i) (Sum.elim g g (finSumFinEquiv.symm i)) ≠ 1
    cases finSumFinEquiv.symm i <;> simp [hii]
  cartan_condition i j := by
    have hh (i j) : χ j (g i) * χ i (g j) = χ i (g i) ^ C.cartan i j := by
      rw [h, h, h, ← zpow_add, ← zpow_mul, CartanDatum.pairing, CartanDatum.pairing,
        CartanDatum.pairing, ← C.symm i j, C.cartan_diag]
      congr 1
      ring
    have hc (i j) : χ j (g i) = χ i (g j) := by
      rw [h, h, CartanDatum.pairing, C.symm i j, CartanDatum.pairing]
    change Sum.elim χ χ⁻¹ (finSumFinEquiv.symm j) (Sum.elim g g (finSumFinEquiv.symm i)) *
      Sum.elim χ χ⁻¹ (finSumFinEquiv.symm i) (Sum.elim g g (finSumFinEquiv.symm j)) =
      Sum.elim χ χ⁻¹ (finSumFinEquiv.symm i) (Sum.elim g g (finSumFinEquiv.symm i)) ^
        Matrix.fromBlocks C.cartan 0 0 C.cartan (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
    rcases finSumFinEquiv.symm i with i | i <;> rcases finSumFinEquiv.symm j with j | j
    · exact hh i j
    · simp [hc i j]
    · simp [hc i j]
    · simpa [mul_comm] using congrArg (·⁻¹) (hh i j)

variable {C : CartanDatum (Fin n)} (hC : C.IsSemisimple) {q : kˣ} (hq : ∀ i, q ^ (2 * C.d i) ≠ 1)
  {g : Fin n → Γ} {χ : Fin n → Γ →* kˣ} (h : ∀ i j, χ j (g i) = q ^ C.pairing i j)

/-- The group elements of the datum of a quantum group. -/
theorem uqDatum_g (i : Fin n ⊕ Fin n) :
    (uqDatum C hC q hq g χ h).g (finSumFinEquiv i) = Sum.elim g g i :=
  congrArg (Sum.elim g g) (finSumFinEquiv.symm_apply_apply i)

/-- The characters of the datum of a quantum group. -/
theorem uqDatum_χ (i : Fin n ⊕ Fin n) :
    (uqDatum C hC q hq g χ h).χ (finSumFinEquiv i) = Sum.elim χ χ⁻¹ i :=
  congrArg (Sum.elim χ χ⁻¹) (finSumFinEquiv.symm_apply_apply i)

/-- The Cartan matrix of the datum of a quantum group. -/
theorem uqDatum_cartan (i j : Fin n ⊕ Fin n) :
    (uqDatum C hC q hq g χ h).cartan (finSumFinEquiv i) (finSumFinEquiv j) =
      Matrix.fromBlocks C.cartan 0 0 C.cartan i j :=
  congrArg₂ (Matrix.fromBlocks C.cartan 0 0 C.cartan) (finSumFinEquiv.symm_apply_apply i)
    (finSumFinEquiv.symm_apply_apply j)

/-- The two copies of the Cartan matrix have no common component. -/
theorem uqDatum_component_ne (i j : Fin n) :
    (uqDatum C hC q hq g χ h).component (finSumFinEquiv (Sum.inl i)) ≠
      (uqDatum C hC q hq g χ h).component (finSumFinEquiv (Sum.inr j)) := fun e => by
  have h1 := congrArg (Quot.lift (fun a => (finSumFinEquiv.symm a).isLeft) fun a b hab => by
    change Matrix.fromBlocks C.cartan 0 0 C.cartan (finSumFinEquiv.symm a) (finSumFinEquiv.symm b)
      ≠ 0 at hab
    generalize finSumFinEquiv.symm a = a at hab ⊢
    generalize finSumFinEquiv.symm b = b at hab ⊢
    cases a <;> cases b <;> simp_all) e
  change (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i))).isLeft =
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))).isLeft at h1
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h1
  exact Bool.noConfusion h1

/-- The linking parameters `(q_i⁻¹ - q_i)⁻¹` of a quantum group, between the two copies of a
vertex. -/
def uqLinking (hg : ∀ i, g i * g i ≠ 1) : (uqDatum C hC q hq g χ h).LinkingParameters where
  scalar a b := Matrix.fromBlocks 0 (Matrix.diagonal fun i =>
    (((q ^ C.d i)⁻¹ : kˣ) - (q ^ C.d i : kˣ) : k)⁻¹) 0 0 (finSumFinEquiv.symm a)
      (finSumFinEquiv.symm b)
  of_ne_zero a b hab := by
    obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective a
    obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective b
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hab
    rcases a with i | i <;> rcases b with j | j
    · simp at hab
    · obtain rfl : i = j := by
        by_contra hij
        simp [hij] at hab
      refine ⟨?_, uqDatum_component_ne hC hq h i i, ?_, ?_⟩
      · change (i : ℕ) < n + i
        omega
      · rw [uqDatum_g, uqDatum_g]
        exact hg i
      · rw [uqDatum_χ, uqDatum_χ]
        exact mul_inv_cancel (χ i)
    · simp at hab
    · simp at hab

/-- The values of the linking parameters of a quantum group. -/
theorem uqLinking_scalar (hg : ∀ i, g i * g i ≠ 1) (i j : Fin n ⊕ Fin n) :
    (uqLinking hC hq h hg).scalar (finSumFinEquiv i) (finSumFinEquiv j) =
      Matrix.fromBlocks 0 (Matrix.diagonal fun i =>
        (((q ^ C.d i)⁻¹ : kˣ) - (q ^ C.d i : kˣ) : k)⁻¹) 0 0 i j :=
  congrArg₂ (Matrix.fromBlocks 0 (Matrix.diagonal fun i =>
    (((q ^ C.d i)⁻¹ : kˣ) - (q ^ C.d i : kˣ) : k)⁻¹) 0 0) (finSumFinEquiv.symm_apply_apply i)
      (finSumFinEquiv.symm_apply_apply j)

/-- **Quantum groups**: `U_q(𝔤)` maps onto the Hopf algebra `U(D, λ)` of its datum, if the `g_i`
generate the group, by `E_i ↦ x_i`, `F_i ↦ x_(n + i) g_i⁻¹` and `K_i ↦ g_i`. -/
theorem exists_surjective_uq (hg : ∀ i, g i * g i ≠ 1) (hΓ : Subgroup.closure (Set.range g) = ⊤) :
    ∃ φ : Uq k q (RootDatum.rootLattice C) →ₐ[k] LinkedHopfAlgebra (uqLinking hC hq h hg),
      Function.Surjective φ ∧
      (∀ u, Coalgebra.comul (R := k) (φ u) = TensorProduct.map φ.toLinearMap φ.toLinearMap
        (TensorProduct.comm k _ _ (Coalgebra.comul (R := k) u))) ∧
      ∀ i, φ (Uq.E k q _ i) = x _ (finSumFinEquiv (Sum.inl i)) ∧
        φ (Uq.F k q _ i) = x _ (finSumFinEquiv (Sum.inr i)) * group _ (g i)⁻¹ ∧
        φ (Uq.K k q _ (Finsupp.single i 1)) = group _ (g i) := by
  set lam := uqLinking hC hq h hg
  have hE (a : Γ) (j : Fin n) : group lam a * x lam (finSumFinEquiv (Sum.inl j)) * group lam a⁻¹ =
      (χ j a : k) • x lam (finSumFinEquiv (Sum.inl j)) := by
    rw [group_mul_x_mul_group, uqDatum_χ, Sum.elim_inl]
  have hF (a : Γ) (j : Fin n) : group lam a * x lam (finSumFinEquiv (Sum.inr j)) * group lam a⁻¹ =
      ((χ j a)⁻¹ : kˣ) • x lam (finSumFinEquiv (Sum.inr j)) := by
    rw [group_mul_x_mul_group, uqDatum_χ, Sum.elim_inr]
    rfl
  have hpow (i j : Fin n) : χ j (g i) = (q ^ C.d i) ^ C.cartan i j := by
    rw [h, CartanDatum.pairing, zpow_mul, zpow_natCast]
  have hEF (i j : Fin n) : x lam (finSumFinEquiv (Sum.inl i)) *
        (x lam (finSumFinEquiv (Sum.inr j)) * group lam (g j)⁻¹) -
      x lam (finSumFinEquiv (Sum.inr j)) * group lam (g j)⁻¹ * x lam (finSumFinEquiv (Sum.inl i)) =
      lam.scalar (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j)) •
        (group lam (g j)⁻¹ - group lam (g i)) := by
    have h1 := x_mul_x_sub lam (show finSumFinEquiv (Sum.inl i) < finSumFinEquiv (Sum.inr j) by
      change (i : ℕ) < n + j
      omega) (uqDatum_component_ne hC hq h i j)
    rw [uqDatum_χ, uqDatum_g, uqDatum_g, Sum.elim_inl, Sum.elim_inr, Sum.elim_inr] at h1
    have h3 := congrArg (· * group lam (g j)⁻¹) h1
    simp only [sub_mul, smul_mul_assoc, one_mul, ← map_mul, mul_inv_cancel_right] at h3
    have h4 : (χ i (g j)⁻¹ : k) = (χ⁻¹ j (g i) : kˣ) := by
      rw [map_inv, Pi.inv_apply, MonoidHom.inv_apply, h, h, CartanDatum.pairing, C.symm,
        CartanDatum.pairing]
    rw [← h3, mul_assoc _ (group lam (g j)⁻¹), group_mul_of_action group_mul_x_mul_group,
      uqDatum_χ, Sum.elim_inl, h4, mul_smul_comm, mul_assoc, mul_assoc]
  obtain ⟨φ, hφ⟩ : ∃ φ : Uq k q (RootDatum.rootLattice C) →ₐ[k] LinkedHopfAlgebra lam,
      ∀ i, φ (Uq.E k q _ i) = x lam (finSumFinEquiv (Sum.inl i)) ∧
        φ (Uq.F k q _ i) = x lam (finSumFinEquiv (Sum.inr i)) * group lam (g i)⁻¹ ∧
        φ (Uq.K k q _ (Finsupp.single i 1)) = group lam (g i) := by
    refine ⟨Uq.liftRootLattice (fun i => x lam (finSumFinEquiv (Sum.inl i)))
      (fun i => x lam (finSumFinEquiv (Sum.inr i)) * group lam (g i)⁻¹)
      (fun i => (group lam).toHomUnits (g i)) ?_ ?_ ?_ ?_ ?_ ?_ ?_, fun i =>
        ⟨Uq.liftRootLattice_E .., Uq.liftRootLattice_F .., Uq.liftRootLattice_K_single ..⟩⟩
    · intro i j
      rw [← map_mul, mul_comm, map_mul]
    · intro i j
      rw [← map_inv, ← hpow]
      exact hE (g i) j
    · intro i j
      rw [← map_inv]
      change group lam (g i) * (x lam (finSumFinEquiv (Sum.inr j)) * group lam (g j)⁻¹) *
        group lam (g i)⁻¹ = _
      rw [← mul_assoc, mul_assoc _ (group lam (g j)⁻¹), ← map_mul, mul_comm (g j)⁻¹, map_mul,
        ← mul_assoc, hF, smul_mul_assoc, hpow, zpow_neg]
      rfl
    · intro i
      rw [hEF, uqLinking_scalar, Matrix.fromBlocks_apply₁₂, Matrix.diagonal_apply_eq, ← neg_sub,
        inv_neg, neg_smul, ← smul_neg, neg_sub, ← map_inv]
      rfl
    · intro i j hij
      rw [← sub_eq_zero, hEF, uqLinking_scalar, Matrix.fromBlocks_apply₁₂,
        Matrix.diagonal_apply_ne _ hij, zero_smul]
    · intro i j hij
      have h1 := qSerre_x_eq_zero lam (i := finSumFinEquiv (Sum.inl i))
        (j := finSumFinEquiv (Sum.inl j)) (v := q ^ C.d i) (by simpa using hij)
        (by rw [uqLinking_scalar]; rfl) (by rw [uqLinking_scalar]; rfl)
        (by rw [uqDatum_χ, uqDatum_g, Sum.elim_inl, Sum.elim_inl, hpow, C.cartan_diag]; rfl)
        (by rw [uqDatum_χ, uqDatum_g, uqDatum_cartan]; exact hpow i j)
      rwa [CartanDatum.serreExp, uqDatum_cartan] at h1
    · intro i j hij
      have h1 := qSerre_x_eq_zero lam (i := finSumFinEquiv (Sum.inr i))
        (j := finSumFinEquiv (Sum.inr j)) (v := (q ^ C.d i)⁻¹) (by simpa using hij)
        (by rw [uqLinking_scalar]; rfl) (by rw [uqLinking_scalar]; rfl)
        (by
          rw [uqDatum_χ, uqDatum_g, Sum.elim_inr, Sum.elim_inr, Pi.inv_apply, MonoidHom.inv_apply,
            hpow, C.cartan_diag, inv_pow]
          rfl)
        (by
          rw [uqDatum_χ, uqDatum_g, uqDatum_cartan, inv_zpow]
          exact congrArg (·⁻¹) (hpow i j))
      rw [CartanDatum.serreExp, uqDatum_cartan, qSerre_inv] at h1
      have hG (i j : Fin n) : group lam (g i)⁻¹ * x lam (finSumFinEquiv (Sum.inr j)) =
          (χ j (g i) : k) • (x lam (finSumFinEquiv (Sum.inr j)) * group lam (g i)⁻¹) := by
        rw [group_mul_of_action group_mul_x_mul_group, uqDatum_χ, Sum.elim_inr]
        simp
      refine qSerre_mul_right_eq_zero _ _ (hG i i) (hG i j) ?_ ?_ h1
      · rw [hG, h, h, CartanDatum.pairing, C.symm, CartanDatum.pairing]
      · rw [← map_mul, ← map_mul, mul_comm]
  refine ⟨φ, fun u => ?_, comul_uq lam (e := fun i => finSumFinEquiv (Sum.inl i))
    (f := fun i => finSumFinEquiv (Sum.inr i)) φ (by simpa only [uqDatum_g, Sum.elim_inl] using hφ)
      fun i => by rw [uqDatum_g, uqDatum_g]; rfl, hφ⟩
  have hG (a : Γ) : group lam a ∈ φ.range ∧ group lam a⁻¹ ∈ φ.range := by
    have ha : a ∈ Subgroup.closure (Set.range g) := hΓ ▸ Subgroup.mem_top a
    induction ha using Subgroup.closure_induction with
    | mem a ha =>
      obtain ⟨i, rfl⟩ := ha
      refine ⟨⟨_, (hφ i).2.2⟩, Uq.K k q _ (-Finsupp.single i 1), ?_⟩
      have h1 := congrArg φ (Uq.K_mul_K (k := k) (q := q) (R := RootDatum.rootLattice C)
        (-Finsupp.single i 1) (Finsupp.single i 1))
      rw [neg_add_cancel, Uq.K_zero, map_mul, map_one, (hφ i).2.2] at h1
      exact left_inv_eq_right_inv h1 (by rw [← map_mul, mul_inv_cancel, map_one])
    | one => simp [one_mem]
    | mul a b _ _ ha hb =>
      rw [mul_inv_rev, map_mul, map_mul]
      exact ⟨mul_mem ha.1 hb.1, mul_mem hb.2 ha.2⟩
    | inv a _ ha => exact ⟨ha.2, by rw [inv_inv]; exact ha.1⟩
  change u ∈ φ.range
  induction u using LinkedHopfAlgebra.induction_on with
  | scalar r => exact algebraMap_mem _ r
  | x i =>
    obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i
    · exact ⟨_, (hφ i).1⟩
    · have h1 : φ (Uq.F k q _ i) * group lam (g i) ∈ φ.range :=
        mul_mem ⟨_, rfl⟩ (hG _).1
      rwa [(hφ i).2.1, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at h1
  | group a => exact (hG a).1
  | add a b ha hb => exact add_mem ha hb
  | mul a b ha hb => exact mul_mem ha hb

end QuantumGroup

end FurtherTheorems.PointedHopf.LinkedSanity

end
