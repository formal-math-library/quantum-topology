/-
The torus at a level of refined Chern–Simons theory.
-/
import Canon.DAHA.TypeA.KnotOperator
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.Alcove
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.Basis
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.Norm
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.Window
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.WordValue
import Canon.Lemmas.DAHA.TypeA.SigmaWord
import Canon.Lemmas.DAHA.TypeA.Stable.Divisibility
import Canon.Lemmas.DAHA.TypeA.Stable.Parameters
import Canon.Lemmas.DAHA.TypeA.Stable.Triangular

/-!
# The levels of refined Chern–Simons theory

At a level the partitions with at most `N` parts and `μ_1 - μ_N ≤ k` have specialised Macdonald
polynomials, which are eigenvectors at their points, and there are bases of them.  In such a basis
`S` is a multiple of the Fourier transform and `T` a multiple of the twist.

## Main results

* `DAHA.TypeA.exists_isMacdonaldSpecialization`, `DAHA.TypeA.IsMacdonaldSpecialization.unique`:
  the specialisations.
* `DAHA.TypeA.exists_isTorusBasis`: a basis of Macdonald polynomials.
* `DAHA.TypeA.exists_refinedS_unit`, `DAHA.TypeA.exists_refinedT_unit`: `S` and `T`.
-/

noncomputable section

open Finset MvPolynomial

namespace DAHA.TypeA

variable {n k β : ℕ} {r v : ℂˣ}

/-! ### Levels -/

/-- The order of `q` exceeds `β N`. -/
theorem IsRefinedLevel.lt_order (hL : IsRefinedLevel n k β r v) :
    β * (n + 1) < k + β * (n + 1) := by
  have := hL.level_pos
  omega

/-- The unit `q` is a primitive root. -/
theorem IsRefinedLevel.isPrimitiveRoot_sq (hL : IsRefinedLevel n k β r v) :
    IsPrimitiveRoot (r ^ 2) (k + β * (n + 1)) :=
  IsPrimitiveRoot.coe_units_iff.1 (by simpa using hL.primitive)

/-- The square root of `t`. -/
theorem IsRefinedLevel.sq_root (hL : IsRefinedLevel n k β r v) : v ^ 2 = (r ^ 2) ^ β := by
  rw [hL.root_eq, ← pow_mul, ← pow_mul, mul_comm]

/-- The Gaussian of the level is well defined. -/
theorem IsRefinedLevel.gaussian_periodic (hL : IsRefinedLevel n k β r v)
    (hroot : r ^ ((k + β * (n + 1)) * (k + β)) = 1) :
    (r ^ (1 - (β : ℤ) * n)) ^ (k + β * (n + 1)) * (r ^ 2) ^ (k + β * (n + 1)).choose 2 = 1 := by
  set M := k + β * (n + 1) with hM
  have h2 : 2 * ((M.choose 2 : ℕ) : ℤ) = M * ((M : ℤ) - 1) := by
    have hd : 2 * M.choose 2 = M * (M - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self M).two_dvd]
    have hM0 : 1 ≤ M := by have := hL.level_pos; omega
    rw [← Nat.cast_one, ← Nat.cast_sub hM0]
    exact_mod_cast hd
  have hc := hroot
  rw [← zpow_natCast r] at hc
  rw [← zpow_natCast (r ^ (1 - (β : ℤ) * n)), ← zpow_mul, ← pow_mul, ← zpow_natCast r, ← zpow_add]
  convert hc using 2
  push_cast
  rw [h2]
  have hMz : (M : ℤ) = k + β * (n + 1) := by rw [hM]; push_cast; ring
  rw [hMz]
  ring

/-- The scalar of the Gaussian of the level is that of `τ₊`. -/
theorem IsRefinedLevel.gaussian_scalar (hL : IsRefinedLevel n k β r v) :
    r⁻¹ = (r ^ 2)⁻¹ * r ^ (1 - (β : ℤ) * n) * v ^ n := by
  rw [hL.root_eq, ← pow_mul, ← zpow_natCast r 2, ← zpow_natCast r (β * n), ← zpow_neg_one,
    ← zpow_neg, ← zpow_add, ← zpow_add]
  congr 1
  push_cast
  ring

/-! ### Specialisations -/

/-- The values of integer Laurent polynomials in two regular units are the values of the
rational functions they give. -/
theorem isRationalValue_of_mem_parameterPairs {σ : Type*} {p : σ → ℂ}
    {R V : (FractionRing (MvPolynomial σ ℚ))ˣ}
    (hR : IsRationalValue p (R : FractionRing (MvPolynomial σ ℚ)) (r : ℂ))
    (hV : IsRationalValue p (V : FractionRing (MvPolynomial σ ℚ)) (v : ℂ))
    {x : FractionRing (MvPolynomial σ ℚ)} {z : ℂ} (h : (x, z) ∈ parameterPairs R V r v) :
    IsRationalValue p x z := by
  obtain ⟨F, hF⟩ := h
  rw [← mem_valuePairs (a := (x, z)), ← hF]
  clear hF
  induction F using AddMonoidAlgebra.induction_linear with
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add a b ha hb => rw [map_add]; exact add_mem ha hb
  | single d c =>
    rw [show (AddMonoidAlgebra.single d c : AddMonoidAlgebra ℤ (ℤ × ℤ)) =
        c • AddMonoidAlgebra.single d 1 by simp [AddMonoidAlgebra.smul_single], map_zsmul]
    refine zsmul_mem ?_ c
    rw [RingHom.prod_apply, parameterEval_single, parameterEval_single, Units.val_mul,
      Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val,
      Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val]
    exact (hR.zpow r.ne_zero _).mul (hV.zpow v.ne_zero _)

/-- A specialisation is unique. -/
theorem IsMacdonaldSpecialization.unique {μ : YoungDiagram} {Q Q' : Laurent ℂ n}
    (h : IsMacdonaldSpecialization r v μ Q) (h' : IsMacdonaldSpecialization r v μ Q') : Q = Q' := by
  obtain ⟨R, V, G, hR, hV, hG, hQ⟩ := h
  obtain ⟨R', V', G', hR', hV', hG', hQ'⟩ := h'
  obtain rfl : R = R' := Units.ext (hR.trans hR'.symm)
  obtain rfl : V = V' := Units.ext (hV.trans hV'.symm)
  obtain rfl := hG.unique (independentParameters_sq_variables hR hV) hG'
  exact AddMonoidAlgebra.ext (Finsupp.ext fun a => (hQ a).unique (hQ' a))

/-- The variables as units of the field of rational functions. -/
theorem exists_variable_units : ∃ R V : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ,
    (R : FractionRing (MvPolynomial (Fin 2) ℚ)) = algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 0) ∧
      (V : FractionRing (MvPolynomial (Fin 2) ℚ)) =
        algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 1) := by
  have h : ∀ i : Fin 2,
      algebraMap (MvPolynomial (Fin 2) ℚ) (FractionRing (MvPolynomial (Fin 2) ℚ)) (X i) ≠ 0 :=
    fun i h => X_ne_zero i (IsFractionRing.injective _ _ (h.trans (map_zero _).symm))
  exact ⟨Units.mk0 _ (h 0), Units.mk0 _ (h 1), rfl, rfl⟩

/-- **The specialisation of a partition with at most `N` parts and `μ_1 - μ_N ≤ k`.** -/
theorem exists_isMacdonaldSpecialization (hL : IsRefinedLevel n k β r v)
    [NeZero (k + β * (n + 1))] {μ : YoungDiagram}
    (hn : μ.colLen 0 ≤ n + 1) (hgap : μ.rowLen 0 ≤ μ.rowLen n + k) :
    ∃ Q : Laurent ℂ n, IsMacdonaldSpecialization r v μ Q ∧
      IsPointEigenvector (r ^ 2) v (partitionPoint n (k + β * (n + 1)) β μ) Q ∧
      (μ = ⊥ → Q = 1) ∧
      setWeight (r ^ 2) β n (univ.image (partitionPoint n (k + β * (n + 1)) β μ)) / evalRho v Q =
        pointWeight (r ^ 2) β (rhoPoint n (k + β * (n + 1)) β) *
          (evalRho v Q / macdonaldNormRatio n β (r ^ 2) μ) := by
  have hq := hL.isPrimitiveRoot_sq
  obtain ⟨R, V, hR, hV⟩ := exists_variable_units
  obtain ⟨G, Q, d₀, d, hG, hd, hd0, hlift, hs, hlead, htri, hval, hY⟩ :=
    exists_specialised_macdonald (independentParameters_variables hR hV) hL.beta_pos hq
      hL.sq_root μ hn (by omega)
  have hR' : IsRationalValue ![(r : ℂ), (v : ℂ)] (R : FractionRing (MvPolynomial (Fin 2) ℚ)) r :=
    hR ▸ isRationalValue_X ![(r : ℂ), (v : ℂ)] 0
  have hV' : IsRationalValue ![(r : ℂ), (v : ℂ)] (V : FractionRing (MvPolynomial (Fin 2) ℚ)) v :=
    hV ▸ isRationalValue_X ![(r : ℂ), (v : ℂ)] 1
  have hd' := isRationalValue_of_mem_parameterPairs hR' hV' hd
  refine ⟨Q, ⟨R, V, G, hR, hV, hG, fun a => ?_⟩,
    ⟨hs, hval, fun b hb => by rw [hY b hb, evalPoint_partitionPoint hq.pow_eq_one hL.sq_root]⟩,
    fun hμ => ?_, setWeight_div_evalRho (independentParameters_variables hR hV) hL.beta_pos hq
      hL.sq_root hL.lt_order hn (by omega) hG hd hd0 hlift hval⟩
  · have h := (isRationalValue_of_mem_parameterPairs hR' hV' (hlift a)).div hd' hd0
    simpa only [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
      mul_div_cancel_left₀ _ (hd'.ne_zero hd0), mul_div_cancel_left₀ _ hd0] using h
  · subst hμ
    have h0 : partitionExponent n (⊥ : YoungDiagram) = 0 := funext fun j => by
      simp [partitionExponent, rowLen_bot]
    refine AddMonoidAlgebra.ext (Finsupp.ext fun a => ?_)
    rw [h0] at hlead
    rcases eq_or_ne a 0 with rfl | ha
    · rw [hlead]
      simp [AddMonoidAlgebra.one_def]
    · have hz : Q.coeff a = 0 := by
        by_contra hQa
        obtain ⟨hnn, -, hsum⟩ := htri a hQa
        refine ha (funext fun j => ?_)
        have hle := Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ j)
        rw [hsum] at hle
        have := hnn j
        simp [partialSum, rowLen_bot] at hle
        exact le_antisymm hle this
      simp [hz, AddMonoidAlgebra.one_def, ha]

/-- A specialisation of the alcove is an eigenvector at the point of the partition. -/
theorem IsMacdonaldSpecialization.isPointEigenvector (hL : IsRefinedLevel n k β r v)
    {μ : YoungDiagram} {Q : Laurent ℂ n} (h : IsMacdonaldSpecialization r v μ Q)
    (hn : μ.colLen 0 ≤ n + 1) (hgap : μ.rowLen 0 ≤ μ.rowLen n + k) :
    IsPointEigenvector (r ^ 2) v (partitionPoint n (k + β * (n + 1)) β μ) Q := by
  have : NeZero (k + β * (n + 1)) := ⟨by have := hL.level_pos; omega⟩
  obtain ⟨Q', hQ', hP, -, -⟩ := exists_isMacdonaldSpecialization hL hn hgap
  rwa [h.unique hQ']

/-- An eigenvector at every admissible point. -/
theorem IsRefinedLevel.exists_pointEigenvectors (hL : IsRefinedLevel n k β r v)
    [NeZero (k + β * (n + 1))] :
    ∃ P : (Fin (n + 1) → ZMod (k + β * (n + 1))) → Laurent ℂ n,
      ∀ p, IsAdmissiblePoint β p → IsPointEigenvector (r ^ 2) v p (P p) := by
  classical
  obtain ⟨R, V, hR, hV⟩ := exists_variable_units
  choose! P hP using fun p (hp : IsAdmissiblePoint β p) =>
    exists_isPointEigenvector (n := n) (independentParameters_variables hR hV) hL.beta_pos
      hL.isPrimitiveRoot_sq hL.sq_root hL.lt_order hp
  exact ⟨P, hP⟩

/-- The point `X_j = q^(μ_j) t^(ρ_j)` with `ρ` centred is the inverse of the spectral point. -/
theorem evalSpectrum_eq (hL : IsRefinedLevel n k β r v) [NeZero (k + β * (n + 1))]
    (μ : YoungDiagram) (f : Laurent ℂ n) :
    evalSpectrum n (r ^ 2) (v ^ 2) μ (degreeScale (v ^ n)⁻¹ f) =
      evalPoint (pointCoord (r ^ 2) v (partitionPoint n (k + β * (n + 1)) β μ)) (invertVars f) := by
  rw [evalPoint_partitionPoint hL.isPrimitiveRoot_sq.pow_eq_one hL.sq_root, spectralEval_invertVars]

/-! ### Bases -/

/-- The point of the empty partition. -/
theorem partitionPoint_bot (n M β : ℕ) :
    partitionPoint n M β ⊥ = rhoPoint n M β := by
  funext j
  simp [partitionPoint, rhoPoint, rowLen_bot]

/-- **A basis of Macdonald polynomials.** -/
theorem exists_isTorusBasis (hL : IsRefinedLevel n k β r v) :
    ∃ (B : Finset YoungDiagram) (P : B → Laurent ℂ n)
      (b : Module.Basis B ℂ (TorusSpace n r v)), IsTorusBasis k r v B P b := by
  classical
  have : NeZero (k + β * (n + 1)) := ⟨by have := hL.level_pos; omega⟩
  obtain ⟨E, hE⟩ := hL.exists_pointEigenvectors
  choose μ hn hk hlt hS using fun S : {S // S ∈ admissibleSets n (k + β * (n + 1)) β} =>
    Window.exists_image_eq hL.beta_pos hL.lt_order S.2
  have himg : ∀ (ν : YoungDiagram) (σ : Equiv.Perm (Fin (n + 1))),
      univ.image (partitionPoint n (k + β * (n + 1)) β ν ∘ σ) =
        univ.image (partitionPoint n (k + β * (n + 1)) β ν) := fun ν σ => by
    rw [← image_image, image_univ_of_surjective σ.surjective]
  set B := univ.image μ
  have hB : ∀ ν, ν ∈ B ↔
      ν.colLen 0 ≤ n + 1 ∧ ν.rowLen 0 ≤ ν.rowLen n + k ∧ ν.rowLen 0 < k + β := fun ν => by
    refine ⟨fun hν => ?_, fun ⟨h1, h2, h3⟩ => ?_⟩
    · obtain ⟨S, -, rfl⟩ := mem_image.1 hν
      have := hk S
      have := hlt S
      rw [mul_add] at *
      exact ⟨hn S, by omega, by omega⟩
    · obtain ⟨σ, hσ⟩ := exists_perm_isAdmissiblePoint_partitionPoint (n := n) hL.lt_order (μ := ν)
        (by omega)
      exact mem_image.2 ⟨⟨_, image_mem_admissibleSets hσ⟩, mem_univ _,
        eq_of_image_partitionPoint_eq hL.beta_pos (hn _) h1 (hlt _) (by rw [mul_add]; omega)
          ((hS _).trans (himg ν σ))⟩
  choose P hP hpe _ _ using fun ν : B =>
    exists_isMacdonaldSpecialization hL ((hB _).1 ν.2).1 ((hB _).1 ν.2).2.1
  choose σ hσ using fun ν : B => exists_perm_isAdmissiblePoint_partitionPoint (n := n) hL.lt_order
    (μ := (ν : YoungDiagram)) (by have := ((hB _).1 ν.2).2.1; omega)
  set Q : B → symmetricLaurent ℂ n := fun ν => ⟨P ν, mem_symmetricLaurent.2 (hpe ν).1⟩
  obtain ⟨b, hb⟩ := exists_torus_basis hL.beta_pos hL.lt_order hL.isPrimitiveRoot_sq hL.sq_root hE
    (Q := Q) hσ (fun ν => (hpe ν).comp_perm (σ ν)) ⟨fun ν ν' e => Subtype.ext
      (eq_of_image_partitionPoint_eq hL.beta_pos ((hB _).1 ν.2).1 ((hB _).1 ν'.2).1
        (by have := ((hB _).1 ν.2).2.2; rw [mul_add]; omega)
        (by have := ((hB _).1 ν'.2).2.2; rw [mul_add]; omega)
        ((himg _ _).symm.trans ((congrArg Subtype.val e).trans (himg _ _)))),
      fun S => ⟨⟨μ S, mem_image_of_mem _ (mem_univ S)⟩, Subtype.ext ((himg _ _).trans (hS S))⟩⟩
  exact ⟨B, P, b, ⟨β, hL, hB⟩, hP, fun ν => ⟨Q ν, rfl, hb ν⟩⟩

variable {B : Finset YoungDiagram} {P : B → Laurent ℂ n}
  {b : Module.Basis B ℂ (TorusSpace n r v)}

/-- **The labels of a basis.** -/
theorem IsTorusBasis.mem_iff (hb : IsTorusBasis k r v B P b) (hL : IsRefinedLevel n k β r v)
    (μ : YoungDiagram) :
    μ ∈ B ↔ μ.colLen 0 ≤ n + 1 ∧ μ.rowLen 0 ≤ μ.rowLen n + k ∧ μ.rowLen 0 < k + β := by
  obtain ⟨β', hL', hB⟩ := hb.exists_mem_iff
  obtain rfl : β = β' := Nat.eq_of_mul_eq_mul_right n.succ_pos
    (Nat.add_left_cancel (hL.primitive.unique hL'.primitive))
  exact hB μ

/-- A label has at most `N` rows. -/
theorem IsTorusBasis.length_le (hb : IsTorusBasis k r v B P b) (μ : B) :
    (μ : YoungDiagram).colLen 0 ≤ n + 1 := by
  obtain ⟨_, -, hB⟩ := hb.exists_mem_iff
  exact ((hB μ).1 μ.2).1

/-- The level bounds the first row of a label less the last. -/
theorem IsTorusBasis.gap_le (hb : IsTorusBasis k r v B P b) (μ : B) :
    (μ : YoungDiagram).rowLen 0 ≤ (μ : YoungDiagram).rowLen n + k := by
  obtain ⟨_, -, hB⟩ := hb.exists_mem_iff
  exact ((hB μ).1 μ.2).2.1

/-- A basis of Macdonald polynomials is one of eigenvectors at admissible points. -/
theorem IsTorusBasis.exists_points (hb : IsTorusBasis k r v B P b)
    (hL : IsRefinedLevel n k β r v) [NeZero (k + β * (n + 1))] :
    ∃ (σ : B → Equiv.Perm (Fin (n + 1))) (Q : B → symmetricLaurent ℂ n),
      (∀ μ : B, IsAdmissiblePoint β
        (partitionPoint n (k + β * (n + 1)) β (μ : YoungDiagram) ∘ σ μ)) ∧
      (∀ μ : B, IsPointEigenvector (r ^ 2) v
        (partitionPoint n (k + β * (n + 1)) β (μ : YoungDiagram) ∘ σ μ) (Q μ : Laurent ℂ n)) ∧
      ∀ μ : B, (Q μ : Laurent ℂ n) = P μ ∧ b μ = Submodule.Quotient.mk (Q μ) := by
  choose σ hσ using fun μ : B => exists_perm_isAdmissiblePoint_partitionPoint
    (M := k + β * (n + 1)) (β := β) hL.lt_order (μ := (μ : YoungDiagram)) (by
      have := hb.gap_le μ
      omega)
  choose Q hQP hbQ using hb.class_eq
  refine ⟨σ, Q, hσ, fun μ => ?_, fun μ => ⟨hQP μ, hbQ μ⟩⟩
  rw [hQP]
  exact ((hb.specialization μ).isPointEigenvector hL (hb.length_le μ) (hb.gap_le μ)).comp_perm _

/-- The polynomial of the empty partition in a basis is `1`. -/
theorem IsTorusBasis.apply_bot (hb : IsTorusBasis k r v B P b) (hL : IsRefinedLevel n k β r v) :
    P ⟨⊥, hb.bot_mem⟩ = 1 := by
  have : NeZero (k + β * (n + 1)) := ⟨by have := hL.level_pos; omega⟩
  obtain ⟨Q, hQ, -, h1, -⟩ := exists_isMacdonaldSpecialization hL (μ := (⊥ : YoungDiagram))
    (by simp [colLen_bot]) (by simp [rowLen_bot])
  rw [(hb.specialization ⟨⊥, hb.bot_mem⟩).unique hQ, h1 rfl]

/-- **The matrix `S` is a multiple of the Fourier transform**, and its first row is the value at
`t^ρ`. -/
theorem exists_refinedS_unit (hb : IsTorusBasis k r v B P b) (hL : IsRefinedLevel n k β r v)
    [NeZero (k + β * (n + 1))]
    {E : (Fin (n + 1) → ZMod (k + β * (n + 1))) → Laurent ℂ n}
    (hE : ∀ p, IsAdmissiblePoint β p → IsPointEigenvector (r ^ 2) v p (E p)) :
    ∃ (S : (Module.End ℂ (TorusSpace n r v))ˣ) (a : ℂ) (F : Module.End ℂ (TorusSpace n r v)),
      S.val = refinedS hL hb ∧ InducesOnTorus (fourierMap (r ^ 2) v β E) F ∧ S.val = a • F ∧
      ∀ f : symmetricLaurent ℂ n,
        b.coord ⟨⊥, hb.bot_mem⟩ (S.val (Submodule.Quotient.mk f)) =
          evalRho v (f : Laurent ℂ n) := by
  classical
  have hnorm : ∀ μ : B,
      setWeight (r ^ 2) β n
          (univ.image (partitionPoint n (k + β * (n + 1)) β (μ : YoungDiagram))) /
          evalRho v (P μ) =
        pointWeight (r ^ 2) β (rhoPoint n (k + β * (n + 1)) β) *
          (evalRho v (P μ) / macdonaldNormRatio n β (r ^ 2) (μ : YoungDiagram)) := fun μ => by
    obtain ⟨Q', hQ', -, -, h⟩ :=
      exists_isMacdonaldSpecialization hL (hb.length_le μ) (hb.gap_le μ)
    rwa [(hb.specialization μ).unique hQ']
  obtain ⟨σ, Q, hσ, hQ, hQb⟩ := hb.exists_points hL
  have hq := hL.isPrimitiveRoot_sq
  set c := pointWeight (r ^ 2) β (rhoPoint n (k + β * (n + 1)) β) with hc
  have hc0 : c ≠ 0 := pointWeight_rhoPoint_ne_zero hL.lt_order hq
  obtain ⟨F, hF⟩ := exists_fourier_unit hL.beta_pos hL.lt_order hq hL.sq_root hE
  have happ : ∀ f : symmetricLaurent ℂ n, F.val (Submodule.Quotient.mk f) = ∑ μ : B,
      (c * (evalSpectrum n (r ^ 2) (v ^ 2) μ (degreeScale (v ^ n)⁻¹ (f : Laurent ℂ n)) *
        evalRho v (P μ) / macdonaldNormRatio n β (r ^ 2) (μ : YoungDiagram))) • b μ := fun f => by
    rw [fourier_apply_basis hL.beta_pos hL.lt_order hq hL.sq_root hE hσ hQ hF b
      (fun μ => (hQb μ).2) f]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [evalPoint_comp_perm _ _ (simpleSwap_invertVars (mem_symmetricLaurent.1 f.2)),
      ← image_image, image_univ_of_surjective (σ μ).surjective, (hQb μ).1,
      ← evalSpectrum_eq hL, mul_div_right_comm, hnorm]
    congr 1
    ring
  have hS : c⁻¹ • F.val = refinedS hL hb := b.ext fun μ => by
    rw [LinearMap.smul_apply, (hQb μ).2, happ, ← (hQb μ).2, refinedS, Module.Basis.constr_basis,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun ν _ => by
      rw [smul_smul, inv_mul_cancel_left₀ hc0, (hQb μ).1, refinedEntry]
  refine ⟨Units.map (algebraMap ℂ (Module.End ℂ (TorusSpace n r v))).toMonoidHom
    (Units.mk0 c⁻¹ (inv_ne_zero hc0)) * F, c⁻¹, F.val, ?_, hF, ?_, fun f => ?_⟩
  · simpa [← Algebra.smul_def] using hS
  · simp [← Algebra.smul_def]
  · have hbot : evalSpectrum n (r ^ 2) (v ^ 2) ⊥ (degreeScale (v ^ n)⁻¹ (f : Laurent ℂ n)) =
        evalRho v (f : Laurent ℂ n) := by
      rw [evalSpectrum_eq hL, partitionPoint_bot,
        evalPoint_invertVars hq.pow_eq_one hL.sq_root (mem_symmetricLaurent.1 f.2),
        reflectPoint_rhoPoint, evalPoint_rhoPoint hq.pow_eq_one hL.sq_root]
    have h := hnorm ⟨⊥, hb.bot_mem⟩
    rw [hb.apply_bot hL, map_one, div_one, partitionPoint_bot,
      setWeight_rhoPoint hL.beta_pos hL.lt_order, ← hc] at h
    have hg : (1 : ℂ) / macdonaldNormRatio n β (r ^ 2) (⊥ : YoungDiagram) = 1 :=
      mul_left_cancel₀ hc0 (by rw [mul_one]; exact h.symm)
    rw [Units.val_mul, Units.coe_map, Module.End.mul_apply]
    change b.coord _ (algebraMap ℂ (Module.End ℂ _) c⁻¹ _) = _
    rw [Module.algebraMap_end_apply, map_smul, happ, map_sum,
      Finset.sum_eq_single ⟨⊥, hb.bot_mem⟩ (fun μ _ hμ => by simp [hμ])
        (by simp)]
    rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
      smul_eq_mul, smul_eq_mul, mul_one, inv_mul_cancel_left₀ hc0, hb.apply_bot hL, map_one,
      mul_div_assoc, hg, mul_one, hbot]

/-- **The twist has the eigenvalues of `T`**, up to one constant, at the Macdonald polynomials of
all partitions of the level. -/
theorem IsMacdonaldSpecialization.twist_apply (hL : IsRefinedLevel n k β r v)
    (hroot : r ^ ((k + β * (n + 1)) * (k + β)) = 1) [NeZero (k + β * (n + 1))]
    {E : (Fin (n + 1) → ZMod (k + β * (n + 1))) → Laurent ℂ n}
    (hE : ∀ p, IsAdmissiblePoint β p → IsPointEigenvector (r ^ 2) v p (E p))
    {W : Module.End ℂ (TorusSpace n r v)}
    (hW : InducesOnTorus (twistMap (r ^ 2) v (r ^ (1 - (β : ℤ) * n)) β E) W) {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ n + 1) (hgap : μ.rowLen 0 ≤ μ.rowLen n + k) {Q : symmetricLaurent ℂ n}
    (hQ : IsMacdonaldSpecialization r v μ (Q : Laurent ℂ n)) :
    W (Submodule.Quotient.mk Q) =
      ((r ^ (-(∑ j : Fin (n + 1), (β : ℤ) ^ 2 * (j : ℤ) * ((n : ℤ) - j))) *
        refinedEigenvalue n r v μ : ℂˣ) : ℂ) • Submodule.Quotient.mk Q := by
  have hq := hL.isPrimitiveRoot_sq
  obtain ⟨σ, hσ⟩ := exists_perm_isAdmissiblePoint_partitionPoint (M := k + β * (n + 1)) (β := β)
    hL.lt_order (μ := μ) (by omega)
  rw [twist_apply_eigenvector hL.beta_pos hL.lt_order hq hL.sq_root hE hW hσ
    ((hQ.isPointEigenvector hL hμ hgap).comp_perm σ)]
  congr 1
  simp only [Function.comp_apply]
  rw [Equiv.prod_comp σ fun j => ((gaussianFactor (r ^ 2) (r ^ (1 - (β : ℤ) * n))
    (((β * n : ℕ) : ZMod (k + β * (n + 1))) - partitionPoint n (k + β * (n + 1)) β μ j) : ℂˣ) : ℂ),
    ← Units.coe_prod]
  congr 1
  set e : Fin (n + 1) → ℕ := fun j => β * (n - j) + μ.rowLen j with he
  have hcast : ∀ j : Fin (n + 1), ((β * n : ℕ) : ZMod (k + β * (n + 1))) -
      partitionPoint n (k + β * (n + 1)) β μ j = (e j : ZMod _) := fun j => by
    simp only [partitionPoint, he, Nat.cast_add, Nat.cast_mul, Nat.cast_sub j.is_le]
    push_cast
    ring
  rw [Finset.prod_congr rfl fun j _ => by
    rw [hcast, gaussianFactor_natCast hq.pow_eq_one (hL.gaussian_periodic hroot)]]
  have hz : ∀ f : Fin (n + 1) → ℤ, r ^ (∑ j, f j) = ∏ j, r ^ f j := fun f => by
    induction (Finset.univ : Finset (Fin (n + 1))) using Finset.induction with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add, ih]
  rw [refinedEigenvalue, one_pow, div_one, hL.root_eq, ← zpow_natCast r β, ← zpow_mul, ← zpow_add,
    ← zpow_add, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib, hz]
  refine Finset.prod_congr rfl fun j _ => congrArg (r ^ ·) ?_
  simp only [he, Nat.cast_add, Nat.cast_mul, Nat.cast_sub j.is_le]
  ring

/-- **The matrix `T` is a multiple of the twist.** -/
theorem exists_refinedT_unit (hb : IsTorusBasis k r v B P b) (hL : IsRefinedLevel n k β r v)
    (hroot : r ^ ((k + β * (n + 1)) * (k + β)) = 1)
    [NeZero (k + β * (n + 1))]
    {E : (Fin (n + 1) → ZMod (k + β * (n + 1))) → Laurent ℂ n}
    (hE : ∀ p, IsAdmissiblePoint β p → IsPointEigenvector (r ^ 2) v p (E p)) :
    ∃ (T : (Module.End ℂ (TorusSpace n r v))ˣ) (a : ℂ) (W : Module.End ℂ (TorusSpace n r v)),
      T.val = refinedT hL hb ∧
      InducesOnTorus (twistMap (r ^ 2) v (r ^ (1 - (β : ℤ) * n)) β E) W ∧ T.val = a • W := by
  obtain ⟨W, hW⟩ := exists_twist_induces hL.beta_pos hL.lt_order hL.isPrimitiveRoot_sq hL.sq_root hE
    (r ^ (1 - (β : ℤ) * n))
  set γ : ℂˣ := r ^ (-(∑ j : Fin (n + 1), (β : ℤ) ^ 2 * (j : ℤ) * ((n : ℤ) - j))) with hγ
  have hTb : ∀ μ, (refinedT hL hb) (b μ) = (refinedEigenvalue n r v μ : ℂ) • b μ :=
    b.constr_basis ℂ _
  let T : (Module.End ℂ (TorusSpace n r v))ˣ :=
    ⟨refinedT hL hb, b.constr ℂ fun μ => ((refinedEigenvalue n r v μ)⁻¹ : ℂˣ).val • b μ,
      b.ext fun μ => by
        rw [Module.End.mul_apply, Module.Basis.constr_basis, map_smul, hTb, smul_smul,
          Units.inv_mul, one_smul, Module.End.one_apply],
      b.ext fun μ => by
        rw [Module.End.mul_apply, hTb, map_smul, Module.Basis.constr_basis, smul_smul,
          Units.mul_inv, one_smul, Module.End.one_apply]⟩
  refine ⟨T, ((γ⁻¹ : ℂˣ) : ℂ), W, rfl, hW, b.ext fun μ => ?_⟩
  obtain ⟨Q, hQ, hbQ⟩ := hb.class_eq μ
  rw [LinearMap.smul_apply, hbQ, IsMacdonaldSpecialization.twist_apply hL hroot hE hW
    (hb.length_le μ) (hb.gap_le μ) (hQ ▸ hb.specialization μ), ← hγ, smul_smul, ← Units.val_mul,
    inv_mul_cancel_left, ← hbQ]
  exact hTb μ

end DAHA.TypeA

end
