/-
The diagonal matrices of SU(N) in the sectors of the space of the torus.
-/
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.Sectors

/-!
# Diagonal matrices in the sectors

In the sectors of the space of the torus the matrix `T` of `SU(N)` is the twist with a factor
`z^(-c²)`, and the values of a polynomial `P` of degree `d` at the weights of the states are the
eigenvalues of `P(Y⁻¹)` with a factor `z^(-2dc)`.

## Main results

* `DAHA.TypeA.sectorMap_valueAtWeight`: the values of a polynomial at the weights.
* `DAHA.TypeA.exists_sectorMap_refinedT`: the matrix `T`.
-/

noncomputable section

open Finset

namespace DAHA.TypeA

variable {n k β : ℕ} {r v z : ℂˣ} {B : Finset YoungDiagram} {Q : B → symmetricLaurent ℂ n}

/-- The square of a residue as an exponent of `z`. -/
theorem zpow_sq_eq (hz : z ^ (n + 1) = r) (hroot : r ^ ((k + β * (n + 1)) * (k + β)) = 1)
    (hζ : (z ^ 2) ^ ((n + 1) * (k + β * (n + 1))) = 1) {a c : ℤ}
    (h : (a : ZMod ((n + 1) * (k + β * (n + 1)))) = c) : z ^ a ^ 2 = z ^ c ^ 2 := by
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h
  obtain ⟨m, hm⟩ := Nat.even_mul_succ_self n
  set L := (n + 1) * (k + β * (n + 1)) with hL
  have h1 : z ^ (L * L) = 1 := by
    have e : L * L = (n + 1) * ((k + β * (n + 1)) * (k + β)) * (n + 1) + 2 * L * (β * m) := by
      have e1 : (n + 1) * n = 2 * m := by rw [mul_comm, hm, two_mul]
      calc L * L = L * ((n + 1) * (k + β) + β * ((n + 1) * n)) := by rw [hL]; ring
        _ = _ := by rw [e1, hL]; ring
    rw [e, pow_add, pow_mul, pow_mul z (n + 1), hz, hroot, one_pow, one_mul, pow_mul, pow_mul z 2,
      hζ, one_pow]
  have e2 : c ^ 2 = a ^ 2 + ((2 * L : ℕ) : ℤ) * (t * a) + ((L * L : ℕ) : ℤ) * t ^ 2 := by
    rw [show c = a + L * t by rw [← ht]; ring]
    push_cast
    ring
  rw [e2, zpow_add, zpow_add, zpow_mul z ((2 * L : ℕ) : ℤ), zpow_mul z ((L * L : ℕ) : ℤ),
    zpow_natCast, zpow_natCast, h1, pow_mul, hζ, one_zpow, one_zpow, mul_one, mul_one]

/-- A diagonal matrix whose entries are the eigenvalues of an endomorphism, up to a factor of the
sector. -/
theorem sectorMap_mul {d : B → ℂ} {A : Module.End ℂ (TorusSpace n r v)} {x : ℂ}
    {c : ZMod ((n + 1) * (k + β * (n + 1)))}
    (h : ∀ (i : B) (s : ℕ),
      ((i.1.card + s * (n + 1) : ℕ) : ZMod ((n + 1) * (k + β * (n + 1)))) = c →
      x • A (Submodule.Quotient.mk (fullColumn ℂ n ^ s * Q i)) =
        d i • Submodule.Quotient.mk (fullColumn ℂ n ^ s * Q i)) (u : B → ℂ) :
    sectorMap k β r v Q c (d * u) = x • A (sectorMap k β r v Q c u) := by
  simp only [sectorMap, Fintype.linearCombination_apply, sectorVector, map_sum, smul_sum, map_smul,
    Pi.mul_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun s _ => ?_
  split_ifs with hs
  · rw [smul_comm x, h i s hs, smul_smul, mul_comm]
  · simp

/-- **The Verlinde formula in the sectors**: the element `P(Y⁻¹)` acts on the states by the values
of `P` at their weights. -/
theorem sectorMap_valueAtWeight [NeZero (k + β * (n + 1))] [NeZero ((n + 1) * (k + β * (n + 1)))]
    (hL : IsRefinedLevel n k β r v) (hz : z ^ (n + 1) = r)
    (hζ : (z ^ 2) ^ ((n + 1) * (k + β * (n + 1))) = 1)
    (hB : ∀ i, i ∈ B ↔ i.colLen 0 ≤ n ∧ i.rowLen 0 ≤ k)
    (hQ : ∀ i : B, IsMacdonaldSpecialization r v i (Q i : Laurent ℂ n)) {P : symmetricLaurent ℂ n}
    {d : ℤ} (hP : (P : Laurent ℂ n) ∈ degreePart ℂ n d) {A : Module.End ℂ (TorusSpace n r v)}
    (hA : ActsOnTorusSpace (tauWord n r v sigmaWord (scaledOfLaurent (P : Laurent ℂ n))) A)
    (u : B → ℂ) (c : ℤ) :
    sectorMap k β r v Q c ((fun i : B => valueAtWeight r v z i (P : Laurent ℂ n)) * u) =
      ((z ^ (-(2 * c * d)) : ℂˣ) : ℂ) • A (sectorMap k β r v Q c u) := by
  refine sectorMap_mul (fun i s hs => ?_) u
  have hi := (hB i).1 i.2
  have hq := hL.isPrimitiveRoot_sq
  obtain ⟨g, hg, hgA⟩ := hA (fullColumn ℂ n ^ s * Q i)
  have h1 := ((hQ i).isPointEigenvector hL (hi.1.trans n.le_succ)
    (hi.2.trans (Nat.le_add_left _ _))).leadingProd_pow_mul hq.pow_eq_one s
  have h2 : ((fullColumn ℂ n ^ s * Q i : symmetricLaurent ℂ n) : Laurent ℂ n) =
    leadingProd ℂ n (n + 1) ^ s * Q i := by simp [fullColumn]
  rw [tauWord_eq_scalarTauWord, scalarTauWord_sigma_ofLaurent (by rw [mul_one, sq]), h2,
    h1.2.2 _ fun i => simpleSwap_invertVars (mem_symmetricLaurent.1 P.2) i,
    evalPoint_invertVars_sub hq.pow_eq_one _ s hP, ← h2] at hg
  have hg' : g = ((((r ^ 2) ^ ((s : ℤ) * d) : ℂˣ) : ℂ) * evalPoint (pointCoord (r ^ 2) v
      (partitionPoint n (k + β * (n + 1)) β i)) (invertVars (P : Laurent ℂ n))) •
        (fullColumn ℂ n ^ s * Q i) := Subtype.ext hg
  have h3 := congrArg Units.val (zpow_label hz hζ hs d)
  rw [hgA, hg', Submodule.Quotient.mk_smul, smul_smul, valueAtWeight_of_mem_degreePart hL _ hP,
    ← h3, Units.val_mul]
  exact congrArg (· • _) (mul_assoc _ _ _).symm

/-- The twist on a Macdonald polynomial with full columns. -/
theorem twist_apply_label [NeZero (k + β * (n + 1))] (hL : IsRefinedLevel n k β r v)
    (hz : z ^ (n + 1) = r) (hroot : r ^ ((k + β * (n + 1)) * (k + β)) = 1)
    {E : (Fin (n + 1) → ZMod (k + β * (n + 1))) → Laurent ℂ n}
    (hE : ∀ p, IsAdmissiblePoint β p → IsPointEigenvector (r ^ 2) v p (E p))
    {W : Module.End ℂ (TorusSpace n r v)}
    (hW : InducesOnTorus (twistMap (r ^ 2) v (r ^ (1 - (β : ℤ) * n)) β E) W) {i : YoungDiagram}
    (hi : i.colLen 0 ≤ n + 1) (hgap : i.rowLen 0 ≤ i.rowLen n + k) {P : symmetricLaurent ℂ n}
    (hP : IsMacdonaldSpecialization r v i (P : Laurent ℂ n)) (s : ℕ) :
    W (Submodule.Quotient.mk (fullColumn ℂ n ^ s * P)) =
      ((r ^ (-(∑ j : Fin (n + 1), (β : ℤ) ^ 2 * (j : ℤ) * ((n : ℤ) - j))) *
        (r ^ (∑ j : Fin (n + 1), i.rowLen j ^ 2) *
          v ^ (∑ j : Fin (n + 1), ((n : ℤ) - 2 * j) * i.rowLen j) / z ^ i.card ^ 2) *
        z ^ (i.card + s * (n + 1)) ^ 2 : ℂˣ) : ℂ) •
        Submodule.Quotient.mk (fullColumn ℂ n ^ s * P) := by
  have hq := hL.isPrimitiveRoot_sq
  obtain ⟨σ, hσ⟩ := exists_perm_isAdmissiblePoint_sub hL hgap s
  have h := ((hP.isPointEigenvector hL hi hgap).leadingProd_pow_mul hq.pow_eq_one s).comp_perm σ
  rw [twist_apply_eigenvector hL.beta_pos hL.lt_order hq hL.sq_root hE hW hσ
    (Q := fullColumn ℂ n ^ s * P) (by simpa [fullColumn] using h)]
  congr 1
  simp only [Function.comp_apply]
  rw [Equiv.prod_comp σ fun j => ((gaussianFactor (r ^ 2) (r ^ (1 - (β : ℤ) * n))
    (((β * n : ℕ) : ZMod (k + β * (n + 1))) - (partitionPoint n (k + β * (n + 1)) β i j -
      (s : ZMod (k + β * (n + 1))))) : ℂˣ) : ℂ), ← Units.coe_prod]
  congr 1
  set e : Fin (n + 1) → ℕ := fun j => β * (n - j) + i.rowLen j + s with he
  have hcast : ∀ j : Fin (n + 1), ((β * n : ℕ) : ZMod (k + β * (n + 1))) -
      (partitionPoint n (k + β * (n + 1)) β i j - (s : ZMod (k + β * (n + 1)))) =
        (e j : ZMod _) := fun j => by
    simp only [partitionPoint, he, Nat.cast_add, Nat.cast_mul, Nat.cast_sub j.is_le]
    push_cast
    ring
  rw [prod_congr rfl fun j _ => by
    rw [hcast, gaussianFactor_natCast hq.pow_eq_one (hL.gaussian_periodic hroot)],
    ← zpow_sum_eq_prod]
  have h0 : ∑ j : Fin (n + 1), ((n : ℤ) - 2 * (j : ℕ)) = 0 := by
    have h1 := Finset.sum_range_id_mul_two (n + 1)
    rw [← Fin.sum_univ_eq_sum_range (fun j => j)] at h1
    rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    zify at h1
    push_cast at h1 ⊢
    linear_combination -h1
  have key : ∑ j : Fin (n + 1), ((e j : ℤ) ^ 2 - β * n * e j) =
      -∑ j : Fin (n + 1), (β : ℤ) ^ 2 * (j : ℤ) * ((n : ℤ) - j) +
        ((∑ j : Fin (n + 1), i.rowLen j ^ 2 : ℕ) : ℤ) +
          β * ∑ j : Fin (n + 1), ((n : ℤ) - 2 * j) * i.rowLen j +
            (2 * s * i.card + (n + 1) * s ^ 2) := by
    have h1 : ∀ j : Fin (n + 1), (e j : ℤ) ^ 2 - β * n * e j =
        -((β : ℤ) ^ 2 * (j : ℤ) * ((n : ℤ) - j)) + (i.rowLen j : ℤ) ^ 2 +
          β * (((n : ℤ) - 2 * j) * i.rowLen j) + 2 * s * i.rowLen j + s ^ 2 +
            β * s * ((n : ℤ) - 2 * (j : ℕ)) := fun j => by
      simp only [he, Nat.cast_add, Nat.cast_mul, Nat.cast_sub j.is_le]
      ring
    rw [sum_congr rfl fun j _ => h1 j, YoungDiagram.card_eq_sum hi, ← Fin.sum_univ_eq_sum_range]
    simp only [sum_add_distrib, sum_neg_distrib, ← mul_sum, h0, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have h5 : r ^ ((2 * s * i.card + (n + 1) * s ^ 2 : ℤ)) =
      z ^ (i.card + s * (n + 1)) ^ 2 / z ^ i.card ^ 2 := by
    rw [eq_div_iff_mul_eq', ← hz]
    simp only [← zpow_natCast, ← zpow_mul, ← zpow_add]
    congr 1
    push_cast
    ring
  rw [key, zpow_add, zpow_add, zpow_add, h5, zpow_natCast, zpow_mul r, zpow_natCast r β,
    ← hL.root_eq]
  have gen : ∀ a b c x y : ℂˣ, a * b * c * (x / y) = a * (b * c / y) * x := fun a b c x y => by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    ac_rfl
  exact gen _ _ _ _ _

/-- The twist as an invertible endomorphism. -/
theorem exists_twist_unit [NeZero (k + β * (n + 1))] (hL : IsRefinedLevel n k β r v)
    (hroot : r ^ ((k + β * (n + 1)) * (k + β)) = 1)
    {E : (Fin (n + 1) → ZMod (k + β * (n + 1))) → Laurent ℂ n}
    (hE : ∀ p, IsAdmissiblePoint β p → IsPointEigenvector (r ^ 2) v p (E p)) :
    ∃ (T : (Module.End ℂ (TorusSpace n r v))ˣ) (a : ℂ) (W : Module.End ℂ (TorusSpace n r v)),
      a ≠ 0 ∧ InducesOnTorus (twistMap (r ^ 2) v (r ^ (1 - (β : ℤ) * n)) β E) W ∧
        T.val = a • W := by
  obtain ⟨B, P, b, hb⟩ := exists_isTorusBasis hL
  obtain ⟨T, a, W, -, hW, hT⟩ := exists_refinedT_unit hb hL hroot hE
  refine ⟨T, a, W, fun h0 => b.ne_zero ⟨⊥, hb.bot_mem⟩ ?_, hW, hT⟩
  have h := LinearMap.congr_fun T.inv_val (b ⟨⊥, hb.bot_mem⟩)
  rw [hT, h0, zero_smul, mul_zero] at h
  exact h.symm

/-- **The matrix `T` in the sectors**: the twist with a factor `z^(-c²)`. -/
theorem exists_sectorMap_refinedT [NeZero (k + β * (n + 1))] (hL : IsRefinedLevel n k β r v)
    (hz : z ^ (n + 1) = r) (hroot : r ^ ((k + β * (n + 1)) * (k + β)) = 1)
    (hζ : (z ^ 2) ^ ((n + 1) * (k + β * (n + 1))) = 1)
    (hB : ∀ i, i ∈ B ↔ i.colLen 0 ≤ n ∧ i.rowLen 0 ≤ k)
    (hQ : ∀ i : B, IsMacdonaldSpecialization r v i (Q i : Laurent ℂ n))
    {E : (Fin (n + 1) → ZMod (k + β * (n + 1))) → Laurent ℂ n}
    (hE : ∀ p, IsAdmissiblePoint β p → IsPointEigenvector (r ^ 2) v p (E p))
    {T W : Module.End ℂ (TorusSpace n r v)} {a : ℂ} (ha : a ≠ 0)
    (hW : InducesOnTorus (twistMap (r ^ 2) v (r ^ (1 - (β : ℤ) * n)) β E) W) (hT : T = a • W) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ (u : B → ℂ) (c : ℤ),
      sectorMap k β r v Q c ((refinedTMatrix hQ (Or.inr hz) 1).mulVec u) =
        (κ * (z ^ (-c ^ 2) : ℂˣ)) • T (sectorMap k β r v Q c u) := by
  classical
  set γ : ℂˣ := r ^ (-(∑ j : Fin (n + 1), (β : ℤ) ^ 2 * (j : ℤ) * ((n : ℤ) - j))) with hγ
  refine ⟨(a * γ)⁻¹, inv_ne_zero (mul_ne_zero ha γ.ne_zero), fun u c => ?_⟩
  rw [← sectorMap_mul (d := fun i : B => ((r ^ (∑ j : Fin (n + 1), i.1.rowLen j ^ 2) *
    v ^ (∑ j : Fin (n + 1), ((n : ℤ) - 2 * j) * i.1.rowLen j) / z ^ i.1.card ^ 2 : ℂˣ) : ℂ))]
  · congr 1
    funext i
    rw [refinedTMatrix, Matrix.mulVec_diagonal, one_mul, Pi.mul_apply]
  · intro i s hs
    have hi := (hB i).1 i.2
    have h1 := zpow_sq_eq hz hroot hζ (a := ((i.1.card + s * (n + 1) : ℕ) : ℤ)) (c := c)
      (by rw [Int.cast_natCast, hs])
    rw [hT, LinearMap.smul_apply, twist_apply_label hL hz hroot hE hW (hi.1.trans n.le_succ)
      (hi.2.trans (Nat.le_add_left _ _)) (hQ i), ← hγ, smul_smul, smul_smul]
    congr 1
    rw [← zpow_natCast z ((i.1.card + s * (n + 1)) ^ 2), Nat.cast_pow, h1, Units.val_mul,
      Units.val_mul, zpow_neg, Units.val_inv_eq_inv_val]
    field_simp

end DAHA.TypeA

end
