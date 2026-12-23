/-
A diagonal count of the tube that consists of products is given by its first coefficient.
-/
import Canon.Lemmas.BareCurves.PlaneCircle
import Canon.Lemmas.BareCurves.Tube.BoundaryFunctions
import Canon.Lemmas.BareCurves.Tube.Separation
import Canon.Lemmas.SkeinStructure.SchurDegree

/-!
# Counts of the tube that consist of products

The closed idempotents multiply like the Schur functions.  So if the values of the curves in the
tube are sums of products, the coefficients of the count are the powers of the first one.

## Main definitions

* `BareCurves.countPart`: the part of a count at one power of the framing variable.

## Main results

* `BareCurves.exists_linearMap_schur`: the symmetric functions in the skein of the solid torus.
* `BareCurves.apply_eq_pow_card_of_isSplitCount`
-/

open LowDimensionalTopology.OoguriVafa (halfPower)
open Homfly hiding thickening
open LaurentPolynomial SkeinCount SymmetricFunction
open scoped LaurentSeries

noncomputable section

namespace BareCurves

section Field

variable {K : Type*} [Field K] {s : Kˣ}

/-- A Laurent polynomial that vanishes at all powers of `s` is zero. -/
theorem eq_zero_of_forall_eval₂_zpow (hs : ∀ m : ℤ, m ≠ 0 → s ^ m ≠ 1) {G : K[T;T⁻¹]}
    (h : ∀ m : ℤ, eval₂ (RingHom.id K) (s ^ m) G = 0) : G = 0 := by
  obtain ⟨m, f, hf⟩ := G.exists_T_pow
  have hf0 : f = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot f ((Set.infinite_range_of_injective
      (f := fun j : ℤ => ((s ^ j : Kˣ) : K)) fun i j hij => ?_).mono ?_)
    · by_contra hne
      exact hs (i - j) (sub_ne_zero.2 hne) (by rw [zpow_sub, Units.ext hij, mul_inv_cancel])
    · rintro _ ⟨j, rfl⟩
      have e := congrArg (eval₂ (RingHom.id K) (s ^ j)) hf
      rw [eval₂_toLaurent, map_mul, h, zero_mul, Polynomial.eval₂_id] at e
      exact e
  rw [hf0, map_zero] at hf
  exact ((isUnit_T (m : ℤ)).mul_left_eq_zero).1 hf.symm

/-- The coefficients of a Laurent polynomial given by pairs of one sum. -/
private theorem coeff_sum_antidiagonal (u : ℕ × ℕ → K) {n : ℕ} {y : ℕ × ℕ}
    (hy : y ∈ Finset.HasAntidiagonal.antidiagonal n) :
    (∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, C (u x) * T ((x.1 : ℤ) - x.2)).coeff
      ((y.1 : ℤ) - y.2) = u y := by
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single y]
  · rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  · intro x hx hxy
    rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
    intro h
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx hy
    exact hxy (Prod.ext (by omega) (by omega))
  · exact fun h => absurd hy h

variable [Algebra ℚ K]

variable (s) in
/-- The part of degree zero. -/
theorem unknotPart_zero (c : K) : unknotPart s c 0 = 1 := by
  rw [unknotPart, completeOfPowerSum]

/-- The sum of the Schur functions with the coefficients of the values of the unknot. -/
theorem sum_coeff_smul_schur (hs : ∀ m : ℤ, m ≠ 0 → s ^ m ≠ 1) (p q : ℕ) :
    ∑ μ ∈ YoungDiagram.ofCard (p + q), (hookContent s μ).coeff ((p : ℤ) - q) • schur K μ =
      unknotPart s 1 p * unknotPart s (-1) q := by
  classical
  refine (schurBasis K).repr.injective (Finsupp.ext fun μ => ?_)
  rw [map_sum, Finsupp.finsetSum_apply]
  simp only [map_smul, ← schurBasis_apply K, Module.Basis.repr_self, Finsupp.smul_single,
    Finsupp.single_apply]
  rw [Finset.sum_ite_eq' _ μ]
  split_ifs with h
  · rw [YoungDiagram.mem_ofCard] at h
    rw [hookContent_eq_sum hs, h, smul_eq_mul, mul_one]
    exact coeff_sum_antidiagonal (y := (p, q)) (fun x =>
      (schurBasis K).repr (unknotPart s 1 x.1 * unknotPart s (-1) x.2) μ)
        (Finset.HasAntidiagonal.mem_antidiagonal.2 rfl)
  · by_contra h'
    exact h (YoungDiagram.mem_ofCard.2 (SkeinStructure.Macdonald.card_eq_of_repr_ne_zero
      ((isWeightedHomogeneous_unknotPart s 1 p).mul (isWeightedHomogeneous_unknotPart s (-1) q))
        (Ne.symm h')))

end Field

/-- **The symmetric functions in the skein of the solid torus**: the closed idempotents multiply
like the Schur functions. -/
theorem exists_linearMap_schur {K : Type} [Field K] [CharZero K] {s : Kˣ}
    (hs : Transcendental ℤ (s : K)) (v : Kˣ) :
    ∃ f : MvPolynomial ℕ K →ₗ[K] ClosedSkein Annulus.region 1 v ((s : K) - ((s⁻¹ : Kˣ) : K)),
      (∀ p q, f (p * q) = Annulus.mul 1 v _ (f p) (f q)) ∧
        ∀ μ, Annulus.IsIdempotentClosure 1 v s μ (f (schur K μ)) := by
  obtain ⟨f, hmul, hf1, hX⟩ := Annulus.exists_map_row v (x := (1 : Kˣ)) hs rfl
  refine ⟨f, hmul, fun μ => ?_⟩
  obtain ⟨W, α, hα, hW⟩ := Annulus.exists_isIdempotentClosure 1 v s
    (admissible_and_injective_eval₂ hs).1 μ
  refine ⟨α, hα, ?_⟩
  rw [aistonMortonElement, mkAlgHom_eq_skeinClass] at hα ⊢
  exact (congrArg ((α : K) • ·) (Annulus.map_jacobiTrudi v hs rfl hmul hf1 hX μ hα _ le_rfl)).trans
    (smul_inv_smul₀ α.ne_zero _)

section Split

variable {a : ℚ⸨X⸩ˣ} {g : RingSkein a →ₗ[ℚ⸨X⸩] ℚ⸨X⸩}

/-- The product with a fixed element is bounded. -/
theorem IsBounded.comp_mul (hg : IsBounded g) (x : RingSkein a) :
    IsBounded (g ∘ₗ Annulus.mul 1 a⁻¹ _ x) := by
  obtain ⟨N, hN⟩ := hg
  induction x using ClosedSkein.induction_mk with
  | zero => exact ⟨0, fun D m _ => by simp⟩
  | add x y hx hy =>
    obtain ⟨M, hM⟩ := hx
    obtain ⟨M', hM'⟩ := hy
    refine ⟨min M M', fun D m hm => ?_⟩
    have h1 := hM D m (hm.trans_le (min_le_left _ _))
    have h2 := hM' D m (hm.trans_le (min_le_right _ _))
    rw [LinearMap.comp_apply] at h1 h2 ⊢
    rw [map_add, LinearMap.add_apply, map_add, HahnSeries.coeff_add, h1, h2, add_zero]
  | smul r L =>
    refine ⟨r.order + N, fun D m hm => ?_⟩
    rw [LinearMap.comp_apply, map_smul, LinearMap.smul_apply, Annulus.mul_mk, map_smul, smul_eq_mul]
    exact coeff_mul_eq_zero_of_lt (fun _ => HahnSeries.coeff_eq_zero_of_lt_order) (hN _) hm

/-- The part of a diagonal count with `k` windings and the power `m` of the framing variable of
the unknot, as a symmetric function. -/
def countPart (Ψ : YoungDiagram → ℚ⸨X⸩) (k : ℕ) (m : ℤ) : MvPolynomial ℕ ℚ⸨X⸩ :=
  ∑ μ ∈ YoungDiagram.ofCard k, (Ψ μ * (hookContent (halfPower ℚ) μ).coeff m) • schur ℚ⸨X⸩ μ

variable {Ψ : YoungDiagram → YoungDiagram → ℚ⸨X⸩} {k₀ : ℕ} {ε : ℤˣ}
  {X Y : ℕ → (RingSkein a →ₗ[ℚ⸨X⸩] ℚ⸨X⸩) → ℚ⸨X⸩}

/-- The coefficients of the powers of the framing variable of the unknot. -/
theorem IsSplitCount.exists_apply_eq (h : IsSplitCount Ψ a k₀ ε X Y)
    (hne : ∀ μ ν : YoungDiagram, μ.card = ν.card → μ ≠ ν → Ψ μ ν = 0)
    (hs : ∀ m : ℤ, m ≠ 0 → halfPower ℚ ^ m ≠ 1)
    {f : MvPolynomial ℕ ℚ⸨X⸩ →ₗ[ℚ⸨X⸩] RingSkein a}
    (hf : ∀ μ, Annulus.IsIdempotentClosure 1 a⁻¹ (halfPower ℚ) μ (f (schur _ μ)))
    (hg : IsBounded g) : ∃ h' : ℕ → RingSkein a →ₗ[ℚ⸨X⸩] ℚ⸨X⸩,
      (∀ q ≤ k₀, IsBounded (h' q) ∧ ∀ x, h' q x = Y q (g ∘ₗ Annulus.mul 1 a⁻¹ _ x)) ∧
        ∀ p q, p + q ≤ k₀ →
          X p (h' q) = g (f (countPart (fun μ => Ψ μ μ) (p + q) (ε * ((p : ℤ) - q)))) := by
  obtain ⟨h', h1, h2⟩ := h.exists_partial g hg
  refine ⟨h', h1, fun p q hpq => ?_⟩
  have h3 := eq_zero_of_forall_eval₂_zpow hs
    (G := ∑ μ ∈ YoungDiagram.ofCard (p + q), C (Ψ μ μ * g (f (schur _ μ))) *
      hookContent (halfPower ℚ) μ -
        ∑ j ∈ Finset.range (p + q + 1), C (X j (h' (p + q - j))) * T (ε * (2 * j - (p + q : ℕ))))
    fun M => by
      rw [map_sub, sub_eq_zero, map_sum, map_sum]
      refine (Finset.sum_congr rfl fun μ hμ => ?_).trans ((h2 _ hpq M _ hf).trans
        (Finset.sum_congr rfl fun j _ => ?_))
      · rw [Finset.sum_eq_single_of_mem μ hμ fun ν hν hμν => by
          rw [hne μ ν (by rw [YoungDiagram.mem_ofCard.1 hμ, YoungDiagram.mem_ofCard.1 hν]) hμν.symm,
            zero_mul, zero_mul], map_mul, eval₂_C, RingHom.id_apply, unknotValue]
        ring
      · rw [map_mul, eval₂_C, eval₂_T, RingHom.id_apply, ← zpow_mul, mul_comm, mul_left_comm,
          mul_assoc]
  have h4 := congrArg (fun G : ℚ⸨X⸩[T;T⁻¹] => G.coeff (ε * ((p : ℤ) - q))) (sub_eq_zero.1 h3)
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at h4
  rw [Finset.sum_eq_single_of_mem p (by simp) fun j _ hj => ?_, ← single_eq_C_mul_T,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_pos (by push_cast; ring),
    Nat.add_sub_cancel_left] at h4
  · rw [← h4, countPart, map_sum, map_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← smul_eq_C_mul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul]
    ring
  · rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
    intro h5
    have h6 := mul_left_cancel₀ (Units.ne_zero ε) h5
    omega

/-- The functionals of a count that consists of products see products. -/
theorem IsSplitCount.apply_countPart (h : IsSplitCount Ψ a k₀ ε X Y)
    (hne : ∀ μ ν : YoungDiagram, μ.card = ν.card → μ ≠ ν → Ψ μ ν = 0)
    (hs : ∀ m : ℤ, m ≠ 0 → halfPower ℚ ^ m ≠ 1)
    {f : MvPolynomial ℕ ℚ⸨X⸩ →ₗ[ℚ⸨X⸩] RingSkein a}
    (hmul : ∀ x y, f (x * y) = Annulus.mul 1 a⁻¹ _ (f x) (f y))
    (hf : ∀ μ, Annulus.IsIdempotentClosure 1 a⁻¹ (halfPower ℚ) μ (f (schur _ μ)))
    (hg : IsBounded g) {p q : ℕ} (hpq : p + q ≤ k₀) :
    g (f (countPart (fun μ => Ψ μ μ) (p + q) (ε * ((p : ℤ) - q)))) =
      g (f (countPart (fun μ => Ψ μ μ) p (ε * p) * countPart (fun μ => Ψ μ μ) q (-(ε * q)))) := by
  have hX {g} (hg : IsBounded g) (p) (hp : p ≤ k₀) :
      X p g = g (f (countPart (fun μ => Ψ μ μ) p (ε * p))) := by
    obtain ⟨h', h1, h2⟩ := h.exists_apply_eq hne hs hf hg
    have h3 : h' 0 = g := LinearMap.ext fun x => by
      rw [(h1 0 (Nat.zero_le _)).2, (h.apply_zero _ (hg.comp_mul x)).2, LinearMap.comp_apply,
        Annulus.mul_comm', Annulus.empty_mul]
    simpa [h3] using h2 p 0 hp
  have hY {g} (hg : IsBounded g) (q) (hq : q ≤ k₀) :
      Y q g = g (f (countPart (fun μ => Ψ μ μ) q (-(ε * q)))) := by
    obtain ⟨h', h1, h2⟩ := h.exists_apply_eq hne hs hf hg
    have h3 := h2 0 q ((zero_add q).trans_le hq)
    rw [(h.apply_zero _ (h1 q hq).1).1, (h1 q hq).2, show g ∘ₗ Annulus.mul 1 a⁻¹ _
      (ClosedSkein.mk 1 a⁻¹ _ (ClosedLink.empty _)) = g from
        LinearMap.ext fun x => congrArg g (Annulus.empty_mul x)] at h3
    simpa using h3
  obtain ⟨h', h1, h2⟩ := h.exists_apply_eq hne hs hf hg
  have hq := (Nat.le_add_left q p).trans hpq
  rw [← h2 p q hpq, hX (h1 q hq).1 p ((Nat.le_add_right p q).trans hpq), (h1 q hq).2,
    hY (hg.comp_mul _) q hq, LinearMap.comp_apply, hmul]

end Split

/-- The parts of a constant count are products. -/
theorem countPart_const (hs : ∀ m : ℤ, m ≠ 0 → halfPower ℚ ^ m ≠ 1) (c : ℚ⸨X⸩) (p q : ℕ) :
    countPart (fun _ => c) (p + q) ((p : ℤ) - q) =
      c • (unknotPart (halfPower ℚ) 1 p * unknotPart (halfPower ℚ) (-1) q) := by
  rw [← sum_coeff_smul_schur hs, countPart, Finset.smul_sum]
  exact Finset.sum_congr rfl fun μ _ => mul_smul _ _ _

/-- **A diagonal count that consists of products** is given by its first coefficient. -/
theorem apply_eq_pow_card_of_isSplitCount {Ψ : YoungDiagram → YoungDiagram → ℚ⸨X⸩} {ε' : ℤˣ}
    (h0 : Ψ ⊥ ⊥ = 1) (h1 : ∀ μ : YoungDiagram, μ.card = 1 → Ψ μ μ = ((ε' : ℤ) : ℚ⸨X⸩))
    (hne : ∀ μ ν : YoungDiagram, μ.card = ν.card → μ ≠ ν → Ψ μ ν = 0)
    (h : ∀ k : ℕ, ∃ ε X Y, IsSplitCount Ψ (halfPower ℚ ^ (k + 1)) k ε X Y) (μ : YoungDiagram) :
    Ψ μ μ = (((ε' ^ μ.card : ℤˣ) : ℤ) : ℚ⸨X⸩) := by
  have : CharZero ℚ⸨X⸩ := algebraRat.charZero _
  have hT := transcendental_halfPowerSeries (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℚ))
  have hs (m : ℤ) (hm : m ≠ 0) : halfPower ℚ ^ m ≠ 1 :=
    LowDimensionalTopology.zpow_ne_one_of_transcendental hT hm
  induction hn : μ.card using Nat.strong_induction_on generalizing μ with
  | _ n ih =>
    rcases n with - | - | n
    · rw [YoungDiagram.eq_bot_of_card_eq_zero hn, h0]
      simp
    · rw [h1 μ hn, zero_add, pow_one]
    · obtain ⟨ε, X, Y, hXY⟩ := h (n + 2)
      obtain ⟨f, hmul, hf⟩ := exists_linearMap_schur (s := halfPower ℚ) hT
        (halfPower ℚ ^ (n + 2 + 1))⁻¹
      obtain ⟨g, m, A, hgS, hA⟩ := exists_linearMap_idempotentClosure (k := n + 2)
        (s := halfPower ℚ) (v := (halfPower ℚ ^ (n + 2 + 1))⁻¹)
        (S := (HahnSeries.ofPowerSeries ℤ ℚ).range) hT (inv_inv _) ⟨_, rfl⟩ ⟨_, rfl⟩
      have hg (j : ℕ) : IsBounded (a := halfPower ℚ ^ (n + 2 + 1)) (g j) := ⟨0, fun D m hm => by
        obtain ⟨x, hx⟩ := hgS j D
        exact (congrArg (HahnSeries.coeff · m) hx).symm.trans
          ((PowerSeries.coeff_coe x m).trans (if_pos hm))⟩
      let c (k : ℕ) : ℚ⸨X⸩ := ((ε' ^ k : ℤˣ) : ℤ)
      have hlow (k : ℕ) (hk : k < n + 2) (m : ℤ) :
          countPart (fun μ => Ψ μ μ) k m = countPart (fun _ => c k) k m :=
        Finset.sum_congr rfl fun μ hμ => by
          beta_reduce
          rw [ih k hk μ (YoungDiagram.mem_ofCard.1 hμ)]
      have h2 : countPart (fun μ => Ψ μ μ) 1 1 * countPart (fun μ => Ψ μ μ) (n + 1) (-(n + 1)) =
          countPart (fun _ => c (n + 2)) (n + 2) (-n) := by
        have e1 := countPart_const hs (c 1) 1 0
        have e2 := countPart_const hs (c (n + 1)) 0 (n + 1)
        have e3 := countPart_const hs (c (n + 2)) 1 (n + 1)
        rw [unknotPart_zero, mul_one, Nat.cast_one, Nat.cast_zero, sub_zero] at e1
        rw [unknotPart_zero, one_mul, Nat.cast_zero, zero_sub, zero_add, Nat.cast_succ] at e2
        rw [add_comm 1, Nat.cast_one, Nat.cast_succ, sub_add_cancel_right] at e3
        rw [hlow 1 (by omega), hlow (n + 1) (by omega), e1, e2, e3, smul_mul_smul_comm]
        congr 1
        simp only [c]
        push_cast
        ring
      have key (j : ℕ) : g j (f (countPart (fun μ => Ψ μ μ) (n + 2) (-n))) =
          g j (f (countPart (fun _ => c (n + 2)) (n + 2) (-n))) := by
        rw [← h2]
        obtain rfl | rfl := Int.units_eq_one_or ε
        · have h3 := hXY.apply_countPart hne hs hmul hf (hg j) (p := 1) (q := n + 1) (by omega)
          rw [add_comm 1] at h3
          simpa using h3
        · have h3 := hXY.apply_countPart hne hs hmul hf (hg j) (p := n + 1) (q := 1) (by omega)
          rw [mul_comm (countPart _ 1 1)]
          simpa using h3
      have h3 := hA _ hf (fun μ => (Ψ μ μ - c (n + 2)) * (hookContent (halfPower ℚ) μ).coeff (-n)) μ
        hn
      have h4 : ∑ᶠ ν ∈ {ν : YoungDiagram | ν.card = n + 2},
          ((Ψ ν ν - c (n + 2)) * (hookContent (halfPower ℚ) ν).coeff (-n)) • f (schur _ ν) =
            f (countPart (fun μ => Ψ μ μ) (n + 2) (-n)) -
              f (countPart (fun _ => c (n + 2)) (n + 2) (-n)) := by
        rw [← map_sub, countPart, countPart, ← Finset.sum_sub_distrib, map_sum,
          finsum_mem_eq_finite_toFinset_sum _ (YoungDiagram.finite_setOf_card (n + 2))]
        exact Finset.sum_congr rfl fun ν _ => by rw [← sub_smul, ← sub_mul, map_smul]
      simp only [h4, map_sub, key, sub_self, mul_zero, Finset.sum_const_zero] at h3
      have h5 := (hookContent_coeff_ne_zero hT (s := halfPower ℚ) (μ := μ) (by
        rintro rfl
        simp at hn)).2
      rw [hn, show (2 : ℤ) - (n + 1 + 1 : ℕ) = -n by push_cast; ring] at h5
      exact sub_eq_zero.1 ((mul_eq_zero.1 h3.symm).resolve_right h5)

end BareCurves
