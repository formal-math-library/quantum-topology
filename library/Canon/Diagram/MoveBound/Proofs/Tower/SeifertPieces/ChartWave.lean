/-
Piecewise affine waves of a functional on a torus, and a bound of periods from a cover.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.ChartFunctional
import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# The wave of a functional on a torus

A functional of integer periods, mod `1`, has no pieces on a torus, but its distances to two
classes a quarter turn apart do, boundedly many.  Where these two are affine and vary by less than
an eighth, one of them stays off `0` and `1 / 2` and gives an affine lift of the functional.
Conversely a periodic lift of a map to the circle with lifts of bounded variation on boundedly many
convex sets has bounded periods.

## Main results

* `LowDimensionalTopology.Tower.IsTorusChart.exists_periodWave`: the two distances.
* `LowDimensionalTopology.Tower.IsTorusChart.abs_sub_le_of_convexCover`,
  `LowDimensionalTopology.Tower.IsTorusChart.abs_period_le_of_cover`: the bound of the periods.
-/

open Set Complex Topology

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The distance to the integers. -/
def turnWave (y : ℝ) : ℝ :=
  ‖(y : UnitAddCircle)‖

/-- The formula. -/
theorem turnWave_eq (y : ℝ) : turnWave y = |y - round y| :=
  UnitAddCircle.norm_eq

/-- The distance to the integers is continuous. -/
theorem continuous_turnWave : Continuous turnWave :=
  continuous_norm.comp (AddCircle.continuous_mk' 1)

/-- The distance is between `0` and `1 / 2`. -/
theorem turnWave_mem (y : ℝ) : turnWave y ∈ Icc (0 : ℝ) (1 / 2) := by
  rw [turnWave_eq]
  exact ⟨abs_nonneg _, abs_sub_round y⟩

/-- A turn changes no distance to the integers. -/
theorem turnWave_add_int (y : ℝ) (m : ℤ) : turnWave (y + m) = turnWave y := by
  simp [turnWave_eq, round_add_intCast]

/-- The affine function that is the distance to the integers on the `k`-th quarter. -/
def quarterBranch (k : ℤ) : ℝ →ᵃ[ℝ] ℝ :=
  if k % 4 < 2 then AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ ((k / 4 : ℤ) : ℝ)
  else AffineMap.const ℝ ℝ ((k / 4 + 1 : ℤ) : ℝ) - AffineMap.id ℝ ℝ

/-- On the quarter below a number the distance is that function. -/
theorem turnWave_eq_quarterBranch {y : ℝ} {k : ℤ} (hk : ⌊4 * y⌋ = k) :
    turnWave y = quarterBranch k y := by
  obtain ⟨h1, h2⟩ := Int.floor_eq_iff.1 hk
  obtain ⟨r, hr⟩ : ∃ r, k % 4 = r := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, k / 4 = m := ⟨_, rfl⟩
  have hkR : (k : ℝ) = 4 * m + r := by
    have : k = 4 * m + r := by omega
    exact_mod_cast this
  rw [turnWave_eq, quarterBranch]
  split_ifs with hlt
  · have hr0 : (0 : ℝ) ≤ r ∧ (r : ℝ) ≤ 1 := by
      constructor <;> exact_mod_cast (by omega)
    rw [show round y = m by rw [round_eq, Int.floor_eq_iff]; constructor <;> linarith,
      abs_of_nonneg (by linarith)]
    simp [hm]
  · have hr0 : (2 : ℝ) ≤ r ∧ (r : ℝ) ≤ 3 := by
      constructor <;> exact_mod_cast (by omega)
    rw [show round y = m + 1 by
        rw [round_eq, Int.floor_eq_iff]; push_cast; constructor <;> linarith,
      abs_of_nonpos (by push_cast; linarith)]
    simp [hm]

/-- The two distances have one affine piece on each quarter. -/
theorem hasPiecesOn_turnWave_pair (Q : ℕ) :
    HasPiecesOn (8 * Q + 1) (fun y => (turnWave y, turnWave (y + 1 / 4)))
      (Icc (-(Q : ℝ)) Q) := by
  let A : Fin (8 * Q + 1) → ℝ →ᵃ[ℝ] ℝ × ℝ := fun i =>
    (quarterBranch ((i : ℕ) - 4 * Q)).prod
      ((quarterBranch ((i : ℕ) - 4 * Q + 1)).comp
        (AffineMap.id ℝ ℝ + AffineMap.const ℝ ℝ (1 / 4)))
  refine ⟨A, fun y hy => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, ⌊4 * y⌋ = k := ⟨_, rfl⟩
  have hk' : ⌊4 * (y + 1 / 4)⌋ = k + 1 := by
    rw [mul_add, show (4 : ℝ) * (1 / 4) = 1 by norm_num, Int.floor_add_one, hk]
  obtain ⟨h1, h2⟩ := Int.floor_eq_iff.1 hk
  have hlo : -(4 * Q : ℤ) ≤ k := by
    rw [← hk, Int.le_floor]
    push_cast
    linarith [hy.1]
  have hhi : k ≤ (4 * Q : ℤ) := by
    have : (k : ℝ) ≤ ((4 * Q : ℤ) : ℝ) := by push_cast; linarith [hy.2]
    exact_mod_cast this
  refine ⟨⟨(k + 4 * Q).toNat, by omega⟩, ?_⟩
  have he : (((k + 4 * Q).toNat : ℕ) : ℤ) - 4 * Q = k := by omega
  simp only [A, AffineMap.prod_apply, he]
  exact Prod.ext (turnWave_eq_quarterBranch hk) (by
    simpa using turnWave_eq_quarterBranch hk')

/-- A number off the integers and the halves is one of plus or minus its distance, mod `1`. -/
theorem exp_turn_eq_turnWave_or (y : ℝ) :
    Circle.exp (2 * Real.pi * y) = Circle.exp (2 * Real.pi * turnWave y) ∨
      Circle.exp (2 * Real.pi * y) = Circle.exp (2 * Real.pi * -turnWave y) := by
  rcases le_total 0 (y - round y) with h | h
  · exact .inl (exp_turn_eq.2 ⟨round y, by rw [turnWave_eq, abs_of_nonneg h]; ring⟩)
  · exact .inr (exp_turn_eq.2 ⟨round y, by rw [turnWave_eq, abs_of_nonpos h]; ring⟩)

/-- One of the distances of `y` and of `y + 1 / 4` is off the ends by an eighth. -/
theorem turnWave_mem_middle_or (y : ℝ) :
    turnWave y ∈ Icc (1 / 8 : ℝ) (3 / 8) ∨ turnWave (y + 1 / 4) ∈ Icc (1 / 8 : ℝ) (3 / 8) := by
  by_cases h : turnWave y ∈ Icc (1 / 8 : ℝ) (3 / 8)
  · exact .inl h
  refine .inr ?_
  rw [mem_Icc, not_and_or, not_le, not_le] at h
  obtain ⟨s, hs⟩ : ∃ s, y - round y = s := ⟨_, rfl⟩
  have habs : |s| ≤ 1 / 2 := hs ▸ abs_sub_round y
  rw [turnWave_eq, hs] at h
  rw [show y + 1 / 4 = s + 1 / 4 + (round y : ℤ) by rw [← hs]; ring, turnWave_add_int, turnWave_eq]
  rw [abs_le] at habs
  rcases h with h | h
  · rw [abs_lt] at h
    rw [show round (s + 1 / 4) = 0 by
        rw [round_eq, Int.floor_eq_iff]; push_cast; constructor <;> linarith,
      Int.cast_zero, sub_zero, abs_of_nonneg (by linarith)]
    constructor <;> linarith
  · rcases lt_abs.1 h with h | h
    · rw [show round (s + 1 / 4) = 1 by
          rw [round_eq, Int.floor_eq_iff]; push_cast; constructor <;> linarith,
        Int.cast_one, abs_of_nonpos (by linarith)]
      constructor <;> linarith
    · rw [show round (s + 1 / 4) = 0 by
          rw [round_eq, Int.floor_eq_iff]; push_cast; constructor <;> linarith,
        Int.cast_zero, sub_zero, abs_of_nonpos (by linarith)]
      constructor <;> linarith

/-- A continuous circle valued function on a preconnected set that is everywhere plus or minus a
continuous number strictly between `0` and `1 / 2`, mod `1`, has one sign throughout. -/
theorem exists_sign_of_isPreconnected {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
    {u : Y → Circle} {w : Y → ℝ} (hu : Continuous u) (hw : Continuous w)
    (hmem : ∀ y, w y ∈ Ioo (0 : ℝ) (1 / 2))
    (h : ∀ y, u y = Circle.exp (2 * Real.pi * w y) ∨ u y = Circle.exp (2 * Real.pi * -w y)) :
    ∃ s : ℝ, |s| = 1 ∧ ∀ y, u y = Circle.exp (2 * Real.pi * (s * w y)) := by
  rcases isEmpty_or_nonempty Y with hY | ⟨⟨y₀⟩⟩
  · exact ⟨1, by simp, isEmptyElim⟩
  let P : Set Y := {y | u y = Circle.exp (2 * Real.pi * w y)}
  let M : Set Y := {y | u y = Circle.exp (2 * Real.pi * -w y)}
  have hPM : Pᶜ = M := by
    ext y
    refine ⟨(h y).resolve_left, fun hM hP => ?_⟩
    obtain ⟨m, hm⟩ := exp_turn_eq.1 ((Eq.symm hP).trans hM)
    obtain ⟨h1, h2⟩ := hmem y
    have h3 : (0 : ℝ) < m := by linarith
    have h4 : (m : ℝ) < 1 := by linarith
    have h3' : 0 < m := by exact_mod_cast h3
    have h4' : m < 1 := by exact_mod_cast h4
    omega
  have hP : IsClosed P := isClosed_eq hu (by fun_prop)
  have hM : IsClosed M := isClosed_eq hu (by fun_prop)
  have hPc : IsClopen P := ⟨hP, by
    rw [← compl_compl P, hPM]
    exact hM.isOpen_compl⟩
  rcases isClopen_iff.1 hPc with h0 | h0
  · refine ⟨-1, by simp, fun y => ?_⟩
    have : y ∈ M := by rw [← hPM, h0]; simp
    simpa [M] using this
  · refine ⟨1, by simp, fun y => ?_⟩
    have : y ∈ P := by rw [h0]; simp
    simpa [P] using this

namespace IsTorusChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ} {T : Set E} {c : ℂ → E}
  {d : E → ℂ}

/-- **The wave of a functional.**  Two functions with boundedly many pieces on the torus from which
the functional, mod `1`, lifts affinely wherever they are affine and vary little. -/
theorem exists_periodWave (hc : IsTorusChart N T c d) {R : ℕ} {p : ℤ × ℤ} (hp1 : |p.1| ≤ R)
    (hp2 : |p.2| ≤ R) :
    ∃ ψ : E → ℝ × ℝ, HasPiecesOn (16 * (R + 2) ^ 2 * N) ψ T ∧ ContinuousOn ψ T ∧
      (∀ x, (ψ x).1 ∈ Icc (0 : ℝ) (1 / 2) ∧ (ψ x).2 ∈ Icc (0 : ℝ) (1 / 2)) ∧
      ∀ C ⊆ T, Convex ℝ C → ∀ A : E →ᵃ[ℝ] ℝ × ℝ, EqOn ψ A C →
        (∀ x ∈ C, ∀ y ∈ C, ‖ψ x - ψ y‖ < 1 / 8) →
        ∃ G : E →ᵃ[ℝ] ℝ, (∀ x ∈ C, Circle.exp (2 * Real.pi * G x) =
            Circle.exp (2 * Real.pi * periodFunctional p (d x))) ∧
          ∀ x ∈ C, ∀ y ∈ C, |G x - G y| < 1 / 3 := by
  let w : ℝ → ℝ × ℝ := fun y => (turnWave y, turnWave (y + 1 / 4))
  let L : E → ℝ := fun x => periodFunctional p (d x)
  have hLc : ∀ z, ∃ k : ℤ, L (c z) = periodFunctional p z + k := fun z => by
    obtain ⟨m, n, e⟩ := (hc.eq_iff (d (c z)) z).1 (hc.section_spec _ (hc.apply_mem z)).1
    exact ⟨_, by rw [← periodFunctional_add, ← e, add_sub_cancel]⟩
  have hwint : ∀ (y : ℝ) (k : ℤ), w (y + k) = w y := fun y k => by
    simp only [w, turnWave_add_int, show y + k + 1 / 4 = y + 1 / 4 + k by ring]
  have hψc : ContinuousOn (w ∘ L) T := by
    refine hc.continuousOn_of_comp ?_
    rw [show (w ∘ L) ∘ c = fun z => w (periodFunctional p z) from funext fun z => by
      obtain ⟨k, hk⟩ := hLc z
      simp [Function.comp_apply, hk, hwint]]
    exact (continuous_turnWave.comp (periodFunctional p).continuous).prodMk
      (continuous_turnWave.comp ((periodFunctional p).continuous.add continuous_const))
  have hpieces : HasPiecesOn (16 * (R + 2) ^ 2 * N) (w ∘ L) T := by
    have hL : HasPiecesOn (1 * N) L T :=
      (hasPiecesOn_affine (periodFunctional p).toLinearMap.toAffineMap univ).comp hc.piecesSection
        (mapsTo_univ _ _)
    refine (((hasPiecesOn_turnWave_pair (2 * R)).comp hL fun x hx => ?_).mono ?_)
    · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (hc.section_spec x hx).2
      have hp1' : |(p.1 : ℝ)| ≤ R := by exact_mod_cast hp1
      have hp2' : |(p.2 : ℝ)| ≤ R := by exact_mod_cast hp2
      rw [abs_le] at hp1' hp2'
      simp only [L, periodFunctional_apply, mem_Icc]
      push_cast
      constructor <;> nlinarith
    · rw [one_mul]
      exact Nat.mul_le_mul_right _ (by nlinarith)
  refine ⟨w ∘ L, hpieces, hψc, fun x => ⟨turnWave_mem _, turnWave_mem _⟩,
    fun C hCT hC A hA hsmall => ?_⟩
  rcases C.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨AffineMap.const ℝ E 0, by simp⟩
  have hcoord : ∀ x ∈ C, turnWave (L x) = (A x).1 ∧ turnWave (L x + 1 / 4) = (A x).2 :=
    fun x hx => ⟨congrArg Prod.fst (hA hx), congrArg Prod.snd (hA hx)⟩
  -- the coordinate that stays off the ends, with its shift
  obtain ⟨π', s₀, hπ, hwave, hmid⟩ : ∃ (π' : ℝ × ℝ →ₗ[ℝ] ℝ) (s₀ : ℝ),
      (∀ v, |π' v| ≤ ‖v‖) ∧ (∀ x, turnWave (L x + s₀) = π' (w (L x))) ∧
        turnWave (L x₀ + s₀) ∈ Icc (1 / 8 : ℝ) (3 / 8) := by
    rcases turnWave_mem_middle_or (L x₀) with h | h
    · exact ⟨LinearMap.fst ℝ ℝ ℝ, 0, fun v => norm_fst_le v, fun x => by simp [w],
        by simpa using h⟩
    · exact ⟨LinearMap.snd ℝ ℝ ℝ, 1 / 4, fun v => norm_snd_le v, fun x => by simp [w], h⟩
  have hvar : ∀ x ∈ C, ∀ y ∈ C,
      |turnWave (L x + s₀) - turnWave (L y + s₀)| < 1 / 8 := fun x hx y hy => by
    rw [hwave, hwave, ← map_sub]
    exact (hπ _).trans_lt (hsmall x hx y hy)
  have : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.1 hC.isPreconnected
  have hu : ContinuousOn (fun x => Circle.exp (2 * Real.pi * (L x + s₀))) T := by
    simp only [mul_add, Circle.exp_add]
    exact (hc.continuousOn_exp_periodFunctional p).mul continuousOn_const
  have hw : ContinuousOn (fun x => turnWave (L x + s₀)) T := by
    simp only [hwave]
    exact π'.continuous_of_finiteDimensional.comp_continuousOn hψc
  obtain ⟨s, hs, hsign⟩ := exists_sign_of_isPreconnected
    (u := fun x : C => Circle.exp (2 * Real.pi * (L x + s₀)))
    (w := fun x : C => turnWave (L x + s₀))
    (continuousOn_iff_continuous_domRestrict.1 (hu.mono hCT))
    (continuousOn_iff_continuous_domRestrict.1 (hw.mono hCT))
    (fun x => by
      have := abs_lt.1 (hvar x x.2 x₀ hx₀)
      obtain ⟨h1, h2⟩ := hmid
      constructor <;> linarith)
    fun x => exp_turn_eq_turnWave_or _
  refine ⟨s • π'.toAffineMap.comp A - AffineMap.const ℝ E s₀, fun x hx => ?_, fun x hx y hy => ?_⟩
  · have hxv : π' (A x) = turnWave (L x + s₀) := by rw [hwave, ← hA hx]; rfl
    have := hsign ⟨x, hx⟩
    rw [exp_turn_eq] at this ⊢
    obtain ⟨m, hm⟩ := this
    refine ⟨-m, ?_⟩
    simp [hxv]
    simp only [L] at hm
    linarith
  · have hxv : ∀ x ∈ C, π' (A x) = turnWave (L x + s₀) := fun x hx => by
      rw [hwave, ← hA hx]; rfl
    have := hvar x hx y hy
    simp [hxv x hx, hxv y hy]
    rw [show s * turnWave (L x + s₀) - s * turnWave (L y + s₀) =
      s * (turnWave (L x + s₀) - turnWave (L y + s₀)) by ring, abs_mul, hs, one_mul]
    linarith

/-- **Variation from a cover.**  A lift on the plane of a map to the circle that has lifts of
variation `M` on convex sets covering the torus varies boundedly on the square. -/
theorem abs_sub_le_of_convexCover [FiniteDimensional ℝ E] (hc : IsTorusChart N T c d)
    {ι : Type*} [Fintype ι] {f : E → Circle} {G : C(ℂ, ℝ)}
    (hG : ∀ z, Circle.exp (2 * Real.pi * G z) = f (c z)) (S : ι → Set E)
    (hS : ∀ i, Convex ℝ (S i)) (hcov : ∀ x ∈ T, ∃ i, x ∈ S i) (φ : ι → E → ℝ) (M : ℕ)
    (hφc : ∀ i, ContinuousOn (φ i) (S i ∩ T))
    (hφ : ∀ i, ∀ x ∈ S i ∩ T, Circle.exp (2 * Real.pi * φ i x) = f x)
    (hM : ∀ i, ∀ x ∈ S i ∩ T, ∀ y ∈ S i ∩ T, |φ i x - φ i y| ≤ M) {z w : ℂ}
    (hz : z ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1) (hw : w ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1) :
    |G z - G w| ≤
      ((2 * Fintype.card ι * 3 ^ (Module.finrank ℝ E * N ^ 2) * (M + 1) : ℕ) : ℝ) := by
  have hQ : Convex ℝ (Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1) :=
    ((convex_Icc 0 1).linear_preimage reCLM.toLinearMap).inter
      ((convex_Icc 0 1).linear_preimage imCLM.toLinearMap)
  obtain ⟨D, hD, hDcov⟩ := exists_cells hc.piecesMap hQ hc.continuous.continuousOn
  choose hDc hDQ A hA using hD
  have := isPreconnected_iff_preconnectedSpace.1 hQ.isPreconnected
  let κ := (Fin (Module.finrank ℝ E * N ^ 2) → SignType) × ι
  let Y : κ → Set ℂ := fun k => D k.1 ∩ A k.1 ⁻¹' S k.2
  have hY : ∀ k, Convex ℝ (Y k) := fun k => (hDc k.1).inter ((hS k.2).affine_preimage (A k.1))
  have hYmem : ∀ k, MapsTo c (Y k) (S k.2 ∩ T) := fun k u hu =>
    ⟨(hA k.1 hu.1).symm ▸ hu.2, hc.apply_mem u⟩
  have key : ∀ k, ∀ u ∈ Y k, ∀ v ∈ Y k, |G u - G v| ≤ M := fun k u hu v hv => by
    have := isPreconnected_iff_preconnectedSpace.1 (hY k).isPreconnected
    have hcont : ContinuousOn (fun u => G u - φ k.2 (c u)) (Y k) :=
      G.continuous.continuousOn.sub
        ((hφc k.2).comp hc.continuous.continuousOn (hYmem k))
    have heq := eq_of_intValued (H := fun u : Y k => G u - φ k.2 (c u))
      (continuousOn_iff_continuous_domRestrict.1 hcont) (fun u => by
        obtain ⟨m, hm⟩ := exp_turn_eq.1 ((hG u).trans (hφ _ _ (hYmem k u.2)).symm)
        exact ⟨m, by rw [hm]; ring⟩) ⟨u, hu⟩ ⟨v, hv⟩
    simp only at heq
    rw [show G u - G v = φ k.2 (c u) - φ k.2 (c v) by linarith]
    exact hM k.2 _ (hYmem k hu) _ (hYmem k hv)
  have hM1 : (0 : ℝ) < M + 1 := by positivity
  have h := abs_sub_le_of_cover
    (F := fun u : (Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1 : Set ℂ) => G u / (M + 1)) (by fun_prop)
    (fun k : κ => Subtype.val ⁻¹' Y k) (fun u => by
      obtain ⟨σ, hσ⟩ := hDcov u u.2
      obtain ⟨i, hi⟩ := hcov _ (hc.apply_mem (u : ℂ))
      exact ⟨(σ, i), hσ, show A σ u ∈ S i by rw [← hA σ hσ]; exact hi⟩)
    (fun k u hu v hv => by
      rw [← sub_div, abs_div, abs_of_pos hM1, div_le_one hM1]
      linarith [key k u hu v hv]) ⟨z, hz⟩ ⟨w, hw⟩
  rw [← sub_div, abs_div, abs_of_pos hM1, div_le_iff₀ hM1] at h
  refine h.trans_eq ?_
  rw [show Fintype.card κ = 3 ^ (Module.finrank ℝ E * N ^ 2) * Fintype.card ι by
    simp [κ, show Fintype.card SignType = 3 from rfl]]
  push_cast
  ring

/-- **The bound of the periods.**  A map to the circle with lifts of bounded variation on
boundedly many convex sets covering a torus has bounded periods there. -/
theorem abs_period_le_of_cover [FiniteDimensional ℝ E] (hc : IsTorusChart N T c d) {X : Set E}
    (hTX : T ⊆ X) {c' : C(ℂ, X)} (hc' : ∀ z, (c' z : E) = c z) {F : C(X, Circle)} {G : C(ℂ, ℝ)}
    {q : ℤ × ℤ} (hG : IsPeriodicLift c' F G q) {ι : Type*} [Fintype ι] (S : ι → Set E)
    (hS : ∀ i, Convex ℝ (S i)) (hcov : ∀ x ∈ T, ∃ i, x ∈ S i) (φ : ι → E → ℝ) (M : ℕ)
    (hφc : ∀ i, ContinuousOn (φ i) (S i ∩ T))
    (hφ : ∀ i, ∀ x : X, (x : E) ∈ S i ∩ T → Circle.exp (2 * Real.pi * φ i x) = F x)
    (hM : ∀ i, ∀ x ∈ S i ∩ T, ∀ y ∈ S i ∩ T, |φ i x - φ i y| ≤ M) :
    |q.1| ≤ (2 * Fintype.card ι * 3 ^ (Module.finrank ℝ E * N ^ 2) * (M + 1) : ℕ) ∧
      |q.2| ≤ (2 * Fintype.card ι * 3 ^ (Module.finrank ℝ E * N ^ 2) * (M + 1) : ℕ) := by
  classical
  let f : E → Circle := fun x => if hx : x ∈ X then F ⟨x, hx⟩ else 1
  have hf : ∀ x : X, f x = F x := fun x => dif_pos x.2
  have h := fun z w => hc.abs_sub_le_of_convexCover (f := f) (G := G) (z := z) (w := w)
    (fun z => by rw [hG.1, ← hc', hf]) S hS hcov φ M hφc
    (fun i x hx => (hφ i ⟨x, hTX hx.2⟩ hx).trans (hf ⟨x, hTX hx.2⟩).symm) hM
  have h1 := h 1 0 (by simp [mem_reProdIm]) (by simp [mem_reProdIm])
  have h2 := h I 0 (by simp [mem_reProdIm]) (by simp [mem_reProdIm])
  have e1 := hG.2 0 1 0
  have e2 := hG.2 0 0 1
  simp only [Int.cast_one, Int.cast_zero, zero_mul, add_zero, zero_add, one_mul] at e1 e2
  rw [e1, add_sub_cancel_left] at h1
  rw [e2, add_sub_cancel_left] at h2
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

end IsTorusChart

end LowDimensionalTopology.Tower
