import Canon.Coxeter.ArtinTypes
import Canon.Lemmas.Coxeter.ArtinKPiOne.Subsystem
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Finite and infinite triangles of generators

A positive definite Cartan form forces a finite group: the orbit of a point inside the chamber
lies in a compact ellipsoid and is uniformly discrete.  Hence two generators with a finite entry
span a finite subgroup, and so do three with `1/p + 1/q + 1/r > 1`.

* `CoxeterMatrix.finite_of_quadraticForm_pos`: positive definite forms give finite groups.
* `CoxeterMatrix.finite_parabolicSubgroup_pair`: two generators with a finite entry.
* `CoxeterMatrix.IsTwoDimensional.ncard_le_two`: finite parabolic subgroups have rank at most two.
* `CoxeterMatrix.IsTwoDimensional.sum_inv_le_one`: the inequality of the triangles.
-/

namespace CoxeterMatrix

variable {B : Type*} (M : CoxeterMatrix B)

section Form

variable [Fintype B] [DecidableEq B]

/-- The action on `V` preserves the quadratic form of the Cartan matrix. -/
theorem dotProduct_toDualCoords_titsRepresentation (w : M.Group) (v : B → ℝ) :
    M.titsRepresentation w v ⬝ᵥ M.toDualCoords (M.titsRepresentation w v) =
      v ⬝ᵥ M.toDualCoords v := by
  induction w using M.toCoxeterSystem.simple_induction_left with
  | one => simp
  | mul_simple_left g i ih =>
    rw [M.toCoxeterSystem_simple, map_mul, Module.End.mul_apply, ← ih]
    generalize M.titsRepresentation g v = u
    have h1 : M.titsRepresentation (M.simple i) u =
        u - M.toDualCoords u i • Pi.single i 1 := by
      funext r
      rw [M.titsRepresentation_simple_apply' i r, toDualCoords_apply]
      by_cases hr : r = i <;> simp [hr]
    have h2 : ∀ r, M.toDualCoords (Pi.single i 1) r = M.geometricCartanMatrix i r := fun r => by
      simp [toDualCoords_apply, Pi.single_apply]
    have h3 : u ⬝ᵥ M.toDualCoords (Pi.single i 1) = M.toDualCoords u i := by
      simp only [dotProduct, h2]
      rw [toDualCoords_apply]
      exact Finset.sum_congr rfl fun r _ => by rw [M.geometricCartanMatrix_comm i r]
    rw [h1, map_sub, map_smul, sub_dotProduct, smul_dotProduct, dotProduct_sub, dotProduct_sub,
      dotProduct_smul, dotProduct_smul, h3, single_one_dotProduct, single_one_dotProduct, h2,
      geometricCartanMatrix_self]
    simp only [smul_eq_mul]
    ring

/-- A Coxeter group with positive definite Cartan form is finite. -/
theorem finite_of_quadraticForm_pos
    (h : ∀ v : B → ℝ, v ≠ 0 → 0 < v ⬝ᵥ M.toDualCoords v) : Finite M.Group := by
  let D := LinearMap.toContinuousLinearMap M.toDualCoords
  have hD : ∀ v, D v = M.toDualCoords v := fun _ => rfl
  have hQ : Continuous fun v : B → ℝ => v ⬝ᵥ D v := continuous_finsetSum _ fun i _ =>
    (continuous_apply i).mul ((continuous_apply i).comp D.continuous)
  obtain ⟨c, hc, hc'⟩ := (isCompact_sphere (0 : B → ℝ) 1).exists_forall_le' hQ.continuousOn
    (a := 0) fun v hv => h v (ne_zero_of_mem_unit_sphere ⟨v, hv⟩)
  have hle : ∀ v : B → ℝ, c * ‖v‖ ^ 2 ≤ v ⬝ᵥ D v := by
    intro v
    by_cases hv : v = 0
    · simp [hv]
    have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hu := hc' (‖v‖⁻¹ • v) (by simp [norm_smul, hn.ne'])
    simp only [map_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at hu
    rw [← mul_assoc, ← mul_inv, le_inv_mul_iff₀ (by positivity)] at hu
    calc c * ‖v‖ ^ 2 = ‖v‖ * ‖v‖ * c := by ring
      _ ≤ _ := hu
  have hinj : Function.Injective M.toDualCoords := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra hne
    simpa [hv] using h v hne
  obtain ⟨v₀, hv₀⟩ := LinearMap.injective_iff_surjective.1 hinj fun _ => (1 : ℝ)
  let f : M.Group → B → ℝ := fun w => M.titsRepresentation w v₀
  have hsep : ∀ g : M.Group, g ≠ 1 → 1 ≤ ‖D‖ * ‖f g - v₀‖ := by
    intro g hg
    obtain ⟨s, hs⟩ := M.toCoxeterSystem.exists_leftDescent_of_ne_one hg
    have h1 : M.dualTitsRepresentation g (fun _ => 1) s ≤ 0 := by
      rw [M.dualTitsRepresentation_apply]
      exact Finset.sum_nonpos fun r _ => by simpa using M.root_nonpos g s hs r
    have h2 : D (f g - v₀) s = M.dualTitsRepresentation g (fun _ => 1) s - 1 := by
      simp [hD, f, M.toDualCoords_titsRepresentation, hv₀]
    have h3 := (norm_le_pi_norm (D (f g - v₀)) s).trans (D.le_opNorm _)
    rw [h2, Real.norm_eq_abs, abs_of_neg (by linarith)] at h3
    linarith
  by_contra hinf
  rw [not_finite_iff_infinite] at hinf
  let e := Infinite.natEmbedding M.Group
  set R := Real.sqrt ((v₀ ⬝ᵥ D v₀) / c)
  have hmem : ∀ n, f (e n) ∈ Metric.closedBall (0 : B → ℝ) R := fun n => by
    rw [mem_closedBall_zero_iff]
    refine Real.le_sqrt_of_sq_le ((le_div_iff₀ hc).2 ?_)
    have := hle (f (e n))
    rw [hD, M.dotProduct_toDualCoords_titsRepresentation] at this
    rw [hD]
    linarith
  obtain ⟨x, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : B → ℝ) R).tendsto_subseq hmem
  set g : ℕ → M.Group := fun n => (e (φ n))⁻¹ * e (φ (n + 1))
  have hg : ∀ n, g n ≠ 1 := fun n he =>
    (hφ n.lt_succ_self).ne (e.injective (inv_mul_eq_one.1 he))
  have hd : Filter.Tendsto (fun n => f (e (φ (n + 1))) - f (e (φ n))) Filter.atTop (nhds 0) := by
    simpa using (hlim.comp (Filter.tendsto_add_atTop_nat 1)).sub hlim
  have hQlim := (hQ.tendsto 0).comp hd
  simp only [map_zero, dotProduct_zero] at hQlim
  have hQeq : ∀ n, (f (g n) - v₀) ⬝ᵥ D (f (g n) - v₀) =
      (f (e (φ (n + 1))) - f (e (φ n))) ⬝ᵥ D (f (e (φ (n + 1))) - f (e (φ n))) := by
    intro n
    have he : f (e (φ (n + 1))) - f (e (φ n)) =
        M.titsRepresentation (e (φ n)) (f (g n) - v₀) := by
      simp [f, g, map_sub, ← Module.End.mul_apply, ← map_mul]
    rw [he, hD, hD, M.dotProduct_toDualCoords_titsRepresentation]
  have hlow : ∀ n, c ≤ ‖D‖ ^ 2 * ((f (g n) - v₀) ⬝ᵥ D (f (g n) - v₀)) := fun n => by
    have h1 := hsep _ (hg n)
    have h2 := hle (f (g n) - v₀)
    have h3 : 1 ≤ (‖D‖ * ‖f (g n) - v₀‖) ^ 2 := one_le_pow₀ h1
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖D‖)]
  have : (c : ℝ) ≤ ‖D‖ ^ 2 * 0 := ge_of_tendsto' (hQlim.const_mul (‖D‖ ^ 2)) fun n =>
    (hlow n).trans_eq (by simp only [Function.comp_apply, hQeq n])
  rw [mul_zero] at this
  linarith

end Form

/-- Two generators with a finite entry span a finite subgroup. -/
theorem finite_parabolicSubgroup_pair [Finite B] {s t : B} (hst : M s t ≠ 0) :
    Finite (M.toCoxeterSystem.parabolicSubgroup {s, t}) := by
  classical
  let := Fintype.ofFinite B
  rw [finite_parabolicSubgroup_iff]
  refine finite_of_quadraticForm_pos _ fun v hv => ?_
  let S : ({s, t} : Set B) := ⟨s, by simp⟩
  let T : ({s, t} : Set B) := ⟨t, by simp⟩
  rcases eq_or_ne s t with rfl | hne
  · have hu : (Finset.univ : Finset ({s, s} : Set B)) = {S} := by
      ext r; obtain ⟨r, hr⟩ := r; simpa [S] using hr
    have : v S ≠ 0 := fun h => hv (funext fun r => by
      have := Finset.mem_univ r; rw [hu, Finset.mem_singleton] at this; simpa [this] using h)
    simp only [dotProduct, toDualCoords_apply, hu, Finset.sum_singleton, geometricCartanMatrix_self]
    nlinarith [mul_self_pos.2 this]
  have hu : (Finset.univ : Finset ({s, t} : Set B)) = {S, T} := by
    ext r; obtain ⟨r, hr⟩ := r; simpa [S, T] using hr
  have hST : S ≠ T := fun h => hne (congrArg Subtype.val h)
  set a := Real.cos (Real.pi / M s t)
  have hG : M.geometricCartanMatrix s t = -(2 * a) := by
    simp [geometricCartanMatrix, hst, a]
  have hG' : M.geometricCartanMatrix t s = -(2 * a) := M.geometricCartanMatrix_comm t s ▸ hG
  have h2 : 2 ≤ M s t := by have := M.off_diagonal s t hne; omega
  have ha : a ^ 2 < 1 := by
    have hsin : 0 < Real.sin (Real.pi / M s t) := by
      refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
      rw [div_lt_iff₀ (by positivity)]
      have : (2 : ℝ) ≤ M s t := by exact_mod_cast h2
      nlinarith [Real.pi_pos]
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi / M s t)]
  simp only [dotProduct, toDualCoords_apply, hu, Finset.sum_pair hST, geometricCartanMatrix_self,
    geometricCartanMatrix_restrict]
  simp only [S, T, hG, hG']
  set x := v S
  set y := v T
  rcases ne_or_eq y 0 with hy | hy
  · nlinarith [sq_nonneg (x - a * y), mul_pos (sub_pos.2 ha) (mul_self_pos.2 hy)]
  · have hx : x ≠ 0 := fun hx => hv (funext fun r => by
      have := Finset.mem_univ r
      rw [hu, Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl <;> assumption)
    rw [hy]
    nlinarith [mul_self_pos.2 hx]

/-- Three generators with `1/p + 1/q + 1/r > 1` span a finite subgroup. -/
theorem finite_parabolicSubgroup_triple [Finite B] {s t u : B} (hst : s ≠ t) (htu : t ≠ u)
    (hus : u ≠ s) (h1 : M s t ≠ 0) (h2 : M t u ≠ 0) (h3 : M u s ≠ 0)
    (h : (1 : ℝ) < 1 / M s t + 1 / M t u + 1 / M u s) :
    Finite (M.toCoxeterSystem.parabolicSubgroup {s, t, u}) := by
  classical
  let := Fintype.ofFinite B
  rw [finite_parabolicSubgroup_iff]
  refine finite_of_quadraticForm_pos _ fun v hv => ?_
  let S : ({s, t, u} : Set B) := ⟨s, by simp⟩
  let T : ({s, t, u} : Set B) := ⟨t, by simp⟩
  let U : ({s, t, u} : Set B) := ⟨u, by simp⟩
  have hu : (Finset.univ : Finset ({s, t, u} : Set B)) = {S, T, U} := by
    ext r; obtain ⟨r, hr⟩ := r; simpa [S, T, U] using hr
  have hST : S ∉ ({T, U} : Finset _) := by simp [S, T, U, hst, hus.symm]
  have hTU : T ≠ U := fun h => htu (congrArg Subtype.val h)
  have hcast : ∀ x y : B, x ≠ y → M x y ≠ 0 → (2 : ℝ) ≤ M x y := fun x y hxy h0 => by
    have := M.off_diagonal x y hxy
    exact_mod_cast (show 2 ≤ M x y by omega)
  set α := Real.pi / M s t
  set β := Real.pi / M u s
  set γ := Real.pi / M t u
  have hang : ∀ m : ℝ, 2 ≤ m → 0 < Real.pi / m ∧ Real.pi / m ≤ Real.pi / 2 := fun m hm =>
    ⟨by positivity, by gcongr⟩
  obtain ⟨hα, hα'⟩ := hang _ (hcast s t hst h1)
  obtain ⟨hβ, hβ'⟩ := hang _ (hcast u s hus h3)
  obtain ⟨hγ, hγ'⟩ := hang _ (hcast t u htu h2)
  have hsum : Real.pi < α + β + γ := by
    have := mul_lt_mul_of_pos_left h Real.pi_pos
    simp only [α, β, γ, div_eq_mul_one_div Real.pi]
    linarith
  have hG : ∀ x y : B, x ≠ y → M x y ≠ 0 →
      M.geometricCartanMatrix x y = -(2 * Real.cos (Real.pi / M x y)) := fun x y hxy h0 => by
    simp [geometricCartanMatrix, h0]
  set a := Real.cos α
  set b := Real.cos β
  set c := Real.cos γ
  have hdet : 0 < 1 - a ^ 2 - b ^ 2 - c ^ 2 - 2 * a * b * c := by
    have hcs : ∀ x y z : ℝ, 1 - Real.cos x ^ 2 - Real.cos y ^ 2 - Real.cos z ^ 2 -
        2 * Real.cos x * Real.cos y * Real.cos z = -4 * Real.cos ((x + y + z) / 2) *
          Real.cos ((-x + y + z) / 2) * Real.cos ((x - y + z) / 2) *
            Real.cos ((x + y - z) / 2) := by
      intro x y z
      have h12 := congrArg₂ (· * ·) (Real.cos_add_cos (x + y) z) (Real.cos_add_cos (x - y) z)
      simp only [Real.cos_add x y, Real.cos_sub x y] at h12
      rw [show (-x + y + z) / 2 = -((x - y - z) / 2) by ring, Real.cos_neg]
      linear_combination (-1 : ℝ) * h12 + Real.sin_sq_add_cos_sq y * (Real.cos x ^ 2 - 1) -
        Real.sin y ^ 2 * Real.sin_sq_add_cos_sq x
    rw [hcs]
    have n1 : Real.cos ((α + β + γ) / 2) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
    have p : ∀ x, -(Real.pi / 2) < x → x < Real.pi / 2 → 0 < Real.cos x := fun x l r =>
      Real.cos_pos_of_mem_Ioo ⟨l, r⟩
    have p1 := p ((-α + β + γ) / 2) (by linarith) (by linarith)
    have p2 := p ((α - β + γ) / 2) (by linarith) (by linarith)
    have p3 := p ((α + β - γ) / 2) (by linarith) (by linarith)
    nlinarith [mul_pos (mul_pos p1 p2) p3]
  simp only [dotProduct, toDualCoords_apply, hu, Finset.sum_insert hST, Finset.sum_pair hTU,
    geometricCartanMatrix_self, geometricCartanMatrix_restrict]
  have hG' : ∀ x y : B, x ≠ y → M x y ≠ 0 →
      M.geometricCartanMatrix y x = -(2 * Real.cos (Real.pi / M x y)) := fun x y hxy h0 =>
    M.geometricCartanMatrix_comm y x ▸ hG x y hxy h0
  simp only [S, T, U, hG s t hst h1, hG t u htu h2, hG u s hus h3, hG' s t hst h1, hG' t u htu h2,
    hG' u s hus h3]
  set x := v S
  set y := v T
  set z := v U
  have ha1 : 0 < 1 - a ^ 2 := by
    have : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
    nlinarith [Real.sin_sq_add_cos_sq α]
  suffices H : 0 < (1 - a ^ 2) * ((x - a * y - b * z) ^ 2) +
      ((1 - a ^ 2) * y - (c + a * b) * z) ^ 2 +
        (1 - a ^ 2 - b ^ 2 - c ^ 2 - 2 * a * b * c) * z ^ 2 by
    nlinarith
  rcases eq_or_ne z 0 with hz | hz
  · rcases eq_or_ne y 0 with hy | hy
    · have hx : x ≠ 0 := fun hx => hv (funext fun r => by
        have := Finset.mem_univ r
        simp only [hu, Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl <;> assumption)
      simp [hy, hz]; positivity
    · simp only [hz, mul_zero, sub_zero]
      positivity
  · positivity

variable {M}

/-- In two-dimensional type a finite parabolic subgroup has rank at most two. -/
theorem IsTwoDimensional.ncard_le_two [Finite B] (hM : M.IsTwoDimensional) {J : Set B}
    (hJ : Finite (M.toCoxeterSystem.parabolicSubgroup J)) : J.ncard ≤ 2 := by
  by_contra h
  obtain ⟨T, hT, hcard⟩ := Set.exists_subset_card_eq (s := J) (n := 3) (by omega)
  have := hM T hcard
  have hle : M.toCoxeterSystem.parabolicSubgroup T ≤ M.toCoxeterSystem.parabolicSubgroup J :=
    Subgroup.closure_mono (Set.image_mono hT)
  exact not_finite_iff_infinite.2 this (Finite.of_injective _ (Subgroup.inclusion_injective hle))

/-- In two-dimensional type the entries of a triangle satisfy `1/p + 1/q + 1/r ≤ 1`. -/
theorem IsTwoDimensional.sum_inv_le_one [Finite B] (hM : M.IsTwoDimensional) {s t u : B}
    (hst : s ≠ t) (htu : t ≠ u) (hus : u ≠ s) (h1 : M s t ≠ 0) (h2 : M t u ≠ 0)
    (h3 : M u s ≠ 0) : (1 / M s t + 1 / M t u + 1 / M u s : ℝ) ≤ 1 := by
  by_contra! h
  have h3' : ({s, t, u} : Set B).ncard = 3 := by
    rw [Set.ncard_eq_three]
    exact ⟨s, t, u, hst, hus.symm, htu, rfl⟩
  exact not_finite_iff_infinite.2 (hM _ h3')
    (M.finite_parabolicSubgroup_triple hst htu hus h1 h2 h3 h)

end CoxeterMatrix
