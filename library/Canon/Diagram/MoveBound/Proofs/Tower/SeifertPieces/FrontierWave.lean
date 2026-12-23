/-
The waves of two pairs on the frontier of a level.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.ClassTorus

/-!
# The waves on the frontier

On each of two tori of the frontier the two waves of a pair, and their clamps to the eight
sixteenths up to `1 / 2`, make one map with boundedly many pieces, zero on the other tori.  Where
it is affine on a convex set the waves stay in two sixteenths, so the functional of the pair lifts
affinely there and varies under a third.

## Main results

* `LowDimensionalTopology.Tower.IsSeifertLevel.exists_frontierWave`: the map.
-/

open Set Diagram

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The clamp to the interval between `k / 16` and `(k + 1) / 16`. -/
def sixteenthClamp (k : ℕ) (v : ℝ) : ℝ :=
  min (max v (k / 16)) ((k + 1) / 16)

/-- A number and its clamps, for both coordinates. -/
def clampedPair (v : ℝ × ℝ) : Fin 9 → ℝ × ℝ :=
  Fin.cons v fun k : Fin 8 => (sixteenthClamp k v.1, sixteenthClamp k v.2)

/-- The clamped pair is continuous. -/
theorem continuous_clampedPair : Continuous clampedPair := by
  refine continuous_pi fun i => ?_
  induction i using Fin.cases with
  | zero =>
    simp only [clampedPair, Fin.cons_zero]
    fun_prop
  | succ k =>
    simp only [clampedPair, Fin.cons_succ, sixteenthClamp]
    fun_prop

/-- The clamped pair has boundedly many pieces. -/
theorem hasPiecesOn_clampedPair (X : Set (ℝ × ℝ)) : HasPiecesOn (3 ^ 16) clampedPair X := by
  let g : Fin 3 → ℕ → (ℝ × ℝ →ᵃ[ℝ] ℝ) → (ℝ × ℝ →ᵃ[ℝ] ℝ) := fun s k π' =>
    ![π', AffineMap.const ℝ (ℝ × ℝ) ((k : ℝ) / 16),
      AffineMap.const ℝ (ℝ × ℝ) (((k : ℝ) + 1) / 16)] s
  let q₁ : ℝ × ℝ →ᵃ[ℝ] ℝ := (LinearMap.fst ℝ ℝ ℝ).toAffineMap
  let q₂ : ℝ × ℝ →ᵃ[ℝ] ℝ := (LinearMap.snd ℝ ℝ ℝ).toAffineMap
  let A : (Fin 8 → Fin 3 × Fin 3) → ℝ × ℝ →ᵃ[ℝ] (Fin 9 → ℝ × ℝ) := fun s =>
    AffineMap.pi (Fin.cons (AffineMap.id ℝ (ℝ × ℝ)) fun k : Fin 8 =>
      (g (s k).1 k q₁).prod (g (s k).2 k q₂))
  have hsel : ∀ (k : ℕ) (π' : ℝ × ℝ →ᵃ[ℝ] ℝ) (v : ℝ × ℝ),
      ∃ s : Fin 3, sixteenthClamp k (π' v) = g s k π' v := fun k π' v => by
    unfold sixteenthClamp
    rcases le_total (π' v) ((k : ℝ) / 16) with h | h
    · refine ⟨1, ?_⟩
      rw [max_eq_right h, min_eq_left (by linarith)]
      simp [g]
    · rcases le_total (π' v) (((k : ℝ) + 1) / 16) with h' | h'
      · exact ⟨0, by rw [max_eq_left h, min_eq_left h']; simp [g]⟩
      · exact ⟨2, by rw [max_eq_left h, min_eq_right h']; simp [g]⟩
  have e : Fintype.card (Fin 8 → Fin 3 × Fin 3) = 3 ^ 16 := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
    norm_num
  refine ⟨fun i => A ((Fintype.equivFinOfCardEq e).symm i), fun v _ => ?_⟩
  choose s₁ hs₁ using fun k : Fin 8 => hsel k q₁ v
  choose s₂ hs₂ using fun k : Fin 8 => hsel k q₂ v
  refine ⟨Fintype.equivFinOfCardEq e fun k => (s₁ k, s₂ k), ?_⟩
  simp only [Equiv.symm_apply_apply]
  funext i
  induction i using Fin.cases with
  | zero => simp [A, clampedPair]
  | succ k =>
    simp only [A, clampedPair, AffineMap.pi_apply, Fin.cons_succ, AffineMap.prod_apply]
    exact Prod.ext (hs₁ k) (hs₂ k)

/-- A coordinate that is affine with all its clamps on a convex set varies under an eighth
there. -/
theorem abs_sub_lt_of_affine_clamps {E : Type*} [AddCommGroup E] [Module ℝ E] {C : Set E}
    (hC : Convex ℝ C) {v : E → ℝ} (hv : ∀ x ∈ C, v x ∈ Icc (0 : ℝ) (1 / 2))
    (hA : ∃ A : E →ᵃ[ℝ] ℝ, EqOn v A C)
    (hk : ∀ k < 8, ∃ A : E →ᵃ[ℝ] ℝ, EqOn (fun x => sixteenthClamp k (v x)) A C) {x y : E}
    (hx : x ∈ C) (hy : y ∈ C) : |v x - v y| < 1 / 8 := by
  wlog hle : v x ≤ v y generalizing x y
  · rw [abs_sub_comm]
    exact this hy hx (le_of_not_ge hle)
  rw [abs_of_nonpos (by linarith)]
  by_contra hfar
  rw [not_lt] at hfar
  obtain ⟨j, hj⟩ : ∃ j : ℕ, ⌊16 * v x⌋₊ = j := ⟨_, rfl⟩
  have hx0 := (hv x hx).1
  have h1 : (j : ℝ) ≤ 16 * v x := hj ▸ Nat.floor_le (by linarith)
  have h2 : 16 * v x < j + 1 := hj ▸ Nat.lt_floor_add_one _
  have hj8 : j + 1 < 8 := by
    have : ((j + 1 : ℕ) : ℝ) < 8 := by push_cast; linarith [(hv y hy).2]
    exact_mod_cast this
  obtain ⟨B, hB⟩ := hA
  obtain ⟨A, hA⟩ := hk _ hj8
  set lo : ℝ := ((j + 1 : ℕ) : ℝ) / 16 with hlo
  have hlo' : lo = ((j : ℝ) + 1) / 16 := by simp [hlo]
  have hxlo : v x < lo := by rw [hlo']; linarith
  have hyhi : lo + 1 / 16 ≤ v y := by rw [hlo']; linarith
  have hAx : A x = lo := by
    rw [← hA hx]
    simp only [sixteenthClamp]
    rw [← hlo, max_eq_right hxlo.le, min_eq_left (by rw [hlo]; linarith)]
  have hAy : A y = lo + 1 / 16 := by
    rw [← hA hy]
    simp only [sixteenthClamp]
    rw [← hlo, max_eq_left (by linarith), min_eq_right (by linarith [hlo])]
    rw [hlo]; ring
  obtain ⟨s, hs⟩ : ∃ s, (lo - v x) / (v y - v x) = s := ⟨_, rfl⟩
  have hden : 0 < v y - v x := by linarith
  have hs0 : 0 < s := hs ▸ div_pos (by linarith) hden
  have hs1 : s ≤ 1 := hs ▸ (div_le_one hden).2 (by linarith)
  have hm := hC.lineMap_mem hx hy ⟨hs0.le, hs1⟩
  have hvm : v (AffineMap.lineMap x y s) = lo := by
    rw [hB hm, AffineMap.apply_lineMap, ← hB hx, ← hB hy, AffineMap.lineMap_apply_ring', ← hs,
      div_mul_cancel₀ _ hden.ne']
    ring
  have := hA hm
  simp only [sixteenthClamp, hvm, ← hlo, max_self] at this
  rw [min_eq_left (by rw [hlo]; linarith), AffineMap.apply_lineMap, hAx, hAy,
    AffineMap.lineMap_apply_ring'] at this
  nlinarith

/-- Where a clamped pair is affine the pair varies under an eighth. -/
theorem exists_affine_small_of_clampedPair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : Convex ℝ C) {ψ : E → ℝ × ℝ}
    (hψ : ∀ x ∈ C, (ψ x).1 ∈ Icc (0 : ℝ) (1 / 2) ∧ (ψ x).2 ∈ Icc (0 : ℝ) (1 / 2))
    {φ : E →ᵃ[ℝ] (Fin 9 → ℝ × ℝ)} (hφ : EqOn (clampedPair ∘ ψ) φ C) :
    ∃ A : E →ᵃ[ℝ] ℝ × ℝ, EqOn ψ A C ∧ ∀ x ∈ C, ∀ y ∈ C, ‖ψ x - ψ y‖ < 1 / 8 := by
  let Q : Fin 9 → E →ᵃ[ℝ] ℝ × ℝ := fun i => (LinearMap.proj i).toAffineMap.comp φ
  have hQ : ∀ i, ∀ x ∈ C, clampedPair (ψ x) i = Q i x := fun i x hx => congrFun (hφ hx) i
  have h0 : ∀ x ∈ C, ψ x = Q 0 x := fun x hx => by
    rw [← hQ 0 x hx]; simp [clampedPair]
  have hk : ∀ (k : ℕ) (h : k < 8), ∀ x ∈ C,
      (sixteenthClamp k (ψ x).1, sixteenthClamp k (ψ x).2) = Q (⟨k, h⟩ : Fin 8).succ x :=
    fun k h x hx => by rw [← hQ _ x hx, clampedPair, Fin.cons_succ]
  refine ⟨Q 0, h0, fun x hx y hy => ?_⟩
  let p₁ : ℝ × ℝ →ᵃ[ℝ] ℝ := (LinearMap.fst ℝ ℝ ℝ).toAffineMap
  let p₂ : ℝ × ℝ →ᵃ[ℝ] ℝ := (LinearMap.snd ℝ ℝ ℝ).toAffineMap
  rw [Prod.norm_def, max_lt_iff]
  exact ⟨abs_sub_lt_of_affine_clamps hC (fun x hx => (hψ x hx).1)
      ⟨p₁.comp (Q 0), fun x hx => congrArg Prod.fst (h0 x hx)⟩
      (fun k h => ⟨p₁.comp (Q (⟨k, h⟩ : Fin 8).succ),
        fun x hx => congrArg Prod.fst (hk k h x hx)⟩) hx hy,
    abs_sub_lt_of_affine_clamps hC (fun x hx => (hψ x hx).2)
      ⟨p₂.comp (Q 0), fun x hx => congrArg Prod.snd (h0 x hx)⟩
      (fun k h => ⟨p₂.comp (Q (⟨k, h⟩ : Fin 8).succ),
        fun x hx => congrArg Prod.snd (hk k h x hx)⟩) hx hy⟩

/-- The pieces of the waves on the frontier are under a tower. -/
theorem waveBound_le_tower (t N R : ℕ) :
    (128 * t + 4) ^ 12 * (3 ^ 16 * (16 * (R + 2) ^ 2 * N) + 1) ≤
      iteratedExp 8 (t + N + R + 10) := by
  set x := t + N + R + 10 with hx
  have hlt := Nat.lt_two_pow_self (n := x)
  have h1 : (128 * t + 4) ^ 12 ≤ 2 ^ 2 ^ x := by
    refine le_trans (le_trans le_self_add (polyhedron_size_le_iteratedExp t)) ?_
    simp only [iteratedExp_succ, iteratedExp_zero]
    exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega))
  have h2 : 3 ^ 16 * (16 * (R + 2) ^ 2 * N) + 1 ≤ 2 ^ (30 + 3 * x) := by
    calc 3 ^ 16 * (16 * (R + 2) ^ 2 * N) + 1 ≤ 3 ^ 16 * 16 * ((R + 2) ^ 2 * (N + 1)) := by
          have : 1 ≤ (R + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
          nlinarith
      _ ≤ 2 ^ 30 * ((2 ^ x) ^ 2 * 2 ^ x) := Nat.mul_le_mul (by norm_num)
          (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (by omega))
      _ = 2 ^ (30 + 3 * x) := by rw [← pow_mul, ← pow_add, ← pow_add]; ring_nf
  refine le_trans (Nat.mul_le_mul h1 h2) ?_
  rw [← pow_add]
  refine le_trans ?_ (iteratedExp_le_iteratedExp (show 3 ≤ 8 by norm_num) (le_refl x))
  rw [show iteratedExp 3 x = 2 ^ 2 ^ 2 ^ x by simp [iteratedExp_succ, iteratedExp_zero]]
  refine Nat.pow_le_pow_right two_pos ?_
  clear_value x
  have h7 : 2 ^ (x + 7) = 2 ^ x * 2 ^ 7 := pow_add 2 x 7
  calc 2 ^ x + (30 + 3 * x) ≤ 2 ^ (x + 7) := by omega
    _ ≤ 2 ^ 2 ^ x := Nat.pow_le_pow_right two_pos (by
        have : 2 ^ (x - 1) * 2 = 2 ^ x := by rw [← pow_succ, show x - 1 + 1 = x by omega]
        have := Nat.lt_two_pow_self (n := x - 1)
        omega)

/-- **The waves on the frontier.**  One map with boundedly many pieces on the frontier, from which
the functionals of two pairs on two tori lift affinely wherever it is affine. -/
theorem IsSeifertLevel.exists_frontierWave {t N R : ℕ} {X : Set (EuclideanSpace ℝ (Fin 3))}
    {h : ∀ x : X, FundamentalGroup X x} (hX : IsSeifertLevel t X h)
    {xa xb : EuclideanSpace ℝ (Fin 3)} (hxa : xa ∈ frontier X) (hxb : xb ∈ frontier X)
    (hab : connectedComponentIn (frontier X) xa ≠ connectedComponentIn (frontier X) xb)
    {ca cb : ℂ → EuclideanSpace ℝ (Fin 3)} {da db : EuclideanSpace ℝ (Fin 3) → ℂ} {pa pb : ℤ × ℤ}
    (hca : IsTorusChart N (connectedComponentIn (frontier X) xa) ca da)
    (hcb : IsTorusChart N (connectedComponentIn (frontier X) xb) cb db)
    (ha₁ : |pa.1| ≤ R) (ha₂ : |pa.2| ≤ R) (hb₁ : |pb.1| ≤ R) (hb₂ : |pb.2| ≤ R) :
    ∃ f : EuclideanSpace ℝ (Fin 3) → (Fin 9 → ℝ × ℝ),
      HasPiecesOn (iteratedExp 8 (t + N + R + 10)) f (frontier X) ∧
      ContinuousOn f (frontier X) ∧
      ∀ C, Convex ℝ C → (∃ φ : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] (Fin 9 → ℝ × ℝ), EqOn f φ C) →
        (C ⊆ connectedComponentIn (frontier X) xa →
          ∃ G : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] ℝ, (∀ y ∈ C, Circle.exp (2 * Real.pi * G y) =
              Circle.exp (2 * Real.pi * periodFunctional pa (da y))) ∧
            ∀ y ∈ C, ∀ y' ∈ C, |G y - G y'| < 1 / 3) ∧
        (C ⊆ connectedComponentIn (frontier X) xb →
          ∃ G : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] ℝ, (∀ y ∈ C, Circle.exp (2 * Real.pi * G y) =
              Circle.exp (2 * Real.pi * periodFunctional pb (db y))) ∧
            ∀ y ∈ C, ∀ y' ∈ C, |G y - G y'| < 1 / 3) := by
  classical
  obtain ⟨ψa, hψaN, hψac, hψaI, hψa⟩ := hca.exists_periodWave ha₁ ha₂
  obtain ⟨ψb, hψbN, hψbc, hψbI, hψb⟩ := hcb.exists_periodWave hb₁ hb₂
  set Ta := connectedComponentIn (frontier X) xa
  set Tb := connectedComponentIn (frontier X) xb
  let f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → (Fin 9 → ℝ × ℝ) := fun x =>
    if connectedComponentIn (frontier X) x = Ta then clampedPair ∘ ψa
    else if connectedComponentIn (frontier X) x = Tb then clampedPair ∘ ψb else 0
  obtain ⟨F, hFN, hFc, hF⟩ := hX.polyhedron.isPolyhedronWith_frontier.exists_componentwise
    (K := 3 ^ 16 * (16 * (R + 2) ^ 2 * N) + 1) f (fun x _ y _ e => by simp only [f, e])
    (fun x hx => by
      simp only [f]
      split_ifs with h1 h2
      · exact h1 ▸ ((hasPiecesOn_clampedPair univ).comp hψaN (mapsTo_univ _ _)).mono le_self_add
      · exact h2 ▸ ((hasPiecesOn_clampedPair univ).comp hψbN (mapsTo_univ _ _)).mono le_self_add
      · exact ((hasPiecesOn_affine (AffineMap.const ℝ _ (0 : Fin 9 → ℝ × ℝ)) _).congr
          fun _ _ => rfl).mono le_add_self)
    (fun x hx => by
      simp only [f]
      split_ifs with h1 h2
      · exact h1 ▸ continuous_clampedPair.comp_continuousOn hψac
      · exact h2 ▸ continuous_clampedPair.comp_continuousOn hψbc
      · exact continuousOn_const)
  refine ⟨F, hFN.mono ?_, hFc, fun C hC ⟨φ, hφ⟩ => ⟨fun hCT => ?_, fun hCT => ?_⟩⟩
  · exact waveBound_le_tower t N R
  · obtain ⟨A, hA, hsmall⟩ := exists_affine_small_of_clampedPair hC (fun x _ => hψaI x)
      (φ := φ) fun x hx => by rw [← hφ hx, hF xa hxa (hCT hx)]; simp [f, Ta]
    exact hψa C hCT hC A hA hsmall
  · obtain ⟨A, hA, hsmall⟩ := exists_affine_small_of_clampedPair hC (fun x _ => hψbI x)
      (φ := φ) fun x hx => by rw [← hφ hx, hF xb hxb (hCT hx)]; simp [f, Ta, Tb, hab.symm]
    exact hψb C hCT hC A hA hsmall

end LowDimensionalTopology.Tower
