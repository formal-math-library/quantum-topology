/-
Bounded homeomorphisms of links from maps between exteriors of normalised tubes.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.MappedChains
import Canon.Diagram.MoveBound.Proofs.Tower.Tube.Exterior
import Canon.Diagram.MoveBound.Proofs.Tower.Tube.RefinedFrames
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith

/-!
# From exteriors of normalised tubes to the links

Two links are brought to polygons with one number of vertices by subdividing their edges and by
affine maps that preserve orientation.  A piecewise affine map between exteriors of thin tubes of
these polygons then gives a homeomorphism of bounded support carrying one link to the other, with
the pieces of the map times a numeral and a polynomial in the numbers of vertices.

## Main results

* `LowDimensionalTopology.Tower.IsImage.symm`: images are undone by the inverse homeomorphism.
* `LowDimensionalTopology.Tower.Tube.isImage_affine`, `LowDimensionalTopology.Tower.Tube.isImage_tubes`.
* `LowDimensionalTopology.Tower.Tube.exists_isPLWithin_of_exterior`.
-/

open Set Bornology Diagram Reidemeister

noncomputable section

namespace LowDimensionalTopology.Tower

/-- An image under a homeomorphism is undone by its inverse. -/
theorem IsImage.symm {k m m' : ℕ} [NeZero m] [NeZero m']
    {h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)}
    {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)}
    {X : Fin k × ZMod m' → EuclideanSpace ℝ (Fin 3)} (hX : IsImage h v X) :
    IsImage h.symm X v := fun i => by
  obtain ⟨φ, hφc, hφm, hφp, hφ⟩ := hX i
  let e : ℝ ≃o ℝ := hφm.orderIsoOfSurjective φ (surjective_of_add_period
    (Nat.cast_pos.2 (NeZero.pos m)) hφc (Nat.cast_pos.2 (NeZero.pos m')) hφp)
  have he : ∀ y, φ (e.symm y) = y := e.apply_symm_apply
  exact ⟨e.symm, e.symm.continuous, e.symm.strictMono, fun t => hφm.injective (by
    simp only [he, hφp]), fun t => by rw [hφ, he, h.symm_apply_apply]⟩

namespace Tube

variable {k m m' n : ℕ}

/-- An affine map carries polygons to their images. -/
theorem isImage_affine [NeZero m]
    (A : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3))
    (v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)) : IsImage A v (A ∘ v) := fun i =>
  ⟨id, continuous_id, strictMono_id, fun _ => rfl, fun t => by
    simp only [id, polyCurve_eq_edgePoint, edgePoint, Function.comp_apply]
    exact (Convex.combo_affine_apply (sub_add_cancel _ _)).symm⟩

/-- A map that keeps the parameters of tubes carries the polygon to the polygon. -/
theorem isImage_tubes [NeZero n] {v v' : Fin k × ZMod n → EuclideanSpace ℝ (Fin 3)}
    {o o' : Fin k × ZMod n → Fin 3 → EuclideanSpace ℝ (Fin 3)} {ε : ℝ}
    {h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hh : ∀ a, ∀ p ∈ PrismParam, h (tubePoint (cyclicNext (Fin k) n) v o ε a p) =
      tubePoint (cyclicNext (Fin k) n) v' o' ε a p) : IsImage h v v' := fun i =>
  ⟨id, continuous_id, strictMono_id, fun _ => rfl, fun t => by
    have hp : (Int.fract t, (0 : Fin 3 → ℝ)) ∈ PrismParam :=
      ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, fun _ => le_rfl, by simp, 0, rfl⟩
    have := hh (i, ((⌊t⌋ : ℤ) : ZMod n)) _ hp
    rw [tubePoint_centre, tubePoint_centre] at this
    simp only [id, polyCurve_eq_edgePoint]
    exact this.symm⟩

/-- A map that preserves orientation is realised on a link with bounded support. -/
theorem exists_homeomorph_isImage [NeZero m] [NeZero n]
    {A : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hA : 0 < LinearMap.det A.linear) {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)}
    {v₁ : Fin k × ZMod n → EuclideanSpace ℝ (Fin 3)} (hv : IsImage A v v₁) :
    ∃ G : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      HasPieces (18 ^ 14) G ∧ IsBounded {x | G x ≠ x} ∧ IsImage G v v₁ := by
  have hK : IsBounded (⋃ a, segment ℝ (v a) (v (cyclicNext (Fin k) m a))) :=
    (isCompact_iUnion fun a => by
      rw [← convexHull_pair]
      exact (toFinite _).isCompact_convexHull ℝ).isBounded
  obtain ⟨G, hG, ⟨R, hR⟩, hGK⟩ := isRealisable_affine A hA _ hK
  refine ⟨G, hG, (Metric.isBounded_closedBall (x := 0) (r := R)).subset fun x hx => ?_,
    fun i => ?_⟩
  · rw [mem_closedBall_zero_iff]
    by_contra h
    exact hx (hR x (not_le.1 h).le)
  · obtain ⟨φ, hc, hm, hp, hφ⟩ := hv i
    refine ⟨φ, hc, hm, hp, fun t => (hφ t).trans (hGK ?_).symm⟩
    rw [polyCurve_eq_edgePoint]
    exact mem_iUnion.2 ⟨_, edgePoint_mem_segment _ v _
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩

/-- The pieces of the composed homeomorphism stay below a tower of height ten. -/
theorem pieces_le_iteratedExp {V N E : ℕ} (hE : E ≤ (100 * (V + 2)) ^ 100) :
    3 * (18 ^ 14 * (N + (E * 81 + 1)) * 18 ^ 14) ^ 2 ≤ iteratedExp 10 (V + N + 10) := by
  set x := V + N + 10 with hx
  have h10 : 10 ≤ x := by omega
  have hpow : ∀ {a b}, a ≤ b → x ^ a ≤ x ^ b := fun h => Nat.pow_le_pow_right (by omega) h
  have hnum : ∀ a, 10 ^ a ≤ x ^ a := fun a => Nat.pow_le_pow_left h10 a
  have h1 : E ≤ x ^ 300 := by
    refine hE.trans ((Nat.pow_le_pow_left (show 100 * (V + 2) ≤ x ^ 3 from ?_) 100).trans ?_)
    · calc 100 * (V + 2) ≤ x ^ 2 * x := Nat.mul_le_mul ((hnum 2).trans' (by norm_num)) (by omega)
        _ = x ^ 3 := (pow_succ x 2).symm
    · rw [← pow_mul]
  have h2 : N + (E * 81 + 1) ≤ x ^ 303 := by
    have : x ^ 1 ≤ x ^ 300 := hpow (by norm_num)
    rw [pow_one] at this
    calc N + (E * 81 + 1) ≤ 10 ^ 3 * x ^ 300 := by omega
      _ ≤ x ^ 3 * x ^ 300 := Nat.mul_le_mul_right _ (hnum 3)
      _ = x ^ 303 := by rw [← pow_add]
  have h3 : 18 ^ 14 ≤ x ^ 18 := le_trans (by norm_num) (hnum 18)
  have h4 : 3 * (18 ^ 14 * (N + (E * 81 + 1)) * 18 ^ 14) ^ 2 ≤ x ^ 679 := by
    calc _ ≤ x * (x ^ 18 * x ^ 303 * x ^ 18) ^ 2 :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left
            (Nat.mul_le_mul (Nat.mul_le_mul h3 h2) h3) 2)
      _ = x ^ (1 + (18 + 303 + 18) * 2) := by rw [← pow_add, ← pow_add, ← pow_mul, pow_add x 1,
          pow_one]
      _ = x ^ 679 := by norm_num
  have h5 : x < 2 ^ x := Nat.lt_two_pow_self
  have h6 : 679 * x ≤ 2 ^ (2 ^ x) := by
    calc 679 * x ≤ 2 ^ x * 2 ^ x :=
          Nat.mul_le_mul ((Nat.pow_le_pow_right (by norm_num) h10).trans' (by norm_num)) h5.le
      _ = 2 ^ (x + x) := (pow_add 2 x x).symm
      _ ≤ 2 ^ (2 ^ x) := Nat.pow_le_pow_right (by norm_num) (by
          have := Nat.lt_two_pow_self (n := x - 1)
          rw [show x = x - 1 + 1 by omega, pow_succ]
          omega)
  refine (h4.trans ((Nat.pow_le_pow_left h5.le 679).trans ?_)).trans
    (iteratedExp_le_iteratedExp (show 3 ≤ 10 by norm_num) le_rfl)
  rw [← pow_mul, iteratedExp_succ, iteratedExp_succ, iteratedExp_succ, iteratedExp_zero]
  exact Nat.pow_le_pow_right (by norm_num) (by rwa [mul_comm])

/-- **A map between exteriors of normalised tubes gives a bounded homeomorphism of the links.** -/
theorem exists_isPLWithin_of_exterior [NeZero m] [NeZero m'] [NeZero n]
    {v : Fin k × ZMod m → EuclideanSpace ℝ (Fin 3)}
    {w : Fin k × ZMod m' → EuclideanSpace ℝ (Fin 3)}
    {A B : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hA : 0 < LinearMap.det A.linear) (hB : 0 < LinearMap.det B.linear)
    {v₁ w₁ : Fin k × ZMod n → EuclideanSpace ℝ (Fin 3)}
    (hv : IsImage A v v₁) (hw : IsImage B w w₁)
    (hn : k * n ≤ (100 * (k * m + k * m' + 2)) ^ 100)
    {o o' : Fin k × ZMod n → Fin 3 → EuclideanSpace ℝ (Fin 3)} {ε : ℝ}
    {F : Set (EuclideanSpace ℝ (Fin 3))}
    (hM : IsClosed (tubeExterior F (cyclicNext (Fin k) n) v₁ o ε)) (hFb : IsBounded Fᶜ)
    (htube : IsEmbeddedTube (cyclicNext (Fin k) n) v₁ o ε)
    (htube' : IsEmbeddedTube (cyclicNext (Fin k) n) w₁ o' ε)
    (hinj : ∀ a, InjOn (tubePoint (cyclicNext (Fin k) n) v₁ o ε a) PrismParam)
    (hoff : AgreesOff F (cyclicNext (Fin k) n) v₁ w₁ o o' ε) {N : ℕ}
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : HasPiecesOn N f (tubeExterior F (cyclicNext (Fin k) n) v₁ o ε))
    (hfc : ContinuousOn f (tubeExterior F (cyclicNext (Fin k) n) v₁ o ε))
    (hfb : BijOn f (tubeExterior F (cyclicNext (Fin k) n) v₁ o ε)
      (tubeExterior F (cyclicNext (Fin k) n) w₁ o' ε))
    (hfg : EqOn f (standardMap (cyclicNext (Fin k) n) v₁ w₁ o o' ε)
      (frontier (tubeExterior F (cyclicNext (Fin k) n) v₁ o ε))) :
    ∃ h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      IsPLWithin (iteratedExp 10 (k * m + k * m' + N + 10)) h ∧ IsImage h v w := by
  obtain ⟨h₀, hh₀, hb₀, hpar⟩ :=
    exists_homeomorph_of_exterior hM hFb htube htube' hinj hoff hf hfc hfb hfg
  obtain ⟨G, hG, hGb, hGv⟩ := exists_homeomorph_isImage hA hv
  obtain ⟨G', hG', hGb', hGw⟩ := exists_homeomorph_isImage hB hw
  have hcard : Fintype.card (Fin k × ZMod n) = k * n := by simp
  rw [hcard] at hh₀
  refine ⟨(G.trans h₀).trans G'.symm,
    (((hG'.symm.comp (hh₀.comp hG)).isPLWithin ?_)).mono ?_,
    (hGv.trans (isImage_tubes hpar)).trans hGw.symm⟩
  · refine (hGb.union (hb₀.union hGb')).subset fun x hx => ?_
    by_contra hn'
    simp only [mem_union, mem_ofPred_eq, ne_eq, not_or, not_not] at hn'
    exact hx (by
      simp only [Homeomorph.trans_apply, hn'.1, hn'.2.1]
      exact (Homeomorph.symm_apply_eq G').2 hn'.2.2.symm)
  · rw [finrank_euclideanSpace_fin]
    refine le_trans (le_of_eq ?_) (pieces_le_iteratedExp (N := N) hn)
    ring

end Tube

end LowDimensionalTopology.Tower
