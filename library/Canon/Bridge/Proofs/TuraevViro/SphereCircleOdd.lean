import Canon.Bridge.Proofs.TuraevViro.OppositeCores

/-!
# Two opposite coloured circles at an odd level

At a primitive `2p`-th root of unity the colours `1, …, p - 3` of a core of the product of the
circle and the sphere vanish. So two colours with sum at most `p - 3`, at `p = 2m + 1` any two
colours below `m`, of the two opposite cores have the value of the empty link if they are equal
and vanish otherwise; every functional of pair values reads this as one or zero.

## Main results

* `Canon.CircleSurgery.threadEach_cores_chebyshev_of_add_le`
* `Canon.CircleSurgery.apply_threadEach_cores_chebyshev_of_odd`
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff

namespace Canon

namespace CircleSurgery

variable {p : ℕ} {a : ℂˣ}

/-- At a primitive `2p`-th root of unity the colours `1, …, p - 3` of a core vanish. -/
lemma coresSkeinMap_chebyshev_eq_zero_of_two_mul (ha : IsPrimitiveRoot (a : ℂ) (2 * p)) {k : ℕ}
    (hk : 0 < k) (hk' : k + 3 ≤ p) :
    coresSkeinMap (aeval (Skein.Torus.threaded a 1 0) (Chebyshev.S ℂ (k : ℤ))) = 0 := by
  refine (smul_eq_zero.1 (smul_coresSkeinMap_chebyshev (k : ℤ))).resolve_left fun h => ?_
  have h0 : (a : ℂ) ≠ 0 := a.ne_zero
  have hz : ∀ n : ℕ, ((a ^ (-(n : ℤ)) : ℂˣ) : ℂ) = ((a : ℂ) ^ n)⁻¹ := fun n => by simp
  have h' : ((a : ℂ) ^ (2 * k) - 1) * ((a : ℂ) ^ (2 * k + 4) - 1) = 0 := by
    rw [show 2 * (k : ℤ) + 2 = ((2 * k + 2 : ℕ) : ℤ) by push_cast; ring, hz, zpow_natCast,
      Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, inv_pow] at h
    field_simp at h
    refine (mul_eq_zero.1 (?_ : (a : ℂ) ^ 2 * _ = 0)).resolve_left (pow_ne_zero 2 h0)
    linear_combination -h
  rcases mul_eq_zero.1 h' with h | h
  · exact ha.pow_ne_one_of_pos_of_lt (by omega) (by omega) (sub_eq_zero.1 h)
  · exact ha.pow_ne_one_of_pos_of_lt (by omega) (by omega) (sub_eq_zero.1 h)

/-- Two colours with sum at most `p - 3` on the two cores have the value of the empty link if
they are equal and vanish otherwise. -/
theorem threadEach_cores_chebyshev_of_add_le (ha : IsPrimitiveRoot (a : ℂ) (2 * p)) {n k : ℕ}
    (hnk : n + k + 3 ≤ p) :
    SkeinModule.threadEach flatOrientation a (nearFramedCore.union farFramedCore disjoint_image_framedCores)
        (Fin.append (fun _ => Chebyshev.S ℂ (n : ℤ)) fun _ => Chebyshev.S ℂ (k : ℤ)) =
      if n = k then SkeinModule.mk flatOrientation ℂ a (FramedLink.emptyLink _ _) else 0 := by
  have hS : Chebyshev.S ℂ (n : ℤ) * Chebyshev.S ℂ (k : ℤ) = ∑ j ∈ Finset.range (min n k + 1),
      Chebyshev.S ℂ (((n - k) + (k - n) + 2 * j : ℕ) : ℤ) := by
    simpa [Polynomial.map_sum] using
      congrArg (Polynomial.map (Int.castRingHom ℂ)) (TL.chebyshevS_mul_nat n k)
  rw [threadEach_framedCores, hS, map_sum, map_sum]
  split_ifs with h
  · subst h
    rw [Finset.sum_eq_single 0 (fun j hj h0 => coresSkeinMap_chebyshev_eq_zero_of_two_mul ha
      (by omega) (by simp only [Finset.mem_range] at hj; omega)) (by simp)]
    simp [coresSkeinMap_one]
  · exact Finset.sum_eq_zero fun j hj => coresSkeinMap_chebyshev_eq_zero_of_two_mul ha (by omega)
      (by simp only [Finset.mem_range] at hj; omega)

/-- At `p = 2m + 1` two colours below `m` on the two cores have the value of the empty link if
they are equal and vanish otherwise. -/
theorem threadEach_cores_chebyshev_of_odd {m : ℕ}
    (ha : IsPrimitiveRoot (a : ℂ) (2 * (2 * m + 1))) {n k : ℕ} (hn : n < m) (hk : k < m) :
    SkeinModule.threadEach flatOrientation a (nearFramedCore.union farFramedCore disjoint_image_framedCores)
        (Fin.append (fun _ => Chebyshev.S ℂ (n : ℤ)) fun _ => Chebyshev.S ℂ (k : ℤ)) =
      if n = k then SkeinModule.mk flatOrientation ℂ a (FramedLink.emptyLink _ _) else 0 :=
  threadEach_cores_chebyshev_of_add_le ha (by omega)

/-- At `p = 2m + 1` a functional of pair values is one on the empty link. -/
theorem apply_emptyLink_eq_one_of_odd {m : ℕ} (hm : 1 ≤ m)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * (2 * m + 1)))
    (Φ : SkeinModule circleTimesSphereManifold.orientation ℂ a →ₗ[ℂ] ℂ)
    (hΦ : ∀ (K : FramedLink (𝓡 3) circleTimesSphereManifold.carrier) v,
      circleTimesSphereManifold.IsPairValue (2 * m + 1) a K v →
        v = Φ (SkeinModule.mk circleTimesSphereManifold.orientation ℂ a K)) :
    Φ (SkeinModule.mk circleTimesSphereManifold.orientation ℂ a
      (FramedLink.emptyLink _ _)) = 1 :=
  (hΦ _ _ (circleTimesSphereManifold_isPairValue_empty (by omega) ha)).symm

/-- At `p = 2m + 1` a functional of pair values reads two colours below `m` on the cores as one
if they are equal and as zero otherwise. -/
theorem apply_threadEach_cores_chebyshev_of_odd {m : ℕ}
    (ha : IsPrimitiveRoot (a : ℂ) (2 * (2 * m + 1)))
    (Φ : SkeinModule circleTimesSphereManifold.orientation ℂ a →ₗ[ℂ] ℂ)
    (hΦ : ∀ (K : FramedLink (𝓡 3) circleTimesSphereManifold.carrier) v,
      circleTimesSphereManifold.IsPairValue (2 * m + 1) a K v →
        v = Φ (SkeinModule.mk circleTimesSphereManifold.orientation ℂ a K))
    {n k : ℕ} (hn : n < m) (hk : k < m) :
    Φ (SkeinModule.threadEach circleTimesSphereManifold.orientation a
        (nearFramedCore.union farFramedCore disjoint_image_framedCores)
        (Fin.append (fun _ => Chebyshev.S ℂ (n : ℤ)) fun _ => Chebyshev.S ℂ (k : ℤ))) =
      if n = k then 1 else 0 := by
  refine (congrArg Φ (threadEach_cores_chebyshev_of_odd ha hn hk)).trans ?_
  split_ifs
  · exact apply_emptyLink_eq_one_of_odd (by omega) ha Φ hΦ
  · exact map_zero Φ

end CircleSurgery

end Canon
