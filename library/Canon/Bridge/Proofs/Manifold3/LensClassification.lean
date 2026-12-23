import Canon.Bridge.Proofs.Manifold3.LensExponent
import Canon.Bridge.Proofs.Manifold3.LensOrientation
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Manifold3.LensSpace.HomeomorphLift
import Canon.Lemmas.Manifold3.LensSpace.SmoothModel
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Diffeomorph

/-!
# The classification of lens spaces

A homeomorphism of lens spaces may be taken to be a diffeomorphism, and its lift to the sphere
has an exponent.  The exponent and its multiple by the inverse of the first parameter, which
belongs to the lift after exchanging the coordinates, determine the second parameter.

## Main result

* `Manifold3.LensSpace.modEq_of_homeomorph`: `L(p, q) ≃ L(p, q')` implies `q' ≡ ± q` or
  `q q' ≡ ± 1` modulo `p`.
-/

noncomputable section

open Set Metric Topology Canon
open scoped Manifold ContDiff

namespace Manifold3.LensClassification

open ComplexSphere

attribute [local instance] ComplexSphere.fact_finrank_real

/-- The exponent of a lift of a homeomorphism of lens spaces: it, and its multiple by an inverse
of the first parameter, are `± 1` or `± 1 / m'` modulo `p`. -/
theorem exists_exponent {p : ℕ} (hp : 3 ≤ p) {m : ℕ} {m' : ℤ} (hm : IsCoprime (p : ℤ) m)
    (hm' : IsCoprime (p : ℤ) m') (h : LensSpace p m ≃ₜ LensSpace p m') :
    ∃ k : ℤ, (k ≡ 1 [ZMOD p] ∨ k ≡ -1 [ZMOD p] ∨ m' * k ≡ 1 [ZMOD p] ∨ m' * k ≡ -1 [ZMOD p]) ∧
      ∀ r : ℕ, (m : ℤ) * r ≡ 1 [ZMOD p] → (k * r ≡ 1 [ZMOD p] ∨ k * r ≡ -1 [ZMOD p] ∨
        m' * (k * r) ≡ 1 [ZMOD p] ∨ m' * (k * r) ≡ -1 [ZMOD p]) := by
  have hp0 : 0 < p := by omega
  have hζ := Circle.isPrimitiveRoot_exp_two_pi_div p hp0.ne'
  have hfib := LensSpace.mk_eq_mk_iff p (m : ℤ)
  have hfib' := LensSpace.mk_eq_mk_iff p m'
  have hf : IsQuotientMap (LensSpace.mk p (m : ℤ)) := isQuotientMap_quotient_mk'
  have hf' : IsQuotientMap (LensSpace.mk p m') := isQuotientMap_quotient_mk'
  have hS := connectedSpace
  have : T2Space (LensSpace p (m : ℤ)) := t2Space_of_cyclic hf hζ.pow_eq_one hp0 hfib
  have : T2Space (LensSpace p m') := t2Space_of_cyclic hf' hζ.pow_eq_one hp0 hfib'
  have : CompactSpace (LensSpace p (m : ℤ)) := hf.surjective.compactSpace hf.continuous
  have : CompactSpace (LensSpace p m') := hf'.surjective.compactSpace hf'.continuous
  have : ConnectedSpace (LensSpace p (m : ℤ)) := hf.surjective.connectedSpace hf.continuous
  have : ConnectedSpace (LensSpace p m') := hf'.surjective.connectedSpace hf'.continuous
  -- smooth models, their orientations and a diffeomorphism
  obtain ⟨cs, hM, hloc⟩ := LensSpace.exists_chartedSpace_isManifold_smooth p hp0 (m : ℤ) hm
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (LensSpace p (m : ℤ)) := cs
  have : IsManifold (𝓡 3) ∞ (LensSpace p (m : ℤ)) := hM
  obtain ⟨cs', hM', hloc'⟩ := LensSpace.exists_chartedSpace_isManifold_smooth p hp0 m' hm'
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (LensSpace p m') := cs'
  have : IsManifold (𝓡 3) ∞ (LensSpace p m') := hM'
  obtain ⟨o⟩ := nonempty_manifoldOrientation_of_rot hloc hf.surjective fun x y hxy => by
    obtain ⟨j, h0, h1⟩ := (hfib x y).1 hxy
    exact ⟨_, _, rot_eq_iff.2 ⟨h0, h1⟩, fun z => ((hfib z _).2 ⟨j, rfl, rfl⟩).symm⟩
  obtain ⟨o'⟩ := nonempty_manifoldOrientation_of_rot hloc' hf'.surjective fun x y hxy => by
    obtain ⟨j, h0, h1⟩ := (hfib' x y).1 hxy
    exact ⟨_, _, rot_eq_iff.2 ⟨h0, h1⟩, fun z => ((hfib' z _).2 ⟨j, rfl, rfl⟩).symm⟩
  obtain ⟨Φ⟩ := nonempty_diffeomorph_of_homeomorph o o' h
  -- the lift
  obtain ⟨H, k, hlift, hrot⟩ := exists_homeomorph_lift_of_cyclic hf hf' hζ hp0 hm hm' hfib hfib'
    Φ.toHomeomorph
  have hH : ContMDiff (𝓡 3) (𝓡 3) ∞ H := (hloc'.contMDiff_comp_iff_left H.continuous).1 <| by
    rw [show LensSpace.mk p m' ∘ H = Φ ∘ LensSpace.mk p (m : ℤ) from funext hlift]
    exact Φ.contMDiff.comp hloc.contMDiff
  have hH' : ContMDiff (𝓡 3) (𝓡 3) ∞ H.symm :=
    (hloc.contMDiff_comp_iff_left H.symm.continuous).1 <| by
      rw [show LensSpace.mk p (m : ℤ) ∘ H.symm = Φ.symm ∘ LensSpace.mk p m' from funext fun y => by
        have := hlift (H.symm y)
        rw [H.apply_symm_apply] at this
        exact (Φ.symm_apply_apply _).symm.trans (congrArg Φ.symm this.symm)]
      exact Φ.symm.contMDiff.comp hloc'.contMDiff
  set ζ := Circle.exp (2 * Real.pi / p)
  have hrot' : ∀ x, H (rot ζ (ζ ^ (m : ℤ)) x) =
      rot (ζ ^ (k : ℤ)) (ζ ^ (m' * k)) (H x) := fun x => by
    rw [hrot, ← zpow_natCast (rot ζ (ζ ^ m')), rot_zpow, ← zpow_mul]
  have hrotn : ∀ (n : ℕ) x, H (rot (ζ ^ (n : ℤ)) (ζ ^ ((m : ℤ) * n)) x) =
      rot (ζ ^ ((k : ℤ) * n)) (ζ ^ (m' * (k * n))) (H x) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro x
      rw [Nat.cast_succ, mul_add, mul_add, mul_add, mul_one, mul_one, zpow_add, zpow_add,
        zpow_one, zpow_add, zpow_add, rot_mul, ih, hrot', ← rot_mul]
  have hk : IsCoprime (p : ℤ) k := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
    obtain ⟨n, hn⟩ := Nat.gcd_dvd_left p k
    obtain ⟨c, hc⟩ := Nat.gcd_dvd_right p k
    set g := Nat.gcd p k
    have hkn : ζ ^ ((k : ℤ) * n) = 1 := (hζ.zpow_eq_one_iff_dvd _).2 ⟨c, by
      rw [hc, hn]; push_cast; ring⟩
    have h1 := hrotn n samplePoint
    rw [mul_comm m', zpow_mul _ ((k : ℤ) * n), hkn, one_zpow, rot_one_one] at h1
    obtain ⟨h0, -⟩ := (rot_samplePoint_eq_iff (a := ζ ^ (n : ℤ)) (b := ζ ^ ((m : ℤ) * n))).1
      (H.injective h1)
    rw [hζ.zpow_eq_one_iff_dvd, Int.natCast_dvd_natCast] at h0
    have hn0 : n ≠ 0 := fun h => by simp [h] at hn; omega
    obtain ⟨d, hd⟩ := h0
    have : g * d = 1 := by
      refine Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn0) ?_
      calc n * (g * d) = (g * n) * d := by ring
        _ = n := by rw [← hn, ← hd]
        _ = n * 1 := (mul_one n).symm
    exact (Nat.eq_one_of_mul_eq_one_right this)
  refine ⟨k, modEq_of_smooth_lift hp hm hm' hk Φ.toHomeomorph H hH hH' hlift hrot', fun r hr => ?_⟩
  -- the exchange of the coordinates
  have hr' : IsCoprime (p : ℤ) r := by
    obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.1 hr
    exact ⟨c, m, by linear_combination -hc⟩
  have hg : IsQuotientMap (LensSpace.mk p (m : ℤ) ∘ swap) :=
    hf.comp swap.isQuotientMap
  obtain ⟨e, he⟩ := exists_homeomorph_of_modEq
    (f := LensSpace.mk p (r : ℤ)) isQuotientMap_quotient_mk' hg hζ.pow_eq_one
    (LensSpace.mk_eq_mk_iff p r) (cyclicFibres_comp_swap hfib hζ.pow_eq_one hr)
    (Int.ModEq.refl _)
  have hsym : ∀ y, swap.symm y = swap y := fun y =>
    swap.symm_apply_eq.2 (swap_swap y).symm
  refine modEq_of_smooth_lift hp hr' hm' (hk.mul_right hr') (e.trans Φ.toHomeomorph)
    (swap.trans H) (hH.comp (contMDiff_swap.of_le le_top)) ?_ (fun x => ?_) fun x => ?_
  · refine ContMDiff.congr (f := swap ∘ H.symm) ((contMDiff_swap.of_le le_top).comp hH') fun y => ?_
    exact hsym _
  · exact (hlift (swap x)).trans (congrArg Φ.toHomeomorph (he x).symm)
  · have hsw : swap (rot ζ (ζ ^ (r : ℤ)) x) =
        rot (ζ ^ (r : ℤ)) (ζ ^ ((m : ℤ) * r)) (swap x) := by
      rw [zpow_eq_zpow_of_modEq hζ.pow_eq_one hr, zpow_one]
      refine (rot_eq_iff.2 ⟨?_, ?_⟩).symm
      · simp
      · simp
    rw [Homeomorph.trans_apply, hsw, hrotn, Homeomorph.trans_apply]

/-- The parameters of homeomorphic lens spaces agree up to sign and inversion, or the first is
`± 1`. -/
theorem modEq_or_modEq_one {p : ℕ} (hp : 3 ≤ p) {q q' : ℤ} (hq : IsCoprime (p : ℤ) q)
    (hq' : IsCoprime (p : ℤ) q') (h : LensSpace p q ≃ₜ LensSpace p q') :
    (q' ≡ q [ZMOD p] ∨ q' ≡ -q [ZMOD p] ∨ q * q' ≡ 1 [ZMOD p] ∨ q * q' ≡ -1 [ZMOD p]) ∨
      q ≡ 1 [ZMOD p] ∨ q ≡ -1 [ZMOD p] := by
  obtain ⟨s, t, hst⟩ := id hq
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) ≡ q [ZMOD p] :=
    ⟨(q % p).toNat,
      (congrArg (· % (p : ℤ)) (Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)))).trans
        (Int.mod_modEq _ _)⟩
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (r : ℤ) ≡ t [ZMOD p] :=
    ⟨(t % p).toNat,
      (congrArg (· % (p : ℤ)) (Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)))).trans
        (Int.mod_modEq _ _)⟩
  have hmc : IsCoprime (p : ℤ) m := by
    obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.1 hm.symm
    rw [show (m : ℤ) = q + p * c by linear_combination hc]
    exact hq.add_mul_left_right c
  obtain ⟨e, -⟩ := ComplexSphere.exists_homeomorph_of_modEq isQuotientMap_quotient_mk'
    isQuotientMap_quotient_mk' (Circle.exp_two_pi_div_pow_self p) (LensSpace.mk_eq_mk_iff p m)
    (LensSpace.mk_eq_mk_iff p q) hm
  obtain ⟨k, h₁, h₂⟩ := exists_exponent hp hmc hq' (e.trans h)
  have ht : (t : ℤ) * q ≡ 1 [ZMOD p] := Int.modEq_iff_dvd.2 ⟨s, by linear_combination -hst⟩
  have h₂' := h₂ r ((hm.mul hr).trans (by rwa [mul_comm]))
  have hZ : ∀ {a b : ℤ}, a ≡ b [ZMOD p] ↔ (a : ZMod p) = b := fun {a b} =>
    (ZMod.intCast_eq_intCast_iff a b p).symm
  simp only [hZ, Int.cast_mul, Int.cast_neg, Int.cast_one, Int.cast_natCast] at *
  rw [hr] at h₂'
  grind

end Manifold3.LensClassification

namespace Manifold3.LensSpace

/-- **The classification of lens spaces**, necessity: homeomorphic lens spaces `L(p, q)` and
`L(p, q')` have `q' ≡ ± q` or `q q' ≡ ± 1` modulo `p`. -/
theorem modEq_of_homeomorph {p : ℕ} (hp : 0 < p) {q q' : ℤ} (hq : IsCoprime (p : ℤ) q)
    (hq' : IsCoprime (p : ℤ) q') (h : LensSpace p q ≃ₜ LensSpace p q') :
    q' ≡ q [ZMOD p] ∨ q' ≡ -q [ZMOD p] ∨ q * q' ≡ 1 [ZMOD p] ∨ q * q' ≡ -1 [ZMOD p] := by
  rcases Nat.lt_or_ge p 3 with hp3 | hp3
  · left
    interval_cases p
    · simp [Int.modEq_one]
    · rw [Int.isCoprime_iff_gcd_eq_one] at hq hq'
      have h2 : ∀ a : ℤ, Int.gcd ((2 : ℕ) : ℤ) a = 1 → a % 2 = 1 := fun a ha => by
        by_contra hne
        have : (2 : ℤ) ∣ a := by omega
        have := Int.dvd_gcd (dvd_refl ((2 : ℕ) : ℤ)) (by exact_mod_cast this)
        rw [ha] at this
        norm_num at this
      show q' % ((2 : ℕ) : ℤ) = q % ((2 : ℕ) : ℤ)
      have := h2 q hq
      have := h2 q' hq'
      omega
  rcases LensClassification.modEq_or_modEq_one hp3 hq hq' h with h₁ | hq1
  · exact h₁
  have h₂ := LensClassification.modEq_or_modEq_one hp3 hq' hq h.symm
  have hZ : ∀ {a b : ℤ}, a ≡ b [ZMOD p] ↔ (a : ZMod p) = b := fun {a b} =>
    (ZMod.intCast_eq_intCast_iff a b p).symm
  simp only [hZ, Int.cast_mul, Int.cast_neg, Int.cast_one] at *
  grind

end Manifold3.LensSpace

end
