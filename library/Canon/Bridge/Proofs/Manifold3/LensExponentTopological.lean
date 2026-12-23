import Canon.Bridge.Proofs.Manifold.Chartwise.DiffeomorphMarked
import Canon.Bridge.Proofs.Manifold3.LensClassification
import Canon.Lemmas.Manifold3.LensSpace.LiftExponentPath
import Canon.Lemmas.Manifold3.LensSpace.TowerUnit

/-!
# The exponent of the lift of a homeomorphism of lens spaces

A homeomorphism of lens spaces has the action on loops of a diffeomorphism, so its lift to the
sphere has the exponent of a smooth lift.  Together with the degree of an equivariant map this
gives the classification with orientations.

## Main results

* `Manifold3.LensClassification.modEq_of_lift`: the exponent of any lift.
* `Manifold3.LensClassification.modEq_of_lift_of_degree_one`: if the lift acts as the identity on
  the third homology, then `m' ≡ m` or `m m' ≡ 1`.
-/

noncomputable section

open Set Metric Topology Canon
open scoped Manifold ContDiff

namespace Manifold3.LensClassification

open ComplexSphere

attribute [local instance] ComplexSphere.fact_finrank_real

/-- The natural power of the generating rotation, written with an integer exponent. -/
theorem rot_pow_apply (ζ : Circle) (q : ℤ) (k : ℕ)
    (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    (rot ζ (ζ ^ q) ^ k) x = rot (ζ ^ (k : ℤ)) (ζ ^ (q * k)) x := by
  rw [← zpow_natCast (rot ζ (ζ ^ q)), rot_zpow, ← zpow_mul]

/-- **The exponent of a lift of any homeomorphism.** -/
theorem modEq_of_lift {p : ℕ} (hp : 3 ≤ p) {m : ℕ} {m' : ℤ} (hm : IsCoprime (p : ℤ) m)
    (hm' : IsCoprime (p : ℤ) m') (h : LensSpace p m ≃ₜ LensSpace p m')
    (H : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ≃ₜ sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) {k : ℕ}
    (hlift : ∀ x, LensSpace.mk p m' (H x) = h (LensSpace.mk p m x))
    (hrot : ∀ x, H (rot (Circle.exp (2 * Real.pi / p)) (Circle.exp (2 * Real.pi / p) ^ (m : ℤ)) x) =
      (rot (Circle.exp (2 * Real.pi / p)) (Circle.exp (2 * Real.pi / p) ^ m') ^ k) (H x)) :
    (k : ℤ) ≡ 1 [ZMOD p] ∨ (k : ℤ) ≡ -1 [ZMOD p] ∨ m' * k ≡ 1 [ZMOD p] ∨
      m' * k ≡ -1 [ZMOD p] := by
  have hp0 : 0 < p := by omega
  have hζ := Circle.isPrimitiveRoot_exp_two_pi_div p hp0.ne'
  set ζ := Circle.exp (2 * Real.pi / p)
  have hfib := LensSpace.mk_eq_mk_iff p (m : ℤ)
  have hfib' := LensSpace.mk_eq_mk_iff p m'
  have hf : IsQuotientMap (LensSpace.mk p (m : ℤ)) := isQuotientMap_quotient_mk'
  have hf' : IsQuotientMap (LensSpace.mk p m') := isQuotientMap_quotient_mk'
  have hS := ComplexSphere.connectedSpace
  have : T2Space (LensSpace p (m : ℤ)) := t2Space_of_cyclic hf hζ.pow_eq_one hp0 hfib
  have : T2Space (LensSpace p m') := t2Space_of_cyclic hf' hζ.pow_eq_one hp0 hfib'
  have : CompactSpace (LensSpace p (m : ℤ)) := hf.surjective.compactSpace hf.continuous
  have : CompactSpace (LensSpace p m') := hf'.surjective.compactSpace hf'.continuous
  have : ConnectedSpace (LensSpace p (m : ℤ)) := hf.surjective.connectedSpace hf.continuous
  have : ConnectedSpace (LensSpace p m') := hf'.surjective.connectedSpace hf'.continuous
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
  -- a diffeomorphism with the same action on loops
  obtain ⟨Φ, -, z, r, hloop⟩ := exists_diffeomorph_marked o o' h
  obtain ⟨G, k₁, hlift₁, hrot₁⟩ := exists_homeomorph_lift_of_cyclic hf hf' hζ hp0 hm hm' hfib hfib'
    Φ.toHomeomorph
  have hG : ContMDiff (𝓡 3) (𝓡 3) ∞ G := (hloc'.contMDiff_comp_iff_left G.continuous).1 <| by
    rw [show LensSpace.mk p m' ∘ G = Φ ∘ LensSpace.mk p (m : ℤ) from funext hlift₁]
    exact Φ.contMDiff.comp hloc.contMDiff
  have hG' : ContMDiff (𝓡 3) (𝓡 3) ∞ G.symm :=
    (hloc.contMDiff_comp_iff_left G.symm.continuous).1 <| by
      rw [show LensSpace.mk p (m : ℤ) ∘ G.symm = Φ.symm ∘ LensSpace.mk p m' from funext fun y => by
        have := hlift₁ (G.symm y)
        rw [G.apply_symm_apply] at this
        exact (Φ.symm_apply_apply _).symm.trans (congrArg Φ.symm this.symm)]
      exact Φ.symm.contMDiff.comp hloc'.contMDiff
  have hrotH : ∀ x, H (rot ζ (ζ ^ (m : ℤ)) x) = rot (ζ ^ (k : ℤ)) (ζ ^ (m' * k)) (H x) :=
    fun x => (hrot x).trans (rot_pow_apply _ _ _ _)
  have hrotG : ∀ x, G (rot ζ (ζ ^ (m : ℤ)) x) = rot (ζ ^ (k₁ : ℤ)) (ζ ^ (m' * k₁)) (G x) :=
    fun x => (hrot₁ x).trans (rot_pow_apply _ _ _ _)
  have hk : (k : ℤ) ≡ k₁ [ZMOD p] := modEq_of_loops_homotopic hf hf' hζ hp0 hm' hfib hfib'
    (h := (h : C(LensSpace p (m : ℤ), LensSpace p m'))) (g := ⟨Φ, Φ.continuous⟩)
    H.continuous G.continuous hlift hlift₁ hrotH hrotG r hloop
  -- the exponent is prime to the order
  have hk₁ : IsCoprime (p : ℤ) k₁ := by
    have hD : ∃ D : ℤ, (D = 1 ∨ D = -1) ∧ ∀ c, (HomologicalComplex.homologyMap
        (AlgebraicTopology.singularChainMap ℤ
          (G : C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
            sphere (0 : EuclideanSpace ℂ (Fin 2)) 1))) 3).hom c = D • c := by
      rcases homologyMap_homeomorph_eq_or_eq_neg G with hs | hs
      · exact ⟨1, Or.inl rfl, fun c => (hs c).trans (one_zsmul c).symm⟩
      · exact ⟨-1, Or.inr rfl, fun c => (hs c).trans (neg_one_zsmul c).symm⟩
    obtain ⟨D, hD1, hD⟩ := hD
    obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.1 (modEq_of_intertwining hζ hp0 _ k₁ hrot₁ hD)
    obtain ⟨u, v, huv⟩ := hm
    rcases hD1 with rfl | rfl
    · exact ⟨u - v * c, v * k₁ * m', by linear_combination huv + v * hc⟩
    · exact ⟨u + v * c, -(v * k₁ * m'), by linear_combination huv - v * hc⟩
  rcases modEq_of_smooth_lift hp hm hm' hk₁ Φ.toHomeomorph G hG hG' hlift₁ hrotG with
    h1 | h1 | h1 | h1
  · exact Or.inl (hk.trans h1)
  · exact Or.inr (Or.inl (hk.trans h1))
  · exact Or.inr (Or.inr (Or.inl ((hk.mul_left m').trans h1)))
  · exact Or.inr (Or.inr (Or.inr ((hk.mul_left m').trans h1)))

/-- **The classification with orientations.**  If a lift of a homeomorphism of lens spaces acts
as the identity on the third homology, then `m' ≡ m` or `m m' ≡ 1` modulo `p`. -/
theorem modEq_of_lift_of_degree_one {p : ℕ} (hp : 0 < p) {q q' : ℤ} (hq : IsCoprime (p : ℤ) q)
    (hq' : IsCoprime (p : ℤ) q') (h : LensSpace p q ≃ₜ LensSpace p q')
    (H : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ≃ₜ sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)
    (hlift : ∀ x, LensSpace.mk p q' (H x) = h (LensSpace.mk p q x))
    (hdeg : ∀ c, (HomologicalComplex.homologyMap (AlgebraicTopology.singularChainMap ℤ
      (H : C(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1,
        sphere (0 : EuclideanSpace ℂ (Fin 2)) 1))) 3).hom c = c) :
    q' ≡ q [ZMOD p] ∨ q * q' ≡ 1 [ZMOD p] := by
  have hζ := Circle.isPrimitiveRoot_exp_two_pi_div p hp.ne'
  rcases Nat.lt_or_ge p 3 with hp3 | hp3
  · left
    have hu : ∀ {a : ℤ}, IsCoprime (p : ℤ) a → a ≡ 1 [ZMOD p] := fun {a} ha => by
      interval_cases p
      · simp [Int.modEq_one]
      · obtain ⟨u, v, huv⟩ := ha
        rcases Int.even_or_odd a with ⟨b, rfl⟩ | ⟨b, rfl⟩
        · push_cast at huv
          have h2 : (2 : ℤ) ∣ 1 := ⟨u + v * b, by linear_combination -huv⟩
          omega
        · exact Int.modEq_iff_dvd.2 ⟨-b, by push_cast; ring⟩
    exact (hu hq').trans (hu hq).symm
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) ≡ q [ZMOD p] :=
    ⟨(q % p).toNat,
      (congrArg (· % (p : ℤ)) (Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)))).trans
        (Int.mod_modEq _ _)⟩
  have hmc : IsCoprime (p : ℤ) m := by
    obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.1 hm.symm
    rw [show (m : ℤ) = q + p * c by linear_combination hc]
    exact hq.add_mul_left_right c
  obtain ⟨e, he⟩ : ∃ e : LensSpace p m ≃ₜ LensSpace p q,
      ∀ x, e (LensSpace.mk p m x) = LensSpace.mk p q x :=
    ComplexSphere.exists_homeomorph_of_modEq isQuotientMap_quotient_mk'
      isQuotientMap_quotient_mk' hζ.pow_eq_one (LensSpace.mk_eq_mk_iff p m)
      (LensSpace.mk_eq_mk_iff p q) hm
  set ζ := Circle.exp (2 * Real.pi / p)
  obtain ⟨G, k, hG, hGrot⟩ := exists_homeomorph_lift_of_cyclic
    (f := LensSpace.mk p (m : ℤ)) (f' := LensSpace.mk p q') isQuotientMap_quotient_mk'
    isQuotientMap_quotient_mk' hζ hp hmc hq' (LensSpace.mk_eq_mk_iff p m)
    (LensSpace.mk_eq_mk_iff p q') (e.trans h)
  -- the two lifts differ by a rotation
  obtain ⟨i, hi⟩ : ∃ i : ℤ, ∀ x, H x = rot (ζ ^ i) (ζ ^ (q' * i)) (G x) := by
    have hcov := ComplexSphere.isCoveringMap_of_cyclic (f := LensSpace.mk p q')
      isQuotientMap_quotient_mk' hζ hp hq' (LensSpace.mk_eq_mk_iff p q')
    have hsame : ∀ x, LensSpace.mk p q' (H x) = LensSpace.mk p q' (G x) := fun x =>
      (hlift x).trans ((hG x).trans (congrArg h (he x))).symm
    obtain ⟨i, hi⟩ := (LensSpace.mk_eq_mk_iff p q' _ _).1 (hsame samplePoint).symm
    have := ComplexSphere.connectedSpace
    refine ⟨i, congrFun (hcov.eq_of_comp_eq H.continuous
      ((rot (ζ ^ i) (ζ ^ (q' * i))).continuous.comp G.continuous) (funext fun x => ?_)
      samplePoint (rot_eq_iff.2 hi).symm)⟩
    exact (hsame x).trans ((LensSpace.mk_eq_mk_iff p q' _ _).2 ⟨i, rfl, rfl⟩)
  have hHrot : ∀ x, H (rot ζ (ζ ^ (m : ℤ)) x) = (rot ζ (ζ ^ q') ^ k) (H x) := fun x => by
    rw [hi, hi, hGrot, rot_pow_apply, rot_pow_apply, ← rot_mul, ← rot_mul, mul_comm (ζ ^ i),
      mul_comm (ζ ^ (q' * i))]
  have hk := modEq_of_lift hp3 hmc hq' (e.trans h) H
    (fun x => (hlift x).trans (congrArg h (he x)).symm) hHrot
  have hd : (1 : ℤ) * m ≡ (k : ℤ) ^ 2 * q' [ZMOD p] := modEq_of_intertwining hζ hp _ k hHrot
    fun c => (hdeg c).trans (one_zsmul c).symm
  have hZ : ∀ {a b : ℤ}, a ≡ b [ZMOD p] ↔ (a : ZMod p) = b := fun {a b} =>
    (ZMod.intCast_eq_intCast_iff a b p).symm
  simp only [hZ, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast] at *
  grind

end Manifold3.LensClassification

end
