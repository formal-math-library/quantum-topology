/-
A counterexample to the asymptotic expansion with positive amplitudes.
-/
import Canon.Gauge.AsymptoticExpansion.Statements
import Canon.Gauge.AsymptoticExpansion.Proofs.ConjectureProofs.ModelValues
import Canon.Gauge.AsymptoticExpansion.Proofs.ConjectureProofs.PhaseUniqueness
import Canon.Bridge.Proofs.QuantumLie.LieValue
import Canon.Bridge.Proofs.QuantumLie.TypeA
import Canon.Lemmas.Gauge.ChernSimons.TrivialConnection
import Canon.Lemmas.Gauge.Serre
import Canon.Lemmas.QuantumInvariant.Modules
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.Manifold.ProdHalfSpace
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold.Orientation.Prod
import Canon.Surface.Torus
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Diffeomorph

/-!
# Our reading of the expansion with a positive amplitude at every value fails in Lean

For `SU(2)` and the lens space of order `25` given by the chain `13, 2` the flat connections with
value `0` of the Chern-Simons functional, the trivial one among them, contribute nothing to the
invariant at any order.  So no expansion has a positive amplitude at `c 0 = 0`, and the conjecture
of the asymptotic expansion, as we formalise it in its first form, fails in Lean, with a positive
amplitude `v j` at every value `c j`.  The statement `Gauge.exists_asymptotic_expansion_quantumInvariant` has polynomials in
the logarithm of the level in their place, which may vanish.

## Main results

* `ConjectureProofs.AsymptoticExpansion.not_forall_exists_asymptotic_expansion`
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.L2Operator Real
open Filter Asymptotics Finset

namespace ConjectureProofs.AsymptoticExpansion

open Metric in
/-- The product of the circle and the sphere of the other part of the library is diffeomorphic to the product
of the manifolds. -/
theorem nonempty_diffeomorph_circle_prod_sphere :
    Nonempty (Canon.CircleSurgery.circleTimesSphereManifold.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 1).prod (𝓡 2)⟯
      Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  let c : Fin 1 ⊕ Fin 2 ≃ Fin 3 := (Equiv.sumComm (Fin 1) (Fin 2)).trans finSumFinEquiv
  have hc : c (Sum.inr 0) = 0 := rfl
  let P : Type := Manifold.EuclideanProdOverHalfSpace c hc
    (Circle × Manifold.OverHalfSpace 2 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
  let o : Manifold.Orientation (𝓡 3) (Manifold.OverEuclidean 3 P) :=
    Manifold.OverEuclidean.orientation 3
      (Manifold.EuclideanProdOverHalfSpace.orientation c hc
        (Surface.circleOrientation.prod
          (Manifold.OverHalfSpace.orientation 2 (Manifold.sphereOrientation 2))))
  let φ : Manifold.OverEuclidean 3 P ≃ₘ^∞⟮𝓡 3, (𝓡 1).prod (𝓡 2)⟯
      Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    (((Manifold.prodCongrDiffeomorph (Diffeomorph.refl (𝓡 1) Circle ∞)
      (Manifold.OverHalfSpace.diffeomorph 2 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞)).trans
      (Manifold.EuclideanProdOverHalfSpace.diffeomorph c hc
        (Circle × Manifold.OverHalfSpace 2 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∞)).trans
      (Manifold.OverEuclidean.diffeomorph 3 P ∞)).symm
  let X := Canon.CircleSurgery.circleTimesSphereManifold
  have : ConnectedSpace X.carrier := Canon.CircleSurgery.connectedSpace_circleTimesSphere
  let e : X.carrier ≃ₜ Manifold.OverEuclidean 3 P :=
    (Homeomorph.refl (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).trans
      φ.toHomeomorph.symm
  have : T2Space (Manifold.OverEuclidean 3 P) := e.symm.isEmbedding.t2Space
  have : CompactSpace (Manifold.OverEuclidean 3 P) := e.compactSpace
  have : ConnectedSpace (Manifold.OverEuclidean 3 P) := e.surjective.connectedSpace e.continuous
  obtain ⟨d⟩ := Canon.nonempty_diffeomorph_of_homeomorph X.orientation o.toOther e
  exact ⟨d.trans φ⟩

/-- A value of the surgery formula at a level is the invariant of the other part of the library. -/
theorem isLieWRTInvariant_of_isValue {T : Canon.ClosedOrientedManifold 3} {k : ℕ} {z : ℂ}
    (h : WRT.Lie.IsValue (QuantumGroup.CartanDatum.typeA 1) (Complex.exp (2 * Real.pi * Complex.I /
          (2 * (QuantumGroup.CartanDatum.typeA 1).rootLengthRatio *
            (QuantumGroup.CartanDatum.typeA 1).index *
            (k + (QuantumGroup.CartanDatum.typeA 1).dualCoxeterNumber)))) T.carrier
      (Manifold.Orientation.ofOther T.orientation) z) :
    T.IsLieWRTInvariant (Canon.CartanDatum.typeA 1) (Canon.CartanDatum.suLevelRoot 2 k) z := by
  rw [QuantumGroup.CartanDatum.exp_level_typeA QuantumInvariant.isSimple_typeA_one k] at h
  have hroot : (Canon.CartanDatum.typeA 1).IsWRTRoot (Canon.CartanDatum.suLevelRoot 2 k) := by
    rw [← Canon.CartanDatum.shiftedLevelRoot_typeA]
    exact Canon.CartanDatum.TypeA.isNormalisedSimple.isWRTRoot_kirbyLevelRoot
      (Dvd.intro _ rfl) (Canon.CartanDatum.le_shiftedLevel k)
  rw [← QuantumGroup.CartanDatum.toOther_typeA] at hroot ⊢
  exact h.isLieWRTInvariant hroot (Φ := Diffeomorph.refl (𝓡 3) T.carrier ∞)
    (Manifold.Orientation.Preserves.id _)

/-- **Our reading of the asymptotic expansion with positive amplitudes fails in Lean**: the amplitude `v 0` of the
value `c 0 = 0` cannot be positive for `SU(2)` and a lens space of order `25`. -/
theorem not_forall_exists_asymptotic_expansion :
    ¬ ∀ {n : ℕ} (G : Submonoid (Matrix (Fin n) (Fin n) ℂ))
      (_ : Gauge.IsCompactSimplyConnectedSimple G) {ι : Type} [Fintype ι] [DecidableEq ι]
      (C : QuantumGroup.CartanDatum ι) (_ : C.IsSimple) (_ : Gauge.HasCartanType G C.cartan)
      {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      (o : Manifold.Orientation (𝓡 3) M)
      {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
      [IsManifold (𝓡 3) ∞ N] (oN : Manifold.Orientation (𝓡 3) N)
      (_ : Nonempty (N ≃ₘ^∞⟮𝓡 3, (𝓡 1).prod (𝓡 2)⟯
        Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)),
      (∀ k : ℕ,
        (∃ z : ℂ, WRT.Lie.IsValue C (Complex.exp (2 * Real.pi * Complex.I /
          (2 * C.rootLengthRatio * C.index * (k + C.dualCoxeterNumber)))) M o z) ∧
        (∃ z : ℂ, WRT.Lie.IsValue C (Complex.exp (2 * Real.pi * Complex.I /
          (2 * C.rootLengthRatio * C.index * (k + C.dualCoxeterNumber)))) N oN z) ∧
        ∀ z : ℂ, WRT.Lie.IsValue C (Complex.exp (2 * Real.pi * Complex.I /
          (2 * C.rootLengthRatio * C.index * (k + C.dualCoxeterNumber)))) N oN z → z ≠ 0) ∧
      ∃ (m : ℕ) (c : Fin (m + 1) → ℝ), c 0 = 0 ∧
        Function.Injective (fun j => (c j : AddCircle (1 : ℝ))) ∧
        Set.range (fun j => (c j : AddCircle (1 : ℝ))) = Gauge.flatChernSimonsValues o G ∧
        ∀ τ τ₀ : ℕ → ℂ,
          (∀ k : ℕ, WRT.Lie.IsValue C (Complex.exp (2 * Real.pi * Complex.I /
          (2 * C.rootLengthRatio * C.index * (k + C.dualCoxeterNumber)))) M o (τ k)) →
          (∀ k : ℕ, WRT.Lie.IsValue C (Complex.exp (2 * Real.pi * Complex.I /
          (2 * C.rootLengthRatio * C.index * (k + C.dualCoxeterNumber)))) N oN (τ₀ k)) →
          ∃ (d I' : Fin (m + 1) → ℚ) (v : Fin (m + 1) → ℝ) (a : Fin (m + 1) → ℕ → ℂ),
            (∀ j, 0 < v j) ∧
            ∀ E : ℕ, ∃ cE : ℝ, ∀ k : ℕ,
              ‖τ k / τ₀ k -
                  ∑ j, Complex.exp (2 * Real.pi * Complex.I * (k + C.dualCoxeterNumber) * c j) *
                    (((k + C.dualCoxeterNumber : ℝ) ^ (d j : ℝ) : ℝ) : ℂ) *
                    Complex.exp (Real.pi * Complex.I * (I' j : ℂ) / 4) * v j *
                    (1 + ∑ e ∈ Finset.Icc 1 E,
                      a j e * (((k + C.dualCoxeterNumber : ℝ) ^ (-(e : ℝ)) : ℝ) : ℂ))‖ ≤
                cE * (k + C.dualCoxeterNumber : ℝ) ^ ((⨆ j, (d j : ℝ)) - E - 1) := by
  intro H
  obtain ⟨T, hTc, hquot⟩ := exists_lens_quotient
  -- the product of the circle and the sphere with the charts of the other part of the library
  let N := Canon.CircleSurgery.circleTimesSphereManifold
  have hN : Nonempty (N.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 1).prod (𝓡 2)⟯
      Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    nonempty_diffeomorph_circle_prod_sphere
  obtain ⟨hval, m, c, hc0, hcinj, -, hexp⟩ :=
    H (Matrix.specialUnitaryGroup (Fin 2) ℂ) Gauge.isCompactSimplyConnectedSimple_su_two
      (QuantumGroup.CartanDatum.typeA 1) QuantumInvariant.isSimple_typeA_one
      Gauge.exists_serre_iso_sl2
      (Manifold.Orientation.ofOther T.orientation)
      (Manifold.Orientation.ofOther N.orientation) hN
  choose τ hτ using fun k => (hval k).1
  choose τ₀ hτ₀ using fun k => (hval k).2.1
  obtain ⟨s, φ, hφ, hq⟩ := hquot τ τ₀ (fun k => isLieWRTInvariant_of_isValue (hτ k))
    (fun k => isLieWRTInvariant_of_isValue (hτ₀ k)) fun k => (hval k).2.2 _ (hτ₀ k)
  obtain ⟨d, I', v, a, hv, hbound⟩ := hexp τ τ₀ hτ hτ₀
  have hh : (QuantumGroup.CartanDatum.typeA 1).dualCoxeterNumber = 2 := by
    rw [QuantumGroup.CartanDatum.typeA_dualCoxeterNumber]
  simp only [hh, Nat.cast_ofNat] at hbound
  -- orders beyond the leading one at the phase `1`
  obtain ⟨E, hE⟩ := exists_nat_gt ((⨆ j, (d j : ℝ)) - 1 - (d 0 : ℝ))
  obtain ⟨n, hn⟩ := exists_nat_gt (s - (d 0 : ℝ))
  obtain ⟨cE, hcE⟩ := hbound E
  choose b hb using fun j => exists_taylor_inv 2 s (hφ j)
  set cc : Fin (m + 1) → ℕ → ℂ := fun j e =>
    Complex.exp (2 * π * Complex.I * 2 * c j) * Complex.exp (π * Complex.I * (I' j : ℂ) / 4) * v j *
      (if e = 0 then 1 else a j e) with hcc
  set wA : Fin (m + 1) → ℂ := fun j => Complex.exp (2 * π * Complex.I * c j) with hwA
  have hexpand : ∀ k : ℕ, ∀ j : Fin (m + 1),
      Complex.exp (2 * Real.pi * Complex.I * (k + 2) * c j) *
        ((((k : ℝ) + 2) ^ (d j : ℝ) : ℝ) : ℂ) *
        Complex.exp (Real.pi * Complex.I * (I' j : ℂ) / 4) * v j *
        (1 + ∑ e ∈ Finset.Icc 1 E, a j e * ((((k : ℝ) + 2) ^ (-(e : ℝ)) : ℝ) : ℂ)) =
      ∑ e ∈ range (E + 1),
        cc j e * wA j ^ k * ((((k : ℝ) + 2) ^ ((d j : ℝ) - e) : ℝ) : ℂ) := fun k j => by
    have hr : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hexp : Complex.exp (2 * Real.pi * Complex.I * (k + 2) * c j) =
        Complex.exp (2 * π * Complex.I * 2 * c j) * wA j ^ k := by
      simp only [hwA, ← Complex.exp_nat_mul, ← Complex.exp_add]
      ring_nf
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot E.succ_pos,
      ← Finset.Ico_succ_right_eq_Icc,
      hexp, mul_add, mul_sum]
    refine congrArg₂ (· + ·) (by simp [hcc]; ring) (sum_congr rfl fun e he => ?_)
    have he0 : e ≠ 0 := by have := (mem_Ico.1 he).1; omega
    simp only [hcc, if_neg he0, sub_eq_add_neg, Real.rpow_add hr]
    push_cast
    ring
  -- the total is negligible at the order `d 0`
  let w : Fin (m + 1) × Fin (E + 1) ⊕ ↥lensClasses × Fin n → ℂ :=
    Sum.elim (fun p => wA p.1) fun p => lensPhase p.1
  let ex : Fin (m + 1) × Fin (E + 1) ⊕ ↥lensClasses × Fin n → ℝ :=
    Sum.elim (fun p => (d p.1 : ℝ) - (p.2 : ℕ)) fun p => s - (p.2 : ℕ)
  let co : Fin (m + 1) × Fin (E + 1) ⊕ ↥lensClasses × Fin n → ℂ :=
    Sum.elim (fun p => cc p.1 p.2) fun p => -b p.1 p.2
  have hlead : (fun k : ℕ => τ k / τ₀ k - ∑ j, ∑ e ∈ range (E + 1),
      cc j e * wA j ^ k * ((((k : ℝ) + 2) ^ ((d j : ℝ) - e) : ℝ) : ℂ))
        =o[atTop] fun k : ℕ => ((k : ℝ) + 2) ^ (d 0 : ℝ) := by
    refine IsBigO.trans_isLittleO (IsBigO.of_bound cE (Eventually.of_forall fun k => ?_))
      (isLittleO_level_rpow 2 (by linarith : (⨆ j, (d j : ℝ)) - E - 1 < (d 0 : ℝ)))
    rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by positivity) _),
      ← sum_congr rfl fun j _ => hexpand k j]
    exact hcE k
  have hlens : (fun k : ℕ => ∑ j ∈ lensClasses, (lensPhase j ^ k *
      (((((k : ℝ) + 2) ^ s : ℝ) : ℂ) * φ j (invLevel k)) - ∑ i ∈ range n,
        b j i * lensPhase j ^ k * ((((k : ℝ) + 2) ^ (s - i) : ℝ) : ℂ)))
          =o[atTop] fun k : ℕ => ((k : ℝ) + 2) ^ (d 0 : ℝ) := by
    have hterm : ∀ j ∈ lensClasses, (fun k : ℕ => lensPhase j ^ k *
        (((((k : ℝ) + 2) ^ s : ℝ) : ℂ) * φ j (invLevel k)) - ∑ i ∈ range n,
          b j i * lensPhase j ^ k * ((((k : ℝ) + 2) ^ (s - i) : ℝ) : ℂ))
            =o[atTop] fun k : ℕ => ((k : ℝ) + 2) ^ (d 0 : ℝ) := by
      intro j _
      refine IsBigO.trans_isLittleO ?_
        (isLittleO_level_rpow 2 (by linarith : s - n < (d 0 : ℝ)))
      obtain ⟨K, hK⟩ := (hb j n).bound
      refine IsBigO.of_bound K (hK.mono fun k hk => ?_)
      refine le_trans (le_of_eq ?_) hk
      rw [invLevel, ← one_mul ‖((((k : ℝ) + 2) ^ s : ℝ) : ℂ) * φ j _ - _‖,
        ← one_pow (M := ℝ) k, ← norm_lensPhase j, ← norm_pow, ← norm_mul, mul_sub, mul_sum]
      congr 2
      exact sum_congr rfl fun i _ => by ring
    exact (IsLittleO.sum hterm).congr_left fun k => sum_apply k _ _
  have htotal : (fun k : ℕ => ∑ i, co i * w i ^ k * ((((k : ℝ) + 2) ^ ex i : ℝ) : ℂ))
      =o[atTop] fun k : ℕ => ((k : ℝ) + 2) ^ (d 0 : ℝ) := by
    refine (hlens.sub hlead).congr_left fun k => ?_
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, co, w, ex, Sum.elim_inl, Sum.elim_inr,
      neg_mul, sum_neg_distrib]
    rw [hq k, sum_sub_distrib, ← sum_coe_sort lensClasses fun j => ∑ i ∈ range n,
      b j i * lensPhase j ^ k * ((((k : ℝ) + 2) ^ (s - i) : ℝ) : ℂ)]
    simp only [← Fin.sum_univ_eq_sum_range]
    ring
  have hnorm : ∀ i, ‖w i‖ = 1 := by
    rintro (⟨j, e⟩ | ⟨j, i⟩)
    · simp [w, hwA, Complex.norm_exp]
    · exact norm_lensPhase _
  have hkill := sum_fibre_eq_zero co w ex hnorm htotal 1 (d 0 : ℝ) le_rfl
  rw [sum_eq_single_of_mem (Sum.inl (0, 0))
    (mem_filter.2 ⟨mem_univ _, by simp [w, hwA, hc0], by simp [ex]⟩)] at hkill
  · have hne : (v 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hv 0).ne'
    simp [co, hcc, hne, Complex.exp_ne_zero] at hkill
  rintro (⟨j, e⟩ | ⟨j, i⟩) hi hne
  · obtain ⟨-, hw1, he1⟩ := mem_filter.1 hi
    exfalso
    simp only [w, hwA, Sum.elim_inl, Complex.exp_eq_one_iff] at hw1
    obtain ⟨l, hl⟩ := hw1
    have hcj : c j = (l : ℝ) := by
      have h2 : (c j : ℂ) = (l : ℂ) := by
        refine mul_left_cancel₀ Complex.two_pi_I_ne_zero ?_
        linear_combination hl
      exact_mod_cast h2
    have hj : j = 0 := hcinj (by
      show (c j : AddCircle (1 : ℝ)) = (c 0 : AddCircle (1 : ℝ))
      rw [hc0, hcj, AddCircle.coe_zero, AddCircle.coe_eq_zero_iff]
      exact ⟨l, by simp⟩)
    subst hj
    have he : e = 0 := by
      simp only [ex, Sum.elim_inl, sub_eq_self, Nat.cast_eq_zero] at he1
      exact Fin.ext he1
    exact hne (by rw [he])
  · obtain ⟨-, hw1, -⟩ := mem_filter.1 hi
    obtain ⟨hj25, hj5⟩ := mem_filter.1 j.2
    exact absurd ((lensPhase_eq_one_iff (mem_range.1 hj25)).1 hw1) hj5

end ConjectureProofs.AsymptoticExpansion

end
