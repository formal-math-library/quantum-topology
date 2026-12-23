/-
Finiteness of a stack chart over its ratios to the other stack charts.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Charts.Regular
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Plucker
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-!
# A stack chart is finite over the ratios to the stack charts

The products of minors `frameMinor s t` are the ratios of the Plücker coordinate of `t` to that of
`s`.  All of them generate the ring of the chart of `s`; those of the stack charts alone have that
ring finite over them, as the stack charts cover the chains: in a valuation ring containing them
the largest coordinate is that of a stack chart.

## Main results

* `CautisKamnitzer.adjoin_range_frameMinor`: all ratios generate.
* `CautisKamnitzer.map_frameMinor_eq_mul`: they multiply.
* `CautisKamnitzer.finite_adjoin_stackMinors`: finiteness over the ratios of the stack charts.
-/

noncomputable section

namespace CautisKamnitzer

open Chain

variable {A : Type} [CommRing A] [Algebra ℂ A] {N n : ℕ}

/-- All minors generate the ring of a chart. -/
theorem adjoin_range_frameMinor (s : Frame N n) :
    Algebra.adjoin ℂ (Set.range (frameMinor s)) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction p using MvPolynomial.induction_on with
  | C r => exact Subalgebra.algebraMap_mem _ r
  | add p q hp hq => rw [map_add]; exact add_mem (hp trivial) (hq trivial)
  | mul_X p v hp =>
    rw [map_mul]
    refine mul_mem (hp trivial) ?_
    obtain ⟨i, c, r⟩ := v
    refine Algebra.subset_adjoin ⟨Function.update s i (Function.update (s i) r c), ?_⟩
    rw [frameMinor, Finset.prod_eq_single i]
    · rw [Function.update_self]
      exact (isFrameMatrix_universalChain s i).det_update r c
    · intro j _ hj
      rw [Function.update_of_ne hj, (isFrameMatrix_universalChain s j).1, Matrix.det_one]
    · exact fun h => absurd (Finset.mem_univ i) h

/-- Where two charts meet their ratios multiply. -/
theorem map_frameMinor_eq_mul {s t : Frame N n} {φ : ChartRing s →ₐ[ℂ] A}
    {ψ : ChartRing t →ₐ[ℂ] A}
    (h : (universalChain s).map φ.toRingHom = (universalChain t).map ψ.toRingHom) (u : Frame N n) :
    φ (frameMinor s u) = φ (frameMinor s t) * ψ (frameMinor t u) := by
  have hs := isFrameMatrix_map_universalChain φ
  have ht := isFrameMatrix_map_universalChain ψ
  rw [h] at hs
  have := congrFun (minorCoords_eq_mul (fr := ![t, u]) (b := 0) hs ht).2 1
  rw [← map_minorCoords, ← map_minorCoords] at this
  exact this

variable (hn : n ≤ N)

/-- In a valuation ring the ratios of the stack charts to one of them bound all others. -/
theorem mem_of_forall_stackMinor_mem {K : Type} [Field K] [Algebra ℂ K] (V : ValuationSubring K)
    (hC : ∀ a : ℂ, algebraMap ℂ K a ∈ V) {w : ℕ → Fin 2}
    (χ : ChartRing (stackFrame w hn) →ₐ[ℂ] K)
    (hV : ∀ w', χ (frameMinor (stackFrame w hn) (stackFrame w' hn)) ∈ V) (t : Frame N n) :
    χ (frameMinor (stackFrame w hn) t) ∈ V := by
  classical
  let x (t : Frame N n) : K := χ (frameMinor (stackFrame w hn) t)
  obtain ⟨t₀, -, ht₀⟩ := Finset.exists_max_image Finset.univ (fun t => V.valuation (x t))
    ⟨stackFrame w hn, Finset.mem_univ _⟩
  have hx₀ : x t₀ ≠ 0 := by
    intro h0
    have h := ht₀ (stackFrame w hn) (Finset.mem_univ _)
    simp [x, frameMinor_self] at h h0
    rw [h0, map_zero] at h
    exact not_lt.2 h zero_lt_one
  obtain ⟨χ₀, hχ₀⟩ := exists_map_universalChain_eq (s := t₀)
    ((isFramedBy_map_universalChain_iff _ t₀ χ).2 hx₀.isUnit)
  have hmul (u : Frame N n) : x u = x t₀ * χ₀ (frameMinor t₀ u) :=
    map_frameMinor_eq_mul hχ₀.symm u
  -- the chain over the valuation ring
  let V' : Subalgebra ℂ K := { V.toSubring with algebraMap_mem' := hC }
  have : IsLocalRing V' := inferInstanceAs (IsLocalRing V)
  have hmem : ∀ y, χ₀ y ∈ V' := by
    suffices (⊤ : Subalgebra ℂ (ChartRing t₀)) ≤ V'.comap χ₀ from fun y => this trivial
    rw [← adjoin_range_frameMinor, Algebra.adjoin_le_iff]
    rintro _ ⟨u, rfl⟩
    refine (V.valuation_le_one_iff _).1 ?_
    have h := ht₀ u (Finset.mem_univ _)
    rw [hmul u, map_mul] at h
    exact le_of_mul_le_mul_left (h.trans_eq (mul_one _).symm)
      (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx₀))
  let ψ₀ : ChartRing t₀ →ₐ[ℂ] V' := χ₀.codRestrict V' hmem
  obtain ⟨g, hg, w', hw'⟩ := exists_isFramedBy_stackFrame hn
    ((universalChain t₀).map ψ₀.toRingHom) (IsLocalRing.closedPoint V')
  have hgu : IsUnit g := by
    by_contra h
    exact hg ((IsLocalRing.mem_maximalIdeal g).2 h)
  have hframed : ((universalChain t₀).map ψ₀.toRingHom).IsFramedBy (stackFrame w' hn) := by
    have := hw'.map (IsLocalization.Away.lift g (g := RingHom.id V') hgu :
      Localization.Away g →+* V')
    rw [map_map, IsLocalization.Away.lift_comp, map_id] at this
    exact this
  obtain ⟨r, hr⟩ := ((isFramedBy_map_universalChain_iff t₀ _ ψ₀).1 hframed).exists_right_inv
  have hx₀V : x t₀ ∈ V := by
    have h : x (stackFrame w' hn) * r = x t₀ := by
      rw [hmul, mul_assoc]
      exact (congrArg (x t₀ * ·) (congrArg Subtype.val hr : _ = (1 : K))).trans (mul_one _)
    exact h ▸ V.mul_mem _ _ (hV w') r.2
  change x t ∈ V
  rw [hmul t]
  exact V.mul_mem _ _ hx₀V (hmem _)

/-- The ring of a stack chart is finite over the ratios of the stack charts to it. -/
theorem finite_adjoin_stackMinors (w : ℕ → Fin 2) :
    Module.Finite (Algebra.adjoin ℂ
        (Set.range fun w' => frameMinor (stackFrame w hn) (stackFrame (N := N) w' hn)))
      (ChartRing (stackFrame w hn)) := by
  let s := stackFrame (N := N) w hn
  let S := Algebra.adjoin ℂ (Set.range fun w' => frameMinor s (stackFrame (N := N) w' hn))
  obtain ⟨e⟩ := nonempty_chartRing_equiv (N := N) w hn
  have : IsDomain (ChartRing s) := MulEquiv.isDomain (MvPolynomial (Fin n) ℂ) e.toMulEquiv
  have hft : Algebra.FiniteType S (ChartRing s) := by
    have : Algebra.FiniteType ℂ (ChartRing s) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ _) Ideal.Quotient.mk_surjective
    exact Algebra.FiniteType.of_restrictScalars_finiteType ℂ S (ChartRing s)
  suffices Algebra.IsIntegral S (ChartRing s) from
    @Algebra.IsIntegral.finite S (ChartRing s) _ _ _ this hft
  suffices h : ∀ t, IsIntegral S (frameMinor s t) by
    refine ⟨fun x => ?_⟩
    have : (⊤ : Subalgebra ℂ (ChartRing s)) ≤
        (integralClosure S (ChartRing s)).restrictScalars ℂ := by
      rw [← adjoin_range_frameMinor, Algebra.adjoin_le_iff]
      rintro _ ⟨t, rfl⟩
      exact h t
    exact this trivial
  intro t
  let K := FractionRing (ChartRing s)
  let χ : ChartRing s →ₐ[ℂ] K := IsScalarTower.toAlgHom ℂ _ _
  refine (isIntegral_algebraMap_iff (B := K) (IsFractionRing.injective (ChartRing s) K)).1 ?_
  by_contra hnot
  have : IsIntegrallyClosedIn (integralClosure S K).toSubring K :=
    inferInstanceAs (IsIntegrallyClosedIn (integralClosure S K) K)
  obtain ⟨V, hle, hVnot⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (R := (integralClosure S K).toSubring) hnot
  refine hVnot (mem_of_forall_stackMinor_mem hn V (fun a => hle ?_) χ (fun w' => hle ?_) t)
  · rw [IsScalarTower.algebraMap_apply ℂ S K]
    exact (integralClosure S K).algebraMap_mem _
  · exact (integralClosure S K).algebraMap_mem
      (⟨_, Algebra.subset_adjoin ⟨w', rfl⟩⟩ : S)

end CautisKamnitzer
