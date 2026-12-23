/-
Invariance of the signed count with the parity sign.
-/
import Canon.Lemmas.Analysis.SymmetricFamilyCount.LatticeInvariance
import Canon.Lemmas.Analysis.SymmetricFamilyCount.Parity
import Canon.Lemmas.SpectralFlow.CompactResolvent.Congruence

/-!
# The parity sign of perturbed families

For a phase family on the whole space with a lattice action the parity sign, taken from a point
fixed by the phases at one end, is a sign for all perturbed families.  At the ends it does not
see the perturbation, so the sum of the parity signs of the zeros is the same at both ends.

## Main results

* `SymmetricFamilyCount.paritySign_eq_of_homotopy`: deformations fixed at the two points.
* `SymmetricFamilyCount.IsPhaseFamily.sum_paritySign_eq`: the invariance.
-/

open Set Filter Topology AffineMap
open scoped RealInnerProductSpace ContDiff

namespace SymmetricFamilyCount

variable {D H G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Group G] [MulAction G D]
  {j : D →L[ℝ] H} {J : H →L[ℝ] H} {JD : D →L[ℝ] D} {A : G → D ≃L[ℝ] D} {U : G → H ≃ₗᵢ[ℝ] H}

/-- **A deformation which is fixed at the base and at the point keeps the sign.** -/
theorem paritySign_eq_of_homotopy {T : ℝ × (ℝ × D) → D →L[ℝ] H} {C : Set (ℝ × D)}
    (hC : Convex ℝ C) (hT : ContinuousOn T (Icc 0 1 ×ˢ C))
    (hcr : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ C, SpectralFlow.CompactResolvent j (T q)) {z₀ z : ℝ × D}
    (hz₀ : z₀ ∈ C) (hz : z ∈ C) (h₀ : ∀ θ ∈ Icc (0 : ℝ) 1, T (θ, z₀) = T (0, z₀))
    (h₁ : ∀ θ ∈ Icc (0 : ℝ) 1, T (θ, z) = T (0, z)) (b : H) (l : ℝ) :
    paritySign j J (fun p => T (0, p)) z₀ (z, b, l) =
      paritySign j J (fun p => T (1, p)) z₀ (z, b, l) := by
  have hcont : ContinuousOn (fun q : ℝ × (ℝ × D) × H × ℝ =>
      borderedFamily j J (fun p => T (q.1, p)) q.2) (Icc 0 1 ×ˢ (C ×ˢ univ)) :=
    (continuous_borderedSum j).comp_continuousOn
      (f := fun q : ℝ × (ℝ × D) × H × ℝ => (T (q.1, q.2.1), J (j q.2.1.2), q.2.2.1, q.2.2.2))
      ((hT.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
        fun q hq => ⟨hq.1, hq.2.1⟩).prodMk
        ((J.continuous.comp (j.continuous.comp (continuous_snd.comp
          (continuous_fst.comp continuous_snd)))).prodMk
            (continuous_snd.comp continuous_snd)).continuousOn)
  have key := SpectralFlow.CompactResolvent.segmentFlow_eq_of_homotopy
    (j := borderedIncl j) (C := C ×ˢ (univ : Set (H × ℝ)))
    (G := fun q : ℝ × (ℝ × D) × H × ℝ => borderedFamily j J (fun p => T (q.1, p)) q.2)
    (hC.prod convex_univ) hcont
    (fun q hq => compactResolvent_borderedSum (hcr (q.1, q.2.1) ⟨hq.1, hq.2.1⟩) _ _ _)
    (x := (z₀, 0, 1)) (y := (z, b, l)) ⟨hz₀, trivial⟩ ⟨hz, trivial⟩ ?_
  · exact congrArg (fun n : ℤ => ((n.negOnePow : ℤˣ) : ℤ)) key
  · rintro w (rfl | rfl) θ hθ
    · simp only [borderedFamily, h₀ θ hθ]
    · simp only [borderedFamily, h₁ θ hθ]

omit [CompleteSpace D] [CompleteSpace H] in
/-- The derivatives of an equivariant family are equivariant. -/
theorem spaceDeriv_equivariant (hA : ∀ (g : G) (x : D), HasFDerivAt (g • ·) (A g : D →L[ℝ] D) x)
    {Ψ : ℝ × D → H} (hΨ : Differentiable ℝ Ψ)
    (heq : ∀ (g : G) (z : ℝ × D), Ψ (z.1, g • z.2) = U g (Ψ z)) (g : G) (z : ℝ × D) :
    (∀ w, spaceDeriv Ψ (z.1, g • z.2) (A g w) = U g (spaceDeriv Ψ z w)) ∧
      timeDeriv Ψ (z.1, g • z.2) = U g (timeDeriv Ψ z) := by
  have hT : HasFDerivAt (fun y : ℝ × D => (y.1, g • y.2))
      ((ContinuousLinearMap.fst ℝ ℝ D).prod ((A g : D →L[ℝ] D).comp (.snd ℝ ℝ D))) z :=
    hasFDerivAt_fst.prodMk ((hA g z.2).comp z hasFDerivAt_snd)
  have h3 := ((hΨ _).hasFDerivAt.comp z (f := fun y : ℝ × D => (y.1, g • y.2)) hT).unique
    (((U g).toContinuousLinearEquiv.hasFDerivAt.comp z (hΨ z).hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall (heq g)))
  refine ⟨fun w => ?_, ?_⟩
  · simpa [spaceDeriv] using congrArg (fun L : ℝ × D →L[ℝ] H => L (0, w)) h3
  · simpa [timeDeriv] using congrArg (fun L : ℝ × D →L[ℝ] H => L (1, 0)) h3

variable [TopologicalSpace.SeparableSpace D] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MulAction G H] {π : H →L[ℝ] E} {τ : G → E} {Φ : ℝ × D → H}

/-- **Invariance of the sum of the parity signs.**  The base `x₀` is fixed by the phases and
between its translates the family at the time `a` is constant on the vectors they fix. -/
theorem IsPhaseFamily.sum_paritySign_eq (h : IsPhaseFamily j J JD A U Φ univ)
    (hL : IsLatticeAction j J U π τ) (hjc : IsCompactOperator j) (hΦ : ContDiff ℝ ∞ Φ)
    (hcr : ∀ z, SpectralFlow.CompactResolvent j (spaceDeriv Φ z)) {a b : ℝ} (hab : a < b)
    {x₀ : D} (hfix : J (j x₀) = 0)
    (hconst : ∀ (g : G) (θ : ℝ) (w : D), J (j w) = 0 →
      spaceDeriv Φ (a, lineMap x₀ (g • x₀) θ) w = spaceDeriv Φ (a, x₀) w)
    {K : Set (ℝ × D)} (hK : IsCompact K) (hKz : ∀ z ∈ K, z.1 ∈ Icc a b ∧ Φ z = 0)
    (hcov : ∀ z : ℝ × D, z.1 ∈ Icc a b → Φ z = 0 → ∃ g : G, ((z.1, g • z.2) : ℝ × D) ∈ K)
    (hinj : ∀ z : ℝ × D, Φ z = 0 → z.1 = a ∨ z.1 = b →
      ∀ (w : D) (c : ℝ), spaceDeriv Φ z w + c • J (j z.2) = 0 → ⟪J (j z.2), j w⟫ = 0 →
        w = 0 ∧ c = 0)
    {Ra Rb : Finset D} (hRa : ∀ r ∈ Ra, Φ (a, r) = 0) (hRb : ∀ r ∈ Rb, Φ (b, r) = 0)
    (hRa' : ∀ x, Φ (a, x) = 0 → ∃! r, r ∈ Ra ∧ ∃ g : G, g • x = r)
    (hRb' : ∀ x, Φ (b, x) = 0 → ∃! r, r ∈ Rb ∧ ∃ g : G, g • x = r) :
    ∑ r ∈ Ra, paritySign j J (spaceDeriv Φ) (a, x₀) ((a, r), 0, 1) =
      ∑ r ∈ Rb, paritySign j J (spaceDeriv Φ) (a, x₀) ((b, r), 0, 1) := by
  obtain ⟨ρ, hρ, hρne, hρ0⟩ := exists_cutOff (a := a) (b := b)
  let Ψ (F : Finset {V : D → H // IsPerturbationField j J U V}) (s : F → ℝ) : ℝ × D → H :=
    perturbed Φ ρ (fun i : F => i.1.1) s
  have hΦ1 : Differentiable ℝ Φ := hΦ.differentiable (by simp)
  have hsmooth : ∀ F s, ContDiff ℝ ∞ (Ψ F s) := fun F s =>
    contDiffOn_univ.1 ((contDiffOn_perturbed (j := j) (J := J) (U := U) (hΦ.contDiffOn (s := univ))
      hρ (fun i : F => i.1.2)).comp (contDiff_id.prodMk contDiff_const).contDiffOn
        fun z _ => ⟨mem_univ _, mem_univ _⟩)
  have hsp : ∀ (F : Finset {V : D → H // IsPerturbationField j J U V}) (s : F → ℝ) (z : ℝ × D),
      spaceDeriv (Ψ F s) z = spaceDeriv Φ z + ρ z.1 • ∑ i, s i • fderiv ℝ (i : F).1.1 z.2 ∧
      timeDeriv (Ψ F s) z = timeDeriv Φ z + deriv ρ z.1 • ∑ i, s i • (i : F).1.1 z.2 := fun F s z =>
    spaceDeriv_perturbed hρ (fun i : F => i.1.2) s (hΦ1 z)
  have hcrF : ∀ F s z, SpectralFlow.CompactResolvent j (spaceDeriv (Ψ F s) z) := fun F s z =>
    compactResolvent_perturbed hρ (fun i : F => i.1.2) s (hΦ1 z) (hcr z)
  have hcs : ∀ F s, Continuous (spaceDeriv (Ψ F s)) := fun F s =>
    ((hsmooth F s).continuous_fderiv (by simp)).clm_comp continuous_const
  have hct : ∀ F s, Continuous (timeDeriv (Ψ F s)) := fun F s =>
    ((hsmooth F s).continuous_fderiv (by simp)).clm_apply continuous_const
  have heq : ∀ F s (g : G) (z : ℝ × D), Ψ F s (z.1, g • z.2) = U g (Ψ F s z) := fun F s g z => by
    simp only [Ψ, perturbed, h.equivariant g z (mem_univ _), map_add, map_smul, map_sum]
    congr 2
    exact Finset.sum_congr rfl fun i _ => by rw [i.1.2.equivariant]
  let P (F : Finset {V : D → H // IsPerturbationField j J U V}) (s : F → ℝ) (z : ℝ × D)
      (l : ℝ) : ℤ :=
    paritySign j J (spaceDeriv (Ψ F s)) (a, x₀) (z, timeDeriv (Ψ F s) z, l)
  refine h.sum_sign_eq_of_latticeAction (P := P)
    (ε := fun z => paritySign j J (spaceDeriv Φ) (a, x₀) (z, 0, 1)) hL hjc hΦ.contDiffOn
    (fun z _ => hcr z) hab hρ hρne hρ0 (fun z hz => ⟨mem_univ _, (hKz z hz).2, (hKz z hz).1⟩) hK
    (fun z _ h0 ht => hcov z ht h0) (fun F s z _ _ _ l _ => paritySign_eq_one_or _ _ _ _ _)
    (fun F s z _ _ _ l hl => ?_) (fun F s z _ _ _ l l₀ l' h1 h2 h3 hl hl' => ?_)
    (fun F s g z _ _ _ l _ => ?_) (fun z _ h0 ht => ⟨hinj z h0 ht,
      paritySign_eq_one_or _ _ _ _ _, fun F s l₀ l hl hn _ => ?_⟩)
    (fun r hr => ⟨mem_univ _, hRa r hr⟩) (fun r hr => ⟨mem_univ _, hRb r hr⟩)
    (fun x _ => hRa' x) (fun x _ => hRb' x)
  · exact eventually_paritySign_eq convex_univ (hcs F s).continuousOn (fun q _ => hcrF F s q)
      (mem_univ _) (hct F s).continuousAt univ_mem hl.1
  · refine paritySign_eq_neg convex_univ (hcs F s).continuousOn (fun q _ => hcrF F s q)
      (mem_univ _) (mem_univ _) (fun y r => ?_) h1 h2 h3
    obtain ⟨p, hp⟩ := hl.2 (y, r, 0)
    simp only [borderedAt, bordered_apply, Prod.mk.injEq] at hp
    exact ⟨p, hp.1, hp.2.1⟩
  · have e := spaceDeriv_equivariant h.hasFDerivAt_smul ((hsmooth F s).differentiable (by simp))
      (heq F s)
    simp only [P, (e g z).2]
    refine IsPhaseFamily.paritySign_smul convex_univ (hcs F s).continuousOn
      (fun q _ => hcrF F s q) (mem_univ _) h (fun _ _ _ => mem_univ _)
      (fun g q _ w => (e g q).1 w) hfix (fun g θ _ w hw => ?_) g (mem_univ _) _ l
    simpa only [(hsp F s _).1, (hρ0 a (Or.inl rfl)).1, zero_smul, add_zero] using hconst g θ w hw
  · have hz0 : ρ z.1 = 0 ∧ deriv ρ z.1 = 0 := hρ0 _ ht
    have hs : spaceDeriv (Ψ F s) z = spaceDeriv Φ z := by simp [(hsp F s z).1, hz0.1]
    have hb : timeDeriv (Ψ F s) z = timeDeriv Φ z := by simp [(hsp F s z).2, hz0.2]
    have hhom : paritySign j J (spaceDeriv Φ) (a, x₀) (z, timeDeriv Φ z, l) =
        P F s z l := by
      have e := paritySign_eq_of_homotopy (j := j) (J := J)
        (T := fun q : ℝ × (ℝ × D) => spaceDeriv Φ q.2 +
          q.1 • (spaceDeriv (Ψ F s) q.2 - spaceDeriv Φ q.2))
        convex_univ ?_ (fun q _ => ?_) (z₀ := (a, x₀)) (mem_univ _) (z := z) (mem_univ _)
        (fun θ _ => ?_) (fun θ _ => ?_) (timeDeriv Φ z) l
      · simpa [P, hb] using e
      · have := h.continuousOn_spaceDeriv
        rw [continuousOn_univ] at this
        exact ((this.comp continuous_snd).add (continuous_fst.smul
          (((hcs F s).comp continuous_snd).sub (this.comp continuous_snd)))).continuousOn
      · have e1 : spaceDeriv Φ q.2 + q.1 • (spaceDeriv (Ψ F s) q.2 - spaceDeriv Φ q.2) =
            spaceDeriv (Ψ F (q.1 • s)) q.2 := by
          rw [(hsp F (q.1 • s) q.2).1, (hsp F s q.2).1, add_sub_cancel_left, smul_comm,
            Finset.smul_sum]
          simp [smul_smul]
        rw [e1]
        exact hcrF F _ q.2
      · simp [(hsp F s _).1, (hρ0 a (Or.inl rfl)).1]
      · simp [hs]
    rw [← hhom]
    exact paritySign_eq_corner_one convex_univ
      (by simpa [continuousOn_univ] using h.continuousOn_spaceDeriv) (fun q _ => hcr q)
      (mem_univ _) (mem_univ _) (hinj z h0 ht) hl hn

end SymmetricFamilyCount
