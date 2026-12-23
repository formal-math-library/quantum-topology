/-
The solutions of the continuation equation of a family of nearly symmetric structures.
-/
import Canon.FloerAnalysis.Continuation
import Canon.Lemmas.FloerAnalysis.CLS.DiagramPeriodic
import Canon.Lemmas.FloerAnalysis.CONT.ContinuationDomain
import Canon.Lemmas.FloerAnalysis.CONT.PositiveOrder
import Canon.Lemmas.FloerAnalysis.EN.RiemannianMetric
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves

/-!
# The points of a continuation map

For a family `J s t` of paths of the data, constant in `t` for `t ≤ -1` and for `1 ≤ t`, a
solution of the continuation equation has a non-negative domain; one constant tames all the
`J s t`, so with domain zero a solution of finite energy is constant.  In an admissible diagram
the only solution from a generator to itself in a class that avoids the basepoints is therefore
the constant disc, which lies in the class of index zero (Ozsváth and Szabó, p.48).

## Main results

* `FloerAnalysis.exists_nonneg_isDomain_continuation`: the domain is non-negative.
* `FloerAnalysis.eq_const_of_continuation`: with domain zero the solution is constant.
* `FloerAnalysis.natCard_continuation_self`: there is one solution from a generator to itself.
-/

open Set Function Metric Filter HeegaardFloer
open scoped Manifold ContDiff Topology NNReal

noncomputable section

namespace FloerAnalysis

variable {D : PointedDiagram} (A : NearlySymmetricData D)
  {J : ℝ → ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {x y : SymmetricProductSpace D.Surface D.d}
  {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}

/-- The class of a solution of the continuation equation has a non-negative domain. -/
theorem exists_nonneg_isDomain_continuation (hJ : ∀ t, A.IsPath fun s => J s t)
    (hu : u ∈ continuationModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x y φ) :
    ∃ f, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧
      ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f p := by
  obtain ⟨-, hW, hφ, hsm, heq⟩ := hu
  obtain ⟨K, ⟨-, -, hV, -, hBV, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  exact exists_nonneg_isDomain_of_field (fun i => (D.isClosed_circles i).1)
    (fun i => (D.isClosed_circles i).2) A.meetsEveryRegion hV hBV
    (F := fun z => J (stripCoordinate z) (stripTime z))
    (fun z hz x hx v => (hJ _).2.1 _ (MultiplicityPositive.stripCoordinate_mem_Icc hz) x hx v)
    hW hφ hsm fun z hz _ => heq z hz

/-- The structures of a family that is constant for `t ≤ -1` and for `1 ≤ t` are tamed with one
constant. -/
theorem exists_isTamedField_of_family
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
      fun x : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x)
    (hfam : IsAlmostComplexFamily 𝓘(ℝ, Fin D.d → ℂ) J) (hJ : ∀ t, A.IsPath fun s => J s t)
    (hends : ∀ s t, J s t = J s (max (-1) (min 1 t))) :
    ∃ C : ℝ≥0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, IsTamedField A.metric G A.nearDiagonal C (J s t) := by
  obtain ⟨K, ⟨-, -, hV, hdiag, -, -, hg⟩, -⟩ := A.exists_isNearlySymmetric
  set Q : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
  have hJc : Continuous fun a : Q ×
      TangentBundle 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) =>
      (⟨a.2.1, J a.1.1.1 a.1.1.2 a.2.1 a.2.2⟩ :
        TangentBundle 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) :=
    hfam.2.continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      fun a => ⟨⟨a.1.2.1, mem_univ _⟩, mem_univ _⟩
  choose C hC0 hC using fun l : Q =>
    exists_forall_sum_sq_le_taming A.metric hV hdiag hg (J := fun l : Q => J l.1.1 l.1.2) hJc
      (fun l x hx v => (hJ l.1.2).2.1 l.1.1 l.2.1 x hx v) (l₀ := l)
      (fun p hp => (hJ l.1.2).2.2 l.1.1 l.2.1 p hp)
  have : CompactSpace Q := isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨T, -, hT⟩ := isCompact_univ.elim_nhds_subcover _ fun l _ => hC l
  have hQ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, (s, max (-1) (min 1 t)) ∈ Q := fun s hs t =>
    ⟨hs, le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hne : T.Nonempty := by
    obtain ⟨i, hi, -⟩ := mem_iUnion₂.1
      (hT (mem_univ ⟨_, hQ 0 (left_mem_Icc.2 zero_le_one) 0⟩))
    exact ⟨i, hi⟩
  obtain ⟨C', hC', htame⟩ := exists_isTamedField_of_taming A.metric G hV hdiag
    (C₁ := ∑ l ∈ T, C l) (Finset.sum_pos (fun l _ => hC0 l) hne)
  lift C' to ℝ≥0 using hC'.le
  refine ⟨C', fun s hs t => htame _ fun p hp v w hvw => ?_⟩
  obtain ⟨i, hi, hl⟩ := mem_iUnion₂.1 (hT (mem_univ ⟨_, hQ s hs t⟩))
  rw [hends s t] at hvw
  obtain ⟨h0, hle⟩ := hl p hp v w hvw
  exact ⟨h0, hle.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ => (hC0 j).le) hi) h0)⟩

/-- A solution of finite energy in a class of domain zero is constant, at one tuple. -/
theorem eq_const_of_continuation
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
      fun x : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x)
    (hJ : ∀ t, A.IsPath fun s => J s t) (hends : ∀ s t, J s t = J s (max (-1) (min 1 t)))
    (hu : u ∈ continuationModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x y φ)
    (hfin : energy G (ball 0 1) (diskExtension u) ≠ ⊤) {f : D.Surface → ℤ}
    (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (hf0 : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f p = 0) :
    (∀ z, u z = x) ∧ y = x := by
  obtain ⟨hfam, hW, hφ, hsm, heq⟩ := hu
  obtain ⟨C, hC⟩ := exists_isTamedField_of_family A G hfam hJ hends
  obtain ⟨K, ⟨-, -, hV, hdiag, -, hT, hg⟩, -⟩ := A.exists_isNearlySymmetric
  refine eq_const_of_field_of_domain_eq_zero G ?_ hV hdiag hT hg
    (F := fun z => J (stripCoordinate z) (stripTime z))
    (fun z hz x hx v => (hJ _).2.1 _ (MultiplicityPositive.stripCoordinate_mem_Icc hz) x hx v)
    (fun z hz => hC _ (MultiplicityPositive.stripCoordinate_mem_Icc hz) _) hW hφ hsm heq hfin
    hf hf0
  exact isChartNull_iUnion fun k => (isChartNull_range (D.lower_isSmoothEmbedding k).contMDiff).union
    (isChartNull_range (D.upper_isSmoothEmbedding k).contMDiff)

/-- The constant disc at a generator. -/
private theorem isWhitneyDisk_const {x : D.Generator} :
    IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 x.1
      (ContinuousMap.const _ x.1) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => x.2.1, fun _ _ _ => x.2.2⟩

/-- **In an admissible diagram the continuation map counts one solution from a generator to
itself**, the constant disc, when the solutions have finite energy. -/
theorem natCard_continuation_self (hD : D.IsAdmissible) (hfam : IsAlmostComplexFamily
      𝓘(ℝ, Fin D.d → ℂ) J)
    (hJ : ∀ t, A.IsPath fun s => J s t) (hends : ∀ s t, J s t = J s (max (-1) (min 1 t)))
    (hfin : ∀ (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
        fun x : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x)
      (x y : SymmetricProductSpace D.Surface D.d)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y),
      ∀ u ∈ continuationModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x y φ, energy G (ball 0 1) (diskExtension u) ≠ ⊤)
    (x : D.Generator) :
    Nat.card (Σ φ : {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 x.1 //
        IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
          IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0},
      continuationModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 x.1 φ.1) = 1 := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    ⟨(SymmetricProductSpace.mk_surjective (S := D.Surface) (d := D.d)).range_eq ▸
      isCompact_range (ContinuousMap.continuous _)⟩
  obtain ⟨G⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
    (E := Fin D.d → ℂ)
  set c : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) :=
    ContinuousMap.const _ x.1
  set ι : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 x.1 :=
    Quot.mk _ ⟨c, isWhitneyDisk_const⟩
  have hι : (WhitneyPath.classEquiv x.2 x.2).symm (Path.Homotopic.Quotient.refl _) = ι :=
    (Equiv.symm_apply_eq _).2 rfl
  have hι0 : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w ι ∧
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ι 0 := by
    refine ⟨(isWFree_iff fun i => D.w_notMem i).2 fun i => ?_, hι ▸ MaslovSplice.maslovIndex_refl
      D.isCurveFamily_lower D.isCurveFamily_upper D.crosses x.2⟩
    exact hasClassMultiplicity_refl SymmetricProductSpace.mk_eq_mk_iff
      (notMem_of_mem_offCurves (D.w_notMem i)).1 x.2 rfl
  have hcmem : c ∈ continuationModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 x.1 ι := by
    have hev : ∀ z ∈ ball (0 : ℂ) 1, diskExtension c z = x.1 := fun z hz => by
      simp [c, diskExtension, dif_pos (ball_subset_closedBall hz)]
    refine ⟨hfam, isWhitneyDisk_const, rfl, contMDiffOn_const.congr hev, fun z hz => ?_⟩
    rw [(eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hev).mfderiv_eq, mfderiv_const]
    exact (map_zero (J (stripCoordinate z) (stripTime z) (diskExtension c z))).symm
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨?_⟩, ⟨⟨ι, hι0⟩, c, hcmem⟩⟩
  suffices h : ∀ t : Σ φ : {φ : WhitneyClass (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 x.1 // IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
          IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0},
      continuationModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 x.1 φ.1, t = ⟨⟨ι, hι0⟩, c, hcmem⟩ from
    fun t t' => (h t).trans (h t').symm
  rintro ⟨⟨φ, hφ⟩, u, hu⟩
  obtain ⟨f, hf, hpos⟩ := exists_nonneg_isDomain_continuation A hJ hu
  have hzero := PointedDiagram.eq_zero_of_nonneg_domain_loop hD
    (g := f) (by simpa using D.isPeriodicDomain_sub_const hf (c := 0) fun m =>
      ((hf _ (D.w_notMem m) 0).1 ((hφ.1 m 0).2 rfl)).symm) (fun _ _ => rfl) hpos
  obtain rfl : u = c := ContinuousMap.ext
    (eq_const_of_continuation A G hJ hends hu (hfin G _ _ φ u hu) hf hzero).1
  obtain ⟨-, hW, hφ', -⟩ := id hu
  obtain rfl : φ = ι := hφ'.symm
  rfl

end FloerAnalysis
