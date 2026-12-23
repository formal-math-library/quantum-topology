/-
No cokernel for the discs of a moving family at parameters with finitely many coefficients.
-/
import Canon.Lemmas.FloerAnalysis.CONT.PersistenceRegularity
import Canon.Lemmas.FloerAnalysis.GenericCurves.Cokernel
import Canon.Lemmas.FloerAnalysis.GenericCurves.CutOffField
import Canon.Lemmas.FloerAnalysis.GenericCurves.MovedTuples
import Canon.Lemmas.FloerAnalysis.GenericCurves.Proofs.MovedDirection
import Canon.Lemmas.FloerAnalysis.MINUS.Transport.Regular

/-!
# No cokernel along a moving family

At a parameter of a moving family with finitely many coefficients the diffeomorphism carries the
discs to discs of the moved circles for the complex structure.  The moved circles have flat
crossings again.  So no functional annihilates the linearised equation and its derivatives in all
directions of the parameters.

## Main result

* `FloerAnalysis.GenericCurves.IsMovingFamily.eq_zero_of_cokernel`
-/

open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis.TR
open FarFloer SymmetricProductSpace
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis.GenericCurves

variable {D : Based.BasedDiagram} {A : Based.AnalyticData D} {n : ℕ}
  {a b : Fin n → Circle → D.Surface} {φ : OpenPartialHomeomorph D.Surface ℂ}
  {w : crossings a b × ℤˣ × ℕ → ℝ} {Λ : ℂ → Parameters a b →L[ℝ] ℂ} {U : Set (Parameters a b)}
  {Θ : Parameters a b → SymmetricProductSpace D.Surface D.d
    ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯ SymmetricProductSpace D.Surface D.d}
  {G : Parameters a b → A.PathsOf}

section Velocity

variable [DecidableEq (crossings a b × ℤˣ × ℕ)] {c : Parameters a b}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ} {σ : ℝ × ℝ → Fin D.d → ℂ}

/-- The velocity of the diffeomorphisms in the direction of one motion vanishes on the upper edge of
a disc and near its ends. -/
theorem IsMovingFamily.velocity_eq_zero (H : IsMovingFamily A φ Λ U Θ G)
    (hΛ : IsMotionSum a b φ w Λ) (hφ : IsFlat a b φ) (hDa : ∀ i, D.lower i ∈ range a)
    (hDb : ∀ i, D.upper i ∈ range b) (hc : c ∈ U) {K : ℕ} (hK : ∀ i, c i ≠ 0 → i.2.2 + 2 ≤ K)
    {x y : D.Generator}
    (hu : IsWhitneyDisk (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x.1 y.1 u)
    (i : crossings a b × ℤˣ × ℕ)
    (hσ : ∀ q ∈ strip, HasDerivAt (fun r : ℝ => Ψ (q, (Θ c).symm
      (Θ (c + r • lp.single 2 i 1) (stripForm u q)))) (σ q) 0) :
    (∀ t : ℝ, σ (0, t) = 0) ∧ ∃ T : ℝ, ∀ q ∈ strip, T ≤ |q.2| → σ q = 0 := by
  have key : ∀ q ∈ strip, Θ c (stripForm u q) = stripForm u q →
      (∀ᶠ r : ℝ in 𝓝 0, Θ (c + r • lp.single 2 i 1) (stripForm u q) = stripForm u q) → σ q = 0 := by
    intro q hq h0 h1
    refine (hσ q hq).unique ((hasDerivAt_const (0 : ℝ) (Ψ (q, stripForm u q))).congr_of_eventuallyEq
      ?_)
    filter_upwards [h1] with r hr
    rw [hr]
    conv_lhs => rw [← h0]
    rw [(Θ c).symm_apply_apply]
  have hcross : ∀ x : D.Generator, ∀ p ∈ points x.1, p ∈ crossings a b := fun x p hp =>
    ⟨circleSet_subset hDa (mem_circleSet_of_mem_torus x.2.1 hp),
      circleSet_subset hDb (mem_circleSet_of_mem_torus x.2.2 hp)⟩
  refine ⟨fun t => ?_, ?_⟩
  · have h1 := StripDisc.stripForm_mem_of_zero hu t
    refine key _ ⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩ (H.upper c hc _ h1) ?_
    filter_upwards [H.eventually_mem hc (lp.single 2 i 1)] with r hr
    exact H.upper _ hr _ h1
  · set K' := max K (i.2.2 + 2) with hK'
    have hlevel : ∀ r : ℝ, ∀ j, (c + r • lp.single 2 i (1 : ℝ) : Parameters a b) j ≠ 0 →
        j.2.2 + 2 ≤ K' := fun r j hj => by
      by_cases hji : j = i
      · exact hji ▸ le_max_right _ _
      · refine (hK j fun h0 => hj ?_).trans (le_max_left _ _)
        rw [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, h0,
          lp.single_apply_ne 2 i _ hji, smul_zero, add_zero]
    have hnear := fun x : D.Generator => H.eventually_apply_eq hΛ hφ (hcross x) K'
    have hzero : ∀ q ∈ strip, (∀ c ∈ U, (∀ i, c i ≠ 0 → i.2.2 + 2 ≤ K') →
        Θ c (stripForm u q) = stripForm u q) → σ q = 0 := fun q hq hfix =>
      key q hq (hfix c hc fun j hj => (hK j hj).trans (le_max_left _ _)) (by
        filter_upwards [H.eventually_mem hc (lp.single 2 i 1)] with r hr using
          hfix _ hr (hlevel r))
    obtain ⟨T₁, hT₁⟩ := StripDisc.exists_mapsTo_halfStrip_bot hu (hnear x)
    obtain ⟨T₂, hT₂⟩ := StripDisc.exists_mapsTo_halfStrip_top hu (hnear y)
    refine ⟨max T₁ T₂, fun q hq hqT => hzero q hq ?_⟩
    rcases le_abs'.1 hqT with h1 | h1
    · have h2 := hT₁ (x := (q.1, -q.2)) ⟨hq.1, mem_Ici.2 (by linarith [le_max_left T₁ T₂])⟩
      simp only [neg_neg] at h2
      exact h2
    · exact hT₂ (x := q) ⟨hq.1, mem_Ici.2 ((le_max_right T₁ T₂).trans h1)⟩

end Velocity

open Classical in
/-- At a parameter with finitely many coefficients no functional annihilates the linearisation and,
in every direction, the derivative of the equation. -/
theorem IsMovingFamily.eq_zero_of_cokernel (H : IsMovingFamily A φ Λ U Θ G)
    (hΛ : IsMotionSum a b φ w Λ) (hφ : IsFlat a b φ) (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b) (hDa : ∀ i, D.lower i ∈ range a)
    (hDb : ∀ i, D.upper i ∈ range b) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    {c : Parameters a b} (hc : c ∈ U) (hfin : {i | c i ≠ 0}.Finite) {x y : D.Generator}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : Based.TR.IsDisc A (G c) x y u)
    {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}
    (h : IsDiscChart (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    {ξ : StripSections D.d p} (hξ : IsSectionOf Φ ρ ξ u) {q₀ : ℝ × ℝ}
    (hq₀ : q₀ ∉ strip ∨
      q₀ ∈ openStrip ∧ ∀ e ∈ points x.1, ∃ q ∈ strip, e ∉ points (stripForm u q))
    {l : Lp (Fin D.d → ℂ) p (volume.restrict strip) →L[ℝ] ℝ}
    (hl : ∀ η : StripSections D.d p, (∀ᶠ q in 𝓝[strip] q₀, CR.rep η q = 0) →
      l (linearisation Φ (G c).1 ξ η) = 0)
    (hcol : ∀ i, ∃ η : StripSections D.d p,
      (∀ᶠ q in 𝓝[strip] q₀, HasDerivAt (fun r : ℝ => Ψ (q, (Θ c).symm
        (Θ (c + r • lp.single 2 i 1) (Φ (q, CR.rep ξ q + r • CR.rep η q))))) 0 0) ∧
      l (fderiv ℝ (stripMap (chartLead Φ fun s : ℝ => (G (c + s • lp.single 2 i 1)).1)
        (chartZero Φ fun s : ℝ => (G (c + s • lp.single 2 i 1)).1)) (0, ξ) (1, η)) = 0) :
    l = 0 := by
  have hc1 : ‖c‖ < 1 := mem_ball_zero_iff.1 (H.subset_ball hc)
  obtain ⟨g, hg, -, hfix, hcr, hfin'⟩ := hΛ.exists_isFlat hφ ha hb hc1
  obtain ⟨φ', K, hflat, -, hshift⟩ := hfin' hfin
  obtain ⟨K₀, hK₀⟩ : ∃ K : ℕ, ∀ i, c i ≠ 0 → i.2.2 + 2 ≤ K :=
    ⟨hfin.toFinset.sup fun i => i.2.2 + 2, fun i hi =>
      Finset.le_sup (f := fun i : crossings a b × ℤˣ × ℕ => i.2.2 + 2) (hfin.mem_toFinset.2 hi)⟩
  have hga : ∀ i, g ∘ D.lower i ∈ range fun i => g ∘ a i := fun i =>
    (hDa i).imp fun _ hj => congrArg (g ∘ ·) hj
  have hflat' : IsFlat (fun i => g ∘ D.lower i) D.upper φ' :=
    hflat.of_mem_range (isCurveFamily_comp g ha) hb hga hDb
  -- the disc of the moved circles
  have hα := H.mem_torus_iff hc hg
  have hβ := H.mem_upperTorus_iff hc
  have hΘ : ∀ x : D.Generator, Θ c x.1 = x.1 := fun x => H.upper c hc _ x.2.2
  have hJ := H.intertwines c hc
  let f : C(SymmetricProductSpace D.Surface D.d, SymmetricProductSpace D.Surface D.d) :=
    (Θ c).toHomeomorph
  have hstrip : ∀ q, stripForm (f.comp u) q = Θ c (stripForm u q) := fun q =>
    congrFun (stripForm_comp f u) q
  obtain ⟨hsm, hends⟩ := Based.TR.hasSmoothDiscs A x y (G c) u hu
  have hu' : IsWhitneyDisk (torus (range ∘ fun i => g ∘ D.lower i)) (torus (range ∘ D.upper)) x.1
      y.1 (f.comp u) := MaslovTransport.isWhitneyDisk_comp f (fun z hz => (hα z).2 hz)
    (fun z hz => (hβ z).2 hz) (hΘ x) (hΘ y) hu.1
  have hhol' := isHolomorphicDisk_comp hJ hu.2
  have hsm' : IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) (f.comp u) := hsm.comp (Θ c).contMDiff
  have hends' : HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) (f.comp u) (Θ c x.1) (Θ c y.1) :=
    hends.comp (Φ := f) (Θ c).contMDiff
  have h' := h.comp_diffeomorph (Ψ := Θ c) hα hβ
  rw [hΘ, hΘ] at hends' h'
  have hξ' : IsSectionOf (Θ c ∘ Φ) ρ ξ (f.comp u) :=
    ⟨hξ.1, fun q hq => (hstrip q).trans (congrArg (Θ c) (hξ.2 q hq))⟩
  -- the equations agree
  have hlin : linearisation (Θ c ∘ Φ) (complexStructurePath _) ξ = linearisation Φ (G c).1 ξ := by
    have h1 : (chartLead (Θ c ∘ Φ) fun _ : EuclideanSpace ℝ (Fin 0) => complexStructurePath _) =
        chartLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => (G c).1 :=
      funext fun _ => funext fun _ => chartA_comp_diffeomorph hJ Φ _
    have h2 : (chartZero (Θ c ∘ Φ) fun _ : EuclideanSpace ℝ (Fin 0) => complexStructurePath _) =
        chartZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => (G c).1 :=
      funext fun _ => funext fun _ => chartB_comp_diffeomorph hJ Φ _
    rw [linearisation, linearisation, h1, h2]
  have hexpr : ∀ σ, linearExpr (Θ c ∘ Φ) (complexStructurePath _) (CR.rep ξ) σ =
      linearExpr Φ (G c).1 (CR.rep ξ) σ := fun σ => funext fun q => by
    simp only [linearExpr, chartA_comp_diffeomorph hJ, chartB_comp_diffeomorph hJ]
  have hl' : ∀ η : StripSections D.d p, (∀ᶠ q in 𝓝[strip] q₀, CR.rep η q = 0) →
      l (linearisation (Θ c ∘ Φ) (complexStructurePath _) ξ η) = 0 := fun η hη => by
    rw [hlin]
    exact hl η hη
  have hq₀' : q₀ ∉ strip ∨ q₀ ∈ openStrip ∧ ∀ e ∈ points x.1, ∃ q ∈ strip,
      e ∉ points (stripForm (f.comp u) q) := hq₀.imp_right (And.imp_right fun h0 e he => by
    obtain ⟨q, hq, hqe⟩ := h0 e he
    refine ⟨q, hq, fun hmem => hqe ?_⟩
    rw [hstrip] at hmem
    exact (H.mem_points_iff hΛ hφ ha hb hc (circleSet_subset hDb
      (mem_circleSet_of_mem_torus x.2.2 he)) _).1 hmem)
  refine eq_zero_of_motions (isCurveFamily_comp g D.isCurveFamily_lower) D.isCurveFamily_upper
    hflat' hp hp' ⟨by rw [← hΘ x]; exact (hα _).2 x.2.1, x.2.2⟩
    ⟨by rw [← hΘ y]; exact (hα _).2 y.2.1, y.2.2⟩ hu' hhol' hsm' hends' h' hξ' hq₀' hl'
    fun e he ε => ?_
  have he' : e ∈ crossings a b := hcr ▸ ⟨circleSet_subset hga he.1, circleSet_subset hDb he.2⟩
  filter_upwards [eventually_ge_atTop K₀] with j hj
  -- the motion as a direction of the parameters
  set i : crossings a b × ℤˣ × ℕ := (⟨e, he'⟩, ε, j + K) with hi
  obtain ⟨σ₀, hσ₀, hder, hder', E, hE, hfd⟩ :=
    H.exists_direction hp hp' hc hu h hξ (lp.single 2 i 1)
  obtain ⟨η, hη, hlη⟩ := hcol i
  obtain ⟨hσ0, T, hσT⟩ := H.velocity_eq_zero hΛ hφ hDa hDb hc hK₀ hu.1 i hder'
  obtain ⟨σ, hσ, hσT', hσq₀, hσe, hσl⟩ := exists_cutOff h' hp hp' hsm' hends' hξ'
    (hq₀.imp_right And.left) hl' hσ₀ hσT (η := η) (E := E) (by
      filter_upwards [hη, self_mem_nhdsWithin] with q hq hqs using
        (hder q hqs (CR.rep η q)).unique hq) (by rwa [hexpr]) (by rwa [hlin, ← hfd η])
    (w i * 2 ^ K)⁻¹
  refine ⟨σ, hσ, ⟨T, hσT'⟩, hσq₀, fun t => by rw [(hσe t).1, hσ0, smul_zero], fun t => ?_, hσl⟩
  have hκ : w i * 2 ^ K ≠ 0 := (mul_pos (hΛ.weight_pos i) (by positivity)).ne'
  have h1 := StripDisc.stripForm_mem_of_one hu.1 t
  have h2 : HasDerivAt (fun r : ℝ => Ψ ((1, t), (Θ c).symm (SymmetricProductSpace.map
      (shift φ' fun z => (r * w i : ℝ) * 2 ^ K * motion (φ' e) ε j z)
        (stripForm (f.comp u) (1, t))))) (σ₀ (1, t)) 0 := by
    refine (hder' (1, t) ⟨⟨zero_le_one, le_rfl⟩, mem_univ _⟩).congr_of_eventuallyEq ?_
    filter_upwards [H.eventually_mem hc (lp.single 2 i 1)] with r hr
    rw [hstrip, hshift e he', H.apply_add_single hΛ hφ ha hb hc hK₀ (i := i)
      (hj.trans (Nat.le_add_right j K)) hr h1]
  have h3 := h2.scomp_of_eq (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul (w i * 2 ^ K)⁻¹) (by simp)
  rw [(hσe t).2]
  refine (h3.congr_deriv (by rw [mul_one])).congr_of_eventuallyEq (.of_forall fun s => ?_)
  have h4 : (((w i * 2 ^ K)⁻¹ * s * w i : ℝ) : ℂ) * 2 ^ K = s := by
    have h5 : (w i * 2 ^ K)⁻¹ * s * w i * 2 ^ K = s := by
      rw [mul_assoc, mul_right_comm, inv_mul_cancel₀ hκ, one_mul]
    exact_mod_cast h5
  simp only [Function.comp_apply, id, h4]

end FloerAnalysis.GenericCurves
