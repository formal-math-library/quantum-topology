/-
For a generic motion of the circles of a diagram discs with smooth curves are dense.
-/
import Canon.Lemmas.FloerAnalysis.CONT.PersistenceDisc
import Canon.Lemmas.FloerAnalysis.GenericCurves.CleanEdges
import Canon.Lemmas.FloerAnalysis.GenericCurves.Proofs.GenericClean
import Canon.Lemmas.FloerAnalysis.GenericCurves.Proofs.NearbyClean

/-!
# Clean discs are dense for a generic motion

Near a regular disc for a parameter with finitely many non-zero coefficients there are clean discs
for nearby parameters.  Regular discs persist when the parameter changes, and clean discs stay
clean.  So by Baire's theorem, for a generic parameter each disc without constant strands is a limit
of clean discs for the same parameter.

## Main results

* `FloerAnalysis.GenericCurves.eventually_subset_closure`: the generic fibres of a dense open part.
* `FloerAnalysis.GenericCurves.IsMovingFamily.eventually_mem_closure`
-/

open Complex.HadamardThreeLines FarFloer Filter FloerAnalysis.TR HeegaardFloer Metric Set
open SymmetricProductSpace TopologicalSpace
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace FloerAnalysis.GenericCurves

/-- **Generic fibres.**  If the points of the sets `R c` persist when `c` changes, and the sets
`C c` form an open and dense part of the total space of these sets, then for generic `c` the set
`C c` is dense in `R c`.  It is enough that `C` is dense near the `c` of a dense set. -/
theorem eventually_subset_closure {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]
    [SecondCountableTopology X] {Q : Set P} (hQ : Dense Q) {R C : P → Set X}
    (hCR : ∀ c, C c ⊆ R c)
    (hR : ∀ c, ∀ u ∈ R c, ∃ v : P → X, Tendsto v (𝓝 c) (𝓝 u) ∧ ∀ᶠ c' in 𝓝 c, v c' ∈ R c')
    (hC : ∀ c, ∀ u ∈ C c, ∀ᶠ o in 𝓝 (c, u), o.2 ∈ R o.1 → o.2 ∈ C o.1)
    (hd : ∀ c ∈ Q, ∀ u ∈ R c, ∃ᶠ o in 𝓝 (c, u), o.2 ∈ C o.1) :
    ∀ᶠ c in residual P, R c ⊆ closure (C c) := by
  have hopen {O : Set X} (hO : IsOpen O) : IsOpen {c | (O ∩ C c).Nonempty} := by
    refine isOpen_iff_eventually.2 fun c ⟨u, huO, hu⟩ => ?_
    obtain ⟨v, hv, hvR⟩ := hR c u (hCR c hu)
    filter_upwards [hvR, (tendsto_id.prodMk_nhds hv).eventually (hC c u hu),
      hv.eventually (hO.mem_nhds huO)] with c' h1 h2 h3
    exact ⟨v c', h3, h2 h1⟩
  have h := (eventually_countable_ball (countable_countableBasis X)).2 fun O hO =>
    have hO' := hopen (isOpen_of_mem_countableBasis hO)
    (isClosed_frontier.isNowhereDense_iff.2 (frontier_compl {c | (O ∩ C c).Nonempty} ▸
      interior_frontier hO'.isClosed_compl)).isMeagre
  filter_upwards [h] with c hc u hu
  refine (isBasis_countableBasis X).mem_closure_iff.2 fun O hO huO => ?_
  have hO' := isOpen_of_mem_countableBasis hO
  by_contra hcon
  obtain ⟨v, hv, hvR⟩ := hR c u hu
  refine hc O hO ((hopen hO').frontier_eq ▸ ⟨isClosed_closure.mem_of_frequently_of_tendsto
    (((mem_closure_iff_frequently.1 (hQ c)).and_eventually
      (hvR.and (hv.eventually (hO'.mem_nhds huO)))).mono fun c' h => ?_) tendsto_id, hcon⟩)
  exact mem_closure_iff_frequently.2 (continuous_fst.continuousAt.frequently
    (((hd c' h.1 _ h.2.1).and_eventually (continuousAt_snd.eventually (hO'.mem_nhds h.2.2))).mono
      fun o ho => ⟨o.2, ho.2, ho.1⟩))

variable {D : Based.BasedDiagram} {A : Based.AnalyticData D} {n : ℕ}
  {a b : Fin n → Circle → D.Surface} {φ : OpenPartialHomeomorph D.Surface ℂ}
  {w : crossings a b × ℤˣ × ℕ → ℝ} {Λ : ℂ → Parameters a b →L[ℝ] ℂ}
  {U : Set (Parameters a b)}
  {Θ : Parameters a b → SymmetricProductSpace D.Surface D.d
    ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯ SymmetricProductSpace D.Surface D.d}
  {G : Parameters a b → A.PathsOf} {x y : D.Generator} {c : Parameters a b}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} {z : D.Surface}

/-- **Clean discs stay clean** over a compact part of the strip. -/
theorem IsMovingFamily.eventually_isCleanAt_of_isCompact (H : IsMovingFamily A φ Λ U Θ G)
    (hc : c ∈ U) (hu : Based.TR.IsDisc A (G c) x y u) {K : Set ℂ} (hK : IsCompact K)
    (hKs : K ⊆ verticalStrip 0 1)
    (h : ∀ ζ ∈ K, IsCleanAt z (fun ζ => Θ c (stripForm u (ζ.re, ζ.im))) ζ) :
    ∀ᶠ o in 𝓝 (c, u), Based.TR.IsDisc A (G o.1) x y o.2 →
      ∀ ζ ∈ K, IsCleanAt z (fun ζ => Θ o.1 (stripForm o.2 (ζ.re, ζ.im))) ζ := by
  have := ChartedSpace.secondCountable_of_sigmaCompact ℂ D.Surface
  have h' := (hK.prod (isCompact_univ (X := D.Surface))).eventually_forall_of_forall_eventually
    (x₀ := (c, u)) (P := fun o q => Based.TR.IsDisc A (G o.1) x y o.2 →
      q.2 ∈ points (Θ o.1 (stripForm o.2 (q.1.re, q.1.im))) →
        IsCleanPoint z (fun ζ => Θ o.1 (stripForm o.2 (ζ.re, ζ.im))) q.1 q.2) ?_
  · filter_upwards [h'] with o ho hd ζ hζ p hp using ho (ζ, p) ⟨hζ, mem_univ p⟩ hd hp
  rintro ⟨ζ₀, p⟩ ⟨hζ₀, -⟩
  have hmem := (isOpen_Ioo.preimage Complex.continuous_re).eventually_mem (hKs hζ₀)
  by_cases hp : p ∈ points (Θ c (stripForm u (ζ₀.re, ζ₀.im)))
  · let s : Set ((Parameters a b × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) ×
      ℂ × D.Surface) := {o | o.1.1 ∈ U ∧ Based.TR.IsDisc A (G o.1.1) x y o.1.2}
    have hl : Tendsto id (𝓝[s] ((c, u), ζ₀, p)) (𝓝 ((c, u), ζ₀, p)) := nhdsWithin_le_nhds
    have h1 := (h ζ₀ hζ₀ p hp).eventually (l := 𝓝[s] ((c, u), ζ₀, p))
      (V := fun o ζ => Θ o.1.1 (stripForm o.1.2 (ζ.re, ζ.im))) (ζ := fun o => o.2.1)
      (q := fun o => o.2.2) ?_ ((H.contMDiffAt_curve hc hu.2 (hKs hζ₀)).mdifferentiableAt
        (by simp)) ?_ hl.snd_nhds.fst_nhds hl.snd_nhds.snd_nhds
    · filter_upwards [eventually_nhdsWithin_iff.1 h1,
        continuousAt_fst.fst.eventually_mem (H.isOpen.mem_nhds hc)] with o ho hoU hd _
        using ho ⟨hoU, hd⟩
    · filter_upwards [hmem] with ζ hζ
      exact ⟨(H.contMDiffAt_curve hc hu.2 hζ).continuousAt,
        (H.continuousAt_curve hc u hζ).tendsto.comp
          ((hl.fst_nhds.fst_nhds.comp tendsto_fst).prodMk_nhds
            ((hl.fst_nhds.snd_nhds.comp tendsto_fst).prodMk_nhds tendsto_snd))⟩
    · filter_upwards [tendsto_fst.eventually eventually_mem_nhdsWithin, tendsto_snd.eventually hmem]
        with a ha hζ using (H.contMDiffAt_curve ha.1 ha.2.2 hζ).mdifferentiableAt (by simp)
  · have h1 : Tendsto (fun o : (Parameters a b × C(closedBall (0 : ℂ) 1,
        SymmetricProductSpace D.Surface D.d)) × ℂ × D.Surface => (o.1.1, o.1.2, o.2.1))
          (𝓝 ((c, u), ζ₀, p)) (𝓝 (c, u, ζ₀)) := Continuous.tendsto' (by fun_prop) _ _ rfl
    filter_upwards [(((H.continuousAt_curve hc u (hKs hζ₀)).tendsto.comp h1).prodMk_nhds
      continuousAt_snd.snd.tendsto).eventually_mem
        (isClosed_setOf_snd_mem_points.isOpen_compl.mem_nhds hp)] with o ho _ hmem
      using absurd hmem ho

/-- **Regular discs persist** when the parameter changes. -/
theorem IsMovingFamily.exists_tendsto_isDisc (H : IsMovingFamily A φ Λ U Θ G) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) (hc : c ∈ U) (hu : Based.TR.IsDisc A (G c) x y u)
    (hreg : IsRegularDisc p (G c).1 (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x.1 y.1 u) :
    ∃ v : Parameters a b → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d),
      Tendsto v (𝓝 c) (𝓝 u) ∧ ∀ᶠ c' in 𝓝 c, Based.TR.IsDisc A (G c') x y (v c') := by
  obtain ⟨Φ, Ψ, V, W, ρ, R, hΦ, ξ₀, hξ₀, -, hsurj⟩ := hreg
  obtain ⟨hfred, -⟩ := A.hasDiscIndex hp hp' (G c) x y u hu Φ Ψ V W ρ R hΦ ξ₀ hξ₀
  have := hfred.finite_ker
  exact Persistence.exists_tendsto_disc (J := fun c => (G c).1) hp hp' hΦ x.2 y.2
    (fun c => (G c).2.1) (G c).2.1 ((continuous_subtype_val.tendsto _).comp
      (H.continuousOn.continuousAt (H.isOpen.mem_nhds hc)).tendsto) hu.1 hξ₀ hu.2 hsurj

/-- **For a generic parameter** each disc without constant strands is a limit of clean discs. -/
theorem IsMovingFamily.eventually_mem_closure (H : IsMovingFamily A φ Λ U Θ G)
    (hΛ : IsMotionSum a b φ w Λ) (hφ : IsFlat a b φ) (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b) (hDa : ∀ i, D.lower i ∈ range a)
    (hDb : ∀ i, D.upper i ∈ range b) (hz : z ∉ φ.source)
    (hz' : z ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper) :
    ∀ᶠ c in residual (Parameters a b), c ∈ U → ∀ (x y : D.Generator)
      (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      Based.TR.IsDisc A (G c) x y u →
      (∀ e ∈ points x.1, ∃ q ∈ strip, e ∉ points (stripForm u q)) →
      u ∈ closure {v | Based.TR.IsDisc A (G c) x y v ∧ ∀ ζ ∈ verticalStrip 0 1,
        IsCleanAt z (fun ζ => Θ c (stripForm v (ζ.re, ζ.im))) ζ} := by
  have := Based.compactSpace_symmetricProduct D
  have := Based.secondCountableTopology_diskMaps D
  have := D.finite_generator
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  let R (x y : D.Generator) (c : Parameters a b) :
      Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) :=
    {u | c ∈ U ∧ Based.TR.IsDisc A (G c) x y u ∧
      IsRegularDisc 3 (G c).1 (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x.1 y.1 u ∧
      ∀ e ∈ points x.1, ∃ q ∈ strip, e ∉ points (stripForm u q)}
  have hR (x y : D.Generator) {c : Parameters a b}
      {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} (hu : u ∈ R x y c) :
      ∀ᶠ o in 𝓝 (c, u), Based.TR.IsDisc A (G o.1) x y o.2 → o.2 ∈ R x y o.1 := by
    have h1 := Based.TR.eventually_isRegularDisc
      (l := 𝓝[{o | Based.TR.IsDisc A (G o.1) x y o.2}] (c, u)) (J := fun o => G o.1)
      (u := Prod.snd) hp hp' (A.hasDiscIndex hp hp') (fun J x y => Based.TR.hasSmoothDiscs A x y J)
      (((H.continuousOn.continuousAt (H.isOpen.mem_nhds hu.1)).comp
        continuousAt_fst).tendsto.mono_left nhdsWithin_le_nhds) eventually_mem_nhdsWithin hu.2.1
      (continuousAt_snd.tendsto.mono_left nhdsWithin_le_nhds) hu.2.2.1
    filter_upwards [eventually_nhdsWithin_iff.1 h1,
      continuousAt_fst.eventually_mem (H.isOpen.mem_nhds hu.1),
      continuousAt_snd.eventually_mem ((isOpen_setOf_strands x.1).mem_nhds hu.2.2.2)]
      with o h1 h2 h3 h4 using ⟨h2, h4, h1 h4, h3⟩
  have h (x y : D.Generator) : ∀ᶠ c in residual (Parameters a b), R x y c ⊆
      closure {v | v ∈ R x y c ∧ ∀ ζ ∈ verticalStrip 0 1,
        IsCleanAt z (fun ζ => Θ c (stripForm v (ζ.re, ζ.im))) ζ} := by
    refine eventually_subset_closure dense_setOf_finite (fun c u hu => hu.1) (fun c u hu => ?_)
      (fun c u hu => ?_) fun c hfin u hu => ?_
    · obtain ⟨v, hv, hvd⟩ := H.exists_tendsto_isDisc hp hp' hu.1 hu.2.1 hu.2.2.1
      refine ⟨v, hv, ?_⟩
      filter_upwards [hvd, (tendsto_id.prodMk_nhds hv).eventually (hR x y hu)] with c' h1 h2
        using h2 h1
    · obtain ⟨K, hKs, hK, h1⟩ := H.exists_isCompact_isCleanAt hΛ hφ ha hb hz hz' hu.1.1 hu.1.2.1.1
      filter_upwards [h1, H.eventually_isCleanAt_of_isCompact hu.1.1 hu.1.2.1 hK hKs
        fun ζ hζ => hu.2 ζ (hKs hζ)] with o h1 h2 h3
      refine ⟨h3, fun ζ hζ => ?_⟩
      by_cases hζK : ζ ∈ K
      · exact h2 h3.2.1 ζ hζK
      · exact h1 h3.2.1 ζ ⟨hζ, hζK⟩
    · exact ((H.frequently_isCleanAt hΛ hφ ha hb hDa hDb hp hp' hu.1 hfin hu.2.1 hu.2.2.1 hu.2.2.2
        hz hz').and_eventually (hR x y hu)).mono fun o ho => ⟨ho.2 ho.1.1, ho.1.2⟩
  filter_upwards [eventually_all.2 fun x => eventually_all.2 (h x),
    H.eventually_isRegularDisc hΛ hφ ha hb hDa hDb hp hp'] with c hc hreg hcU x y u hu hs
  obtain h0 | ⟨e, he⟩ := (points x.1).empty_or_exists_mem
  · have h0' : D.d = 0 := by rw [← card_points x.1, h0, Multiset.card_zero]
    refine subset_closure ⟨hu, fun ζ _ p hp => ?_⟩
    rw [Multiset.card_eq_zero.1 ((card_points _).trans h0')] at hp
    exact absurd hp (Multiset.notMem_zero p)
  · have hne : ∃ z z', u z ≠ u z' := by
      by_contra! hcon
      obtain ⟨q, -, hqe⟩ := hs e he
      rw [← hu.1.1 ⟨-Complex.I, by simp⟩ rfl] at he
      refine hqe ?_
      unfold stripForm diskExtension
      split_ifs <;> rwa [← hcon ⟨-Complex.I, by simp⟩]
    refine closure_mono ?_ (hc x y ⟨hcU, hu, hreg hcU x y u hu hne, hs⟩)
    exact fun v hv => ⟨hv.1.2.1, hv.2⟩

end FloerAnalysis.GenericCurves
