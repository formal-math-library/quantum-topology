/-
A regular disc persists, as one orbit, when the path of structures varies.
-/
import Canon.Lemmas.FloerAnalysis.CONT.PersistenceEquation
import Canon.Lemmas.FloerAnalysis.CONT.PersistenceOrbits
import Canon.Lemmas.FloerAnalysis.GLUA.LocalFunctional
import Canon.Lemmas.FloerAnalysis.SS.Straightening
import Canon.Lemmas.FloerAnalysis.TR.NearbySections
import Canon.Lemmas.FloerAnalysis.TR.ZeroDisc

/-!
# Persistence of a regular disc

Paths `J i` of almost complex structures tend to `J₀`, and `u` is a non-constant disc of `J₀` at
which the linearisation in a chart family is onto, with kernel of finite dimension.  Then near
`u` every `J i` has a disc, eventually.  If the kernel is a line, spanned by the translations,
then two discs of `J i` near `u` are translates of one another, eventually: the translates of a
disc near `u` meet the hyperplane of a functional that is not zero on the kernel, and there the
zero of the equation is unique.  The kernel is never zero, as the translates of `u` are discs of
`J₀`.

## Main results

* `FloerAnalysis.Persistence.exists_tendsto_sections`: sections of converging discs.
* `FloerAnalysis.Persistence.exists_tendsto_disc`: the persistent disc.
* `FloerAnalysis.Persistence.eventually_isTranslate_of_tendsto`: it is unique up to translation.
* `FloerAnalysis.Persistence.finrank_ker_ne_zero`: the kernel is not zero.
-/

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Metric Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis.Persistence

/-- A surjective map with kernel of finite dimension is the first component of an isomorphism
with the product of its target and a space of tuples. -/
theorem exists_finite_augmented_equiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (L : E →L[ℝ] F)
    [FiniteDimensional ℝ L.ker] (hL : Function.Surjective L) :
    ∃ e : E ≃L[ℝ] F × (Fin (Module.finrank ℝ L.ker) → ℝ), ∀ x, (e x).1 = L x := by
  obtain ⟨e, he, -⟩ := exists_kerProdEquiv L (LinearMap.range_eq_top.2 hL)
    (Submodule.ClosedComplemented.of_finiteDimensional _)
  exact ⟨e.trans ((ContinuousLinearEquiv.refl ℝ F).prodCongr (Module.finBasis ℝ L.ker).equivFunL),
    fun x => he x⟩

/-- A surjective map whose kernel is a line is completed to an isomorphism by one of a family of
functionals, if only zero in the kernel is annihilated by all of them. -/
theorem exists_equiv_of_finrank_ker_eq_one {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (L : E →L[ℝ] F)
    (hL : Function.Surjective L) (hdim : Module.finrank ℝ L.ker = 1) {κ : Type*}
    (ev : κ → E →L[ℝ] ℝ) (hev : ∀ x, (∀ i, ev i x = 0) → x = 0) :
    ∃ i, ∃ e : E ≃L[ℝ] F × ℝ, ∀ w, e w = (L w, ev i w) := by
  obtain ⟨k, hk, hspan⟩ := finrank_eq_one_iff'.1 hdim
  obtain ⟨i, hi⟩ : ∃ i, ev i (k : E) ≠ 0 := by
    by_contra! hcon
    exact hk (Subtype.ext (hev k hcon))
  exact ⟨i, GLUA.exists_augmented_equiv L hL (k := (k : E)) k.2 (fun w hw => by
    obtain ⟨c, hc⟩ := hspan ⟨w, LinearMap.mem_ker.2 hw⟩
    exact ⟨c, (congrArg Subtype.val hc).symm⟩) (ev i) hi⟩

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {ι : Type*} {l : Filter ι}
  {J : ι → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {J₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {u : C(closedBall (0 : ℂ) 1, X)} {ξ₀ : TR.StripSections d p}

/-- The section of a disc of `J₀` is a zero of its equation. -/
theorem equation_eq_zero (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hJ₀ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J₀)
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J₀ u) (hξ₀ : TR.IsSectionOf Φ ρ ξ₀ u) :
    equation Φ J₀ ξ₀ = 0 :=
  TR.stripMap_eq_zero_of_isSectionOf (J := fun _ : EuclideanSpace ℝ (Fin 0) => J₀) h hJ₀.1 hu hξ₀

/-- **Sections of converging discs.**  Discs of the `J i` that tend to `u`, smooth up to the
boundary and with exponential ends, have sections, which are zeros of the equations and tend to
that of `u` in the Sobolev norm. -/
theorem exists_tendsto_sections (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hJ : ∀ i, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (J i))
    (hJ₀ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J₀) (ht : Tendsto J l (𝓝 J₀))
    (hu : IsWhitneyDisk Tα Tβ x y u) (hξ₀ : TR.IsSectionOf Φ ρ ξ₀ u)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J₀ u)
    [FiniteDimensional ℝ (TR.linearisation Φ J₀ ξ₀).ker]
    (hrange : IsClosed (Set.range (TR.linearisation Φ J₀ ξ₀)))
    {v : ι → C(closedBall (0 : ℂ) 1, X)} (hv : Tendsto v l (𝓝 u))
    (hvd : ∀ᶠ i in l, IsWhitneyDisk Tα Tβ x y (v i) ∧
      IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) (J i) (v i) ∧
      IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) (v i) ∧
      HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) (v i) x y) :
    ∃ η : ι → TR.StripSections d p, Tendsto η l (𝓝 ξ₀) ∧
      ∀ᶠ i in l, TR.IsSectionOf Φ ρ (η i) (v i) ∧ equation Φ (J i) (η i) = 0 := by
  classical
  have hsec : ∀ᶠ i in l, ∃ ξ : TR.StripSections d p, TR.IsSectionOf Φ ρ ξ (v i) := by
    filter_upwards [hvd, hv.eventually (TR.eventually_exists_section h hp hp' hu hξ₀)] with i hi hs
    exact (hs hi.1 hi.2.2.1 hi.2.2.2).imp fun ξ hξ => hξ.1
  choose! η hη using fun i (hi : ∃ ξ : TR.StripSections d p, TR.IsSectionOf Φ ρ ξ (v i)) => hi
  have hz : ∀ᶠ i in l, equation Φ (J i) (η i) = 0 := by
    filter_upwards [hsec, hvd] with i hi hd
    exact equation_eq_zero h (hJ i) hd.2.1 (hη i hi)
  refine ⟨η, tendsto_of_stripMap_eq_zero hp hp' h hJ hJ₀ ht hξ₀.1
    (equation_eq_zero h hJ₀ hhol hξ₀) hrange (Metric.tendsto_nhds.2 fun ε hε => ?_) hz,
    (hsec.mono fun i hi => hη i hi).and hz⟩
  filter_upwards [hv.eventually
    (TR.eventually_norm_repBounded_sub_le h hp hp' hu hξ₀ (half_pos hε)), hsec] with i hi hs
  rw [dist_eq_norm]
  exact (hi _ (hη i hs)).trans_lt (half_lt_self hε)

/-- **The persistent disc.**  Where the linearisation at the section of `u` is onto with kernel of
finite dimension, the `J i` eventually have discs tending to `u`. -/
theorem exists_tendsto_disc (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ)
    (hJ : ∀ i, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (J i))
    (hJ₀ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J₀) (ht : Tendsto J l (𝓝 J₀))
    (hu : IsWhitneyDisk Tα Tβ x y u) (hξ₀ : TR.IsSectionOf Φ ρ ξ₀ u)
    (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J₀ u)
    [FiniteDimensional ℝ (TR.linearisation Φ J₀ ξ₀).ker]
    (hsurj : Function.Surjective (TR.linearisation Φ J₀ ξ₀)) :
    ∃ v : ι → C(closedBall (0 : ℂ) 1, X), Tendsto v l (𝓝 u) ∧
      ∀ᶠ i in l, IsWhitneyDisk Tα Tβ x y (v i) ∧
        IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) (J i) (v i) := by
  classical
  have := completeSpace_stripBoundarySpace (V := Fin d → ℂ) hp hp'
    (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d)
  obtain ⟨e, he⟩ := exists_finite_augmented_equiv (TR.linearisation Φ J₀ ξ₀) hsurj
  obtain ⟨δ, -, η, hη, hev⟩ := exists_persistent_zero hp hp' h hJ hJ₀ ht hξ₀.1
    (equation_eq_zero h hJ₀ hhol hξ₀) e he
  have hlim : Tendsto (fun i => TR.repBounded hp hp' (η i)) l (𝓝 (TR.repBounded hp hp' ξ₀)) :=
    ((TR.repBounded hp hp').continuous.tendsto ξ₀).comp hη
  obtain ⟨r, hr, hle⟩ := hξ₀.1
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hle 0)
  have hdisc : ∀ᶠ i in l, ∃ v : C(closedBall (0 : ℂ) 1, X), IsWhitneyDisk Tα Tβ x y v ∧
      IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) (J i) v ∧ TR.IsSectionOf Φ ρ (η i) v := by
    filter_upwards [hev, hlim.eventually (Metric.ball_mem_nhds _
      (show 0 < (ρ - r) / 2 by linarith))] with i hi hi'
    have hb : ∀ q ∈ strip, ‖CR.rep (η i) q‖ ≤ (ρ + r) / 2 := fun q hq => by
      have h₁ := (BoundedContinuousFunction.dist_coe_le_dist (⟨q, hq⟩ : strip)).trans_lt hi'
      rw [TR.repBounded_apply, TR.repBounded_apply, dist_eq_norm] at h₁
      have h₂ := norm_le_norm_add_norm_sub' (CR.rep (η i) q) (CR.rep ξ₀ q)
      linarith [hle q]
    refine TR.exists_disc_of_stripMap_eq_zero (J := fun _ : EuclideanSpace ℝ (Fin 0) => J i)
      hp hp' h (hJ i) hx hy ⟨(ρ + r) / 2, by linarith, fun q => ?_⟩ hi.1
    by_cases hq : q ∈ strip
    · exact hb q hq
    · rw [CR.rep_of_notMem (η i) hq, norm_zero]
      linarith
  have : Nonempty C(closedBall (0 : ℂ) 1, X) := ⟨u⟩
  choose! v hv using fun i (hi : ∃ v : C(closedBall (0 : ℂ) 1, X), IsWhitneyDisk Tα Tβ x y v ∧
      IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) (J i) v ∧ TR.IsSectionOf Φ ρ (η i) v) => hi
  exact ⟨v, TR.tendsto_of_tendsto_repBounded h hp hp' hu hξ₀
    (hdisc.mono fun i hi => ⟨(hv i hi).1, (hv i hi).2.2⟩) hlim,
    hdisc.mono fun i hi => ⟨(hv i hi).1, (hv i hi).2.1⟩⟩

variable {φ : WhitneyClass Tα Tβ x y}

/-- The translates by small numbers of discs of the class near `u` have sections near that of
`u`, which are zeros. -/
theorem exists_translate_sections (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hJ : ∀ i, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (J i))
    (hJ₀ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J₀) (ht : Tendsto J l (𝓝 J₀))
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J₀ Tα Tβ x y φ) (hξ₀ : TR.IsSectionOf Φ ρ ξ₀ u)
    [FiniteDimensional ℝ (TR.linearisation Φ J₀ ξ₀).ker]
    (hrange : IsClosed (Set.range (TR.linearisation Φ J₀ ξ₀)))
    {v : ι → C(closedBall (0 : ℂ) 1, X)} (hv : Tendsto v l (𝓝 u))
    (hvd : ∀ᶠ i in l, v i ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) (J i) Tα Tβ x y φ)
    (hsm : ∀ᶠ i in l, ∀ w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) (J i) Tα Tβ x y φ,
      IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) w ∧ HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) w x y)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ a > 0, ∀ᶠ i in l, ∀ τ ∈ Icc (-a) a, ∃ ζ : TR.StripSections d p,
      ζ ∈ closedBall ξ₀ δ ∧ TR.IsSectionOf Φ ρ ζ (translate τ (v i)) ∧
        equation Φ (J i) ζ = 0 := by
  have hlim : Tendsto (fun a : ι × ℝ => translate a.2 (v a.1)) (l ×ˢ 𝓝 0) (𝓝 u) := by
    have h1 := tendsto_translate (hv.comp (tendsto_fst (f := l) (g := 𝓝 (0 : ℝ)))) tendsto_snd
    rwa [translate_eq_comp_diskShift, diskShift_zero, ContinuousMap.comp_id] at h1
  obtain ⟨η, hη, hev⟩ := exists_tendsto_sections hp hp' h (fun a : ι × ℝ => hJ a.1) hJ₀
    (ht.comp tendsto_fst) hu.2.choose hξ₀ hu.2.choose_spec.2 hrange hlim (by
      filter_upwards [tendsto_fst.eventually hvd, tendsto_fst.eventually hsm] with a ha hs
      obtain ⟨-, hw, -, hh⟩ := translate_mem_moduliSpace ha a.2
      exact ⟨hw, hh, hs _ (translate_mem_moduliSpace ha a.2)⟩)
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1
    ((hη.eventually (closedBall_mem_nhds ξ₀ hδ)).and hev)
  obtain ⟨a, ha, haQ⟩ := Metric.eventually_nhds_iff.1 hQ
  refine ⟨a / 2, half_pos ha, hP.mono fun i hi τ hτ => ?_⟩
  have hτ' : |τ| ≤ a / 2 := abs_le.2 hτ
  obtain ⟨h₁, h₂, h₃⟩ := hPQ hi (haQ (y := τ) (by rw [Real.dist_eq, sub_zero]; linarith))
  exact ⟨_, h₁, h₂, h₃⟩

/-- A kernel element of the equation is zero when its values vanish on the strip. -/
theorem eq_zero_of_forall_rep_eq_zero (hp : 2 < p) (hp' : p ≠ ⊤) {ξ : TR.StripSections d p}
    (hξ : ∀ q ∈ strip, CR.rep ξ q = 0) : ξ = 0 := by
  obtain ⟨Jt, hinj, hJt⟩ := TR.exists_stripJets (d := d) hp hp'
  refine hinj ((Lp.ext ?_).trans (map_zero Jt.val).symm)
  filter_upwards [hJt ξ, CR.rep_ae_eq ξ, Lp.coeFn_zero (Fin d → ℂ) p (volume.restrict strip),
    (ae_restrict_mem CR.measurableSet_strip : ∀ᵐ q ∂volume.restrict strip, q ∈ strip)]
    with q h₁ h₂ h₃ hq
  rw [h₁.1, h₂, hξ q hq, h₃, Pi.zero_apply]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The value at a point of the strip of a section is the coordinate of its disc there. -/
theorem rep_eq_inverse_apply (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    {w : C(closedBall (0 : ℂ) 1, X)} {ζ : TR.StripSections d p} (hζ : TR.IsSectionOf Φ ρ ζ w)
    {q : ℝ × ℝ} (hq : q ∈ strip) :
    (q, w (GLUB.stripPointIn ⟨q.1, hq.1⟩ q.2)) ∈ W ∧
      Ψ (q, w (GLUB.stripPointIn ⟨q.1, hq.1⟩ q.2)) = CR.rep ζ q := by
  rw [GLUB.apply_stripPointIn]
  exact hζ.eq_inverse h hq

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The linearisation with a kernel that is a line is completed to an isomorphism by a coordinate
of discs: a functional of their values in the chart at one point, which is continuous at every
disc with a section. -/
theorem exists_augmented_coordinate (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hsurj : Function.Surjective (TR.linearisation Φ J₀ ξ₀))
    (hdim : Module.finrank ℝ (TR.linearisation Φ J₀ ξ₀).ker = 1) :
    ∃ (e : TR.StripSections d p ≃L[ℝ] Lp (Fin d → ℂ) p (volume.restrict strip) × ℝ)
      (f : C(closedBall (0 : ℂ) 1, X) → ℝ),
      (∀ ζ, (e ζ).1 = TR.linearisation Φ J₀ ξ₀ ζ) ∧
      ∀ (w : C(closedBall (0 : ℂ) 1, X)) (ζ : TR.StripSections d p),
        TR.IsSectionOf Φ ρ ζ w → (e ζ).2 = f w ∧ ContinuousAt f w := by
  have := completeSpace_stripBoundarySpace (V := Fin d → ℂ) hp hp'
    (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d)
  obtain ⟨⟨⟨q, hq⟩, g⟩, e, he⟩ := exists_equiv_of_finrank_ker_eq_one (TR.linearisation Φ J₀ ξ₀)
    hsurj hdim (fun i : strip × ((Fin d → ℂ) →L[ℝ] ℝ) =>
      i.2.comp ((BoundedContinuousFunction.evalCLM ℝ i.1).comp (TR.repBounded hp hp')))
    fun ξ hξ => eq_zero_of_forall_rep_eq_zero hp hp' fun q hq => by
      by_contra hne
      obtain ⟨g, hg⟩ := SeparatingDual.exists_ne_zero (R := ℝ) hne
      exact hg (hξ (⟨q, hq⟩, g))
  refine ⟨e, fun w => g (Ψ (q, w (GLUB.stripPointIn ⟨q.1, hq.1⟩ q.2))), fun ζ => by rw [he],
    fun w ζ hζ => ⟨?_, ?_⟩⟩
  · rw [he]
    exact congrArg g (rep_eq_inverse_apply h hζ hq).2.symm
  · exact g.continuous.continuousAt.comp ((h.contMDiffOn_inverse.continuousOn.continuousAt
      (h.isOpen_target.mem_nhds (rep_eq_inverse_apply h hζ hq).1)).comp_of_eq
        (continuous_const.prodMk (continuous_eval_const _)).continuousAt rfl)

/-- The coordinate is injective along small translates of the disc. -/
theorem exists_injOn_coordinate [T2Space X] (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hJ₀ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J₀)
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J₀ Tα Tβ x y φ) (hne : ∃ z z', u z ≠ u z')
    (hξ₀ : TR.IsSectionOf Φ ρ ξ₀ u)
    [FiniteDimensional ℝ (TR.linearisation Φ J₀ ξ₀).ker]
    (hrange : IsClosed (Set.range (TR.linearisation Φ J₀ ξ₀)))
    (hsm₀ : ∀ w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J₀ Tα Tβ x y φ,
      IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) w ∧ HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) w x y)
    {e : TR.StripSections d p ≃L[ℝ] Lp (Fin d → ℂ) p (volume.restrict strip) × ℝ}
    {f : C(closedBall (0 : ℂ) 1, X) → ℝ} (he : ∀ ζ, (e ζ).1 = TR.linearisation Φ J₀ ξ₀ ζ)
    (hf : ∀ (w : C(closedBall (0 : ℂ) 1, X)) (ζ : TR.StripSections d p),
      TR.IsSectionOf Φ ρ ζ w → (e ζ).2 = f w ∧ ContinuousAt f w) :
    ∃ a > 0, InjOn (fun τ => f (translate τ u)) (Icc (-a) a) ∧
      ∀ τ ∈ Icc (-a) a, ContinuousAt f (translate τ u) := by
  obtain ⟨-, hW, -, hhol⟩ := id hu
  obtain ⟨δ, hδ, η, -, hev⟩ := exists_persistent_zero (ι := Unit) (l := pure ())
    (J := fun _ => J₀) hp hp' h (fun _ => hJ₀) hJ₀ tendsto_const_nhds hξ₀.1
    (equation_eq_zero h hJ₀ hhol hξ₀) e he
  obtain ⟨-, -, hinj⟩ := eventually_pure.1 hev
  obtain ⟨a, ha, hsec⟩ := exists_translate_sections (ι := Unit) (l := pure ())
    (J := fun _ => J₀) hp hp' h (fun _ => hJ₀) hJ₀ tendsto_const_nhds hu hξ₀ hrange
    (v := fun _ => u) tendsto_const_nhds (eventually_pure.2 hu) (eventually_pure.2 hsm₀) hδ
  rw [eventually_pure] at hsec
  refine ⟨a, ha, fun τ hτ σ hσ hτσ => ?_, fun τ hτ => ?_⟩
  · obtain ⟨ζ, hζb, hζs, hζz⟩ := hsec τ hτ
    obtain ⟨ζ', hζb', hζs', hζz'⟩ := hsec σ hσ
    have hζζ : ζ = ζ' := hinj hζb hζb' (Prod.ext (hζz.trans hζz'.symm)
      ((hf _ _ hζs).1.trans (hτσ.trans (hf _ _ hζs').1.symm)))
    have heq : translate τ u = translate σ u :=
      TR.IsSectionOf.disc_unique (translate_mem_moduliSpace hu τ).2.choose
        (translate_mem_moduliSpace hu σ).2.choose hζs (hζζ ▸ hζs')
    refine sub_eq_zero.1 (translate_free hne ?_)
    simp only [translate_eq_comp_diskShift] at heq ⊢
    rw [sub_eq_add_neg, diskShift_add, ← ContinuousMap.comp_assoc, heq, ContinuousMap.comp_assoc,
      ← diskShift_add, add_neg_cancel, diskShift_zero, ContinuousMap.comp_id]
  · obtain ⟨ζ, -, hζs, -⟩ := hsec τ hτ
    exact (hf _ _ hζs).2

/-- **Uniqueness up to translation.**  If the kernel at a non-constant disc is a line, discs of
the class for the `J i` near it are eventually translates of one another. -/
theorem eventually_isTranslate_of_tendsto [T2Space X] (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hJ : ∀ i, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (J i))
    (hJ₀ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J₀) (ht : Tendsto J l (𝓝 J₀))
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J₀ Tα Tβ x y φ) (hne : ∃ z z', u z ≠ u z')
    (hξ₀ : TR.IsSectionOf Φ ρ ξ₀ u)
    (hsurj : Function.Surjective (TR.linearisation Φ J₀ ξ₀))
    (hdim : Module.finrank ℝ (TR.linearisation Φ J₀ ξ₀).ker = 1)
    (hsm₀ : ∀ w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J₀ Tα Tβ x y φ,
      IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) w ∧ HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) w x y)
    (hsm : ∀ᶠ i in l, ∀ w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) (J i) Tα Tβ x y φ,
      IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) w ∧ HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) w x y)
    {v v' : ι → C(closedBall (0 : ℂ) 1, X)} (hv : Tendsto v l (𝓝 u)) (hv' : Tendsto v' l (𝓝 u))
    (hvd : ∀ᶠ i in l, v i ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) (J i) Tα Tβ x y φ)
    (hvd' : ∀ᶠ i in l, v' i ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) (J i) Tα Tβ x y φ) :
    ∀ᶠ i in l, IsTranslate (v i) (v' i) := by
  have : FiniteDimensional ℝ (TR.linearisation Φ J₀ ξ₀).ker :=
    Module.finite_of_finrank_eq_succ hdim
  have hrange : IsClosed (Set.range (TR.linearisation Φ J₀ ξ₀)) :=
    hsurj.range_eq ▸ isClosed_univ
  obtain ⟨e, f, he, hf⟩ := exists_augmented_coordinate hp hp' h hsurj hdim
  obtain ⟨a₀, ha₀, hinj, hcont⟩ := exists_injOn_coordinate hp hp' h hJ₀ hu hne hξ₀ hrange hsm₀
    he hf
  obtain ⟨δ, hδ, η, -, hev⟩ := exists_persistent_zero hp hp' h hJ hJ₀ ht hξ₀.1
    (equation_eq_zero h hJ₀ hu.2.choose_spec.2 hξ₀) e he
  obtain ⟨a₁, ha₁, hs₁⟩ := exists_translate_sections hp hp' h hJ hJ₀ ht hu hξ₀ hrange hv hvd
    hsm hδ
  obtain ⟨a₂, ha₂, hs₂⟩ := exists_translate_sections hp hp' h hJ hJ₀ ht hu hξ₀ hrange hv' hvd'
    hsm hδ
  obtain ⟨a, ha, h₀, h₁, h₂⟩ : ∃ a > 0, a ≤ a₀ ∧ a ≤ a₁ ∧ a ≤ a₂ :=
    ⟨min a₀ (min a₁ a₂), lt_min ha₀ (lt_min ha₁ ha₂), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hroot : ∀ {w : ι → C(closedBall (0 : ℂ) 1, X)} {b : ℝ}, a ≤ b → Tendsto w l (𝓝 u) →
      (∀ᶠ i in l, ∀ τ ∈ Icc (-b) b, ∃ ζ : TR.StripSections d p, ζ ∈ closedBall ξ₀ δ ∧
        TR.IsSectionOf Φ ρ ζ (translate τ (w i)) ∧ equation Φ (J i) ζ = 0) →
      ∀ᶠ i in l, ∃ τ, ∃ ζ : TR.StripSections d p, ζ ∈ closedBall ξ₀ δ ∧
        TR.IsSectionOf Φ ρ ζ (translate τ (w i)) ∧ equation Φ (J i) ζ = 0 ∧ (e ζ).2 = f u := by
    intro w b hb hw hs
    have hI : ∀ {b}, a ≤ b → Icc (-a) a ⊆ Icc (-b) b := fun hb =>
      Icc_subset_Icc (neg_le_neg hb) hb
    filter_upwards [eventually_exists_translate_eq ha (hinj.mono (hI h₀))
      (fun τ hτ => hcont τ (hI h₀ hτ)) hw (hs.mono fun i hi τ hτ =>
        let ⟨_, _, hζ, _⟩ := hi τ (hI hb hτ)
        (hf _ _ hζ).2), hs] with i ⟨τ, hτ, hτf⟩ hi'
    obtain ⟨ζ, hζb, hζs, hζz⟩ := hi' τ (hI hb hτ)
    exact ⟨τ, ζ, hζb, hζs, hζz, (hf _ _ hζs).1.trans hτf⟩
  filter_upwards [hroot h₁ hv hs₁, hroot h₂ hv' hs₂, hev, hvd, hvd']
    with i ⟨τ, ζ, hζb, hζs, hζz, hζe⟩ ⟨σ, ζ', hζb', hζs', hζz', hζe'⟩ hi hd hd'
  have hζζ : ζ = ζ' := hi.2.2 hζb hζb'
    (Prod.ext (hζz.trans hζz'.symm) (hζe.trans hζe'.symm))
  have heq : translate τ (v i) = translate σ (v' i) :=
    TR.IsSectionOf.disc_unique (translate_mem_moduliSpace hd τ).2.choose
      (translate_mem_moduliSpace hd' σ).2.choose hζs (hζζ ▸ hζs')
  exact (GLUB.isTranslate_translate τ (v i)).trans
    (heq ▸ (GLUB.isTranslate_translate σ (v' i)).symm)

/-- **The kernel is not zero** at a non-constant disc whose translates are smooth up to the
boundary with exponential ends. -/
theorem finrank_ker_ne_zero [T2Space X] (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hJ₀ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J₀)
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J₀ Tα Tβ x y φ) (hne : ∃ z z', u z ≠ u z')
    (hξ₀ : TR.IsSectionOf Φ ρ ξ₀ u)
    (hsurj : Function.Surjective (TR.linearisation Φ J₀ ξ₀))
    [FiniteDimensional ℝ (TR.linearisation Φ J₀ ξ₀).ker]
    (hsm₀ : ∀ w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J₀ Tα Tβ x y φ,
      IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) w ∧ HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) w x y) :
    Module.finrank ℝ (TR.linearisation Φ J₀ ξ₀).ker ≠ 0 := by
  intro hdim
  have := completeSpace_stripBoundarySpace (V := Fin d → ℂ) hp hp'
    (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d)
  obtain ⟨-, hW, -, hhol⟩ := id hu
  obtain ⟨e, he⟩ := exists_finite_augmented_equiv (TR.linearisation Φ J₀ ξ₀) hsurj
  obtain ⟨δ, hδ, η, -, hev⟩ := exists_persistent_zero (ι := Unit) (l := pure ())
    (J := fun _ => J₀) hp hp' h (fun _ => hJ₀) hJ₀ tendsto_const_nhds hξ₀.1
    (equation_eq_zero h hJ₀ hhol hξ₀) e he
  obtain ⟨-, -, hinj⟩ := eventually_pure.1 hev
  obtain ⟨a, ha, hsec⟩ := exists_translate_sections (ι := Unit) (l := pure ())
    (J := fun _ => J₀) hp hp' h (fun _ => hJ₀) hJ₀ tendsto_const_nhds hu hξ₀
    (hsurj.range_eq ▸ isClosed_univ) (v := fun _ => u) tendsto_const_nhds
    (eventually_pure.2 hu) (eventually_pure.2 hsm₀) hδ
  obtain ⟨ζ, hζb, hζs, hζz⟩ := eventually_pure.1 hsec a (right_mem_Icc.2 (by linarith))
  have hζ : ζ = ξ₀ := hinj hζb (mem_closedBall_self hδ.le)
    (Prod.ext (hζz.trans (equation_eq_zero h hJ₀ hhol hξ₀).symm)
      (funext fun i => (Fin.cast hdim i).elim0))
  exact ha.ne' (translate_free hne (TR.IsSectionOf.disc_unique
    (translate_mem_moduliSpace hu a).2.choose hW (hζ ▸ hζs) hξ₀))

end FloerAnalysis.Persistence
