/-
Lemmas only: domains of classes with one boundary on a balanced diagram.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.DomainsGlue
import Canon.Lemmas.Sutured.CappedDiagram.ClassTransfer
import Canon.Lemmas.Sutured.FloerDataExists

/-!
# Domains of sums with spheres on a balanced diagram

No component of the surface of a balanced diagram is compact, and domains vanish outside compact
sets.  So disks with one boundary, whose domains differ by a function that is constant on each
component, have equal domains; in particular a sum with spheres keeps the domain.

## Main results

* `FarFloer.Sutured.eq_domain_of_eq_on_circle`: disks with one boundary have one domain.
* `FarFloer.Sutured.eq_domain_of_isSphereSum`: a sum with spheres keeps the domain.
-/

open scoped Manifold ContDiff Real Topology
open Set Metric Filter HeegaardFloer FloerAnalysis Sutured SymmetricProductSpace

noncomputable section

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [Nonempty D.Surface] {x y : D.SymProduct}

/-- Disks that agree on the boundary circle have equal domains. -/
theorem eq_domain_of_eq_on_circle {u u' : C(closedBall (0 : ℂ) 1, D.SymProduct)}
    (hu : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y u)
    (hu' : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y u')
    (heq : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → u' z = u z) {f g : D.Surface → ℤ}
    (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) (Quot.mk _ ⟨u, hu⟩) f)
    (hg : IsDomain (range ∘ D.lower) (range ∘ D.upper) (Quot.mk _ ⟨u', hu'⟩) g) :
    ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), g p = f p := by
  intro p hp
  have : T2Space D.Surface := D.t2Space_surface
  have ha := D.isCurveFamily_lower
  have hb := D.isCurveFamily_upper
  have hball : ∀ t : ℝ, Complex.exp (t * Complex.I) ∈ closedBall (0 : ℂ) 1 := fun t =>
    mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I t).le
  have hdisk : ∀ t : ℝ, diskExtension u' (Complex.exp (t * Complex.I)) =
      diskExtension u (Complex.exp (t * Complex.I)) := fun t => by
    rw [diskExtension, dif_pos (hball t), diskExtension, dif_pos (hball t)]
    exact heq _ (Complex.norm_exp_ofReal_mul_I t)
  obtain ⟨va, hva⟩ := exists_isBoundaryLift (u := u) (t₀ := -(π / 2)) (t₁ := π / 2) ha
    fun t ht => by
      rw [diskExtension, dif_pos (hball t)]
      refine hu.2.2.1 ⟨_, hball t⟩ (Complex.norm_exp_ofReal_mul_I t) ?_
      rw [Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonneg_of_mem_Icc ht
  obtain ⟨vb, hvb⟩ := exists_isBoundaryLift (u := u) (t₀ := π / 2) (t₁ := 3 * π / 2) hb
    fun t ht => by
      rw [diskExtension, dif_pos (hball t)]
      refine hu.2.2.2 ⟨_, hball t⟩ (Complex.norm_exp_ofReal_mul_I t) ?_
      rw [Complex.exp_ofReal_mul_I_re]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2])
  have hva' : IsBoundaryLift D.lower u' (-(π / 2)) (π / 2) va :=
    ⟨hva.1, fun t ht => (hva.2 t ht).trans (hdisk t).symm⟩
  have hvb' : IsBoundaryLift D.upper u' (π / 2) (3 * π / 2) vb :=
    ⟨hvb.1, fun t ht => (hvb.2 t ht).trans (hdisk t).symm⟩
  have hwf := fun w hwa hwb => hasWindingAt_of_isDomain hu hf (w := w) hwa hwb
  have hwg := fun w hwa hwb => hasWindingAt_of_isDomain hu' hg (w := w) hwa hwb
  choose c hc using exists_hasValueNear (f := g - f) ha hb D.transverse (fun q hq => by
      filter_upwards [hg.eventually_eq ha hb hq, hf.eventually_eq ha hb hq] with w h1 h2
      simp [h1, h2])
    (fun k θ hk => by
      simpa using (hasJump_lower ha hb hu' hva' hwg k θ hk).sub
        (hasJump_lower ha hb hu hva hwf k θ hk))
    (fun k θ hk => by
      simpa using (hasJump_upper ha hb hu' hvb' hwg k θ hk).sub
        (hasJump_upper ha hb hu hvb hwf k θ hk))
  have hlc : IsLocallyConstant c := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z
    filter_upwards [(hc z).1.eventually_nhds] with w hw
    obtain ⟨q, hq, hqo⟩ := mem_closure_iff_nhds.1 (hc w).2 _ (inter_mem hw (hc w).1)
    exact (hq.2 hqo).symm.trans (hq.1 hqo)
  -- far out on the component of `p` both domains vanish
  obtain ⟨L, hL, hLu⟩ := D.exists_compact_points u
  obtain ⟨L', hL', hLu'⟩ := D.exists_compact_points u'
  obtain ⟨q, hq, hqn⟩ := not_subset.1 fun h => D.not_isCompact_connectedComponent p
    ((((hL.union hL').union ((D.isCompact_iUnion_range ha).union
      (D.isCompact_iUnion_range hb))).of_isClosed_subset isClosed_connectedComponent h))
  have hqo : q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := fun h => hqn (Or.inr h)
  have hzero : g q - f q = 0 := by
    rw [← (hg q hqo 0).1 (Stab.hasClassMultiplicity_zero_of_notMem_points hu'
        fun z hz => hqn (Or.inl (Or.inr (hLu' z q hz)))),
      ← (hf q hqo 0).1 (Stab.hasClassMultiplicity_zero_of_notMem_points hu
        fun z hz => hqn (Or.inl (Or.inl (hLu z q hz)))), sub_zero]
  have h := hlc.apply_eq_of_isPreconnected isPreconnected_connectedComponent hq
    (mem_connectedComponent (x := p))
  rw [← (hc q).1.self_of_nhds hqo, ← (hc p).1.self_of_nhds hp, Pi.sub_apply, Pi.sub_apply,
    hzero] at h
  linarith

/-- A sum with spheres keeps the domain off the curves. -/
theorem eq_domain_of_isSphereSum [IsManifold 𝓘(ℝ, Fin D.size → ℂ) ∞ D.SymProduct]
    {J : EndomorphismPath 𝓘(ℝ, Fin D.size → ℂ) D.SymProduct}
    {φ φ' : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y}
    {r r' : StripRep D.size D.SymProduct} {n : ℕ}
    {N : ℝ × ℝ → (Fin D.size → ℂ) →L[ℝ] (Fin D.size → ℂ)} {p : Fin n → ℝ × ℝ}
    {v : Fin n → (Fin D.size → ℂ) →L[ℝ] ℂ} (hr : r.IsOver φ) (hr' : r'.IsOver φ')
    (hs : r.IsSphereSum J r' N p v) {f g : D.Surface → ℤ}
    (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f)
    (hg : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ' g) :
    ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), g q = f q := by
  obtain ⟨⟨u, hu, rfl, hru⟩, -⟩ := hr
  obtain ⟨⟨u', hu', rfl, hru'⟩, -⟩ := hr'
  simp only [Orientation.diskExtension_stripPoint_eq] at hru hru'
  obtain ⟨S₀, c₀, ρ, hsp, -, hout⟩ := hs.exists_sphere
  refine eq_domain_of_eq_on_circle hu hu' (fun w hw => ?_) hf hg
  by_cases hI : (w : ℂ) = Complex.I
  · rw [hu.2.1 w hI, hu'.2.1 w hI]
  by_cases hnI : (w : ℂ) = -Complex.I
  · rw [hu.1 w hnI, hu'.1 w hnI]
  set z := HeegaardFloer.stripInv (w : ℂ)
  have hmap : HeegaardFloer.stripMap z = (w : ℂ) := StripDisc.stripMap_stripInv hI hnI
  have hqs : (z.re, z.im) ∈ HeegaardFloer.strip :=
    ⟨StripDisc.re_stripInv_mem w.2, mem_univ _⟩
  have hfar : ρ ≤ StripRep.distFrom c₀ (z.re, z.im) := not_lt.1 fun h => by
    have h' := (hsp.2.1 _ h.le).1
    have h'' := HeegaardFloer.norm_stripMap_lt h'.1 h'.2
    rw [hmap, hw] at h''
    exact lt_irrefl _ h''
  have hval : ∀ e : C(closedBall (0 : ℂ) 1, D.SymProduct), stripForm e (z.re, z.im) = e w :=
    fun e => by rw [stripForm, Complex.re_add_im, hmap, diskExtension, dif_pos w.2]
  rw [← hval u, ← hval u', ← hru _ hqs, ← hru' _ hqs]
  exact (hout _ hqs hfar).1

end FarFloer.Sutured

end
