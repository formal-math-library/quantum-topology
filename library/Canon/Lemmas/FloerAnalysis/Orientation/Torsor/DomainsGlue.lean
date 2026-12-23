/-
Domains of glued strips and of sums with spheres.
-/
import Canon.HeegaardFloer.Holomorphic.Orientation
import Canon.Lemmas.FloerAnalysis.CLS.ClassFromDomain
import Canon.Lemmas.FloerAnalysis.GLUB.StripJuxtapose

/-!
# Classes of glued representatives and of sums with spheres

Representatives that are static beyond a time stand still at their generators there, so the
gluing at a later time is a concatenation of strips: its class is the juxtaposition of the two
classes and its domain the sum of the two domains.  A sum with a sphere changes a strip only
inside a disc in the interior.  Two Whitney disks with the same boundary have the same boundary
angles, so their domains have the same jumps and differ by one constant off the curves.

## Main results

* `FloerAnalysis.Orientation.eq_juxtapose_of_isOver_glue`: the class of a glued representative.
* `FloerAnalysis.Orientation.isDomain_add_of_isOver_glue`: its domain.
* `FloerAnalysis.Orientation.exists_eq_add_const_of_eq_on_circle`: disks with one boundary.
* `FloerAnalysis.Orientation.exists_eq_add_const_of_isSphereSum`: the domains of a sum with a
  sphere.
-/

open scoped Manifold ContDiff Real Topology
open Set Metric Filter HeegaardFloer

noncomputable section

namespace FloerAnalysis.Orientation

/-- The point of the disk with strip coordinates `p` is the one of the strip form. -/
theorem diskExtension_stripPoint_eq {X : Type*} [TopologicalSpace X]
    (u : C(closedBall (0 : ℂ) 1, X)) (p : ℝ × ℝ) :
    diskExtension u (stripPoint p) = stripForm u p := by
  rw [stripForm, HeegaardFloer.stripPoint, HeegaardFloer.stripMap]
  ring_nf

section Static

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace (Fin d → ℂ) X]
  {Tα Tβ : Set X} {x y : X}

omit [ChartedSpace (Fin d → ℂ) X] in
/-- From the time `|R|` on a representative that is static beyond `R` stands at the end of its
disk. -/
theorem stripForm_eq_of_le {r : StripRep d X} {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsWhitneyDisk Tα Tβ x y u) (hr : ∀ p ∈ strip, r.map p = stripForm u p) {R : ℝ}
    (hst : r.IsStaticBeyond R) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : |R| ≤ t) :
    stripForm u (s, t) = y := by
  have h : Tendsto (fun t' : ℝ => ((s, t') : ℝ × ℝ)) atTop GLUB.stripTop := by
    rw [GLUB.stripTop, tendsto_inf, tendsto_comap_iff, tendsto_principal]
    exact ⟨tendsto_id, Eventually.of_forall fun _ => ⟨hs, mem_univ _⟩⟩
  refine tendsto_nhds_unique ?_ ((GLUB.tendsto_stripForm_atTop hu).comp h)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop t] with t' ht'
  have h0 : 0 ≤ t := (abs_nonneg R).trans ht
  rw [Function.comp_apply, ← hr _ ⟨hs, mem_univ _⟩, ← hr _ ⟨hs, mem_univ _⟩]
  exact (hst s t t' (mul_nonneg h0 (h0.trans ht'))
    ((le_abs_self R).trans (ht.trans (le_abs_self t)))
    ((le_abs_self R).trans ((ht.trans ht').trans (le_abs_self t')))).1

omit [ChartedSpace (Fin d → ℂ) X] in
/-- Up to the time `-|R|` it stands at the beginning of its disk. -/
theorem stripForm_eq_of_le_neg {r : StripRep d X} {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsWhitneyDisk Tα Tβ x y u) (hr : ∀ p ∈ strip, r.map p = stripForm u p) {R : ℝ}
    (hst : r.IsStaticBeyond R) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ≤ -|R|) :
    stripForm u (s, t) = x := by
  have h : Tendsto (fun t' : ℝ => ((s, t') : ℝ × ℝ)) atBot GLUB.stripBot := by
    rw [GLUB.stripBot, tendsto_inf, tendsto_comap_iff, tendsto_principal]
    exact ⟨tendsto_id, Eventually.of_forall fun _ => ⟨hs, mem_univ _⟩⟩
  refine tendsto_nhds_unique ?_ ((GLUB.tendsto_stripForm_atBot hu).comp h)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot t] with t' ht'
  have h0 : t ≤ 0 := ht.trans (neg_nonpos.2 (abs_nonneg R))
  rw [Function.comp_apply, ← hr _ ⟨hs, mem_univ _⟩, ← hr _ ⟨hs, mem_univ _⟩]
  exact (hst s t t' (mul_nonneg_of_nonpos_of_nonpos h0 (ht'.trans h0))
    ((le_abs_self R).trans ((le_neg.1 ht).trans (neg_le_abs t)))
    ((le_abs_self R).trans ((le_neg.1 (ht'.trans ht)).trans (neg_le_abs t')))).1

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {z : X}

/-- Representatives static beyond `R`, glued at a time `T ≥ |R|`, lie over the juxtaposition of
their classes. -/
theorem eq_juxtapose_of_isOver_glue (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) (hz : z ∈ Tα ∩ Tβ)
    {φ : WhitneyClass Tα Tβ x y} {φ' : WhitneyClass Tα Tβ y z} {ψ : WhitneyClass Tα Tβ x z}
    {r r' : StripRep d X} {R T : ℝ} (hr : r.IsOver φ) (hr' : r'.IsOver φ')
    (hst : r.IsStaticBeyond R) (hst' : r'.IsStaticBeyond R) (hT : |R| ≤ T)
    (hψ : (r.glue r' T).IsOver ψ) : ψ = juxtapose φ φ' := by
  obtain ⟨⟨u, hu, rfl, hru⟩, -⟩ := hr
  obtain ⟨⟨v, hv, rfl, hrv⟩, -⟩ := hr'
  obtain ⟨⟨w, hw, rfl, hrw⟩, -⟩ := hψ
  simp only [diskExtension_stripPoint_eq] at hru hrv hrw
  refine GLUB.mk_eq_juxtapose_of_concat (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) (w := ⟨w, hw⟩) hx hy hz
    (T₁ := T) (T₂ := T) (fun s hs t ht => stripForm_eq_of_le hu hru hst hs (hT.trans ht))
    (fun s hs t ht => stripForm_eq_of_le_neg hv hrv hst' hs (ht.trans (neg_le_neg hT)))
    fun p hp => ?_
  have hp' : ∀ c : ℝ, ((p.1, c) : ℝ × ℝ) ∈ strip := fun c => ⟨hp.1, mem_univ _⟩
  rw [← hrw p hp]
  show (if p.2 ≤ 0 then r.map (p.1, p.2 + T) else r'.map (p.1, p.2 - T)) = _
  rw [GLUB.stripConcat, hru _ (hp' _), hrv _ (hp' _)]

end Static

section Domains

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Circle → S} {x y : SymmetricProductSpace S d}

/-- Whitney disks that agree on the boundary circle have domains that differ by one constant off
the curves. -/
theorem exists_eq_add_const_of_eq_on_circle [PreconnectedSpace S]
    (ha : CurveFamily.IsCurveFamily a) (hb : CurveFamily.IsCurveFamily b)
    (hab : CurveFamily.Crosses a b) {u u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (hu' : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u')
    (heq : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → u' z = u z) {f g : S → ℤ}
    (hf : IsDomain (range ∘ a) (range ∘ b) (Quot.mk _ ⟨u, hu⟩) f)
    (hg : IsDomain (range ∘ a) (range ∘ b) (Quot.mk _ ⟨u', hu'⟩) g) :
    ∃ c : ℤ, ∀ p ∈ offCurves (range ∘ a) (range ∘ b), g p = f p + c := by
  rcases (offCurves (range ∘ a) (range ∘ b)).eq_empty_or_nonempty with he | ⟨o, ho⟩
  · exact ⟨0, fun p hp => absurd hp (by rw [he]; exact notMem_empty p)⟩
  refine ⟨g o - f o, fun p hp => ?_⟩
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
  have hva' : IsBoundaryLift a u' (-(π / 2)) (π / 2) va :=
    ⟨hva.1, fun t ht => (hva.2 t ht).trans (hdisk t).symm⟩
  have hvb' : IsBoundaryLift b u' (π / 2) (3 * π / 2) vb :=
    ⟨hvb.1, fun t ht => (hvb.2 t ht).trans (hdisk t).symm⟩
  have hwf := fun w hwa hwb => hasWindingAt_of_isDomain hu hf (w := w) hwa hwb
  have hwg := fun w hwa hwb => hasWindingAt_of_isDomain hu' hg (w := w) hwa hwb
  have h := eq_of_forall_hasJump_zero (f := g - f) ha hb hab (fun q hq => by
      filter_upwards [hg.eventually_eq ha hb hq, hf.eventually_eq ha hb hq] with w h1 h2
      simp [h1, h2])
    (fun k θ hk => by
      simpa using (hasJump_lower ha hb hu' hva' hwg k θ hk).sub
        (hasJump_lower ha hb hu hva hwf k θ hk))
    (fun k θ hk => by
      simpa using (hasJump_upper ha hb hu' hvb' hwg k θ hk).sub
        (hasJump_upper ha hb hu hvb hwf k θ hk)) hp ho
  simp only [Pi.sub_apply] at h
  linarith

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d)] {z : SymmetricProductSpace S d}

/-- The domain of a representative glued at a time `T ≥ |R|` from two that are static beyond `R`
is the sum of the two domains. -/
theorem isDomain_add_of_isOver_glue [T2Space (SymmetricProductSpace S d)] {a b : Fin d → Set S} (hx : x ∈ torus a ∩ torus b)
    (hy : y ∈ torus a ∩ torus b) (hz : z ∈ torus a ∩ torus b)
    {φ : WhitneyClass (torus a) (torus b) x y} {φ' : WhitneyClass (torus a) (torus b) y z}
    {ψ : WhitneyClass (torus a) (torus b) x z}
    {r r' : StripRep d (SymmetricProductSpace S d)} {R T : ℝ} (hr : r.IsOver φ)
    (hr' : r'.IsOver φ') (hst : r.IsStaticBeyond R) (hst' : r'.IsStaticBeyond R) (hT : |R| ≤ T)
    (hψ : (r.glue r' T).IsOver ψ) {f g : S → ℤ} (hf : IsDomain a b φ f)
    (hg : IsDomain a b φ' g) : IsDomain a b ψ (f + g) := by
  rw [eq_juxtapose_of_isOver_glue hx hy hz hr hr' hst hst' hT hψ]
  exact isDomain_juxtapose hx hy hz hf hg

/-- A sum with spheres changes the domain by one constant off the curves. -/
theorem exists_eq_add_const_of_isSphereSum [PreconnectedSpace S]
    (ha : CurveFamily.IsCurveFamily a) (hb : CurveFamily.IsCurveFamily b)
    (hab : CurveFamily.Crosses a b)
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {φ φ' : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y}
    {r r' : StripRep d (SymmetricProductSpace S d)} {n : ℕ}
    {M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {p : Fin n → ℝ × ℝ}
    {v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ} (hr : r.IsOver φ) (hr' : r'.IsOver φ')
    (hs : r.IsSphereSum J r' M p v) {f g : S → ℤ}
    (hf : IsDomain (range ∘ a) (range ∘ b) φ f) (hg : IsDomain (range ∘ a) (range ∘ b) φ' g) :
    ∃ c : ℤ, ∀ q ∈ offCurves (range ∘ a) (range ∘ b), g q = f q + c := by
  obtain ⟨⟨u, hu, rfl, hru⟩, -⟩ := hr
  obtain ⟨⟨u', hu', rfl, hru'⟩, -⟩ := hr'
  simp only [diskExtension_stripPoint_eq] at hru hru'
  obtain ⟨S₀, c₀, ρ, hsp, -, hout⟩ := hs.exists_sphere
  refine exists_eq_add_const_of_eq_on_circle ha hb hab hu hu' (fun w hw => ?_) hf hg
  by_cases hI : (w : ℂ) = Complex.I
  · rw [hu.2.1 w hI, hu'.2.1 w hI]
  by_cases hnI : (w : ℂ) = -Complex.I
  · rw [hu.1 w hnI, hu'.1 w hnI]
  have hre := StripDisc.re_stripInv_mem w.2
  have hmap : HeegaardFloer.stripMap (HeegaardFloer.stripInv (w : ℂ)) = (w : ℂ) :=
    StripDisc.stripMap_stripInv hI hnI
  set q : ℝ × ℝ := ((HeegaardFloer.stripInv (w : ℂ)).re, (HeegaardFloer.stripInv (w : ℂ)).im)
    with hq
  have hqs : q ∈ strip := ⟨hre, mem_univ _⟩
  have hedge : q.1 ∉ Ioo (0 : ℝ) 1 := fun h => by
    have h' := HeegaardFloer.norm_stripMap_lt h.1 h.2
    rw [hmap, hw] at h'
    exact lt_irrefl _ h'
  have hfar : ρ ≤ StripRep.distFrom c₀ q := not_lt.1 fun h => hedge (hsp.2.1 q h.le).1
  have hval : ∀ e : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d), stripForm e q = e w :=
    fun e => by
      rw [stripForm, hq, Complex.re_add_im, hmap, diskExtension, dif_pos w.2]
  rw [← hval u, ← hval u', ← hru q hqs, ← hru' q hqs]
  exact (hout q hqs hfar).1

end Domains

end FloerAnalysis.Orientation
