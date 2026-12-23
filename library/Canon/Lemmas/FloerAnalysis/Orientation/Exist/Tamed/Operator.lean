/-
Operators of tamed fields of complex structures with tamed ends are Fredholm.
-/
import Canon.Lemmas.Analysis.EndomorphismInverse
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.EndComposition
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.Forms
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.FieldOperator
import Canon.Lemmas.FloerAnalysis.TR.DiscIndex
import Canon.Lemmas.FloerAnalysis.TR.TamedFamilyIndex
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Operators of tamed fields

A field of complex structures on the strip is tamed when at every point some form tames it, the
real vectors being isotropic on the edges, and when at each end one form tames the limit turned by
the rotations of the end, the real vectors and their rotations at time one being isotropic.
Scaling it to `i` stays among tamed fields, so its operator with a potential of these ends is
Fredholm, and on the edges the real vectors are uniformly moved off the real ones.

## Main definitions and results

* `FloerAnalysis.Orientation.IsTamedField`: tamed fields.
* `FloerAnalysis.Orientation.IsTamedField.isFredholm`: the Fredholm property.
* `FloerAnalysis.Orientation.IsTamedField.exists_edge_bound`: the edges.
-/

open Set Filter MeasureTheory HeegaardFloer
open scoped ContDiff ENNReal Topology

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {φ φp φm : Fin d → ℝ} {K Kp Km : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- One form, with isotropic real vectors before and after the rotation at time one, tames the
structures `K s` turned by the rotations of speeds `φ`. -/
def IsTamedEnd (φ : Fin d → ℝ) (K : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop :=
  ∃ β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ,
    (∀ s ∈ Icc (0 : ℝ) 1,
      IsTamedBy β (TR.endRotation φ s * K s * TR.endRotation φ (-s))) ∧
    IsIsotropicReal β ∧
    IsIsotropicReal (β.bilinearComp (TR.endRotation φ 1) (TR.endRotation φ 1))

/-- A smooth field of tamed complex structures with tamed limits at both ends. -/
structure IsTamedField (φm φp : Fin d → ℝ) (A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (Km Kp : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ A HeegaardFloer.strip
  left : EndLimit A Km (-1)
  right : EndLimit A Kp 1
  tamed : ∀ p ∈ HeegaardFloer.strip, ∃ β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ,
    IsTamedBy β (A p) ∧ (p.1 = 0 ∨ p.1 = 1 → IsIsotropicReal β)
  tamed_left : IsTamedEnd φm Km
  tamed_right : IsTamedEnd φp Kp

/-- The rotations backwards invert the rotations. -/
theorem inverse_endRotation (φ : Fin d → ℝ) (s : ℝ) :
    Ring.inverse (TR.endRotation φ s) = TR.endRotation φ (-s) := by
  refine (left_inv_eq_right_inv (a := TR.endRotation φ s) ?_
    (Ring.mul_inverse_cancel _ (isUnit_endRotation φ s))).symm
  exact ContinuousLinearMap.ext fun v => TR.endRotation_neg_apply φ s v

/-- At every time the limit at a tamed end is tamed, the real vectors being isotropic at the
times zero and one. -/
theorem IsTamedEnd.tamed (h : IsTamedEnd φ K) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ,
      IsTamedBy β (K s) ∧ (s = 0 ∨ s = 1 → IsIsotropicReal β) := by
  obtain ⟨β, hβ, h0, h1⟩ := h
  refine ⟨β.bilinearComp (TR.endRotation φ s) (TR.endRotation φ s), ?_, ?_⟩
  · have := (hβ s hs).conj (isUnit_endRotation φ s) (TR.endRotation_smul_I φ s)
    rwa [inverse_endRotation, ← mul_assoc, ← mul_assoc,
      show TR.endRotation φ (-s) * TR.endRotation φ s = 1 from
        ContinuousLinearMap.ext fun v => TR.endRotation_neg_apply φ s v, one_mul, mul_assoc,
      show TR.endRotation φ (-s) * TR.endRotation φ s = 1 from
        ContinuousLinearMap.ext fun v => TR.endRotation_neg_apply φ s v, mul_one] at this
  · rintro (rfl | rfl)
    · intro v w hv hw
      simp only [ContinuousLinearMap.bilinearComp_apply, TR.endRotation_zero]
      exact h0 v w hv hw
    · exact h1

/-- Scaling a tamed end. -/
theorem IsTamedEnd.scale (h : IsTamedEnd φ K) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsTamedEnd φ fun s => Scaling.scaleToI t (K s) := by
  obtain ⟨β₀, hβ₀⟩ := id h
  refine ⟨β₀, fun s hs => ?_, hβ₀.2⟩
  obtain ⟨β, hβ, -⟩ := h.tamed hs
  have e := hβ.scaleToI_conj (isUnit_endRotation φ (-s)) (TR.endRotation_smul_I φ (-s)) ht
  rw [inverse_endRotation, neg_neg] at e
  rw [← e]
  exact (hβ₀.1 s hs).scale ht

/-- The structures in the domain of scaling by a parameter in `[0, 1]`. -/
theorem isOpen_scalable (t : ℝ) :
    IsOpen {B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) |
      IsUnit (B + Scaling.mulI (Fin d → ℂ)) ∧ IsUnit (1 + t • Scaling.deviation B)} := by
  rw [isOpen_iff_mem_nhds]
  rintro B ⟨h1, h2⟩
  have c1 : ContinuousAt (fun C : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => C + Scaling.mulI (Fin d → ℂ))
      B := (continuous_id.add continuous_const).continuousAt
  have c2 : ContinuousAt (fun C : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) =>
      1 + t • Scaling.deviation C) B :=
    continuousAt_const.add ((Scaling.contDiffAt_deviation h1 (n := 0)).continuousAt.const_smul t)
  exact Filter.inter_mem (c1.preimage_mem_nhds (Units.isOpen.mem_nhds h1))
    (c2.preimage_mem_nhds (Units.isOpen.mem_nhds h2))

/-- The inverse of the test is continuous where it exists. -/
theorem continuousAt_inverse_edgeTest {B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hB : IsUnit (edgeTest B)) :
    ContinuousAt (fun C : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => Ring.inverse (edgeTest C)) B := by
  obtain ⟨u, hu⟩ := hB
  have h1 : ContinuousAt Ring.inverse (edgeTest B) := hu ▸ u.continuousAt_ringInverse
  exact h1.comp (f := edgeTest (d := d)) continuous_edgeTest.continuousAt

namespace IsTamedField

variable (h : IsTamedField φm φp A Km Kp)

include h

/-- The limits are smooth. -/
theorem contDiffOn_limits :
    ContDiffOn ℝ ∞ Km (Icc 0 1) ∧ ContDiffOn ℝ ∞ Kp (Icc 0 1) :=
  ⟨h.left.contDiffOn_limit, h.right.contDiffOn_limit⟩

/-- The scaling is smooth at the field. -/
theorem contDiffAt_scaleToI {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) {p : ℝ × ℝ}
    (hp : p ∈ HeegaardFloer.strip) :
    ContDiffAt ℝ ∞ (fun a : ℝ × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) => Scaling.scaleToI a.1 a.2)
      (τ, A p) := by
  obtain ⟨β, hβ, -⟩ := h.tamed p hp
  exact Scaling.contDiffAt_scaleToI (hβ.isUnit hτ).1 (hβ.isUnit hτ).2

/-- **Scaling a tamed field.** -/
theorem scale {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsTamedField φm φp (fun p => Scaling.scaleToI t (A p)) (fun s => Scaling.scaleToI t (Km s))
      (fun s => Scaling.scaleToI t (Kp s)) := by
  have hΦ : ∀ B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), B ∈ {B | IsUnit (B + Scaling.mulI (Fin d → ℂ)) ∧
      IsUnit (1 + t • Scaling.deviation B)} →
      ContDiffAt ℝ ∞ (fun C : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => Scaling.scaleToI t C) B :=
    fun B hB => (Scaling.contDiffAt_scaleToI hB.1 hB.2).comp B
      (f := fun C : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => (t, C)) (contDiffAt_const.prodMk contDiffAt_id)
  have hlim : ∀ {σ : ℤˣ} {K : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {φ : Fin d → ℝ},
      EndLimit A K σ → IsTamedEnd φ K →
      EndLimit (fun p => Scaling.scaleToI t (A p)) (fun s => Scaling.scaleToI t (K s)) σ :=
    fun hl hK => hl.comp (Φ := fun a : ℝ × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) =>
        Scaling.scaleToI t a.2) (isOpen_univ.prod (isOpen_scalable t))
      (fun a ha => (((hΦ a.2 ha.2.2).comp a contDiffAt_snd)).contDiffWithinAt)
      fun s hs => ⟨mem_univ _, by
        obtain ⟨β, hβ, -⟩ := hK.tamed hs
        exact hβ.isUnit ht⟩
  refine ⟨fun p hp => ?_, hlim h.left h.tamed_left, hlim h.right h.tamed_right, fun p hp => ?_,
    h.tamed_left.scale ht, h.tamed_right.scale ht⟩
  · obtain ⟨β, hβ, -⟩ := h.tamed p hp
    exact (hΦ _ (hβ.isUnit ht)).comp_contDiffWithinAt p (h.contDiffOn p hp)
  · obtain ⟨β, hβ, he⟩ := h.tamed p hp
    exact ⟨β, hβ.scale ht, he⟩

/-- **The operator of a tamed field is Fredholm**, of the index of the ends. -/
theorem isFredholm {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) (hφm : IsGeneric φm)
    (hφp : IsGeneric φp) {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hS : IsPotential φm φp S) :
    (TR.linOperator A S : TR.StripSections d p →L[ℝ] Lp (Fin d → ℂ) p stripVolume).IsFredholm := by
  set Φ : ℝ × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    fun a => Scaling.scaleToI a.1 a.2
  have hΦK : ∀ {K : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {φ : Fin d → ℝ}, IsTamedEnd φ K →
      ∀ τ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ Φ (τ, K s) :=
    fun hK τ hτ s hs => by
      obtain ⟨β, hβ, -⟩ := hK.tamed hs
      exact Scaling.contDiffAt_scaleToI (hβ.isUnit hτ).1 (hβ.isUnit hτ).2
  obtain ⟨hs, hlim, hdlim⟩ := contDiffOn_hasEndLimits_comp (Φ := Φ) h.contDiffOn h.right h.left
    (fun τ hτ q hq => h.contDiffAt_scaleToI hτ hq) (hΦK h.tamed_right) (hΦK h.tamed_left)
  have hfamily : ∀ {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)},
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t, ∃ β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ,
        IsTamedBy β (B (s, t)) ∧ (s = 0 ∨ s = 1 → IsIsotropicReal β)) →
      Gauge.IsTamedFamily fun q : ℝ × ℝ × ℝ => Φ (q.1, B q.2) := fun {B} hB => by
    refine ⟨fun τ hτ s hs t v => ?_, fun s hs t v => ?_, fun τ hτ s hs t => ?_⟩
    · obtain ⟨β, hβ, -⟩ := hB s hs t
      exact DFunLike.congr_fun (hβ.scale hτ).sq v
    · show Scaling.scaleToI 0 (B (s, t)) v = _
      rw [Scaling.scaleToI_zero]
      rfl
    · obtain ⟨β, hβ, he⟩ := hB s hs t
      exact ⟨β, fun v hv => ⟨hβ.form.pos v hv, (hβ.scale hτ).pos v hv⟩, he⟩
  have hKs : ∀ {K : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {φ : Fin d → ℝ}, IsTamedEnd φ K →
      ContDiffOn ℝ ∞ K (Icc 0 1) → ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => Φ (q.1, K q.2.1))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) := fun {K φ} hK hKc q hq => by
    have h1 : ContDiffWithinAt ℝ ∞ (fun a : ℝ × ℝ × ℝ => (a.1, K a.2.1))
        (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ×ˢ univ) q :=
      contDiffWithinAt_fst.prodMk ((hKc q.2.1 hq.2.1).comp (f := fun a : ℝ × ℝ × ℝ => a.2.1) q
        (contDiff_fst.comp contDiff_snd).contDiffWithinAt fun a ha => ha.2.1)
    exact ContDiffAt.comp_contDiffWithinAt (g := Φ) q (hΦK hK q.1 hq.1 q.2.1 hq.2.1) h1
  have htame : ∀ {K : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {φ : Fin d → ℝ}, IsTamedEnd φ K →
      ∀ τ ∈ Icc (0 : ℝ) 1, TR.IsTurnedTame φ (fun a => Φ (a.1, K a.2)) τ := fun {K φ} hK τ hτ => by
    obtain ⟨β, hβ, h0, h1⟩ := hK.scale hτ
    refine ⟨β, (hβ 0 (left_mem_Icc.2 zero_le_one)).form.skew,
      fun v w hv hw => ⟨h0 v w hv hw, h1 v w hv hw⟩, fun s hs v hv => ?_⟩
    exact (hβ s hs).pos v hv
  obtain ⟨hSs, hSlim, -⟩ := contDiffOn_hasEndLimits_comp
    (Φ := fun a : ℝ × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) => a.2) hS.contDiffOn
    (endLimit_of_convergesAtEnd (R := 0) (hS.contDiffOn.mono inter_subset_left) contDiffOn_const
      hS.right)
    (endLimit_of_convergesAtEnd (R := 0) (hS.contDiffOn.mono inter_subset_left) contDiffOn_const
      hS.left)
    (fun _ _ _ _ => contDiffAt_snd) (fun _ _ _ _ => contDiffAt_snd) (fun _ _ _ _ => contDiffAt_snd)
  have hF := (TR.isFredholm_index_linOperator_of_tamedFamily (p := p) (A := S) hp hp'
    (J := fun q => Φ (q.1, A q.2)) (Jp := fun a => Φ (a.1, Kp a.2))
    (Jm := fun a => Φ (a.1, Km a.2)) (hfamily fun s hs t => h.tamed (s, t) ⟨hs, mem_univ _⟩) hs
    (hfamily (B := fun a => Kp a.1) fun s hs _ => h.tamed_right.tamed hs)
    (hKs h.tamed_right h.contDiffOn_limits.2)
    (hfamily (B := fun a => Km a.1) fun s hs _ => h.tamed_left.tamed hs)
    (hKs h.tamed_left h.contDiffOn_limits.1) hlim hdlim hφp hφm hSlim (htame h.tamed_right)
    (htame h.tamed_left)).1
  rwa [TR.linOperator_congr_strip (K' := A) fun q hq => ?_] at hF
  obtain ⟨β, hβ, -⟩ := h.tamed q hq
  exact Scaling.scaleToI_one hβ.sq (hβ.isUnit hq.1).1

/-- **On the edges** a tamed field moves the real vectors uniformly off the real ones. -/
theorem exists_edge_bound :
    ∃ k : ℝ, ∀ p ∈ HeegaardFloer.strip, p.1 = 0 ∨ p.1 = 1 → ∀ v,
      ‖v‖ ≤ k * (‖TorusChart.coordIm d v‖ + ‖TorusChart.coordIm d (A p v)‖) := by
  have key : ∀ c : ℝ, c = 0 ∨ c = 1 → ∃ C, ∀ t, ‖Ring.inverse (edgeTest (A (c, t)))‖ ≤ C := by
    intro c hc'
    have hcI : c ∈ Icc (0 : ℝ) 1 := by rcases hc' with rfl | rfl <;> simp
    set f : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun b => Ring.inverse (edgeTest (A b))
    have hf : ContinuousOn f (({c} : Set ℝ) ×ˢ univ) := fun b hb => by
      have hb1 : b.1 = c := hb.1
      obtain ⟨β, hβ, he⟩ := h.tamed b ⟨hb1.symm ▸ hcI, mem_univ _⟩
      have h1 : ContinuousWithinAt A (({c} : Set ℝ) ×ˢ univ) b :=
        (h.contDiffOn.continuousOn.mono (prod_mono (singleton_subset_iff.2 hcI) Subset.rfl)) b hb
      exact (continuousAt_inverse_edgeTest (hβ.isUnit_edgeTest
        (he (hb1.symm ▸ hc')))).comp_continuousWithinAt (f := A) h1
    have hend : ∀ (σ : ℤˣ) (L : Filter ℝ) (K : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
        (φ : Fin d → ℝ), EndLimit A K σ → IsTamedEnd φ K →
        Tendsto (fun t : ℝ => ((σ : ℤ) : ℝ) * t) L atTop →
        Tendsto f (𝓝[{c}] c ×ˢ L) (𝓝 (Ring.inverse (edgeTest (K c)))) := by
      intro σ L K φ hl hK hL
      obtain ⟨β, hβ, he⟩ := hK.tamed hcI
      have h1 : Tendsto (fun b : ℝ × ℝ => ((0 : ℝ), b)) (𝓝[{c}] c ×ˢ L)
          (Gauge.endFilter 0 c L) :=
        (tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds,
          Eventually.of_forall fun _ => left_mem_Icc.2 zero_le_one⟩).prodMk
          ((tendsto_fst.mono_right (nhdsWithin_mono _ (singleton_subset_iff.2 hcI))).prodMk
            tendsto_snd)
      have h2 : Tendsto A (𝓝[{c}] c ×ˢ L) (𝓝 (K c)) := (hl.tendsto hL (τ₀ := 0) hcI).comp h1
      exact (continuousAt_inverse_edgeTest (hβ.isUnit_edgeTest (he hc'))).tendsto.comp h2
    have hp : Tendsto (fun t : ℝ => (((1 : ℤˣ) : ℤ) : ℝ) * t) atTop atTop :=
      tendsto_id.congr fun t => by simp
    have hm : Tendsto (fun t : ℝ => (((-1 : ℤˣ) : ℤ) : ℝ) * t) atBot atTop :=
      tendsto_neg_atBot_atTop.congr fun t => by simp
    obtain ⟨C, hC⟩ := exists_bound_of_ends (K := ({c} : Set ℝ)) (f := f)
      (gp := fun _ => Ring.inverse (edgeTest (Kp c)))
      (gm := fun _ => Ring.inverse (edgeTest (Km c))) isCompact_singleton hf
      (fun a ha => by rw [mem_singleton_iff] at ha; subst ha; exact hend 1 _ _ _ h.right h.tamed_right hp)
      (fun a ha => by rw [mem_singleton_iff] at ha; subst ha; exact hend (-1) _ _ _ h.left h.tamed_left hm)
    exact ⟨C, fun t => hC c rfl t⟩
  obtain ⟨C₀, h₀⟩ := key 0 (Or.inl rfl)
  obtain ⟨C₁, h₁⟩ := key 1 (Or.inr rfl)
  refine ⟨max C₀ C₁, fun q hq he v => ?_⟩
  obtain ⟨β, hβ, hiso⟩ := h.tamed q hq
  refine (norm_le_of_isUnit_edgeTest (hβ.isUnit_edgeTest (hiso he)) v).trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rcases he with e | e
  · rw [show q = (0, q.2) from Prod.ext e rfl]
    exact (h₀ q.2).trans (le_max_left _ _)
  · rw [show q = (1, q.2) from Prod.ext e rfl]
    exact (h₁ q.2).trans (le_max_right _ _)

end IsTamedField

end FloerAnalysis.Orientation
