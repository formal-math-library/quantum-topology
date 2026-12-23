import Canon.Bridge.Proofs.Export.Surgery.NiceSurfaceDiagram
import Canon.Bridge.Proofs.Export.Surgery.SlideLift
import Canon.Lemmas.FloerAnalysis.INV.NicePullback
import Canon.Lemmas.Manifold.ConnectedSum.BallChart

/-!
# Nice systems in classes closed under lifted slides

A class of systems of curves closed under fingers and under slides whose loop is lifted off the
circle slid contains a nice system.  The systems which a diffeomorphism fixing the marked points
carries into the class are closed under the slides of the other part of the library.

## Main results

* `Export.exists_isNiceDiagram_of_lifted`
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Export

open Canon.Floer.Heegaard Canon.Floer.Heegaard.Slide

/-- The preimage of a system of curves, with the same base points. -/
def pullSystem {S : Type*} {m k : ℕ} (h : S → S) (d : CurveSystem S m k) : CurveSystem S m k :=
  ⟨fun i => h ⁻¹' d.alpha i, fun i => h ⁻¹' d.beta i, d.base⟩

variable {S : Type} {m k l : ℕ}

theorem alphaUnion_pullSystem (h : S → S) (d : CurveSystem S m k) :
    (pullSystem h d).alphaUnion = h ⁻¹' d.alphaUnion := by
  simp [pullSystem, CurveSystem.alphaUnion]

theorem betaUnion_pullSystem (h : S → S) (d : CurveSystem S m k) :
    (pullSystem h d).betaUnion = h ⁻¹' d.betaUnion := by
  simp [pullSystem, CurveSystem.betaUnion]

theorem mem_alphaUnion_pullSystem {h : S → S} {d : CurveSystem S m k} {x : S} :
    x ∈ (pullSystem h d).alphaUnion ↔ h x ∈ d.alphaUnion := by
  rw [alphaUnion_pullSystem, mem_preimage]

theorem mem_betaUnion_pullSystem {h : S → S} {d : CurveSystem S m k} {x : S} :
    x ∈ (pullSystem h d).betaUnion ↔ h x ∈ d.betaUnion := by
  rw [betaUnion_pullSystem, mem_preimage]

variable [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  {o : Manifold.Orientation (𝓡 2) S} {d : CurveSystem S m k} {h : S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S}

/-- The image of a finger chart under a diffeomorphism. -/
def fingerChartOfPull (ho : Canon.IsOrientationPreserving o.toOther o.toOther h.symm)
    (hb : ∀ i, h (d.base i) = d.base i) (χ : (pullSystem h d).FingerChart o.toOther) :
    d.FingerChart o.toOther where
  chart := h.symm.toHomeomorph.toOpenPartialHomeomorph ≫ₕ χ.chart
  isPositive := χ.isPositive.comp_diffeomorph h.symm ho
  target_eq := by simp [χ.target_eq]
  base_notMem i hi := χ.base_notMem i (by
    have h1 : h.symm (d.base i) ∈ χ.chart.source := hi.2
    rwa [← hb i, h.symm_apply_apply] at h1)
  alpha_iff x hx := by
    have h1 := χ.alpha_iff (h.symm x) hx.2
    rwa [mem_alphaUnion_pullSystem, h.apply_symm_apply] at h1
  beta_iff x hx := by
    have h1 := χ.beta_iff (h.symm x) hx.2
    rwa [mem_betaUnion_pullSystem, h.apply_symm_apply] at h1

/-- The image of a site under a diffeomorphism. -/
def siteOfPull (ho : Canon.IsOrientationPreserving o.toOther o.toOther h)
    (hb : ∀ i, h (d.base i) = d.base i) (site : (pullSystem h d).SlideSite o.toOther) :
    d.SlideSite o.toOther :=
  { site with
    map := h ∘ site.map
    contMDiffAt := fun q hq => h.contMDiff.contMDiffAt.comp q (site.contMDiffAt q hq)
    periodic := fun x y => congrArg h (site.periodic x y)
    injective_mod := fun p hp q hq e => site.injective_mod p hp q hq (h.injective e)
    bijective_mfderiv := fun q hq => by
      rw [mfderiv_comp q (h.contMDiff.mdifferentiableAt (by simp))
        ((site.contMDiffAt q hq).mdifferentiableAt (by simp))]
      exact (h.mfderivToContinuousLinearEquiv (by simp) _).bijective.comp
        (site.bijective_mfderiv q hq)
    preservesOrientationAt := fun q hq =>
      Canon.PreservesOrientationAt.comp (g := h) (f := site.map) (ho _)
        (site.preservesOrientationAt q hq) (h.contMDiff.mdifferentiableAt (by simp))
        ((site.contMDiffAt q hq).mdifferentiableAt (by simp))
    alpha_iff := fun q hq => by
      simpa only [mem_alphaUnion_pullSystem, comp_apply] using site.alpha_iff q hq
    alpha_notMem := fun x hx => by
      simpa only [mem_alphaUnion_pullSystem, comp_apply] using site.alpha_notMem x hx
    beta_iff := fun q hq => by
      simpa only [mem_betaUnion_pullSystem, comp_apply] using site.beta_iff q hq
    range_src := (range_comp h fun x => site.map (x, 0)).trans
      ((congrArg (h '' ·) site.range_src).trans (image_preimage_eq _ h.surjective))
    range_over := (range_comp h fun x => site.map (x, 3)).trans
      ((congrArg (h '' ·) site.range_over).trans (image_preimage_eq _ h.surjective))
    base_notMem := fun i => by
      rintro ⟨q, hq, e⟩
      exact site.base_notMem i ⟨q, hq, h.injective (e.trans (hb i).symm)⟩ }

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] in
/-- A homeomorphism fixing some points keeps their number in the pieces that a set cuts out. -/
theorem existsUnique_mem_component_preimage (e : S ≃ₜ S) {w : Fin k → S} (hw : ∀ i, e (w i) = w i)
    {A : Set S} (hA : ∀ y ∈ Aᶜ, ∃! i, w i ∈ connectedComponentIn Aᶜ y) :
    ∀ x ∈ (e ⁻¹' A)ᶜ, ∃! i, w i ∈ connectedComponentIn (e ⁻¹' A)ᶜ x := fun x hx => by
  have h : ∀ i, w i ∈ connectedComponentIn (e ⁻¹' A)ᶜ x ↔ w i ∈ connectedComponentIn Aᶜ (e x) :=
    fun i => by
      have h1 := e.image_connectedComponentIn hx
      rw [← preimage_compl, e.image_preimage] at h1
      rw [← h1, ← preimage_compl]
      conv_rhs => rw [← hw i]
      exact e.injective.mem_set_image.symm
  simpa only [h] using hA (e x) hx

omit [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] in
/-- A map fixing two families of points fixes the points of both. -/
theorem append_fixed (h : S → S) {w : Fin k → S} {z : Fin l → S} (hw : ∀ i, h (w i) = w i)
    (hz : ∀ i, h (z i) = z i) (i : Fin (k + l)) : h (Fin.append w z i) = Fin.append w z i := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left, hw]
  · rw [Fin.append_right, hz]

/-- **Nice systems in classes closed under lifted slides.** -/
theorem exists_isNiceDiagram_of_lifted [T2Space S] [CompactSpace S]
    (o : Manifold.Orientation (𝓡 2) S) {g k l : ℕ} (hS : Surface.IsOfType S g 0 0) (hk : 0 < k)
    (w : Fin k → S) (z : Fin l → S)
    (P : CurveSystem S (g + k - 1) k → Prop)
    (hbase : ∀ c, P c → c.base = w)
    (hz : ∀ c, P c → ∀ i, z i ∈ c.complement)
    (hcircα : ∀ c, P c → ∀ i, ∃ f : Circle → S,
      Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f ∧ range f = c.alpha i)
    (hcircβ : ∀ c, P c → ∀ i, ∃ f : Circle → S,
      Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f ∧ range f = c.beta i)
    (hdisjα : ∀ c, P c → Pairwise (Disjoint on c.alpha))
    (hdisjβ : ∀ c, P c → Pairwise (Disjoint on c.beta))
    (htrans : ∀ c, P c → c.IsTransverse o.toOther)
    (hmem : ∀ c, P c → ∀ i, c.base i ∈ c.complement)
    (huα : ∀ c, P c → ∀ x ∈ (c.alphaUnion)ᶜ,
      ∃! i, c.base i ∈ connectedComponentIn (c.alphaUnion)ᶜ x)
    (huβ : ∀ c, P c → ∀ x ∈ (c.betaUnion)ᶜ,
      ∃! i, c.base i ∈ connectedComponentIn (c.betaUnion)ᶜ x)
    (hmove : ∀ c, P c → ∀ χ : (c.addBases z).FingerChart o.toOther,
      ∃ d, P d ∧ χ.IsFingered (d.addBases z))
    (hsite : ∀ c, P c → ∀ site : (c.addBases z).SlideSite o.toOther,
      P ⟨c.alpha, update c.beta site.src (range fun s => site.map
        (loopX site.width s, 1 / 2 + 4 / 5 * loopY site.width s)), c.base⟩)
    {c₀ : CurveSystem S (g + k - 1) k} (h₀ : P c₀) :
    ∃ c, P c ∧ ∀ {n : ℕ} (α β : Fin n → Circle → S), Manifold3.circleSet α = c.alphaUnion →
      Manifold3.circleSet β = c.betaUnion →
        Manifold3.IsNiceDiagram (univ : Set S) α β (range w ∪ range z) := by
  have hsm : ∀ (h : S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S) (A : Set S),
      (∃ f : Circle → S, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f ∧ range f = A) →
      ∃ f : Circle → S, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f ∧ range f = h ⁻¹' A := by
    rintro h _ ⟨f, hf, rfl⟩
    exact ⟨h.symm ∘ f, hf.diffeomorph_comp h.symm,
      (range_comp _ _).trans (h.toEquiv.symm.image_eq_preimage_symm _)⟩
  obtain ⟨c, ⟨d, hd, h, ho, hw, hz', rfl⟩, hn⟩ := exists_isNiceDiagram_of_closed o hS hk w z
    (fun c => ∃ d, P d ∧ ∃ h : S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S, o.Preserves o h ∧ (∀ i, h (w i) = w i) ∧
      (∀ i, h (z i) = z i) ∧ c = pullSystem h d)
    (by rintro _ ⟨d, hd, h, -, -, -, rfl⟩; exact hbase d hd)
    (by
      rintro _ ⟨d, hd, h, -, -, hz', rfl⟩ i hi
      refine hz d hd i (hi.imp (fun h1 => ?_) fun h1 => ?_)
      · rwa [mem_alphaUnion_pullSystem, hz'] at h1
      · rwa [mem_betaUnion_pullSystem, hz'] at h1)
    (by rintro _ ⟨d, hd, h, -, -, -, rfl⟩ i; exact hsm h _ (hcircα d hd i))
    (by rintro _ ⟨d, hd, h, -, -, -, rfl⟩ i; exact hsm h _ (hcircβ d hd i))
    (by rintro _ ⟨d, hd, h, -, -, -, rfl⟩ i j hij; exact (hdisjα d hd hij).preimage h)
    (by rintro _ ⟨d, hd, h, -, -, -, rfl⟩ i j hij; exact (hdisjβ d hd hij).preimage h)
    (by
      rintro _ ⟨d, hd, h, ho, -, -, rfl⟩ p ⟨hpα, hpβ⟩
      obtain ⟨c⟩ := htrans d hd (h p)
        ⟨mem_alphaUnion_pullSystem.1 hpα, mem_betaUnion_pullSystem.1 hpβ⟩
      exact ⟨⟨h.toHomeomorph.toOpenPartialHomeomorph ≫ₕ c.chart, c.isPositive.comp_diffeomorph h
        ((Manifold.Orientation.preserves_toOther_iff o o h).2 ho), ⟨trivial, c.mem_source⟩,
        c.apply_eq_zero, by simp [c.target_eq],
        fun x hx => mem_alphaUnion_pullSystem.trans (c.alpha_iff (h x) hx.2),
        fun x hx => mem_betaUnion_pullSystem.trans (c.beta_iff (h x) hx.2)⟩⟩)
    (by
      rintro _ ⟨d, hd, h, -, hw, -, rfl⟩ i hi
      have hi' : h (d.base i) = d.base i := by rw [hbase d hd, hw]
      refine hmem d hd i (hi.imp (fun h1 => ?_) fun h1 => ?_)
      · rw [mem_alphaUnion_pullSystem] at h1
        exact hi' ▸ h1
      · rw [mem_betaUnion_pullSystem] at h1
        exact hi' ▸ h1)
    (by
      rintro _ ⟨d, hd, h, -, hw, -, rfl⟩
      have h1 := existsUnique_mem_component_preimage h.toHomeomorph (w := d.base)
        (by rw [hbase d hd]; exact hw) (huα d hd)
      rwa [alphaUnion_pullSystem])
    (by
      rintro _ ⟨d, hd, h, -, hw, -, rfl⟩
      have h1 := existsUnique_mem_component_preimage h.toHomeomorph (w := d.base)
        (by rw [hbase d hd]; exact hw) (huβ d hd)
      rwa [betaUnion_pullSystem])
    (by
      rintro _ ⟨d, hd, h, ho, hw, hz', rfl⟩ χ
      have ho' := (Manifold.Orientation.preserves_toOther_iff o o h.symm).2
        ho.diffeomorph_symm
      let χ' : (d.addBases z).FingerChart o.toOther :=
        fingerChartOfPull ho' (append_fixed h (hbase d hd ▸ hw) hz') χ
      have hχ : ∀ x, χ'.chart (h x) = χ.chart x := fun x => congrArg χ.chart (h.symm_apply_apply x)
      have hs : ∀ x, h x ∈ χ'.chart.source ↔ x ∈ χ.chart.source := fun x => by
        have h1 : h x ∈ χ'.chart.source ↔ h.symm (h x) ∈ χ.chart.source := and_iff_right trivial
        rw [h1, h.symm_apply_apply]
      obtain ⟨d', hd', hf⟩ := hmove d hd χ'
      refine ⟨_, ⟨d', hd', h, ho, hw, hz', rfl⟩, funext fun i => ?_, hf.base_eq, fun x hx => ?_,
        fun x hx => ?_⟩
      · exact congrArg (h ⁻¹' ·) (congrFun hf.alpha_eq i)
      · have h1 := hf.beta_iff (h x) ((hs x).2 hx)
        rw [hχ] at h1
        exact mem_betaUnion_pullSystem.trans h1
      · exact h.continuous.continuousAt.eventually
          (hf.eventually_beta_iff (h x) fun h1 => hx ((hs x).1 h1)))
    (by
      rintro _ ⟨d, hd, h, ho, hw, hz', rfl⟩ site
      obtain ⟨Φ, hΦo, hΦb, hΦα, hΦβ, hΦs⟩ := exists_diffeomorph_slideLift site
        (fun i => by
          obtain ⟨f, hf, hr⟩ := hsm h _ (hcircα d hd i)
          have h1 := (isCompact_range hf.isEmbedding.continuous).isClosed
          rwa [hr] at h1)
        (fun i j hij => (hdisjα d hd hij).preimage h) fun i j hij => (hdisjβ d hd hij).preimage h
      have hpre : ∀ {A B : Set S}, Φ '' A = B → Φ ⁻¹' B = A := fun {A B} hA =>
        hA ▸ preimage_image_eq A Φ.injective
      refine ⟨_, ⟨_, hsite d hd (siteOfPull (d := d.addBases z)
        ((Manifold.Orientation.preserves_toOther_iff o o h).2 ho)
        (append_fixed h (hbase d hd ▸ hw) hz') site), Φ.trans h, hΦo.diffeomorph_trans ho,
        fun i => ?_, fun i => ?_, rfl⟩, Prod.ext (funext fun i => ?_)
          (Prod.ext (funext fun i => ?_) rfl)⟩
      · have h1 := hΦb (Fin.castAdd l i)
        have h2 : ((pullSystem h d).addBases z).base (Fin.castAdd l i) = w i :=
          (Fin.append_left _ _ i).trans (congrFun (hbase d hd) i)
        rw [h2] at h1
        exact (congrArg h h1).trans (hw i)
      · have h1 := hΦb (Fin.natAdd k i)
        have h2 : ((pullSystem h d).addBases z).base (Fin.natAdd k i) = z i :=
          Fin.append_right _ _ i
        rw [h2] at h1
        exact (congrArg h h1).trans (hz' i)
      · exact hpre (hΦα i)
      · show (h ∘ Φ) ⁻¹' (update d.beta site.src _ i) =
          update (fun i => h ⁻¹' d.beta i) site.src site.slidCircle i
        by_cases hi : i = site.src
        · subst hi
          rw [update_self, update_self, ← hpre hΦs, preimage_comp]
          exact congrArg (Φ ⁻¹' ·) ((congrArg (h ⁻¹' ·) (range_comp h _)).trans
            (preimage_image_eq _ h.injective))
        · rw [update_of_ne hi, update_of_ne hi]
          exact hpre (hΦβ i hi))
    (c₀ := c₀) ⟨c₀, h₀, Diffeomorph.refl _ _ _, fun x => o.preservesAt_id x, fun _ => rfl,
      fun _ => rfl, rfl⟩
  refine ⟨d, hd, fun {n} α β hα hβ => ?_⟩
  have hu : ∀ A : Set S, h.symm '' A = h ⁻¹' A := fun A => h.toEquiv.symm.image_eq_preimage_symm A
  refine FloerAnalysis.INV.isNiceDiagram_of_image (f := h.symm) h.symm.toHomeomorph.isEmbedding ?_
  have hm : h.symm '' (range w ∪ range z) = range w ∪ range z := by
    rw [image_union, ← range_comp, ← range_comp]
    congr 2 <;> funext i
    · exact h.injective ((h.apply_symm_apply _).trans (hw i).symm)
    · exact h.injective ((h.apply_symm_apply _).trans (hz' i).symm)
  rw [hu univ, preimage_univ, hm]
  refine hn _ _ ?_ ?_
  · rw [Manifold3.circleSet_comp, hα, hu, alphaUnion_pullSystem]
  · rw [Manifold3.circleSet_comp, hβ, hu, betaUnion_pullSystem]

end Export
