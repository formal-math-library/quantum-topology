/-
Moving the upper circles of a diagram by a diffeomorphism that keeps the lower circles.
-/
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.Stab.StabilisationAt
import Canon.Lemmas.FloerAnalysis.MOV.Transport

/-!
# Pushing the upper circles of a diagram

A diffeomorphism of the surface of a pointed diagram that keeps every lower circle and every
basepoint carries the diagram to the one with the same lower circles and the images of the upper
circles.  A stabilisation of the latter is one of the former.

## Main definitions

* `FloerAnalysis.Stab.pushDiagram`: the new diagram.

## Main results

* `FloerAnalysis.Stab.exists_velocity_comp`: the velocity of a circle kept by a map.
* `FloerAnalysis.Stab.isStabilisationAt_of_pushDiagram`: stabilisations of the two diagrams.
-/

open Set Function HeegaardFloer
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FloerAnalysis.Stab

/-- A smooth map sending a simple curve into itself sends its velocity to a real multiple of
the velocity at the image. -/
theorem exists_velocity_comp {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] {φ : X → Y}
    (hφ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ) {c : Circle → X}
    (hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) {c' : Circle → Y}
    (hc' : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c' (Circle.exp θ)) (hinj : Injective c')
    (hv : ∀ s, velocity c' s ≠ 0) (hsub : ∀ t, φ (c t) ∈ range c') {t s : Circle}
    (hts : φ (c t) = c' s) :
    ∃ r : ℝ, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (c t) : ℂ →L[ℝ] ℂ) (velocity c t) =
      (r : ℂ) * velocity c' s := by
  have hs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => (φ ∘ c) (Circle.exp θ) :=
    ((hφ.comp hc).comp contMDiff_circleExp).of_le (WithTop.coe_le_coe.2 le_top)
  obtain ⟨γ, h0, hγ, hcont, hd⟩ := CurveFamily.isTangentVector_range_real_mul hs t 1
  have htan : IsTangentVector (range c') (c' s) ((1 : ℝ) * velocity (φ ∘ c) t) := by
    rw [← hts]
    exact ⟨γ, h0, fun x => by obtain ⟨u, hu⟩ := hγ x; rw [← hu]; exact hsub u, hcont, hd⟩
  obtain ⟨r, hr⟩ := (CurveFamily.isTangentVector_range_iff hc' hinj hv).1 htan
  exact ⟨r, (MOV.velocity_comp hc hφ t).symm.trans (by simpa using hr)⟩

variable (D : PointedDiagram) (h : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface)
  (hA : ∀ i, h '' range (D.lower i) = range (D.lower i)) (hw : ∀ m, h (D.w m) = D.w m)

include hA in
/-- Where a pushed upper circle meets a lower one their velocities are independent. -/
theorem transverse_push (i j : Fin D.d) (s t : Circle) (hst : D.lower i s = h (D.upper j t)) :
    (conj (velocity (D.lower i) s) * velocity (h ∘ D.upper j) t).im ≠ 0 := by
  obtain ⟨_, ⟨s', rfl⟩, hs'⟩ : D.lower i s ∈ h '' range (D.lower i) := by
    rw [hA i]; exact mem_range_self s
  have hst' : D.lower i s' = D.upper j t := h.injective (hs'.trans hst)
  have hF := D.isCurveFamily_lower
  obtain ⟨r, hr⟩ := exists_velocity_comp h.contMDiff (D.lower_isSmoothEmbedding i).contMDiff
    (hF.contMDiff i) (hF.injective i) (hF.velocity_ne_zero i)
    (fun u => hA i ▸ mem_image_of_mem h (mem_range_self u)) hs'
  rw [MOV.velocity_comp (D.upper_isSmoothEmbedding j).contMDiff h.contMDiff, ← hst']
  set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h (D.lower i s')
  show (conj (velocity (D.lower i) s) * L (velocity (D.upper j) t)).im ≠ 0
  have hne : (conj (L (velocity (D.lower i) s')) * L (velocity (D.upper j) t)).im ≠ 0 :=
    (MOV.im_conj_mul_apply L _ _).trans_ne
      (mul_ne_zero (MOV.det_mfderiv_ne_zero h _) (D.transverse i j s' t hst'))
  have hr' : L (velocity (D.lower i) s') = (r : ℂ) * velocity (D.lower i) s := hr
  rw [hr', map_mul, Complex.conj_ofReal, mul_assoc, Complex.im_ofReal_mul] at hne
  exact right_ne_zero_of_mul hne

/-- **The diagram with pushed upper circles.** -/
def pushDiagram : PointedDiagram where
  genus := D.genus
  k := D.k
  d := D.d
  d_add_one := D.d_add_one
  d_pos := D.d_pos
  Surface := D.Surface
  topology := D.topology
  chartedSpace := D.chartedSpace
  riemannSurface := D.riemannSurface
  nonemptySurface := D.nonemptySurface
  isOfType := D.isOfType
  lower := D.lower
  upper i := h ∘ D.upper i
  w := D.w
  lower_isSmoothEmbedding := D.lower_isSmoothEmbedding
  upper_isSmoothEmbedding i := by
    have := SmoothEmbedding.isManifold_real D.Surface
    exact (D.upper_isSmoothEmbedding i).diffeomorph_comp h
  lower_disjoint := D.lower_disjoint
  upper_disjoint i j hij := by
    simp only [range_comp]
    exact disjoint_image_of_injective h.injective (D.upper_disjoint hij)
  transverse := transverse_push D h hA
  w_injective := D.w_injective
  w_notMem m := by
    rintro (hm | hm)
    · exact D.w_notMem m (Or.inl hm)
    · obtain ⟨i, t, ht⟩ := mem_iUnion.1 hm
      exact D.w_notMem m (Or.inr (mem_iUnion.2 ⟨i, t, h.injective (ht.trans (hw m).symm)⟩))
  lower_component := D.lower_component
  upper_component p hp := by
    have hset : (⋃ i, range (h ∘ D.upper i)) = h '' ⋃ i, range (D.upper i) := by
      simp only [range_comp, image_iUnion]
    rw [hset] at hp ⊢
    obtain ⟨q, rfl⟩ : ∃ q, h q = p := h.surjective p
    have hq : q ∉ ⋃ i, range (D.upper i) := fun hq => hp ⟨q, hq, rfl⟩
    have hcc : connectedComponentIn (h '' ⋃ i, range (D.upper i))ᶜ (h q) =
        h '' connectedComponentIn (⋃ i, range (D.upper i))ᶜ q := by
      have := h.toHomeomorph.image_connectedComponentIn (show q ∈ (⋃ i, range (D.upper i))ᶜ from hq)
      rw [Set.image_compl_eq h.toHomeomorph.bijective] at this
      exact this.symm
    refine (existsUnique_congr fun m => ?_).1 (D.upper_component q hq)
    rw [hcc]
    conv_rhs => rw [← hw m]
    exact h.injective.mem_set_image.symm

/-- A map forming the connected sum for the pushed diagram composes with the push. -/
theorem exists_isStabilisationMap_of_pushDiagram (hor : IsOrientationPreservingOn h univ)
    {D' : PointedDiagram} {p : D.Surface} {f : OpenPartialHomeomorph D.Surface D'.Surface}
    (hS : PointedDiagram.IsStabilisationMap (pushDiagram D h hA hw) D' p f) :
    ∃ g, PointedDiagram.IsStabilisationMap D D' (h.symm p) g ∧ ∀ x, g x = f (h x) := by
  obtain ⟨a, b, c, hp, hab, hsrc, htgt, hf, hf', hfo, hlow, hup⟩ := hS
  have hW : h '' range D.w = range D.w := by rw [← range_comp]; exact congrArg range (funext hw)
  set g := h.toHomeomorph.toOpenPartialHomeomorph.trans f with hg
  have hgap : ∀ x, g x = f (h x) := fun x => rfl
  have hgs : g.source = {h.symm p}ᶜ := by
    ext x
    simp only [hg, OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
      univ_inter, mem_preimage, mem_compl_iff, mem_singleton_iff]
    show h x ∈ f.source ↔ _
    rw [show f.source = {p}ᶜ from hsrc, mem_compl_iff, mem_singleton_iff]
    exact not_congr ⟨fun e => by rw [← e, h.symm_apply_apply],
      fun e => by rw [e, h.apply_symm_apply]⟩
  have hpre : h (h.symm p) = p := h.apply_symm_apply p
  have hmem : ∀ {A B : Set D.Surface}, h '' A = B → h.symm p ∈ A → p ∈ B :=
    fun hAB hx => hAB ▸ ⟨_, hx, hpre⟩
  refine ⟨g, ⟨a, b, c, ?_, hab, hgs, ?_, ?_, ?_, ?_, ?_, ?_⟩, hgap⟩
  · rintro ((hx | hx) | hx)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact hp (Or.inl (Or.inl (mem_iUnion.2 ⟨i, hmem (hA i) hi⟩)))
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact hp (Or.inl (Or.inr (mem_iUnion.2
        ⟨i, hmem (B := range (h ∘ D.upper i)) (range_comp h _).symm hi⟩)))
    · exact hp (Or.inr (hmem hW hx))
  · rw [hg, OpenPartialHomeomorph.trans_target]
    simp only [Homeomorph.toOpenPartialHomeomorph_target, preimage_univ, inter_univ]
    exact htgt
  · exact hf.comp h.contMDiff.contMDiffOn fun x hx => hx.2
  · exact (h.symm.contMDiff.comp_contMDiffOn hf').mono fun x hx => hx.1
  · intro x hx
    have hfx : h x ∈ f.source := hx.2
    show 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (f ∘ h) x : ℂ →L[ℝ] ℂ).det
    exact (mul_pos (hfo _ hfx) (hor x trivial)).trans_eq (det_mfderiv_comp
      ((hf.contMDiffAt (f.open_source.mem_nhds hfx)).mdifferentiableAt (by simp))
      (h.contMDiff.mdifferentiable (by simp) x)).symm
  · refine hlow.trans (congrArg _ (congrArg range (funext fun i => ?_)))
    show range (f ∘ D.lower i) = range (g ∘ D.lower i)
    rw [show g ∘ D.lower i = f ∘ (h ∘ D.lower i) from rfl, range_comp f, range_comp f,
      range_comp h, hA i]
  · exact hup

/-- **A stabilisation of the pushed diagram is a stabilisation of the diagram.** -/
theorem isStabilisationAt_of_pushDiagram (hor : IsOrientationPreservingOn h univ)
    {z : Set D.Surface} (hz : h '' z = z) {D' : PointedDiagram} {z' : Set D'.Surface}
    {p : D.Surface}
    (hS : PointedDiagram.IsStabilisationAt (pushDiagram D h hA hw) z D' z' p) :
    PointedDiagram.IsStabilisationAt D z D' z' (h.symm p) := by
  obtain ⟨f, hf, hpz, hfw, hfz⟩ := (PointedDiagram.isStabilisationAt_iff _ _ _ _).1 hS
  obtain ⟨g, hg, hgf⟩ := exists_isStabilisationMap_of_pushDiagram D h hA hw hor hf
  have hW : h '' range D.w = range D.w := by rw [← range_comp]; exact congrArg range (funext hw)
  refine (PointedDiagram.isStabilisationAt_iff _ _ _ _).2 ⟨g, hg,
    fun hx => hpz (hz ▸ ⟨_, hx, h.apply_symm_apply p⟩), ?_, ?_⟩
  · exact (image_congr fun x _ => hgf x).trans
      ((image_image f h _).symm.trans ((congrArg (f '' ·) hW).trans hfw))
  · exact (image_congr fun x _ => hgf x).trans
      ((image_image f h _).symm.trans ((congrArg (f '' ·) hz).trans hfz))

end FloerAnalysis.Stab

end
