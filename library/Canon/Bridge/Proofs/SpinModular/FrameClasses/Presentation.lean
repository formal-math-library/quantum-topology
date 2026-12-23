import Canon.Bridge.Proofs.BHMV.PairTori
import Canon.Bridge.Proofs.Surgery.TubeRadii
import Canon.Lemmas.Knot.TubeScale
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.SpinModular.FrameClasses.Naturality

/-!
# Surgery along tubes in the sphere read as gluings in space

The result of surgery along a tube of a link of the 3-sphere is, for every link of space isotopic
to the link, a gluing along a tube of that link with the same framings.  The map of the exterior
of the gluing extends the given one, read through a diffeomorphism of the sphere that carries one
tube onto the other, on any prescribed compact set off the tube.  So the classes of frames of the
surgered manifold can be read on the gluing.

## Main results

* `SpinModular.exists_isSurgeryGluing_eqOn`
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff Real

namespace Knot.Tube

/-- A change of the radius by a positive factor does not change the isotopy class of the core
pairs. -/
theorem corePair_scale_isotopicB {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ} {L : Link (𝓡 3) M n} (T : Tube L) {c : ℝ}
    (hc : 0 < c) (i : Fin n) :
    (T.corePair i).IsotopicB ((T.scale c hc.ne').corePair i) := by
  let r : ℝ → ℝ := fun u => 1 + (c - 1) * Real.smoothTransition u
  have hr : ContDiff ℝ ∞ r :=
    contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)
  have hr0 : ∀ u, (r u : ℂ) ≠ 0 := fun u => Complex.ofReal_ne_zero.2 (ne_of_gt (by
    have h0 := Real.smoothTransition.nonneg u
    have h1 := Real.smoothTransition.le_one u
    rcases le_total 1 c with h | h
    · nlinarith
    · nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 h)]))
  have hF : Link.IsSmoothFamily fun u : ℝ => T.pushPair i i (r u) (Or.inr (hr0 u)) := by
    intro a
    have h₂ : ContDiff ℝ ∞ fun x : ℝ × ℝ => ![(0 : ℂ), ((r x.1 : ℝ) : ℂ)] a := by
      fin_cases a
      · exact contDiff_const
      · exact Complex.ofRealCLM.contDiff.comp (hr.comp contDiff_fst)
    exact (T.contMDiff _).comp ((Link.contMDiff_prod_iff_contDiff.2 contDiff_snd).prodMk
      (Link.contMDiff_prod_iff_contDiff.2 h₂))
  have e0 : T.pushPair i i (r 0) (Or.inr (hr0 0)) = T.corePair i := by
    refine Link.ext fun a t => ?_
    fin_cases a
    · rw [Fin.zero_eta, pushPair_zero, corePair_zero]
    · simp [r, pushPair, corePair, Real.smoothTransition.zero]
  have e1 : T.pushPair i i (r 1) (Or.inr (hr0 1)) = (T.scale c hc.ne').corePair i := by
    refine Link.ext fun a t => ?_
    fin_cases a
    · rw [Fin.zero_eta, pushPair_zero, corePair_zero]
    · show T i (t, (r 1 : ℂ)) = T i (t, (c : ℂ) * ((1 : ℕ) : ℂ))
      simp [r, Real.smoothTransition.one]
  have h := Link.isotopic_of_isSmoothFamily hF 0 1
  rwa [e0, e1] at h

end Knot.Tube

namespace SpinModular

open Canon
open Canon.Skein.FrameParity (E3)

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {T : Knot.Tube L} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace E3 M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- Surgery along a tube in the sphere is a gluing along a tube of any isotopic link of space. An
orientation-preserving diffeomorphism `Θ` of the sphere carries the discs of radius at most `R`
of the first tube onto those of the second, up to reflections of the discs, and carries the map of the exterior to
that of the gluing on a given compact set off the tube. -/
theorem exists_isSurgeryGluing_eqOn (h : WRT.IsSurgeryOnTori (fun i => T i) M o g)
    {k : Knot.Link (𝓡 3) E3 n} (hk : L.IsotopicB k.toSphere)
    {C : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hC : IsCompact C)
    (hCT : Disjoint C T.closedTube) {R : ℝ} (hR : 1 ≤ R) :
    ∃ (Θ : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (S : Knot.Tube k)
      (ψ : SphereThree → M) (σ : Fin n → ℝ × ℂ → M),
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Θ ∧
      (∀ i, ∃ d, ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ R →
        Θ (T i (t, w)) = S.toSphere i (Knot.Tube.discConjIf d (t, w))) ∧
      (∀ i, S.toSpatial.framingNumber i = (T.corePair i).sphereLinkingNumber 0 1) ∧
      S.toSpatial.toLink.IsSurgeryGluing o.toOther S.toPeriodOne ψ σ ∧
      ∀ x ∈ C, g x = ψ (Θ x) := by
  obtain ⟨Φ₀, s, hs, S, hΦo, hSeq, hSlk⟩ := T.exists_toSphere_of_isotopicB hk
  have hR0 : 0 < R := one_pos.trans_le hR
  obtain ⟨b, hb⟩ := (T.scale R hR0.ne').exists_conjOn_preserves (Manifold.sphereOrientation 3)
  obtain ⟨b', hb'⟩ := ((T.squeeze s hs).scale R hR0.ne').exists_conjOn_preserves
    (Manifold.sphereOrientation 3)
  obtain ⟨Ξ, hΞo, hΞ⟩ :=
    ((T.scale R hR0.ne').conjOn b).exists_diffeomorph_of_sphereLinkingNumber_eq
    (((T.squeeze s hs).scale R hR0.ne').conjOn b') hb hb' fun i => by
      rw [Knot.Tube.corePair_conjOn, Knot.Tube.corePair_conjOn,
        ← (T.corePair_scale_isotopicB hR0 i).sphereLinkingNumber_eq 0 1,
        ← ((T.squeeze s hs).corePair_scale_isotopicB hR0 i).sphereLinkingNumber_eq 0 1]
      exact (T.corePair_squeeze_isotopicB s hs i).sphereLinkingNumber_eq 0 1
  let Θ := Ξ.trans Φ₀
  -- the diffeomorphism carries the solid tori onto those of the tube in space
  have hΘ : ∀ i, ∃ d, ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ R →
      Θ (T i (t, w)) = S.toSphere i (Knot.Tube.discConjIf d (t, w)) := by
    intro i
    refine ⟨xor (b i) (b' i), fun t w hw => ?_⟩
    obtain ⟨w, rfl⟩ : ∃ z, (R : ℂ) * z = w :=
      ⟨(R : ℂ)⁻¹ * w, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hR0.ne') w⟩
    have hw1 : ‖w‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le] at hw
      exact (mul_le_iff_le_one_right hR0).1 hw
    show Φ₀ (Ξ (T i (t, (R : ℂ) * w))) = _
    have h1 := hΞ i t (Knot.Tube.discConjIf (b i) (t, w)).2
    rw [hSeq]
    cases hbi : b i <;> cases hbi' : b' i <;>
      simp [Knot.Tube.conjOn_apply, hbi, hbi', Knot.Tube.discConjIf, Knot.Tube.discConj,
        Knot.Tube.scale_apply] at h1 ⊢ <;>
      exact h1 hw1
  have hΘo : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Θ := fun x => by
    show Manifold.Orientation.PreservesAt _ _ (Φ₀ ∘ Ξ) x
    exact Manifold.Orientation.PreservesAt.comp (hΦo (Ξ x)) (hΞo x)
      (Φ₀.mdifferentiable (by simp) _) (Ξ.mdifferentiable (by simp) x)
  obtain ⟨N, ψ, σ, gN⟩ :=
    S.isOpenTubeFamily_toPeriodOne.exists_isSurgeryGluing
  have hN : WRT.IsSurgeryOnTori (fun i => S.toSphere i) N.carrier
      (Manifold.Orientation.ofOther N.orientation) ψ := by
    convert gN.isSurgeryOnTori (Equiv.refl (Fin n)) using 1
    funext i q
    show Knot.stereoInv _ = Knot.stereoInv (S i (2 * π * ((2 * π)⁻¹ * q.1), q.2))
    rw [mul_inv_cancel_left₀ (by positivity)]
  have hdisj : Disjoint (Θ '' C) S.toSphere.closedTube := by
    refine disjoint_left.2 fun _ ⟨x, hx, hxy⟩ hm => ?_
    obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, he⟩ := mem_iUnion.1 hm
    obtain ⟨d, hd⟩ := hΘ i
    have hw' : ‖(Knot.Tube.discConjIf d (t, w)).2‖ ≤ 1 := by
      rw [mem_closedBall_zero_iff] at hw
      cases d <;> simpa [Knot.Tube.discConjIf, Knot.Tube.discConj] using hw
    have h1 : Θ (T i (t, (Knot.Tube.discConjIf d (t, w)).2)) = Θ x := by
      rw [hd t _ (hw'.trans hR), hxy, ← he]
      cases d <;> simp [Knot.Tube.discConjIf, Knot.Tube.discConj]
    exact disjoint_left.1 hCT hx (mem_iUnion.2
      ⟨i, (t, _), ⟨mem_univ _, mem_closedBall_zero_iff.2 hw'⟩, Θ.injective h1⟩)
  obtain ⟨Ψ, hΨo, hΨ⟩ := (h.of_diffeomorph Θ hΘo fun i =>
    (hΘ i).imp fun d hd t w hw => hd t w (hw.trans hR)).exists_diffeomorph_eqOn hN
    (hC.image Θ.continuous) hdisj
  have hΨ' : IsOrientationPreserving N.orientation o.toOther Ψ.symm :=
    ((Manifold.Orientation.ofOther N.orientation).preserves_toOther_iff o Ψ.symm).2
      hΨo.diffeomorph_symm
  refine ⟨Θ, S, Ψ.symm ∘ ψ, fun i => Ψ.symm ∘ σ i, hΘo, hΘ, fun i => ?_,
    isSurgeryGluing_map (F := S.toSpatial) gN Ψ.symm hΨ', fun x hx => ?_⟩
  · exact (S.framingNumber_toSpatial i).trans (hSlk i)
  · have h1 := hΨ (Θ x) (mem_image_of_mem _ hx)
    rw [comp_apply, Θ.symm_apply_apply] at h1
    show g x = Ψ.symm (ψ (Θ x))
    rw [← h1, Ψ.symm_apply_apply]

end SpinModular

end
