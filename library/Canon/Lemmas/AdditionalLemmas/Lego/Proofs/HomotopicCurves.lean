/-
Freely homotopic curves of a surface with boundary are isotopic in its interior.
-/
import Canon.Bridge.Proofs.Surface.CurveGraph.HomotopicIsotopic
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.CrossingLabels
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.CurvePlaces
import Canon.Surface.NielsenThurstonTypes.Proofs.Reducible.CurveBound

/-!
# Homotopic curves have one class

Let the interior of a surface be a torus without finitely many points.  Essential curves of the
latter whose places have freely homotopic parameters are isotopic.

## Main results

* `AdditionalLemmas.Lego.classOf_eq_of_homotopic`: the classes agree.
-/

noncomputable section

open Set Surface Function BordismPresentation.CurveComplex
open Canon (SimpleClosedCurve ManifoldOrientation)
open scoped Manifold ContDiff

namespace AdditionalLemmas.Lego

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  [CompactSpace S]
  {P : Finset (standard 1)} [CompactSpace (standard 1)]
  {e : puncturedTorus P ≃ₜ ↥(I.interior S)}
  {C D : {C : Set (puncturedTorus P) // IsEssentialCurve C}}

/-- **Homotopic curves have one class.** -/
theorem classOf_eq_of_homotopic {γ δ : C(Circle, S)} (hγ : Injective γ) (hδ : Injective δ)
    (hC : range γ = place e C.1) (hD : range δ = place e D.1) (h : γ.Homotopic δ) :
    classOf C = classOf D := by
  let K : puncturedTorus P → S := fun x => e x
  have hK : Topology.IsOpenEmbedding K :=
    (ModelWithCorners.isOpen_interior (I := I) (M := S) (n := ∞)
      (by simp)).isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
  have hr : range K = I.interior S := by
    rw [show K = Subtype.val ∘ e from rfl, e.surjective.range_comp, Subtype.range_val]
  -- the parameters as periodic functions
  have key : ∀ {γ : C(Circle, S)} {C : {C : Set (puncturedTorus P) // IsEssentialCurve C}},
      Injective γ → range γ = place e C.1 → ∃ f : ℝ → puncturedTorus P, Continuous f ∧
        Periodic f 1 ∧ (∀ s t, f s = f t → ∃ m : ℤ, t = s + m) ∧ range f = C.1 ∧
          ∀ t, K (f t) = γ (Circle.exp (2 * Real.pi * t)) := by
    intro γ C hγ hC
    choose f hfC hf using fun t : ℝ => hC.subset (mem_range_self (Circle.exp (2 * Real.pi * t)))
    have hc : Continuous f := hK.isInducing.continuous_iff.2 (by
      rw [show K ∘ f = fun t => γ (Circle.exp (2 * Real.pi * t)) from funext hf]
      fun_prop)
    refine ⟨f, hc, fun t => hK.injective ?_, fun s t h => ?_, ?_, hf⟩
    · show (e (f (t + 1)) : S) = e (f t)
      refine (hf _).trans (Eq.trans (congrArg γ ?_) (hf t).symm)
      rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]
    · have h1 := hγ ((hf s).symm.trans ((congrArg K h).trans (hf t)))
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1.symm
      refine ⟨m, ?_⟩
      have := Real.two_pi_pos
      field_simp at hm
      linarith
    · refine Subset.antisymm (range_subset_iff.2 hfC) fun x hx => ?_
      obtain ⟨z, hz⟩ := hC.symm.subset (mem_image_of_mem K hx)
      obtain ⟨t, rfl⟩ := FundamentalGroup.exists_unitInterval_exp_eq z
      exact ⟨t, hK.injective ((hf t).trans hz)⟩
  obtain ⟨f, hf, hfp, hfi, hfC, hfγ⟩ := key hγ hC
  obtain ⟨g, hg, hgp, hgi, hgD, hgδ⟩ := key hδ hD
  have hfg : LoopHomotopic f g := by
    have : IsManifold I 1 S := .of_le (n := ∞) (by simp)
    refine LoopHomotopic.of_interior (I := I) hK hr hf hfp hg hgp ?_
    obtain ⟨F⟩ := h
    refine ⟨fun q => F (projIcc 0 1 zero_le_one q.1, Circle.exp (2 * Real.pi * q.2)), by fun_prop,
      fun t => ?_, fun t => ?_, fun u t => ?_⟩
    · simp [hfγ]
    · simp [hgδ]
    · simp only [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi]
  refine (EssentialCurveClass.mk_eq_mk_iff C.2 D.2).2 ?_
  rw [← hfC, ← hgD]
  refine IsPuncturedSurface.isotopicB_of_loopHomotopic (ι := Subtype.val) (g := 1) (n := P.card)
    ⟨isOfType_standard_iff.2 rfl, (puncturedTorus P).isOpen.isOpenEmbedding_subtypeVal, ?_, ?_⟩ hf
    hfp hfi hg hgp hgi (fun x hx => ?_) hfg
  · rw [Subtype.range_val]
    simp
  · rw [Subtype.range_val]
    simp
  -- the curve is not null-homotopic
  let o : ManifoldOrientation (𝓡 2) (puncturedTorus P) :=
    Manifold.Orientation.toOther ((standardOrientation 1).restrictOpens (puncturedTorus P))
  obtain ⟨c, -, -, hc, hCc, -⟩ := exists_push o C.2 isOpen_univ (subset_univ _)
    (Fin.elim0 (α := SimpleClosedCurve (𝓡 2) (puncturedTorus P)))
  rw [← hfC] at hCc
  obtain ⟨ε, hε, h1⟩ := exists_sign_loopHomotopic_of_isotopicB hf hfp hfi
    c.contMDiff_toFun.continuous c.periodic c.injective_mod hCc
  obtain ⟨G, hG, G0, G1, hGp⟩ := h1.symm.trans hx
  refine c.not_loopHomotopic_const_of_not_boundsDisk o hc.2.1 x
    ⟨fun q => G (q.1, ε * q.2), by fun_prop, fun t => ?_, fun t => G1 _, fun u t => ?_⟩
  · show G (0, ε * t) = c t
    rw [G0]
    rcases hε with rfl | rfl <;> simp
  · rcases hε with rfl | rfl
    · simp only [one_mul, hGp]
    · show G (u, -1 * (t + 1)) = G (u, -1 * t)
      rw [← hGp]
      congr 2
      ring

end AdditionalLemmas.Lego
