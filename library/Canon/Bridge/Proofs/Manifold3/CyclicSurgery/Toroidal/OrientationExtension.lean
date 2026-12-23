/-
An orientation off a closed set which locally does not separate.
-/
import Canon.Bridge.Proofs.Manifold.LocalDegree
import Canon.Lemmas.Topology.LocalDegreeDichotomy
import Canon.Other.Proofs.Lemmas.Manifold.HalfSpace.Double
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Puncture
import Canon.Other.Proofs.Lemmas.Manifold.ParametrisationSign

/-!
# Orientations extend over sets of codimension two

An oriented atlas of the interior off a closed set `C` with dense complement extends to the whole
interior when every point of `C` has a chart whose part off `C` is connected: that chart, or its
reflection, is positive off `C`, and local degree one passes to `C` by connectedness.

## Main results

* `Canon.isOrientableManifold_of_atlas_compl`
-/

noncomputable section

open Set Metric Topology Filter Module

namespace Canon

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]

/-- A chart is positive off `C` when every chart of the atlas reads it there with degree one. -/
private def IsPositiveOff (A : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))))
    (C : Set M) (χ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ e ∈ A, ∀ y ∈ χ.source ∩ e.source, y ∉ C → IsOrientationPreservingAt (e ∘ χ.symm) (χ y)

omit [NeZero n] in
/-- The local class of an injective map is that of the identity or of the reflection. -/
private theorem preserving_or_reflected [NeZero n] (hn : 2 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} {p : EuclideanSpace ℝ (Fin n)} (hU : IsOpen U)
    (hc : ContinuousOn f U) (hi : InjOn f U) (hp : p ∈ U) :
    HasLocalClass f p (sphereToPunctured n) ∨
      HasLocalClass f p (linearSphereClass (coordReflection n).symm) := by
  let R := Submodule.reflection
    (ℝ ∙ (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin n)))ᗮ
  have hR : LinearMap.det (R.toLinearEquiv :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = -1 := by
    change LinearMap.det (Submodule.reflection _).toLinearMap = -1
    rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal,
      finrank_span_singleton (by simp)]
    norm_num
  rcases LocalDegree.isOrientationPreservingAt_or_comp (by simpa using hn) hU hc hi hp R hR
    with h | h
  · exact Or.inl (Bridge.otherPreservingAt_of_preservingAt h)
  have h' : HasLocalClass (coordReflection n ∘ f) p (sphereToPunctured n) :=
    Bridge.otherPreservingAt_of_preservingAt h
  have := HasLocalClass.comp (hasLocalClass_linear (coordReflection n).symm _) h'
    ((coordReflection n).continuous.continuousAt.comp (hc.continuousAt (hU.mem_nhds hp)))
    (Eventually.of_forall fun _ => (coordReflection n).symm.continuous.continuousAt)
    (eventually_nhdsWithin_of_forall fun _ hy h'' => hy ((coordReflection n).symm.injective h''))
  rw [sphereClassComp_sphereToPunctured] at this
  exact Or.inr (this.congr (Eventually.of_forall fun z =>
    (coordReflection n).symm_apply_apply (f z)))

omit [NeZero n] in
/-- Two charts positive off a set with dense complement change with degree one everywhere. -/
private theorem preserving_of_isPositiveOff [NeZero n]
    {A : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))} {C : Set M}
    (hC : Dense Cᶜ)
    (hA : ∀ y ∈ manifoldInterior n M, y ∉ C → ∃ e ∈ A, y ∈ e.source)
    {χ χ' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} (hχ : IsPositiveOff A C χ)
    (hχ' : IsPositiveOff A C χ') {x : M} (hx : x ∈ χ.source ∩ χ'.source) :
    IsOrientationPreservingAt (χ' ∘ χ.symm) (χ x) := by
  set g := χ.symm.trans χ'
  have hxg : χ x ∈ g.source :=
    ⟨χ.map_source hx.1, show χ.symm (χ x) ∈ χ'.source by rw [χ.left_inv hx.1]; exact hx.2⟩
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 (g.open_source.mem_nhds hxg)
  -- a point of the ball off the set
  have hO : IsOpen (χ.source ∩ χ ⁻¹' ball (χ x) r) := χ.isOpen_inter_preimage isOpen_ball
  obtain ⟨y, ⟨hy, hyball⟩, hyC⟩ := hC.inter_open_nonempty _ hO
    ⟨x, hx.1, show χ x ∈ ball (χ x) r from mem_ball_self hr⟩
  refine isOrientationPreservingAt_iff.2 ((hasLocalClass_iff_of_isPreconnected (f := g)
    isOpen_ball (convex_ball _ r).isPreconnected (g.continuousOn.mono hsub) (g.injOn.mono hsub)
    (mem_ball_self hr) hyball).2 ?_)
  have hy' : y ∈ χ'.source := by simpa [χ.left_inv hy] using (hsub hyball).2
  obtain ⟨e, he, hye⟩ := hA y ⟨χ, hy⟩ hyC
  have h1 : χ y ∈ (χ.symm.trans e).source :=
    ⟨χ.map_source hy, show χ.symm (χ y) ∈ e.source by rw [χ.left_inv hy]; exact hye⟩
  have h2 : χ' y ∈ (χ'.symm.trans e).source :=
    ⟨χ'.map_source hy', show χ'.symm (χ' y) ∈ e.source by rw [χ'.left_inv hy']; exact hye⟩
  have h3 : IsOrientationPreservingAt (χ'.symm.trans e).symm (e y) := by
    have := isOrientationPreservingAt_symm (χ'.symm.trans e) h2 (hχ' e he y ⟨hy', hye⟩ hyC)
    rwa [show (χ'.symm.trans e) (χ' y) = e y from congrArg e (χ'.left_inv hy')] at this
  have hmem : χ y ∈ ((χ.symm.trans e).trans (χ'.symm.trans e).symm).source := by
    refine ⟨h1, ?_⟩
    show (χ.symm.trans e) (χ y) ∈ (χ'.symm.trans e).symm.source
    rw [show (χ.symm.trans e) (χ y) = e y from congrArg e (χ.left_inv hy)]
    exact ⟨e.map_source hye, show e.symm (e y) ∈ χ'.source by rw [e.left_inv hye]; exact hy'⟩
  refine ((hasLocalClass_trans (χ.symm.trans e) (χ'.symm.trans e).symm hmem
    (hχ e he y ⟨hy, hye⟩ hyC) (by
      rwa [show (χ.symm.trans e) (χ y) = e y from congrArg e (χ.left_inv hy)])).of_homotopic
    (sphereClassComp_left_homotopic (sphereToPunctured n))).congr ?_
  filter_upwards [(χ.symm.trans e).open_source.mem_nhds h1] with z hz
  exact congrArg χ' (e.left_inv hz.2)

/-- **Orientations extend over sets which do not separate.** An oriented atlas of the interior
off a set `C` with dense complement makes the manifold orientable when every point of `C` has a
chart whose part off `C` is connected. -/
theorem isOrientableManifold_of_atlas_compl (hn : 2 ≤ n)
    (hM : IsTopologicalManifoldWithBoundary n M) {C : Set M} (hCc : IsClosed C) (hC : Dense Cᶜ)
    (A : Set (OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))))
    (hA : ∀ y ∈ manifoldInterior n M, y ∉ C → ∃ e ∈ A, y ∈ e.source)
    (hAA : ∀ e ∈ A, ∀ e' ∈ A, ∀ y ∈ e.source ∩ e'.source,
      IsOrientationPreservingAt (e' ∘ e.symm) (e y))
    (hloc : ∀ c ∈ manifoldInterior n M ∩ C,
      ∃ ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), c ∈ ψ.source ∧
        IsPreconnected (ψ.target ∩ ψ.symm ⁻¹' Cᶜ)) :
    IsOrientableManifold n M := by
  refine ⟨hM, {χ | IsPositiveOff A C χ}, fun x hx => ?_, fun χ hχ χ' hχ' y hy =>
    preserving_of_isPositiveOff hC hA hχ hχ' hy⟩
  by_cases hxC : x ∈ C
  swap
  · obtain ⟨e, he, hxe⟩ := hA x hx hxC
    exact ⟨e, fun e' he' y hy _ => hAA e he e' he' y hy, hxe⟩
  obtain ⟨ψ, hxψ, hD⟩ := hloc x ⟨hx, hxC⟩
  set D := ψ.target ∩ ψ.symm ⁻¹' Cᶜ with hDdef
  have hDo : IsOpen D := ψ.symm.isOpen_inter_preimage hCc.isOpen_compl
  have hcov : ∀ q ∈ D, ∃ e ∈ A, q ∈ (ψ.symm.trans e).source := fun q hq => by
    obtain ⟨e, he, hqe⟩ := hA (ψ.symm q) ⟨ψ, ψ.map_target hq.1⟩ hq.2
    exact ⟨e, he, hq.1, hqe⟩
  obtain ⟨y, hy, hyC⟩ := hC.inter_open_nonempty _ ψ.open_source ⟨x, hxψ⟩
  have hq₀ : ψ y ∈ D :=
    ⟨ψ.map_source hy, show ψ.symm (ψ y) ∈ Cᶜ by rw [ψ.left_inv hy]; exact hyC⟩
  obtain ⟨e₀, he₀, hqe₀⟩ := hcov _ hq₀
  -- one class on the whole part off the set
  have hall : ∀ F, HasLocalClass (ψ.symm.trans e₀) (ψ y) F → ∀ q ∈ D, ∀ e ∈ A,
      q ∈ (ψ.symm.trans e).source → HasLocalClass (ψ.symm.trans e) q F := by
    intro F hF
    let P (q : EuclideanSpace ℝ (Fin n)) : Prop :=
      ∀ e ∈ A, q ∈ (ψ.symm.trans e).source → HasLocalClass (ψ.symm.trans e) q F
    have hchange : ∀ q ∈ ψ.target, ∀ e ∈ A, ∀ e' ∈ A, q ∈ (ψ.symm.trans e).source →
        q ∈ (ψ.symm.trans e').source → HasLocalClass (ψ.symm.trans e) q F →
          HasLocalClass (ψ.symm.trans e') q F := fun q hq e he e' he' h h' hF' =>
      hasLocalClass_chart_change hAA (ψ.continuousAt_symm hq) he he' h.2 h'.2 hF'
    have hP : ∀ p ∈ D, ∀ q ∈ D, (P p ↔ P q) := fun p hp q hq => by
      refine hD.induction₂ (fun p q => P p ↔ P q) (fun p hp => ?_)
        (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) hp hq
      obtain ⟨e, he, hpe⟩ := hcov p hp
      obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 ((ψ.symm.trans e).open_source.mem_nhds hpe)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p hr)] with q hq
      have key := hasLocalClass_iff_of_isPreconnected (F := F) isOpen_ball
        (convex_ball p r).isPreconnected ((ψ.symm.trans e).continuousOn.mono hsub)
        ((ψ.symm.trans e).injOn.mono hsub) (mem_ball_self hr) hq
      exact ⟨fun h e' he' hq' => hchange q (hsub hq).1 e he e' he' (hsub hq) hq'
          (key.1 (h e he hpe)),
        fun h e' he' hp' => hchange p hpe.1 e he e' he' hpe hp' (key.2 (h e he (hsub hq)))⟩
    exact fun q hq => (hP _ hq₀ q hq).1 fun e he he' =>
      hchange _ hqe₀.1 e₀ he₀ e he hqe₀ he' hF
  rcases preserving_or_reflected hn (ψ.symm.trans e₀).open_source
      (ψ.symm.trans e₀).continuousOn (ψ.symm.trans e₀).injOn hqe₀ with h | h
  · refine ⟨ψ, fun e he z hz hzC => hall _ h _ ⟨ψ.map_source hz.1, ?_⟩ e he
      ⟨ψ.map_source hz.1, ?_⟩, hxψ⟩
    · show ψ.symm (ψ z) ∈ Cᶜ
      rwa [ψ.left_inv hz.1]
    · show ψ.symm (ψ z) ∈ e.source
      rw [ψ.left_inv hz.1]
      exact hz.2
  -- otherwise reflect the chart
  let R := (coordReflection n).symm
  let χ := ψ.trans (coordReflection n).toHomeomorph.toOpenPartialHomeomorph
  refine ⟨χ, fun e he z hz hzC => ?_, hxψ, mem_univ _⟩
  have hzψ : z ∈ ψ.source := hz.1.1
  have hval : R (χ z) = ψ z := (coordReflection n).symm_apply_apply _
  have hzD : R (χ z) ∈ D := by
    rw [hval]
    exact ⟨ψ.map_source hzψ, show ψ.symm (ψ z) ∈ Cᶜ by rwa [ψ.left_inv hzψ]⟩
  have hze : R (χ z) ∈ (ψ.symm.trans e).source := by
    rw [hval]
    exact ⟨ψ.map_source hzψ,
      show ψ.symm (ψ z) ∈ e.source by rw [ψ.left_inv hzψ]; exact hz.2⟩
  have hcomp := HasLocalClass.comp (hall _ h _ hzD e he hze)
    (hasLocalClass_linear R (χ z)) R.continuous.continuousAt
    (OpenPartialHomeomorph.eventually_continuousAt (ψ.symm.trans e) hze)
    (by
      filter_upwards [mem_nhdsWithin_of_mem_nhds
          ((ψ.symm.trans e).open_source.mem_nhds hze), self_mem_nhdsWithin] with w hw hne h'
      exact hne ((ψ.symm.trans e).injOn hw hze h'))
  exact (hcomp.of_homotopic (sphereClassComp_linearSphereClass_self R)).congr
    (Eventually.of_forall fun _ => rfl)

end Canon

end
