/-
Operators of finite rank that depend on the values of sections at points.
-/
import Canon.Lemmas.BareCurves.Freezing.FiniteRank
import Canon.Lemmas.BareCurves.Linear.FlatStokes
import Canon.Lemmas.BareCurves.Linear.PointRange

/-!
# Values at points

The values of normal sections at inner points separate the sections.  Forms with support in an open
set that meets all components are enough to separate the functionals whose pullbacks by a normal
operator depend on finitely many values.

## Main definition

* `BareCurves.pointFunctionals`: the functionals that depend on the value at one inner point.

## Main results

* `BareCurves.eq_zero_of_forall_mem_pointFunctionals`
* `BareCurves.eq_zero_of_forall_apply_operatorMap_eq_zero`
-/

open FloerAnalysis.Orientation Function Manifold Set SkeinCount Submodule
open ContinuousLinearMap (IsFredholm smulRight)
open scoped ContDiff Topology

noncomputable section

namespace BareCurves

section Banach

variable {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- Finitely many functionals and values give all operators of a finite-dimensional space. -/
theorem exists_forall_apply_eq_sum {G : Set (W →L[ℝ] ℝ)} {H : Set V}
    {𝒦 : Submodule ℝ (W →L[ℝ] V)} [FiniteDimensional ℝ 𝒦]
    (h : 𝒦 ≤ finiteRank (span ℝ G) (span ℝ H)) :
    ∃ (n : ℕ) (q : Fin n → W →L[ℝ] ℝ) (v : Fin n → V) (c : 𝒦 →L[ℝ] Fin n → ℝ), (∀ j, q j ∈ G) ∧
      (∀ j, v j ∈ H) ∧ ∀ (K : 𝒦) w, K.1 w = ∑ j, (c K j * q j w) • v j := by
  have h1 : finiteRank (span ℝ G) (span ℝ H) = span ℝ (image2 smulRight G H) := by
    let f := LinearMap.mk₂ ℝ (fun (q : W →L[ℝ] ℝ) (v : V) => smulRight q v)
      (fun q q' v => by ext; simp [add_smul]) (fun c q v => by ext; simp [mul_smul])
        (fun q v v' => by ext; simp) fun c q v => by ext; simp [smul_comm c]
    exact (map₂_eq_span_image2 f _ _).symm.trans (map₂_span_span ℝ f G H)
  obtain ⟨s, hs⟩ := (fg_iff_finiteDimensional 𝒦).2 inferInstance
  obtain ⟨T, hT, hsT⟩ := subset_span_finite_of_subset_span (R := ℝ)
    (s := image2 smulRight G H) (t := s) (h1 ▸ (hs ▸ subset_span).trans h)
  choose q hq v hv hqv using fun j => hT (T.equivFin.symm j).2
  let f := Fintype.linearCombination ℝ fun j => smulRight (q j) (v j)
  have h2 : 𝒦 ≤ LinearMap.range f := by
    rw [← hs, Fintype.range_linearCombination]
    refine span_le.2 (hsT.trans (span_mono fun K hK => ⟨T.equivFin ⟨K, hK⟩, ?_⟩))
    simp [hqv]
  obtain ⟨c, hc⟩ := Module.projective_lifting_property f.rangeRestrict
    (Submodule.inclusion h2) f.surjective_rangeRestrict
  refine ⟨_, q, v, LinearMap.toContinuousLinearMap c, hq, hv, fun K w => ?_⟩
  have h3 : f (c K) = K := congrArg Subtype.val (LinearMap.congr_fun hc K)
  rw [← h3]
  simp [f, Fintype.linearCombination_apply, mul_smul]

/-- The good unknowns of a realised Fredholm operator are dense. -/
theorem denseRange_emb [CompleteSpace W] [CompleteSpace V] {U T : Type*} [AddCommGroup U]
    [Module ℝ U] [AddCommGroup T] [Module ℝ T] {U0 : Submodule ℝ U} {T0 : Submodule ℝ T}
    {Q : Set (U → ℝ)} (F : Realisation U0 T0 Q W V) {D : U → T} {L : W →L[ℝ] V}
    (hL : F.Realises D L) (hF : IsFredholm L) : DenseRange F.emb := by
  obtain ⟨b, hb⟩ := F.exists_framing hL hF
  obtain ⟨ℓ, hℓ⟩ := F.exists_borderForms hb.2.1
  have h1 := (F.denseRange_tgt.preimage (isOpenMap_fst (Y := Fin b.n → ℝ))).preimage
    (ContinuousLinearMap.isOpenMap _ ((F.isFraming_iff hL hF b hb.1 hb.2.1 ℓ hℓ).1 hb).2)
  refine (Prod.fst_surjective.denseRange.dense_image continuous_fst h1).mono ?_
  rintro _ ⟨⟨w, p⟩, ⟨f, hf⟩, rfl⟩
  rw [bordered_apply] at hf
  refine hL.regular w (f - ∑ j, p j • ⟨b.ψ j, hb.1 j⟩) ?_
  simp_rw [map_sub, map_sum, map_smul, hf, add_sub_cancel_right]

end Banach

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Type}
  [FiniteDimensional ℝ E] {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {i : M → X} {u : S → X}
  {W V : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {hu : IsBorderedCurve J i u} {π : S → E →L[ℝ] E}
  {F : Realisation (sectionSpace hu π) (formSpace hu π) (pointForms S E) W V}

variable (F) in
/-- The functionals that depend on the value at one inner point, and vanish on the tangent vectors
of the curve there. -/
def pointFunctionals : Set (W →L[ℝ] ℝ) :=
  {ℓ | ∃ q ∈ (𝓡∂ 2).interior S, ∃ a : E →L[ℝ] ℝ,
    (∀ b, a (curveDeriv u q b) = 0) ∧ ∀ w, ℓ (F.emb w) = a (w.1 q)}

/-- The functionals separate the normal sections. -/
theorem eq_zero_of_forall_mem_pointFunctionals
    (hπ : ∀ p x, π p x = 0 ↔ x ∈ range (curveDeriv (E := E) u p)) {w : sectionSpace hu π}
    (h : ∀ ℓ ∈ pointFunctionals F, ℓ (F.emb w) = 0) : w = 0 := by
  have h1 (q) (hq : q ∈ (𝓡∂ 2).interior S) : w.1 q = 0 := by
    have h2 : w.1 q ∈ (curveDeriv (E := E) u q).range := by_contra fun h2 => by
      obtain ⟨a, ha, hau⟩ := exists_le_ker_of_notMem h2
      let a' : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap a
      obtain ⟨ℓ, hℓ⟩ := F.exists_form _ ⟨q, a', rfl⟩
      exact ha ((hℓ w).trans (h ℓ ⟨q, hq, a', fun b => hau ⟨b, rfl⟩, fun w => (hℓ w).symm⟩))
    rw [← w.2.2.1 q, (hπ q _).2 h2]
  exact Subtype.ext (funext fun p => eq_zero_of_frequently w.2.1
    ((mem_closure_iff_frequently.1 ((𝓡∂ 2).dense_interior (M := S) p)).mono h1))

omit [FiniteDimensional ℝ E] in
theorem exists_finite_of_mem_pointFunctionals {ℓ : W →L[ℝ] ℝ} (h : ℓ ∈ pointFunctionals F) :
    ∃ P : Set S, P.Finite ∧ ∀ w : sectionSpace hu π, (∀ p ∈ P, w.1 p = 0) → ℓ (F.emb w) = 0 := by
  obtain ⟨q, -, a, -, h⟩ := h
  exact ⟨{q}, finite_singleton _, fun w hw => by rw [h, hw q rfl, map_zero]⟩

omit [FiniteDimensional ℝ E] in
/-- Sums of functionals that depend on finitely many values depend on finitely many values. -/
theorem exists_finite_of_mem_span {G : Set (W →L[ℝ] ℝ)} (hG : ∀ ℓ ∈ G, ∃ P : Set S, P.Finite ∧
      ∀ w : sectionSpace hu π, (∀ p ∈ P, w.1 p = 0) → ℓ (F.emb w) = 0)
    {ℓ : W →L[ℝ] ℝ} (h : ℓ ∈ span ℝ G) :
    ∃ P : Set S, P.Finite ∧ ∀ w : sectionSpace hu π, (∀ p ∈ P, w.1 p = 0) → ℓ (F.emb w) = 0 := by
  induction h using span_induction with
  | mem ℓ h => exact hG ℓ h
  | zero => exact ⟨∅, finite_empty, fun w _ => rfl⟩
  | add ℓ ℓ' _ _ h h' =>
    obtain ⟨P, hP, h⟩ := h
    obtain ⟨P', hP', h'⟩ := h'
    exact ⟨P ∪ P', hP.union hP', fun w hw => by
      rw [add_apply, h w fun p hp => hw p (.inl hp), h' w fun p hp => hw p (.inr hp), add_zero]⟩
  | smul c ℓ _ h =>
    obtain ⟨P, hP, h⟩ := h
    exact ⟨P, hP, fun w hw => by rw [smul_apply, h w hw, smul_zero]⟩

/-- A functional vanishes if it vanishes on the forms with support in an open set that meets all
components, and if its pullback by an operator depends on finitely many values. -/
theorem eq_zero_of_forall_apply_operatorMap_eq_zero [CompactSpace S]
    (hπ : IsSubbundle J i u π) {A : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E}
    (hA : A ∈ bundlePotentials J u π) {O : Set S} (hO : IsOpen O)
    (hne : ∀ p, (connectedComponent p ∩ O).Nonempty) {l : V →L[ℝ] ℝ}
    (hl : ∀ f : formSpace hu π, tsupport f.1 ⊆ O → l (F.tgt f) = 0) {P : Set S} (hP : P.Finite)
    (h : ∀ w, (∀ p ∈ P, w.1 p = 0) → l (F.tgt (operatorMap hu hπ hA w)) = 0) : l = 0 := by
  refine DFunLike.coe_injective (F.denseRange_tgt.equalizer l.continuous continuous_const
    (funext fun f => ?_))
  obtain ⟨w, hw, hwP, g, hg, hgO, hwg⟩ :=
    exists_bundleOperator_add_eq_of_finite hu hπ hA hO hne hP f.2
  have h1 : f = operatorMap hu hπ hA ⟨w, hw⟩ + ⟨g, hg⟩ :=
    Subtype.ext (funext fun p => (hwg p).symm)
  rw [comp_apply, h1, map_add, map_add, h _ hwP, hl _ hgO]
  exact add_zero 0

end BareCurves
