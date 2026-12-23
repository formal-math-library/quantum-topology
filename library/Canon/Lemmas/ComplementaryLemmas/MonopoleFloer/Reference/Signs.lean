/-
The signs of trajectories if other complex linear operators orient the critical points.
-/
import Canon.Lemmas.ComplementaryLemmas.MonopoleFloer.Reference.SignedBorders
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.TrajectorySigns

/-!
# Signs for other reference operators

The operators `A` join the extended operators of the points of a path to complex linear ones.  Let
coherent signs be given for the operators over the cylinder, after a small exponential weight, which
are the complex signs where the operators are complex linear.  Then the sign of the path for the
choice `A` is the product of the signs of its border and of the borders of its ends.

## Main result

* `ComplementaryLemmas.MonopoleReference.AreTerms.eventually_isSign_iff`
-/

open Set Module Filter Topology UniformSpace Manifold MeasureTheory MonopoleFloer
open FarTopology.InstantonClosed (FrameFields)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SingularInstanton (Border TransportSign)
open FurtherProofs.MonopoleKnot FurtherProofs.MonopoleKnot.SliceDatum
open FurtherProofs.InstantonKnot
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

universe u

noncomputable section

set_option maxSynthPendingDepth 3

namespace ComplementaryLemmas.MonopoleReference

private theorem tendsto_coe_add_bot {l : Filter ℝ} :
    Tendsto (fun t : ℝ => (t : EReal) + ⊥) l (𝓝 ⊥) :=
  tendsto_const_nhds.congr fun t => (EReal.add_bot (t : EReal)).symm

private theorem tendsto_coe_add_top {l : Filter ℝ} :
    Tendsto (fun t : ℝ => (t : EReal) + ⊤) l (𝓝 ⊤) :=
  tendsto_const_nhds.congr fun t => (EReal.coe_add_top t).symm

/-- An isometry detects complex linear operators. -/
private theorem isLinearTerm_of_isometry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N] [CompactSpace N] {n : ℕ}
    {T : MetricFrame I N n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {F : MetricBundle T V} {β : Fin n → V →L[ℝ] V} {Y : N → V →L[ℝ] V}
    (hY : IsComplexField F β Y) (h : IsParallelSymbol F F β)
    {b : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)} {S : Type*}
    [NormedAddCommGroup S] [InnerProductSpace ℝ S] (U : S ≃ₗᵢ[ℝ] SmoothSection F) {A : S → S}
    (hb : ∀ v, b (U v) + h.operator (U v) = U (A v))
    (hA : ∀ v w, U w = hY.sections (U v) → hY.sections (U (A v)) = U (A w)) :
    hY.IsLinearTerm h b := by
  intro v
  obtain ⟨v, rfl⟩ := U.surjective v
  obtain ⟨w, hw⟩ := U.surjective (hY.sections (U v))
  rw [← hw, hb, hb, hY.term_coe, hA v w hw]

attribute [local instance] normedSections innerSections

variable {D : SliceDatum} {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞
    (direction D.isLocalFrameOn D.field)} {hT : SolvableOperator (freeOperator hn)}
  {A : ℝ → BlownUp D.Slice → Extended D.Slice → Extended D.Slice} {γ : EReal → BlownUp D.Slice}
  {K N : EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
  {k : EReal → EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
  {B : C(EReal × EReal, D.TripleTerm)}

variable (A γ) in
/-- The operators `A` of the points `γ a` are complex linear for the parameter one. -/
def IsComplexLinear : Prop := ∀ (a : EReal) (v : FrameFields D.isLocalFrameOn SpinorPair),
  A 1 (γ a) (extendedI D.isLocalFrameOn D.field (extendedSection.symm ⇑v)) =
    extendedI D.isLocalFrameOn D.field (A 1 (γ a) (extendedSection.symm ⇑v))

/-- **Switched operators** are complex linear early on. -/
theorem IsComplexLinear.switched_extendedI (hA : IsComplexLinear A γ) (b : EReal) {δ : ℝ}
    {v : ExtendedPath D.Slice} (hv : v ∈ slowPaths D.Slice δ) :
    switched A γ ⊥ b (fun t => extendedI D.isLocalFrameOn D.field (v t)) =
      fun t => extendedI D.isLocalFrameOn D.field (switched A γ ⊥ b v t) := by
  refine funext fun t => extendedSection.injective (funext fun y => ?_)
  obtain ⟨g, h1⟩ : ∃ g, HasDerivAt (fun s => extendedSection (v s) y) g t :=
    ⟨_, FarTopology.InstantonClosed.hasDerivAt_timePartial
      (isSmoothFamily_slowSections (he := D.isLocalFrameOn) ⟨v, hv⟩) t y⟩
  have h2 : HasDerivAt (fun s => extendedSection (extendedI D.isLocalFrameOn D.field (v s)) y)
      (quarterTurn (direction D.isLocalFrameOn D.field y) g) t := by
    simp only [extendedSection_extendedI]
    exact (quarterTurn (direction D.isLocalFrameOn D.field y)).hasFDerivAt.comp_hasDerivAt t h1
  have h3 := hA (t + b) (slowSections D.isLocalFrameOn δ ⟨v, hv⟩ t)
  rw [coe_slowSections, extendedSection.symm_apply_apply] at h3
  have h4 : switchTime (t + ⊥) = 1 := by rw [EReal.add_bot]; rfl
  simp only [switched, operatorAlong, h4, h3]
  rw [extendedSection_extendedI, map_add, map_add, Pi.add_apply, Pi.add_apply, map_add,
    extendedSection_extendedI, extendedSection_extendedTimeDeriv h1,
    extendedSection_extendedTimeDeriv h2]

namespace AreTerms

variable (h : AreTerms hT A γ K N k B) (hA : IsComplexLinear A γ)

include h

/-- The operators of the parameter one. -/
private theorem apply_one (a : EReal) (v : FrameFields D.isLocalFrameOn SpinorPair) :
    extendedSection (A 1 (γ a) (extendedSection.symm ⇑v)) = ⇑(N a v - freeOperator hn v) := by
  rw [h.apply_eq 1 a v, one_smul, add_sub_cancel]

/-- The operators over the slice after the weight. -/
private theorem sliceTerms_add (δ : ℝ) (b : EReal)
    (v : FrameFields D.isLocalFrameOn SpinorPair) :
    D.sliceTerms B δ (⊥, b) (D.sectionEquiv v) +
      (D.isParallelSymbol_slicePairSymbol.operator (D.sectionEquiv v) :
        Completion (SmoothSection D.pairs)) =
          D.sectionEquiv (N b v - freeOperator hn v - δ • v) := by
  have h1 : B (⊥, b) v = N b v := by
    rw [h.isSquareTerm.apply_coe]
    simp [switchTime]
  have h2 : D.sliceTerms B δ (⊥, b) (D.sectionEquiv v) =
      (D.sectionEquiv (N b v) - δ • D.sectionEquiv v : SmoothSection D.pairs) :=
    weightedTerms_coe h1
  refine (congrArg (· + (D.isParallelSymbol_slicePairSymbol.operator (D.sectionEquiv v) :
    Completion (SmoothSection D.pairs))) h2).trans ((Completion.coe_add _ _).symm.trans ?_)
  rw [map_sub, map_sub, map_smul, sectionEquiv_freeOperator, sub_neg_eq_add, sub_add_eq_add_sub]

include hA

/-- The operators on sections are complex linear for the parameter one. -/
private theorem sections_sub {v w : FrameFields D.isLocalFrameOn SpinorPair}
    (hw : D.sectionEquiv w = D.isComplexField.sections (D.sectionEquiv v)) (b : EReal) :
    D.isComplexField.sections (D.sectionEquiv (N b v - freeOperator hn v)) =
      D.sectionEquiv (N b w - freeOperator hn w) := by
  have h1 : extendedSection.symm ⇑w =
      extendedI D.isLocalFrameOn D.field (extendedSection.symm ⇑v) := by
    refine injective_toSection (funext fun y => ?_)
    exact (DFunLike.congr_fun hw y).trans (toSection_extendedI _ _).symm
  refine sections_sectionEquiv ?_
  rw [← h.apply_one, ← h.apply_one, h1, hA b v, extendedSection.symm_apply_apply]

/-- **The terms of switched operators** are complex linear early on. -/
theorem isComplexTerm_sliceTerms (δ : ℝ) (b : EReal) :
    D.IsComplexTerm (D.sliceTerms B δ (⊥, b)) :=
  isLinearTerm_of_isometry D.isComplexField D.isParallelSymbol_slicePairSymbol D.sectionEquiv
    (h.sliceTerms_add δ b) fun v w hw => by
      rw [map_sub D.sectionEquiv (_ - _), map_smul, map_sub D.isComplexField.sections, map_smul,
        h.sections_sub hA hw, map_sub D.sectionEquiv (_ - _), map_smul, hw]

/-- The terms of the equation along a path, which is switched early on, are complex linear. -/
private theorem isComplexTerm_weightedTerm (δ : ℝ) (b : EReal) (t : ℝ) :
    D.IsComplexTerm (weightedTerm D.sectionEquiv (hasRates_mul δ) (diagonal B ⊥ b) t) := by
  have h3 : weightedTerm D.sectionEquiv (hasRates_mul δ) (diagonal B ⊥ b) t =
      D.sliceTerms B δ (t + ⊥, t + b) := DFunLike.congr_fun (weightedTerm_diagonal
        (Ψ := D.metric.earlyEnd) (F := D.pairs) (U := D.sectionEquiv) (B := B) δ ⊥ b) t
  rw [h3, EReal.add_bot]
  exact h.isComplexTerm_sliceTerms hA δ (t + b)

/-- **Complex framings exist.** -/
theorem exists_isComplexEnd :
    ∃ c, IsComplexEnd A D.isLocalFrameOn D.field (fun t : ℝ => γ t) c := by
  obtain ⟨b, hb⟩ := h.exists_isFraming ⊥ 0
  have hQ (l) (hl : l ∈ evalForms D.Slice) : IsLinearMap ℝ fun v : slowPaths D.Slice 0 => l v :=
    ⟨fun v w => (isLinearMap_of_mem_evalForms hl).map_add v w,
      fun c v => (isLinearMap_of_mem_evalForms hl).map_smul c v⟩
  have hJ := isLinearMap_extendedI (he := D.isLocalFrameOn) (u := D.field)
  simp only [IsComplexEnd, ← switched_bot_zero]
  exact exists_isComplexFraming hb (h.switched_eq_iff ⊥ 0).1
    ⟨fun v w => funext fun t => hJ.map_add _ _, fun c v => funext fun t => hJ.map_smul _ _⟩
    (fun v hv => extendedI_mem_slowPaths hn D.field_ne_zero hv)
    (fun v _ => funext fun t => extendedI_extendedI D.field_ne_zero (v t))
    (fun v hv => hA.switched_extendedI 0 hv) hQ
    (fun v _ hv => eq_zero_of_evalForms hv) fun l hl => neg_comp_extendedI_mem_evalForms hl

/-- Complex framings on the paths with a small rate have the sign one. -/
private theorem hasSign_complexSigns {δ : ℝ} (hδ : 0 < δ)
    (hL : (D.cylinderOperator B δ ⊥ 0).IsFredholm)
    (hR : (D.slowSpaces hδ (hasRates_mul δ)).Realises (switched A γ ⊥ 0)
      (D.cylinderOperator B δ ⊥ 0))
    {c : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}
    (hc : c.IsComplexFraming (switched A γ ⊥ 0)
      (fun v t => extendedI D.isLocalFrameOn D.field (v t))
      (fun v t => extendedI D.isLocalFrameOn D.field (v t)) (slowPaths D.Slice δ)
      (slowPaths D.Slice δ) (evalForms D.Slice)) :
    (D.slowSpaces hδ (hasRates_mul δ)).HasSign (D.cylinderOperator B δ ⊥ 0)
      (complexSigns D.isComplexField.jetsI D.isComplexField.lpI) c 1 := by
  have h2 := h.isComplexTerm_weightedTerm hA δ 0
  rw [cylinderOperator_eq] at hL hR ⊢
  have h3 := (isSquareSpace_slowSections hδ (hasRates_mul δ)).hasSign_complexSigns
    D.isComplexField (hasRates_mul δ).contDiff D.isParallelSymbol_slicePairSymbol
      inner_slicePairSymbol slicePairSymbol_slicePairSymbol h2 hL hR (c := c)
        (Q₀ := evalForms D.Slice) (J := fun v t => extendedI D.isLocalFrameOn D.field (v t))
  refine h3 (fun u => ⟨⟨_, extendedI_mem_slowPaths hn D.field_ne_zero u.2⟩, rfl, fun t => ?_⟩) hc
  refine (sections_sectionEquiv (v := slowSections D.isLocalFrameOn δ u t) ?_).symm
  rw [coe_slowSections, extendedSection.symm_apply_apply]
  rfl

/-- **Complex framings have the sign one** after a small weight. -/
private theorem eventually_isSigned_complexSigns
    {c : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}
    (hc : IsComplexEnd A D.isLocalFrameOn D.field (fun t : ℝ => γ t) c) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ hδ : 0 < δ, IsSigned hδ (D.cylinderOperator B δ ⊥ 0)
      (complexSigns D.isComplexField.jetsI D.isComplexField.lpI) c 1 := by
  rw [IsComplexEnd, ← switched_bot_zero] at hc
  obtain ⟨k, l, ψ, Q, M, hc', hQ, hf⟩ := hc
  filter_upwards [h.eventually_realises, h.eventually_gains,
    eventually_all.2 fun j => eventually_mem_slowPaths (hf.1 j)] with δ h2 h3 h4 hδ
  obtain ⟨h5, h6⟩ := h2 hδ ⊥ 0
  exact ⟨hf.2.1, h.hasSign_complexSigns hA hδ h5 h6 ⟨k, l, ψ, Q, M, hc',
    fun v hv => hQ v (slowPaths_le hδ.le hv), (h3 ⊥ 0).isFraming (slowPaths_le hδ.le) hf h4⟩⟩

end AreTerms

private theorem even_of_isComplexEnd {γ : ℝ → BlownUp D.Slice}
    {c : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}
    (hc : IsComplexEnd A D.isLocalFrameOn D.field γ c) : Even c.m ∧ Even c.n := by
  obtain ⟨k, l, ψ, Q, M, rfl, -⟩ := hc
  exact ⟨even_two.mul_left k, even_two.mul_left l⟩

/-- Signs of borders are units. -/
private theorem isUnit_of_isSigned {δ : ℝ} {hδ : 0 < δ} {𝓛 : Type*} {β : 𝓛 → D.ZeroTerm}
    {σ : 𝓛 → 𝓛 → BorderFunction D.pairs.cylinder.jets (Lp SlicePair 2 D.metric.cylinder.volume)}
    {x y : 𝓛} {p q : EReal} {b : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)} {s : ℤ}
    (hb : IsSigned hδ (D.cylinderOperator B δ p q) (σ x y) b s) (hσ : D.AreSigns β σ)
    (h : D.cylinderOperator B δ p q ∈ D.cylinderOperators (β x) (β y)) : IsUnit s :=
  .of_mul_eq_one _ (hb.hasSign.mul_self (hσ.orients x y) h)

/-- The sign of a complex framing for signs which are multiples of the complex signs. -/
private theorem isSigned_of_complexSigns {δ : ℝ} {hδ : 0 < δ} {β₀ β₁ : D.ZeroTerm}
    {σ : BorderFunction D.pairs.cylinder.jets (Lp SlicePair 2 D.metric.cylinder.volume)}
    {c : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}
    (hc : IsSigned hδ (D.cylinderOperator B δ ⊥ 0)
      (complexSigns D.isComplexField.jetsI D.isComplexField.lpI) c 1)
    (h₀ : β₀ = D.sliceTerms B δ (⊥, ⊤)) (h₁ : β₁ = D.sliceTerms B δ (⊥, ⊥)) {e : ℤ}
    (h : IsMultiple e (D.cylinderOperators β₀ β₁)
      (complexSigns D.isComplexField.jetsI D.isComplexField.lpI) σ) :
    IsSigned hδ (D.cylinderOperator B δ ⊥ 0) σ c e :=
  ⟨hc.mem_evalForms, mul_one e ▸ hc.hasSign.of_isMultiple (cylinderOperator_mem
    tendsto_coe_add_bot (tendsto_coe_add_atTop EReal.zero_ne_bot) tendsto_coe_add_bot
      (tendsto_coe_add_atBot EReal.zero_ne_top) h₀ h₁) h⟩

namespace AreTerms

variable (h : AreTerms hT A γ K N k B) (hA : IsComplexLinear A γ)
  (hgap : ∀ τ x y, IsWeakEigenvector (-freeOperator hn + k ⊤ ⊤) 0 τ x y → x = 0 ∧ y = 0)
  {b f g : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}
  (hb : b.IsFraming (operatorAlong A (fun t : ℝ => γ t) fun _ => 0) (weightedPaths D.Slice)
    (weightedPaths D.Slice) (evalForms D.Slice))
  (hf : f.IsFraming (operatorAt A (γ ⊥)) (weightedPaths D.Slice) (weightedPaths D.Slice)
    (evalForms D.Slice))
  (hg : g.IsFraming (operatorAt A (γ ⊤)) (weightedPaths D.Slice) (weightedPaths D.Slice)
    (evalForms D.Slice))

include h hb hf hg in
/-- The borders of a path and of its ends have signs after a small weight. -/
private theorem eventually_exists_isSigned₃ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) σ σ₁ σ₂,
    (∃ s, IsSigned hδ (D.cylinderOperator B δ ⊤ 0) σ b s) ∧
    (∃ s, IsSigned hδ (D.cylinderOperator B δ 0 ⊥) σ₁ f s) ∧
      ∃ s, IsSigned hδ (D.cylinderOperator B δ 0 ⊤) σ₂ g s := by
  rw [← switched_top_zero] at hb
  rw [← switched_zero_bot] at hf
  rw [← switched_zero_top] at hg
  filter_upwards [h.eventually_exists_isSigned _ _ hb, h.eventually_exists_isSigned _ _ hf,
    h.eventually_exists_isSigned _ _ hg]
    with δ h1 h2 h3 hδ σ σ₁ σ₂ using ⟨h1 hδ σ, h2 hδ σ₁, h3 hδ σ₂⟩

include h hA hgap hb hf hg

/-- Complex framings glue with the same sign. -/
private theorem glues_iff {c c' : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}
    (hc : IsComplexEnd A D.isLocalFrameOn D.field (fun t : ℝ => γ t) c)
    (hc' : IsComplexEnd A D.isLocalFrameOn D.field (fun t : ℝ => γ t) c') (s : ℤ) :
    Glues A (fun t : ℝ => γ t) b c f g s ↔ Glues A (fun t : ℝ => γ t) b c' f g s := by
  have h2 := h.eventually_glues_iff.{0} hgap
  have h3 := eventually_exists_areSigns h.isSquareTerm h.adjoint_apply (𝓛 := Bool × Bool)
    fun z => (cond z.1 ⊤ ⊥, cond z.2 ⊤ ⊥)
  have h4 := h.eventually_exists_isSigned₃ hb hf hg
  have h5 := h.eventually_isSigned_complexSigns hA hc
  have h6 := h.eventually_isSigned_complexSigns hA hc'
  obtain ⟨δ, ⟨h2, h3⟩, ⟨h4, h5⟩, h6, hδ⟩ :=
    ((h2.and h3).and ((h4.and h5).and (h6.and self_mem_nhdsWithin))).exists
  obtain ⟨σ, hσ⟩ := h3
  obtain ⟨e, h7⟩ := hσ.exists_isMultiple (s := (false, true)) (t := (false, false))
    (h.isComplexTerm_sliceTerms hA δ ⊤) (h.isComplexTerm_sliceTerms hA δ ⊥)
  obtain ⟨⟨sb, hsb⟩, ⟨sf, hsf⟩, sg, hsg⟩ := h4 hδ (σ (true, true) (true, false))
    (σ (true, false) (false, false)) (σ (true, true) (false, true))
  have h8 {c} (hc : IsComplexEnd A D.isLocalFrameOn D.field (fun t : ℝ => γ t) c)
      (hs : IsSigned hδ (D.cylinderOperator B δ ⊥ 0)
        (complexSigns D.isComplexField.jetsI D.isComplexField.lpI) c 1) :=
    h2 hδ hσ (x := (true, false)) (x' := (false, false)) (y := (true, true)) (y' := (false, true))
      rfl rfl rfl rfl hsb (isSigned_of_complexSigns hs rfl rfl h7) hsf hsg
        (even_of_isComplexEnd hc).1 (even_of_isComplexEnd hc).2 s
  exact (h8 hc (h5 hδ)).trans (h8 hc' (h6 hδ)).symm

/-- **The sign of a path** is the product of the signs of its border and of the borders of its ends,
if the given signs are the complex signs of complex linear operators. -/
theorem eventually_isSign_iff :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) {𝓛 : Type u} {β : 𝓛 → D.ZeroTerm}
      {σ : 𝓛 → 𝓛 → BorderFunction D.pairs.cylinder.jets
        (Lp SlicePair 2 D.metric.cylinder.volume)},
      D.AreSigns β σ → ∀ {x x' y y' : 𝓛}, β x = D.sliceTerms B δ (⊤, ⊥) →
      β x' = D.sliceTerms B δ (⊥, ⊥) → β y = D.sliceTerms B δ (⊤, ⊤) →
      β y' = D.sliceTerms B δ (⊥, ⊤) →
      IsMultiple 1 (D.cylinderOperators (β y') (β x'))
          (complexSigns D.isComplexField.jetsI D.isComplexField.lpI) (σ y' x') →
      ∀ {sb sf sg : ℤ}, IsSigned hδ (D.cylinderOperator B δ ⊤ 0) (σ y x) b sb →
        IsSigned hδ (D.cylinderOperator B δ 0 ⊥) (σ x x') f sf →
        IsSigned hδ (D.cylinderOperator B δ 0 ⊤) (σ y y') g sg → ∀ s,
          IsSign A D.isLocalFrameOn D.field (fun t : ℝ => γ t) b f g s ↔
            s = (-1) ^ (b.m * (f.m + f.n)) * (sb * sf * sg) := by
  obtain ⟨c, hc⟩ := h.exists_isComplexEnd hA
  filter_upwards [h.eventually_glues_iff.{u} hgap, h.eventually_isSigned_complexSigns hA hc]
    with δ h2 h3 hδ 𝓛 β σ hσ x x' y y' hx hx' hy hy' h4 sb sf sg hsb hsf hsg s
  have hsc := isSigned_of_complexSigns (h3 hδ) hy' hx' h4
  have h6 (c') (hc' : IsComplexEnd A D.isLocalFrameOn D.field (fun t : ℝ => γ t) c') (s) :
      Glues A (fun t : ℝ => γ t) b c' f g s ↔
        s = (-1) ^ (b.m * (f.m + f.n)) * (sb * sf * sg) :=
    (h.glues_iff hA hgap hb hf hg hc' hc s).trans ((h2 hδ hσ hx hx' hy hy' hsb hsc hsf hsg
      (even_of_isComplexEnd hc).1 (even_of_isComplexEnd hc).2 s).trans (by rw [one_mul]))
  have h7 : IsUnit ((-1) ^ (b.m * (f.m + f.n)) * (sb * sf * sg)) := by
    have t0 := tendsto_coe_add_atTop EReal.zero_ne_bot
    have t1 := tendsto_coe_add_atBot EReal.zero_ne_top
    have ub := isUnit_of_isSigned hsb hσ (cylinderOperator_mem tendsto_coe_add_top t0
      tendsto_coe_add_top t1 hy hx)
    have uf := isUnit_of_isSigned hsf hσ (cylinderOperator_mem t0 tendsto_coe_add_bot t1
      tendsto_coe_add_bot hx hx')
    have ug := isUnit_of_isSigned hsg hσ (cylinderOperator_mem t0 tendsto_coe_add_top t1
      tendsto_coe_add_top hy hy')
    exact (isUnit_one.neg.pow _).mul ((ub.mul uf).mul ug)
  constructor
  · rintro ⟨-, ⟨c', hc', h8⟩, -⟩
    exact (h6 c' hc' s).1 h8
  · rintro rfl
    exact ⟨h7, ⟨c, hc, (h6 c hc _).2 rfl⟩, fun c' τ hc' _ h8 => (h6 c' hc' τ).1 h8⟩

end AreTerms

end ComplementaryLemmas.MonopoleReference
