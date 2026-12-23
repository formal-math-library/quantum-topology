/-
The operators that orient monopoles on paths in weighted spaces of square integrable sections.
-/
import Canon.Lemmas.ComplementaryLemmas.MonopoleFloer.Reference.Terms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.FlowTerm

/-!
# Weighted square integrable paths

In the literature the operators that orient critical points act on spaces `exp (-ε t) L²` over the
cylinder, for a small positive `ε`.  The official operators act on smooth paths that decay late and
grow less than every exponential early.  Here a border frames an operator on the official paths if
and only if it does so on the smooth elements of `exp (-ε t) L²`, and two borders have the same
relative sign on both.

## Main definition

* `ComplementaryLemmas.MonopoleReference.squarePaths D ε`: the smooth elements of `exp (-ε t) L²`.

## Main results

* `ComplementaryLemmas.MonopoleReference.mem_squarePaths_iff`: the elements.
* `ComplementaryLemmas.MonopoleReference.eventually_isFraming_endOperator_iff`: the framings and their
  relative signs.
-/

open Set Module Filter Topology UniformSpace Manifold MeasureTheory MonopoleFloer
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SingularInstanton (Border relSign)
open FurtherProofs.MonopoleKnot FurtherProofs.MonopoleKnot.SliceDatum
open FurtherProofs.InstantonKnot
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace ComplementaryLemmas.MonopoleReference

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {X : Type*} [AddCommGroup X] [Module ℝ X] {U₀ : Submodule ℝ X}
  {φ : ℝ → ℝ}

/-- **The operator `d/dt - A + B(t)`** is realised over the cylinder, if the square integrable weak
solutions with a good right-hand side are good. -/
private theorem realises_of_memLp {Φ : U₀ →ₗ[ℝ] ℝ → SmoothSection F} {A : End ℝ (SmoothSection F)}
    {L : F.cylinder.jets →L[ℝ] Lp V 2 T.cylinder.volume}
    {B B' : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)} {D : X → X}
    (h : IsSquareSpace Φ φ) (hφ : ContDiff ℝ ∞ φ) (hA : A.IsSymmetric) (hL : IsTimeOperator A L)
    (hB' : ∀ t, B' t = B t - deriv φ t • ContinuousLinearMap.id ℝ _)
    (hlin : IsLinearMap ℝ fun u : U₀ => D u)
    (hD : ∀ u f : U₀, D u = f → IsWeak toCompletion (-(toCompletion ∘ₗ A)) B
      (fun t => (Φ f t : Completion (SmoothSection F))) fun t => Φ u t)
    (hgood : ∀ (f : U₀) (x : ℝ → Completion (SmoothSection F)), Continuous x →
      MemLp (fun t => Real.exp (φ t) • x t) 2 volume →
      IsWeak toCompletion (-(toCompletion ∘ₗ A)) B (fun t => (Φ f t : Completion _)) x →
        ∃ u : U₀, (∀ t, (Φ u t : Completion (SmoothSection F)) = x t) ∧ D u = f) :
    (h.weakSpaces hφ).Realises D (L + F.sliceTerm B' ∘L F.cylinder.jetValue) where
  isLinearMap := hlin
  exists_weak u f hf := by
    have hc (u : U₀) := hφ.continuous.rexp.smul (h.continuous u)
    have h1 := (hD u f hf).expSmul fun t => (hφ.differentiable (by simp) t).hasDerivAt
    simp only [← hB'] at h1
    obtain ⟨J, hJ, hJ'⟩ := hL.exists_jet_of_isWeak (hc f) (h.memLp f) (hc u) (h.memLp u) h1
    refine ⟨J, F.sliceEquiv.injective (Lp.ext ?_), F.sliceEquiv.injective (Lp.ext ?_)⟩
    · exact (MetricBundle.coeFn_sliceEquiv_jetValue J).trans
        (hJ ▸ (h.coeFn_sliceEquiv_value hφ u).symm)
    · exact hJ'.trans (h.coeFn_sliceEquiv_value hφ f).symm
  exists_good J f hf := by
    have h0 := h.coeFn_sliceEquiv_value hφ f
    rw [← hf] at h0
    have h1 := hL.isWeak hA (hφ.continuous.rexp.smul (h.continuous f)) h0
    have h2 (t : ℝ) : Real.exp (φ t) • Real.exp (-φ t) • F.slicePath J t = F.slicePath J t := by
      rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
    obtain ⟨u, hux, hu⟩ := hgood f (fun t => Real.exp (-φ t) • F.slicePath J t)
      (hφ.continuous.neg.rexp.smul (F.slicePath J).continuous)
      (by
        simp only [h2]
        exact (memLp_congr_ae (MetricBundle.coeFn_sliceEquiv_jetValue J)).1 (Lp.memLp _))
      (.of_expSmul (fun t => (hφ.differentiable (by simp) t).hasDerivAt)
        (by
          simp only [h2, ← hB']
          exact h1))
    refine ⟨u, F.sliceEquiv.injective (Lp.ext ?_), hu⟩
    have h3 : (fun t => Real.exp (φ t) • (Φ u t : Completion (SmoothSection F))) = F.slicePath J :=
      funext fun t => (congrArg _ (hux t)).trans (h2 t)
    have h4 := h.coeFn_sliceEquiv_value hφ u
    rw [h3] at h4
    exact (MetricBundle.coeFn_sliceEquiv_jetValue J).trans h4.symm

/-- **Operators on paths of vectors** are realised over the cylinder, if the square integrable weak
solutions with a good right-hand side are good. -/
private theorem realises_evolution_of_memLp {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℝ S] {U : S ≃ₗᵢ[ℝ] SmoothSection F} {Φ : U₀ →ₗ[ℝ] ℝ → S}
    {β : Fin n → V →L[ℝ] V} {A : End ℝ S} {hA : SolvableOperator A} {a b : ℝ}
    {B : ℝ →ᵇ Completion S →L[ℝ] Completion S} {D : X → X} {K : ℝ → End ℝ S}
    (h : IsSquareSpace (pathsCongr U Φ) φ) (hφ : HasRates φ a b) (hβ : IsParallelSymbol F F β)
    (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
    (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p)
    (hβA : ∀ v, (-hβ.operator) (U v) = U (A v)) (hK : IsOrderZero hA K B)
    (hlin : IsLinearMap ℝ fun u : U₀ => D u)
    (hD : ∀ u w : U₀, D u = w ↔ SolvesPath A K (Φ w) (Φ u))
    (hgood : ∀ (f : U₀) (x : ℝ → Completion S), Continuous x →
      MemLp (fun t => Real.exp (φ t) • completionCongr U (x t)) 2 volume →
      IsWeak toCompletion (-(toCompletion ∘ₗ A)) B (fun t => (Φ f t : Completion S)) x →
        ∃ u : U₀, (∀ t, (Φ u t : Completion S) = x t) ∧ SolvesPath A K (Φ f) (Φ u)) :
    (h.weakSpaces hφ.contDiff).Realises D (F.evolution β (weightedTerm U hφ B)) := by
  have hw (f : U₀) (x : ℝ → Completion S) :
      IsWeak toCompletion (-(toCompletion ∘ₗ (-hβ.operator)))
        ((termCongr U).compLeftContinuousBounded ℝ B)
        (fun t => (pathsCongr U Φ f t : Completion (SmoothSection F)))
        (fun t => completionCongr U (x t)) ↔
      IsWeak toCompletion (-(toCompletion ∘ₗ A)) B (fun t => (Φ f t : Completion S)) x := by
    simp only [coe_pathsCongr]
    exact isWeak_termCongr_iff hβA
  refine realises_of_memLp h hφ.contDiff (A := -hβ.operator)
    (B := (termCongr U).compLeftContinuousBounded ℝ B) (fun v w => ?_) (hβ.isTimeOperator hs hcl)
    (fun t => rfl) hlin (fun u f hf => ?_) fun f x hx hx' hxw => ?_
  · obtain ⟨v, rfl⟩ := U.surjective v
    obtain ⟨w, rfl⟩ := U.surjective w
    rw [hβA, hβA, U.inner_map_map, U.inner_map_map]
    exact hA.isSymmetric v w
  · simpa only [coe_pathsCongr] using (hw f _).2 (hK.isWeak ((hD u f).1 hf))
  · obtain ⟨y, rfl⟩ : ∃ y : ℝ → Completion S, x = fun t => completionCongr U (y t) :=
      ⟨fun t => (completionCongr U).symm (x t), funext fun t =>
        ((completionCongr U).apply_symm_apply _).symm⟩
    obtain ⟨u, hu, hu'⟩ := hgood f y ((completionCongr U).comp_continuous_iff.1 hx) hx'
      ((hw f y).1 hxw)
    exact ⟨u, fun t => (coe_pathsCongr u t).trans (congrArg _ (hu t)), (hD u f).2 hu'⟩

end General

section Smooth

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

omit [ConnectedSpace Y] in
/-- The sections of a smooth path are continuous in the time. -/
private theorem continuous_smoothSections (v : smoothExtendedPaths Y) :
    Continuous fun t => (smoothSections he v t : Completion (FrameFields he SpinorPair)) := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  have hn := SeibergWitten.contMDiff_direction e.isFrame u hu hu0
  have hT := solvableOperator_freeOperator hu hu0 hn
  simpa only [hT.embed_zero] using (isJetScale_freeOperator hu hu0 hn hT).continuous_embed
    (isSmoothFamily_extendedSection_iff.2 v.2) 0

/-- **Weak solutions** with a smooth right-hand side are smooth paths. -/
private theorem exists_smoothSections_eq
    {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)}
    {hT : SolvableOperator (freeOperator (he := he) hn)} {K : ℝ → End ℝ (FrameFields he SpinorPair)}
    {B : ℝ →ᵇ Completion (FrameFields he SpinorPair) →L[ℝ] Completion (FrameFields he SpinorPair)}
    (hK : IsOrderZero hT K B) (f : smoothExtendedPaths Y)
    {x : ℝ → Completion (FrameFields he SpinorPair)} (hx : Continuous x)
    (hw : IsWeak toCompletion (-(toCompletion ∘ₗ freeOperator hn)) B
      (fun t => (smoothSections he f t : Completion _)) x) :
    ∃ v : smoothExtendedPaths Y, (∀ t, (smoothSections he v t : Completion _) = x t) ∧
      SolvesPath (freeOperator hn) K (smoothSections he f) (smoothSections he v) := by
  obtain ⟨o, e, rfl⟩ := FurtherProofs.PropertyP.exists_orientedFrame he
  have hJ := isJetScale_freeOperator hu hu0 hn hT
  have hcore := hasSmoothCore_freeOperator hu hu0 hn hT
  obtain ⟨p, hp, hsol, hpx⟩ := hK.exists_contDiff hcore
    ((hJ.isSmoothFamily_iff hcore).1 (isSmoothFamily_extendedSection_iff.2 f.2)) hx hw
  have h (t : ℝ) : extendedSection (extendedSection.symm ⇑(p t)) = ⇑(p t) :=
    extendedSection.apply_symm_apply _
  obtain ⟨v, rfl⟩ : ∃ v, smoothSections e.isFrame v = p := by
    have h1 : FarTopology.InstantonClosed.IsSmoothFamily
        fun t => extendedSection (extendedSection.symm ⇑(p t)) := by
      simpa only [h] using (hJ.isSmoothFamily_iff hcore).2 hp
    exact ⟨⟨_, isSmoothFamily_extendedSection_iff.1 h1⟩, funext fun t => FrameFields.ext' (h t)⟩
  exact ⟨v, hpx, hsol⟩

end Smooth

attribute [local instance] normedSections innerSections

variable {D : SliceDatum} {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞
    (direction D.isLocalFrameOn D.field)} {hT : SolvableOperator (freeOperator hn)}
  {A : ℝ → BlownUp D.Slice → Extended D.Slice → Extended D.Slice} {γ : EReal → BlownUp D.Slice}
  {K N : EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
  {k : EReal → EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
  {B : C(EReal × EReal, D.TripleTerm)} {ε : ℝ}

variable (D) in
/-- The sections of a smooth path after the weight `exp (ε t)`. -/
private def weightedSections (ε : ℝ) :
    smoothExtendedPaths D.Slice →ₗ[ℝ] ℝ → Completion (SmoothSection D.pairs) :=
  LinearMap.pi fun t => Real.exp (ε * t) • toCompletion ∘ₗ LinearMap.proj t ∘ₗ
    pathsCongr D.sectionEquiv (smoothSections D.isLocalFrameOn)

variable (D) in
/-- The smooth paths `v` for which `exp (ε t) v` is square integrable over the cylinder. -/
def squarePaths (ε : ℝ) : Submodule ℝ (ExtendedPath D.Slice) :=
  Submodule.map (smoothExtendedPaths D.Slice).subtype <| Submodule.comap (weightedSections D ε)
    { carrier := {f | MemLp f 2 volume}
      zero_mem' := MemLp.zero
      add_mem' := fun h h' => h.add h'
      smul_mem' := fun c _ h => h.const_smul c }

variable (D ε) in
theorem squarePaths_le : squarePaths D ε ≤ smoothExtendedPaths D.Slice := by
  rintro _ ⟨v, -, rfl⟩
  exact v.2

variable (D ε) in
/-- The sections of an element. -/
private def squareSections : squarePaths D ε →ₗ[ℝ] ℝ → FrameFields D.isLocalFrameOn SpinorPair :=
  smoothSections D.isLocalFrameOn ∘ₗ Submodule.inclusion (squarePaths_le D ε)

private theorem slowPaths_le_squarePaths (hε : 0 < ε) :
    slowPaths D.Slice ε ≤ squarePaths D ε := fun v hv =>
  ⟨⟨v, slowPaths_le_smooth ε hv⟩,
    (isSquareSpace_slowSections (D := D) hε (hasRates_mul ε)).memLp ⟨v, hv⟩, rfl⟩

/-- The sections of a smooth path over the slice are continuous in the time. -/
private theorem continuous_pathsCongr (v : smoothExtendedPaths D.Slice) :
    Continuous fun t => (pathsCongr D.sectionEquiv (smoothSections D.isLocalFrameOn) v t :
      Completion (SmoothSection D.pairs)) := by
  simp only [coe_pathsCongr]
  exact (completionCongr D.sectionEquiv).continuous.comp
    (continuous_smoothSections D.contMDiff_field D.field_ne_zero _)

/-- **The smooth elements of `exp (-ε t) L²`** are square integrable over the cylinder after the
weight. -/
private theorem isSquareSpace_squarePaths (hε : 0 < ε) :
    IsSquareSpace (pathsCongr D.sectionEquiv (squareSections D ε)) (fun t => ε * t) where
  injective v w h := Subtype.ext <| funext fun t => extendedSection.injective <|
    congrArg DFunLike.coe (D.sectionEquiv.injective (congrFun h t))
  continuous v := continuous_pathsCongr (Submodule.inclusion (squarePaths_le D ε) v)
  memLp := by
    rintro ⟨_, v, hv, rfl⟩
    exact hv
  exists_eq_smul {θ} hθ hs v := by
    obtain ⟨u, hu⟩ :=
      (isSquareSpace_slowSections (D := D) hε (hasRates_mul ε)).exists_eq_smul hθ hs v
    exact ⟨⟨u, slowPaths_le_squarePaths hε u.2⟩, hu⟩

/-- **The elements** are the smooth paths `v` for which `exp (ε t) v` is in `L²` of the cylinder. -/
theorem mem_squarePaths_iff {v : ExtendedPath D.Slice} : v ∈ squarePaths D ε ↔
    v ∈ smoothExtendedPaths D.Slice ∧ MemLp (fun p : ℝ × D.Slice => Real.exp (ε * p.1) •
      ((v p.1).1 p.2, (v p.1).2.1 p.2, (v p.1).2.2 p.2)) 2 (volume.prod (frameVolume D.frame)) := by
  have := SeibergWitten.isFiniteMeasure_frameVolume D.isLocalFrameOn
  have h (v : smoothExtendedPaths D.Slice) : MemLp (weightedSections D ε v) 2 volume ↔
      MemLp (fun p : ℝ × D.Slice => Real.exp (ε * p.1) •
        ((v.1 p.1).1 p.2, (v.1 p.1).2.1 p.2, (v.1 p.1).2.2 p.2)) 2
          (volume.prod (frameVolume D.frame)) := by
    have hv := isSmoothFamily_extendedSection_iff.2 v.2
    have hc : Continuous fun p : ℝ × D.Slice =>
        Real.exp (ε * p.1) • extendedSection (v.1 p.1) p.2 :=
      (by fun_prop : Continuous fun p : ℝ × D.Slice => Real.exp (ε * p.1)).smul hv.continuous
    have h1 : Continuous (weightedSections D ε v) :=
      (by fun_prop : Continuous fun t => Real.exp (ε * t)).smul (continuous_pathsCongr v)
    have h2 (t : ℝ) : ‖weightedSections D ε v t‖ ^ 2 =
        ∫ y, ‖‖Real.exp (ε * t) • extendedSection (v.1 t) y‖ ^ 2‖ ∂frameVolume D.frame := by
      have h3 : ‖weightedSections D ε v t‖ =
          Real.exp (ε * t) * ‖smoothSections D.isLocalFrameOn v t‖ := by
        refine (norm_smul _ _).trans (congrArg₂ _ (Real.norm_of_nonneg (Real.exp_pos _).le) ?_)
        exact (Completion.norm_coe _).trans (D.sectionEquiv.norm_map _)
      rw [h3, mul_pow, ← real_inner_self_eq_norm_sq, FrameFields.inner_def, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y => ?_)
      simp [norm_smul, mul_pow, coe_smoothSections]
    have h3 : (extendedValue ∘ fun p : ℝ × D.Slice => Real.exp (ε * p.1) •
        ((v.1 p.1).1 p.2, (v.1 p.1).2.1 p.2, (v.1 p.1).2.2 p.2)) =
          fun p => Real.exp (ε * p.1) • extendedSection (v.1 p.1) p.2 :=
      funext fun p => map_smul extendedValue _ _
    rw [memLp_two_iff_integrable_sq_norm h1.aestronglyMeasurable,
      ← extendedValue.lipschitz.memLp_comp_iff_of_antilipschitz extendedValue.antilipschitz
        (map_zero _), h3, memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable,
      integrable_prod_iff (by exact (hc.norm.pow 2).aestronglyMeasurable)]
    simp only [h2]
    exact (and_iff_right (.of_forall fun t => ((hc.norm.pow 2).comp (by fun_prop :
      Continuous fun y : D.Slice => (t, y))).integrable_of_hasCompactSupport
        (.of_compactSpace _))).symm
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v.2, (h v).1 hv⟩
  · rintro ⟨hv, hv'⟩
    exact ⟨⟨v, hv⟩, (h ⟨v, hv⟩).2 hv', rfl⟩

variable (D) in
/-- The smooth elements of `exp (-ε t) L²` as square integrable sections over the cylinder, after
the weight. -/
private def squareSpaces (hε : 0 < ε) : WeakSpaces (squarePaths D ε) D.pairs.cylinder.jets
    (Lp SlicePair 2 D.metric.cylinder.volume) :=
  (isSquareSpace_squarePaths hε).weakSpaces (hasRates_mul ε).contDiff

/-- The value of a slow path. -/
private theorem value_inclusion (hε : 0 < ε) (v : slowPaths D.Slice ε) :
    (squareSpaces D hε).value (Submodule.inclusion (slowPaths_le_squarePaths hε) v) =
      (D.slowSpaces hε (hasRates_mul ε)).value v := rfl

namespace AreTerms

variable (h : AreTerms hT A γ K N k B)

include h

/-- **Switched operators** on these paths are realised over the cylinder. -/
private theorem realises_squareSpaces (hε : 0 < ε) (a b : EReal) :
    (squareSpaces D hε).Realises (switched A γ a b) (D.cylinderOperator B ε a b) := by
  rw [cylinderOperator_eq]
  have h1 := h.switched_eq_iff_smooth a b
  let i := Submodule.inclusion (squarePaths_le D ε)
  refine realises_evolution_of_memLp (isSquareSpace_squarePaths hε) (hasRates_mul ε)
    D.isParallelSymbol_slicePairSymbol inner_slicePairSymbol slicePairSymbol_slicePairSymbol
      (fun v => (sectionEquiv_freeOperator v).symm) (h.isSquareTerm.isOrderZero a b)
        ⟨fun v w => h1.1.map_add (i v) (i w), fun c v => h1.1.map_smul c (i v)⟩
          (fun v w => h1.2 (i v) (i w)) fun f x hx hx' hw => ?_
  obtain ⟨v, hv, hv'⟩ := exists_smoothSections_eq D.contMDiff_field D.field_ne_zero
    (h.isSquareTerm.isOrderZero a b) (i f) hx hw
  have h2 : MemLp (fun t => Real.exp (ε * t) • (pathsCongr D.sectionEquiv
      (smoothSections D.isLocalFrameOn) v t : Completion (SmoothSection D.pairs))) 2 volume := by
    simpa only [coe_pathsCongr, hv] using hx'
  exact ⟨⟨v, v, h2, rfl⟩, hv, hv'⟩

/-- **Solutions gain decay** from these paths. -/
private theorem gains_slowPaths (hε : 0 < ε) {a b : EReal}
    (hr : (D.slowSpaces hε (hasRates_mul ε)).Realises (switched A γ a b)
      (D.cylinderOperator B ε a b)) :
    Gains (squarePaths D ε) (slowPaths D.Slice ε) (switched A γ a b) := by
  intro u hu hf
  obtain ⟨J, hJ, hJ'⟩ := (h.realises_squareSpaces hε a b).exists_weak ⟨u, hu⟩
    (Submodule.inclusion (slowPaths_le_squarePaths hε) ⟨_, hf⟩) rfl
  obtain ⟨v, hv, -⟩ := hr.exists_good J ⟨_, hf⟩ hJ'
  have h1 : u = v := congrArg Subtype.val <|
    (squareSpaces D hε).value_injective (hJ.symm.trans (hv.trans (value_inclusion hε v).symm))
  exact h1 ▸ v.2

/-- **The smooth elements of `exp (-ε t) L²`** give the same framings as the official paths, and
the same relative signs of these. -/
theorem eventually_isFraming_squarePaths_iff : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (a b : EReal)
    {f g : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)},
    (∀ j, f.ψ j ∈ slowPaths D.Slice ε) → (∀ j, g.ψ j ∈ slowPaths D.Slice ε) →
      (f.IsFraming (switched A γ a b) (squarePaths D ε) (squarePaths D ε) (evalForms D.Slice) ↔
        f.IsFraming (switched A γ a b) (weightedPaths D.Slice) (weightedPaths D.Slice)
          (evalForms D.Slice)) ∧
      relSign (switched A γ a b) (squarePaths D ε) (squarePaths D ε) (evalForms D.Slice) f g =
        relSign (switched A γ a b) (weightedPaths D.Slice) (weightedPaths D.Slice)
          (evalForms D.Slice) f g := by
  filter_upwards [self_mem_nhdsWithin, h.eventually_realises, h.eventually_gains,
    h.eventually_isFraming_zero] with ε hε h1 h2 h3 a b f g hf hg
  obtain ⟨h4, h5⟩ := h1 hε a b
  have h6 := h.gains_slowPaths hε h5
  have h7 := slowPaths_le_squarePaths (D := D) hε
  have key {f : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}
      (hf : ∀ j, f.ψ j ∈ slowPaths D.Slice ε) :
      (f.IsFraming (switched A γ a b) (squarePaths D ε) (squarePaths D ε) (evalForms D.Slice) ↔
        f.IsFraming (switched A γ a b) (slowPaths D.Slice ε) (slowPaths D.Slice ε)
          (evalForms D.Slice)) ∧
      (f.IsFraming (switched A γ a b) (slowPaths D.Slice 0) (slowPaths D.Slice 0)
          (evalForms D.Slice) ↔
        f.IsFraming (switched A γ a b) (slowPaths D.Slice ε) (slowPaths D.Slice ε)
          (evalForms D.Slice)) :=
    ⟨⟨fun h8 => h6.isFraming h7 h8 hf, (h.realises_squareSpaces hε a b).isFraming_of_le h4 h6 h7
      (D.slowSpaces hε (hasRates_mul ε)).denseRange_value fun l hl => ⟨fun v w =>
        (isLinearMap_of_mem_evalForms hl).map_add v w, fun c v =>
          (isLinearMap_of_mem_evalForms hl).map_smul c v⟩⟩,
      fun h8 => (h2 a b).isFraming (slowPaths_le hε.le) h8 hf, h3 a b⟩
  obtain ⟨k1, k2⟩ := key hf
  obtain ⟨l1, l2⟩ := key hg
  refine ⟨k1.trans k2.symm, ?_⟩
  by_cases h8 : f.IsFraming (switched A γ a b) (slowPaths D.Slice ε) (slowPaths D.Slice ε)
      (evalForms D.Slice) ∧ g.IsFraming (switched A γ a b) (slowPaths D.Slice ε)
        (slowPaths D.Slice ε) (evalForms D.Slice)
  · exact (relSign_eq_of_le h7 (k1.2 h8.1) (l1.2 h8.2) h8.1 h8.2).symm.trans
      (relSign_eq_of_le (slowPaths_le hε.le) (k2.2 h8.1) (l2.2 h8.2) h8.1 h8.2)
  · exact (if_neg fun h9 => h8 ⟨k1.1 h9.1, l1.1 h9.2.1⟩).trans
      (if_neg fun h9 => h8 ⟨k2.1 h9.1, l2.1 h9.2.1⟩).symm

end AreTerms

/-- **The operator that orients a point** has the same framings on the smooth elements of
`exp (-ε t) L²`, with the same relative signs. -/
theorem eventually_isFraming_endOperator_iff {c : BlownUp D.Slice} (hc : IsConfiguration D.frame c)
    {f g : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}
    (hf : ∀ j, f.ψ j ∈ weightedPaths D.Slice) (hg : ∀ j, g.ψ j ∈ weightedPaths D.Slice) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      let P := endOperator D.isLocalFrameOn D.field D.perturbation c
      let W := weightedPaths D.Slice
      (f.IsFraming P (squarePaths D ε) (squarePaths D ε) (evalForms D.Slice) ↔
          f.IsFraming P W W (evalForms D.Slice)) ∧
        relSign P (squarePaths D ε) (squarePaths D ε) (evalForms D.Slice) f g =
          relSign P W W (evalForms D.Slice) f g := by
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn _ D.contMDiff_field D.field_ne_zero
  obtain ⟨-, K, N, k, B, h⟩ := exists_areTerms_point
    (solvableOperator_of_isLocalFrameOn D.contMDiff_field D.field_ne_zero hn) hc 1
  rw [multipleHessian_one] at h
  filter_upwards [h.eventually_isFraming_squarePaths_iff,
    eventually_all.2 fun j => eventually_mem_slowPaths (hf j),
    eventually_all.2 fun j => eventually_mem_slowPaths (hg j)] with ε h1 h2 h3
  have h4 := h1 0 ⊥ h2 h3
  rwa [switched_zero_bot] at h4

end ComplementaryLemmas.MonopoleReference
