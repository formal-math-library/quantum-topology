/-
Tests for the series of configuration space integrals.
-/
import Canon.Jacobi.ConfigurationSeries
import Canon.Jacobi.ConfigurationIntegral.Sanity
import Canon.Jacobi.Space.Sanity
import Canon.Lemmas.Checks.Witnesses.ConfigurationLabels
import Canon.Lemmas.RingTheory.GradedCompletion
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold.Propagator.Sanity
import Canon.Lemmas.Checks.Jacobi.SymmetricAlgebra
import Canon.Lemmas.FurtherTheory.KKT.ThetaFace
import Canon.Lemmas.Jacobi.Vacuum.LogConnected
import Canon.Manifold3.KKTInvariant.Witnesses.TurnedFraming

/-!
# Tests for `Canon.Jacobi.ConfigurationSeries`

* the theta graph and a chord between two legs have no loop, the dumbbell and the lollipop have
  one; without legs this says that no slot is paired with one of its own vertex;
* in every degree the series is the sum over the isomorphism classes `Γ` of graphs without loops
  with the weights `I(Γ)/|Aut Γ|`, and the namings are the permutations of the slots that carry
  vertices to vertices;
* there are exactly six namings of the theta graph, the only graph without loops on two
  vertices, and so `6 * 12 = 72` namings in all, twelve being its number of automorphisms;
* in degree one it is a seventy-second of the sum over these six; it begins with one, is unique,
  and is one for Gauss's propagator of the three-sphere; so zero is not that series, and the zero
  form, which is no propagator, has none;
* every propagator has exactly one series;
* it only reads the form at pairs of distinct points; the integrand of the terms of degree `d` is
  homogeneous of degree `3 d` in the form;
* in degree one it is `I(Θ)/12` times the class of the theta graph, which is not zero, so the
  series of a form with `I(Θ) ≠ 0` is not one;
* in degree two it has the class of two disjoint theta graphs with the coefficient `I(Θ)²/288`,
  besides connected graphs; for a turned framing of the three-sphere `I(Θ)` is one, so that series
  is not a sum over connected graphs.
-/

noncomputable section

namespace Jacobi.ConfigurationSeriesSanity

open Module Diagram ConfigurationIntegralSanity
open FurtherNotions.GraphNamings (IsIsomorphic automorphismCount renamings)
open scoped Manifold ContDiff

/-- The slots of two vertices with a loop at each and an edge between them. -/
def dumbbellSlots : Fin 2 × Fin 3 → Fin 2 × Fin 3 :=
  fun h => if h.2 = 0 then (1 - h.1, 0) else (h.1, 3 - h.2)

theorem dumbbellSlots_dumbbellSlots : ∀ h, dumbbellSlots (dumbbellSlots h) = h := by decide

theorem dumbbellSlots_ne : ∀ h, dumbbellSlots h ≠ h := by decide

/-- The dumbbell. -/
def dumbbell : Diagram (Fin 2) Empty where
  pair := Equiv.sumCongr ⟨dumbbellSlots, dumbbellSlots, dumbbellSlots_dumbbellSlots,
    dumbbellSlots_dumbbellSlots⟩ (Equiv.refl Empty)
  pair_pair x := by
    rcases x with h | e
    · simp [dumbbellSlots_dumbbellSlots]
    · exact e.elim
  pair_ne x := by
    rcases x with h | e
    · simp [dumbbellSlots_ne]
    · exact e.elim

/-- Without legs: no slot is paired with a slot of its own vertex. -/
theorem hasNoLoop_iff_slotPair {V : Type*} (D : Diagram V Empty) :
    D.HasNoLoop ↔ ∀ h, (D.slotPair h).1 ≠ h.1 := by
  have key : ∀ h : V × Fin 3, vertexOf (D.pair (Sum.inl h)) = Sum.inl (D.slotPair h).1 := by
    intro h
    rcases hx : D.pair (Sum.inl h) with a | e
    · simp [slotPair, hx, vertexOf]
    · exact e.elim
  constructor
  · intro hD h e
    exact hD (Sum.inl h) ((key h).trans (congrArg Sum.inl e))
  · rintro hD (h | e)
    · rw [key]
      exact fun e => hD h (Sum.inl_injective e)
    · exact e.elim

/-- A trivalent vertex with a loop and one leg. -/
def lollipop : Diagram (Fin 1) (Fin 1) where
  pair := Equiv.swap (Sum.inl (0, 0)) (Sum.inl (0, 1)) * Equiv.swap (Sum.inl (0, 2)) (Sum.inr 0)
  pair_pair := by decide
  pair_ne := by decide

/-- Example and non-example with legs: one chord between two legs has no loop, the lollipop has
one. -/
theorem hasNoLoop_singleChord : singleChord.HasNoLoop ∧ ¬ lollipop.HasNoLoop := by
  unfold HasNoLoop IsLoopFree
  decide

/-- Example: a theta graph has no loop. -/
theorem hasNoLoop_joined (π : Equiv.Perm (Fin 3)) : (joined π).HasNoLoop := by
  rw [hasNoLoop_iff_slotPair]
  rintro ⟨v, i⟩
  rw [slotPair_joined]
  fin_cases v <;> simp [joinedSlots]

/-- Non-example: the dumbbell has a loop. -/
theorem not_hasNoLoop_dumbbell : ¬ dumbbell.HasNoLoop :=
  fun h => (hasNoLoop_iff_slotPair _).1 h (0, 1) rfl

/-- Value: the graphs without loops on two named vertices are the six namings of the theta
graph. -/
theorem loopless_eq_thetas :
    {D : Diagram (Fin 2) Empty | D.HasNoLoop} = Set.range joined ∧ Function.Injective joined := by
  refine ⟨Set.ext fun D => ⟨fun hD => ?_, fun ⟨π, hπ⟩ => hπ ▸ hasNoLoop_joined π⟩, fun π π' h => ?_⟩
  · have hl : ∀ v i, (D.slotPair (v, i)).1 = 1 - v := by
      intro v i
      have h1 : (D.slotPair (v, i)).1 ≠ v := (hasNoLoop_iff_slotPair D).1 hD (v, i)
      omega
    have hp : ∀ h, D.slotPair (D.slotPair h) = h := fun h => by simp [slotPair]
    let π : Equiv.Perm (Fin 3) :=
      { toFun := fun i => (D.slotPair (0, i)).2
        invFun := fun i => (D.slotPair (1, i)).2
        left_inv := fun i => by
          have h : D.slotPair (0, i) = (1, (D.slotPair (0, i)).2) := Prod.ext (hl 0 i) rfl
          simp [← h, hp]
        right_inv := fun i => by
          have h : D.slotPair (1, i) = (0, (D.slotPair (1, i)).2) := Prod.ext (hl 1 i) rfl
          simp [← h, hp] }
    refine ⟨π, Diagram.ext fun x => ?_⟩
    rcases x with ⟨v, i⟩ | e
    · have h : D.pair (Sum.inl (v, i)) = Sum.inl (D.slotPair (v, i)) := by
        rcases hx : D.pair (Sum.inl (v, i)) with a | e
        · simp [slotPair, hx]
        · exact e.elim
      rw [h, ← Prod.eta (D.slotPair (v, i)), hl v i]
      fin_cases v <;> rfl
    · exact e.elim
  · refine Equiv.ext fun i => ?_
    have h' := congrArg (fun D : Diagram (Fin 2) Empty => D.slotPair (0, i)) h
    simpa [slotPair_joined, joinedSlots] using h'

/-- Value: in degree one there are `72` namings, twelve, the number of automorphisms of the theta
graph, for each of the six named graphs without loops. -/
theorem namingCount_one : namingCount 1 = 72 ∧
    namingCount 1 = 12 * {D : Diagram (Fin 2) Empty | D.HasNoLoop}.ncard := by
  refine ⟨by decide, ?_⟩
  rw [loopless_eq_thetas.1, ← Set.image_univ, Set.ncard_image_of_injective _ loopless_eq_thetas.2,
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_perm]
  decide

/-- Value: in degree zero there is one naming, of the empty graph. -/
theorem namingCount_zero : namingCount 0 = 1 := by decide

/-- Value: in every degree the namings are the permutations of the slots that carry vertices to
vertices. -/
theorem namingCount_eq_card (d : ℕ) : namingCount d =
    Nat.card {e : Equiv.Perm (Fin (2 * d) × Fin 3) //
      ∃ σ : Equiv.Perm (Fin (2 * d)), ∀ h, (e h).1 = σ h.1} :=
  FurtherNotions.GraphNamings.card_renamings.symm

/-- The functional that counts the empty graph. -/
def emptyCount : Space ℝ Empty →ₗ[ℝ] ℝ :=
  Space.lift (fun n _ => if n = 0 then 1 else 0) (fun _ _ _ => rfl)
    (fun n _ v _ _ _ => by simp [show n ≠ 0 from fun h => (h ▸ v).elim0])
    (fun n _ v _ _ _ => by simp [show n ≠ 0 from fun h => (h ▸ v).elim0])

theorem one_ne_zero_space : (1 : Space ℝ Empty) ≠ 0 := by
  intro h
  have h' := congrArg emptyCount h
  rw [Space.one_def, Diagram.cls_fin, map_zero, emptyCount, Space.lift_of, if_pos rfl] at h'
  exact one_ne_zero h'

/-- The one graph without vertices. -/
theorem eq_nil (D : Diagram (Fin 0) Empty) : D = Diagram.nil (Fin 0) Empty :=
  Diagram.ext fun x => by rcases x with ⟨v, _⟩ | e <;> [exact v.elim0; exact e.elim]

/-- The graph without vertices has no loop. -/
theorem hasNoLoop_fin_zero (D : Diagram (Fin 0) Empty) : D.HasNoLoop := by
  rintro (⟨v, _⟩ | e) <;> [exact v.elim0; exact e.elim]

/-- The sum over the graphs without loops on no vertices. -/
theorem finsum_loopless_zero {A : Type*} [AddCommMonoid A] (f : Diagram (Fin 0) Empty → A) :
    ∑ᶠ D ∈ {D : Diagram (Fin 0) Empty | D.HasNoLoop}, f D = f (Diagram.nil (Fin 0) Empty) := by
  rw [show {D : Diagram (Fin 0) Empty | D.HasNoLoop} = {Diagram.nil (Fin 0) Empty} from
    Set.ext fun D => ⟨fun _ => eq_nil D, fun _ => hasNoLoop_fin_zero D⟩, finsum_mem_singleton]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : _root_.Manifold.Orientation (𝓡 3) M}
  {η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}

/-- Value: the series begins with the empty graph, with coefficient one. -/
theorem component_zero {Z : Space.Completed ℝ} (h : Space.IsConfigurationSeries o η Z) :
    GradedCompletion.component (Space.degreePart ℝ) 0 Z = 1 := by
  obtain ⟨I, hI, hZ⟩ := h 0
  change ∀ D : Diagram (Fin 0) Empty, _ at hI
  rw [hZ, show Diagram.namingCount 0 = 1 from namingCount_zero]
  refine (congrArg _ (finsum_loopless_zero fun D => I D • Space.of ℝ 0 D)).trans ?_
  have h0 := hI _ (hasNoLoop_fin_zero (Diagram.nil (Fin 0) Empty))
  rw [ConfigurationIntegralSanity.integral_unique o h0
      ⟨h0.1, h0.2.1, ConfigurationIntegralSanity.integral_empty o η⟩]
  simp [Space.one_def, Diagram.cls_fin]

/-- Value: in degree one the series is a seventy-second of the sum over the six named theta
graphs of integral times class. -/
theorem component_one {Z : Space.Completed ℝ} (h : Space.IsConfigurationSeries o η Z) :
    ∃ I : Equiv.Perm (Fin 3) → ℝ, (∀ π, (joined π).IsConfigurationIntegral o η (I π)) ∧
      GradedCompletion.component (Space.degreePart ℝ) 1 Z =
        (72 : ℝ)⁻¹ • ∑ π, I π • Space.of ℝ 2 (joined π) := by
  obtain ⟨I, hI, hZ⟩ := h 1
  refine ⟨fun π => I (joined π), fun π => hI _ (hasNoLoop_joined π), ?_⟩
  rw [hZ, namingCount_one.1]
  change (72 : ℝ)⁻¹ • ∑ᶠ D ∈ {D : Diagram (Fin 2) Empty | D.HasNoLoop}, I D • Space.of ℝ 2 D = _
  rw [loopless_eq_thetas.1, finsum_mem_range loopless_eq_thetas.2, finsum_eq_sum_of_fintype]

/-- Property: there is at most one series. -/
theorem series_unique {Z Z' : Space.Completed ℝ} (h : Space.IsConfigurationSeries o η Z)
    (h' : Space.IsConfigurationSeries o η Z') : Z = Z' := by
  refine Subtype.ext (PowerSeries.ext fun d => ?_)
  obtain ⟨I, hI, hZ⟩ := h d
  obtain ⟨J, hJ, hZ'⟩ := h' d
  rw [GradedCompletion.component_apply] at hZ hZ'
  rw [hZ, hZ', finsum_mem_congr rfl fun D hD => by
    rw [ConfigurationIntegralSanity.integral_unique o (hI D hD) (hJ D hD)]]

/-- Property: in every degree `d` the series is `Σ_Γ I(Γ)/|Aut Γ| [Γ]`, where `Γ` runs through a
list `S` of the graphs without loops on `2d` vertices up to isomorphism. -/
theorem component_eq_sum_classes {Z : Space.Completed ℝ} (h : Space.IsConfigurationSeries o η Z)
    {d : ℕ} {S : Finset (Diagram (Fin (2 * d)) Empty)} (hS : ∀ D ∈ S, D.HasNoLoop)
    (hS' : ∀ D : Diagram (Fin (2 * d)) Empty, D.HasNoLoop → ∃! D₀, D₀ ∈ S ∧ IsIsomorphic D₀ D)
    {I : Diagram (Fin (2 * d)) Empty → ℝ} (hI : ∀ D ∈ S, D.IsConfigurationIntegral o η (I D)) :
    GradedCompletion.component (Space.degreePart ℝ) d Z =
      ∑ D ∈ S, (I D / automorphismCount D) • Space.of ℝ (2 * d) D := by
  obtain ⟨J, hJ, hZ⟩ := h d
  rw [hZ]
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun φ => ?_)
  let act : MulAction (Equiv.Perm (Fin (2 * d) × Fin 3)) (Diagram (Fin (2 * d)) Empty) :=
    { smul := FurtherNotions.GraphNamings.rename
      one_smul := FurtherNotions.GraphNamings.rename_one
      mul_smul := FurtherNotions.GraphNamings.rename_mul }
  have hiso : ∀ D D', IsIsomorphic D D' ↔ ∃ e : renamings (2 * d), e • D = D' := fun D D' =>
    ⟨fun ⟨e, he, h⟩ => ⟨⟨e, he⟩, FurtherNotions.GraphNamings.rename_eq_iff.2 h⟩,
      fun ⟨e, h⟩ => ⟨e, e.2, FurtherNotions.GraphNamings.rename_eq_iff.1 h⟩⟩
  have key := FurtherNotions.GraphNamings.finsum_div_card (G := renamings (2 * d))
    (T := {D : Diagram (Fin (2 * d)) Empty | D.HasNoLoop}) (S := S)
    (f := fun D => J D * φ (Space.of ℝ (2 * d) D))
    (fun D hD e => ((hiso D _).2 ⟨e, rfl⟩).hasNoLoop (hS D hD))
    (fun D hD => by simpa only [hiso] using hS' D hD)
    fun D hD e => by
      have h1 := (hiso D _).2 ⟨e, rfl⟩
      have h2 := congrArg φ (Checks.ConfigurationLabels.smul_cls_eq h1 (hJ D (hS D hD))
        (hJ _ (h1.hasNoLoop (hS D hD))))
      simpa only [Diagram.cls_fin, map_smul, smul_eq_mul] using h2
  have hfin := Vacuum.finite_diagram (2 * d)
  rw [FurtherNotions.GraphNamings.card_renamings] at key
  have h3 : φ (∑ᶠ D ∈ {D : Diagram (Fin (2 * d)) Empty | D.HasNoLoop}, J D • Space.of ℝ (2 * d) D) =
      ∑ᶠ D ∈ {D : Diagram (Fin (2 * d)) Empty | D.HasNoLoop}, J D * φ (Space.of ℝ (2 * d) D) := by
    rw [← LinearMap.toAddMonoidHom_coe, AddMonoidHom.map_finsum_mem _ _ (Set.toFinite _)]
    simp
  rw [map_sub, map_smul, h3, smul_eq_mul, sub_eq_zero]
  refine key.trans ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun D hD => ?_
  have h4 : Nat.card (MulAction.stabilizer (renamings (2 * d)) D) = automorphismCount D :=
    Nat.card_congr ((Equiv.subtypeEquivRight fun e => MulAction.mem_stabilizer_iff.trans
      FurtherNotions.GraphNamings.rename_eq_iff).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ renamings (2 * d)) fun e =>
        ∀ h, D.slotPair (e h) = e (D.slotPair h)))
  rw [h4, ConfigurationIntegralSanity.integral_unique o (hJ D (hS D hD)) (hI D hD), map_smul,
    smul_eq_mul]
  ring

/-- Property: every propagator has exactly one series. -/
theorem existsUnique_series {e : EuclideanSpace ℝ (Fin 3) → M} {s : ℝ}
    {τ : (x : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) x}
    (hη : _root_.Manifold.IsPropagator o e s τ η) : ∃! Z, Space.IsConfigurationSeries o η Z :=
  PropagatorSeries.existsUnique_isConfigurationSeries hη

/-- The zero form on pairs of points. -/
def zeroForm : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ :=
  fun _ => (0 : TangentSpace ((𝓡 3).prod (𝓡 3)) _ [⋀^Fin 2]→L[ℝ] ℝ)

/-- Non-example: the zero form is no propagator and has no series. -/
theorem not_series_zeroForm [Nontrivial M] (Z : Space.Completed ℝ) :
    ¬ Space.IsConfigurationSeries o zeroForm Z := fun h => by
  obtain ⟨I, hI, -⟩ := h 0
  exact ConfigurationIntegralSanity.not_integral_zero o _ _
    (hI _ (hasNoLoop_fin_zero (Diagram.nil (Fin 0) Empty)))

section Sphere

open _root_.Manifold.PropagatorSanity (sphereForm S)
attribute [local instance] _root_.Manifold.PropagatorWitnesses.chartedSpace
  _root_.Manifold.PropagatorWitnesses.isManifold

/-- Example and value: on the three-sphere the series of Gauss's propagator is one. -/
theorem series_sphere : Space.IsConfigurationSeries
    _root_.Manifold.PropagatorWitnesses.orientation sphereForm 1 := by
  intro d
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨fun _ => 1, fun D _ => by
      obtain rfl : D = Diagram.nil (Fin 0) Empty := eq_nil D
      exact ConfigurationIntegralSanity.integrals_sphere.1, ?_⟩
    rw [GradedCompletion.component_one, namingCount_zero, if_pos rfl]
    refine Eq.trans ?_ (congrArg _ (finsum_loopless_zero fun D => (1 : ℝ) • Space.of ℝ 0 D)).symm
    simp [Space.one_def, Diagram.cls_fin]
  · refine ⟨fun _ => 0, fun D hD =>
      ConfigurationIntegralSanity.integral_sphere D hD ⟨0, by omega⟩, ?_⟩
    rw [GradedCompletion.component_one, if_neg hd.ne']
    simp

/-- Non-example: zero is not that series. -/
theorem not_series_zero : ¬ Space.IsConfigurationSeries
    _root_.Manifold.PropagatorWitnesses.orientation sphereForm 0 := by
  intro h
  have h0 := component_zero h
  rw [map_zero] at h0
  exact one_ne_zero_space h0.symm

end Sphere

section Forms

open MeasureTheory

omit [IsManifold (𝓡 3) ∞ M] [CompactSpace M] in
theorem measurableSet_domain {m : ℕ} (c : Fin m → M) :
    MeasurableSet (configurationChartDomain c) := by
  set U : Set (Fin m → EuclideanSpace ℝ (Fin 3)) :=
    {y | ∀ v, y v ∈ (extChartAt (𝓡 3) (c v)).target}
  have hU : IsOpen U := by
    simp only [U, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun v =>
      (isOpen_extChartAt_target (c v)).preimage (continuous_apply v)
  have hf : ContinuousOn (fun y : Fin m → EuclideanSpace ℝ (Fin 3) => fun v =>
      (extChartAt (𝓡 3) (c v)).symm (y v)) U :=
    continuousOn_pi.2 fun v => (continuousOn_extChartAt_symm (c v)).comp
      (continuous_apply v).continuousOn fun y hy => hy v
  have hO : IsOpen {x : Fin m → M | Function.Injective x} := by
    have e : {x : Fin m → M | Function.Injective x} =
        ⋂ v, ⋂ w, {x | x v = x w → v = w} := by
      ext x
      simp [Function.Injective]
    rw [e]
    refine isOpen_iInter_of_finite fun v => isOpen_iInter_of_finite fun w => ?_
    by_cases h : v = w
    · simp [h]
    · simpa [h] using isOpen_ne_fun (continuous_apply v) (continuous_apply w)
  exact (hf.isOpen_inter_preimage hU hO).measurableSet

/-- Forms that agree at pairs of distinct points have the same integrals. -/
theorem integral_congr {m : ℕ} {D : Diagram (Fin m) Empty} (hD : D.HasNoLoop)
    {η' : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}
    (h : ∀ a b : M, a ≠ b → η (a, b) = η' (a, b))
    (hη' : ∃ e s τ, _root_.Manifold.IsPropagator o e s τ η') {r : ℝ}
    (hr : D.IsConfigurationIntegral o η r) : D.IsConfigurationIntegral o η' r := by
  obtain ⟨-, hl, hr⟩ := hr
  refine ⟨hη', hl, ?_⟩
  intro ρ hρ
  have e : ∀ c, ∀ y ∈ configurationChartDomain (M := M) c,
      weightedIntegrand o (D.configurationDensity η) (fun a b => ρ a b) c y =
        weightedIntegrand o (D.configurationDensity η') (fun a b => ρ a b) c y := by
    intro c y hy
    unfold weightedIntegrand configurationDensity edgeWedge
    congr 2
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    exact Finset.prod_congr rfl fun q _ =>
      DFunLike.congr_fun (h _ _ (hy.2.ne ((hasNoLoop_iff_slotPair D).1 hD q).symm)) _
  refine ⟨fun c => ((hr ρ hρ).1 c).congr_fun (e c) (measurableSet_domain c), ?_⟩
  rw [← (hr ρ hρ).2]
  exact finsum_congr fun c => setIntegral_congr_fun (measurableSet_domain c) fun y hy =>
    (e c y hy).symm

/-- Property: the series depends only on the values of the form at pairs of distinct points, the
interior of the configuration space of two points. -/
theorem series_congr_distinct
    {η' : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}
    (h : ∀ a b : M, a ≠ b → η (a, b) = η' (a, b))
    (hη' : ∃ e s τ, _root_.Manifold.IsPropagator o e s τ η') {Z : Space.Completed ℝ}
    (hZ : Space.IsConfigurationSeries o η Z) : Space.IsConfigurationSeries o η' Z := by
  intro d
  obtain ⟨I, hI, hc⟩ := hZ d
  exact ⟨I, fun D hD => integral_congr hD h hη' (hI D hD), hc⟩

theorem card_tailSlots {m : ℕ} (D : Diagram (Fin m) Empty) : 2 * D.tailSlots.card = m * 3 := by
  classical
  have hp : ∀ q, D.slotPair (D.slotPair q) = q := fun q => by simp [slotPair]
  have hne : ∀ q, D.slotPair q ≠ q := by
    intro q hq
    apply D.pair_ne (Sum.inl q)
    have h' := congrArg (Equiv.sumEmpty (Fin m × Fin 3) Empty).symm hq
    simpa [slotPair] using h'
  have hd : Disjoint D.tailSlots (D.tailSlots.image D.slotPair) := by
    rw [Finset.disjoint_left]
    intro q hq hq'
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hq'
    simp only [tailSlots, Finset.mem_filter, Finset.mem_univ, true_and, hp] at hq hr
    exact lt_asymm hq hr
  have hu : D.tailSlots ∪ D.tailSlots.image D.slotPair = Finset.univ := by
    refine Finset.eq_univ_of_forall fun q => ?_
    simp only [Finset.mem_union, Finset.mem_image]
    rcases lt_or_gt_of_ne (fun h => hne q (toLex.injective h)) with h | h
    · exact Or.inr ⟨D.slotPair q, by simp [tailSlots, hp, h], hp q⟩
    · exact Or.inl (by simp [tailSlots, h])
  have := congrArg Finset.card hu
  rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ D.slotPair.injective,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this
  omega

/-- Property: over a graph of degree `d` multiplying the form by `c` multiplies the integral over
the configurations by `c ^ (3 d)`. -/
theorem integral_smul {d : ℕ} (D : Diagram (Fin (2 * d)) Empty) (c : ℝ) {r : ℝ}
    (h : IsIntegralOverConfigurations o (D.configurationDensity η) r) :
    IsIntegralOverConfigurations o (D.configurationDensity fun p => c • η p)
      (c ^ (3 * d) * r) := by
  intro ρ hρ
  have hcard : D.tailSlots.card = 3 * d := by have := card_tailSlots D; omega
  have e : ∀ x, weightedIntegrand o (D.configurationDensity fun p => c • η p)
      (fun a b => ρ a b) x = fun y => c ^ (3 * d) *
        weightedIntegrand o (D.configurationDensity η) (fun a b => ρ a b) x y := by
    intro x
    funext y
    unfold weightedIntegrand
    rw [ConfigurationIntegralSanity.density_smul, hcard]
    ring
  refine ⟨fun x => ?_, ?_⟩
  · rw [e x]
    exact ((h ρ hρ).1 x).const_mul _
  · rw [← (h ρ hρ).2, mul_finsum]
    exact finsum_congr fun x => by rw [e x, integral_const_mul]

theorem joined_mul_swap (π : Equiv.Perm (Fin 3)) : ∀ {i j : Fin 3}, i ≠ j →
    joined (π * Equiv.swap i j) =
      (joined π).conj (Equiv.swap (Sum.inl (0, i)) (Sum.inl (0, j))) := by
  have h : ∀ (π : Equiv.Perm (Fin 3)) (i j : Fin 3) (x : HalfEdge (Fin 2) Empty), i ≠ j →
      (joined (π * Equiv.swap i j)).pair x =
        ((joined π).conj (Equiv.swap (Sum.inl (0, i)) (Sum.inl (0, j)))).pair x := by
    decide +kernel
  intro i j hij
  exact Diagram.ext fun x => h π i j x hij

theorem of_joined (π : Equiv.Perm (Fin 3)) : Space.of ℝ 2 (joined π) =
    ((Equiv.Perm.sign π : ℤ) : ℝ) • Space.of ℝ 2 (joined 1) := by
  induction π using Equiv.Perm.swap_induction_on' with
  | one => simp
  | mul_swap f i j hij ih =>
    rw [joined_mul_swap f hij, Space.of_swap_slots 2 _ 0 hij, ih, Equiv.Perm.sign_mul,
      Equiv.Perm.sign_swap hij]
    simp

/-- Value: in degree one the series is the integral of the theta graph over twelve, the number of
its automorphisms, times its class. -/
theorem component_one_theta {Z : Space.Completed ℝ} (h : Space.IsConfigurationSeries o η Z)
    {r : ℝ} (hr : (joined 1).IsConfigurationIntegral o η r) :
    GradedCompletion.component (Space.degreePart ℝ) 1 Z =
      (r / 12) • Space.of ℝ 2 (joined 1) := by
  obtain ⟨I, hI, hc⟩ := component_one h
  have e : ∀ π, I π • Space.of ℝ 2 (joined π) = r • Space.of ℝ 2 (joined 1) := by
    intro π
    rw [ConfigurationIntegralSanity.integral_unique o (hI π) (integral_joined π hr), of_joined,
      smul_smul, mul_right_comm, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  rw [hc, Finset.sum_congr rfl fun π _ => e π, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
  norm_num [Nat.factorial]
  congr 1
  ring

/-- The theta graph of the library is one of the six named ones. -/
theorem theta_eq_joined : theta = joined (Equiv.swap 1 2) :=
  Diagram.ext (by decide +kernel :
    ∀ x, theta.pair x = (joined (Equiv.swap 1 2)).pair x)

/-- Value: the class of the theta graph is not zero over the reals. -/
theorem of_theta_ne_zero : Space.of ℝ 2 (joined 1) ≠ 0 := by
  intro h
  have h2 := SpaceSanity.weightHom_cls ℝ (fun l : Empty => l.elim) Diagram.theta
  rw [theta_eq_joined, Diagram.cls_fin, of_joined, h, smul_zero, map_zero] at h2
  have h3 : SpaceSanity.weight (fun l : Empty => l.elim) 2 (joined (Equiv.swap 1 2)) = 0 := by
    exact_mod_cast h2.symm
  have h4 := SpaceSanity.weight_theta_neg (fun l : Empty => l.elim)
  rw [theta_eq_joined] at h4
  omega

/-- Non-example: where the theta graph has an integral other than zero, one is not the series. -/
theorem not_series_one {r : ℝ} (hr : (joined 1).IsConfigurationIntegral o η r) (h0 : r ≠ 0) :
    ¬ Space.IsConfigurationSeries o η 1 := by
  intro h
  have h1 := component_one_theta h hr
  rw [GradedCompletion.component_one, if_neg one_ne_zero] at h1
  exact smul_ne_zero (div_ne_zero h0 (by norm_num)) of_theta_ne_zero h1.symm

end Forms

section Turned

/-- With the cyclic order read from the other side the class of the theta graph changes sign. -/
theorem cls_theta : theta.cls ℝ = -Space.of ℝ 2 (joined 1) := by
  rw [theta_eq_joined, cls_fin, of_joined, Equiv.Perm.sign_swap (by decide)]
  simp

/-- A theta graph is connected. -/
theorem connected_joined (π : Equiv.Perm (Fin 3)) : (joined π).Connected := by
  have h01 : (joined π).Linked (Sum.inl 0) (Sum.inl 1) :=
    Relation.ReflTransGen.single ⟨Sum.inl (0, 0), rfl, rfl⟩
  have all : ∀ a : Fin 2 ⊕ Empty, (joined π).Linked (Sum.inl 0) a := by
    rintro (a | e)
    · fin_cases a
      · exact Linked.refl _ _
      · exact h01
    · exact e.elim
  exact ⟨⟨Sum.inl 0⟩, fun a b => (all a).symm.trans (all b)⟩

/-- Value: in degree two, up to connected graphs, the series is `I(Θ)² / 288` times the class of two
disjoint theta graphs, which have `2 * 12 ^ 2 = 288` automorphisms. -/
theorem component_two_theta {Z : Space.Completed ℝ} (h : Space.IsConfigurationSeries o η Z)
    {r : ℝ} (hr : (joined 1).IsConfigurationIntegral o η r) :
    GradedCompletion.component (Space.degreePart ℝ) 2 Z -
      (r ^ 2 / 288) • Space.of ℝ 2 (joined 1) ^ 2 ∈ connSubmodule ℝ Empty := by
  have e := Vacuum.component_log_mem_connSubmodule h 2
  rw [GradedCompletion.component_two_log (component_zero h), component_one_theta h hr, ← sq,
    smul_pow, smul_smul] at e
  convert e using 3
  norm_num
  ring

/-- The square of a combination of connected graphs other than zero is none. -/
theorem sq_notMem {x : Space ℝ Empty} (hx : x ∈ connSubmodule ℝ Empty) (h0 : x ≠ 0) :
    x ^ 2 ∉ connSubmodule ℝ Empty := by
  intro h
  obtain ⟨φ, hφ⟩ : ∃ φ : Dual ℝ (Space ℝ Empty), φ x ≠ 0 := by
    by_contra! hn
    exact h0 ((forall_dual_apply_eq_zero_iff ℝ x).1 hn)
  let f : connSubmodule ℝ Empty →ₗ[ℝ] Polynomial ℝ :=
    (Polynomial.monomial 1).comp (φ.comp (connSubmodule ℝ Empty).subtype)
  have hf := Checks.ConnectedPart.valueAlgHom_coe f
  have e : f ⟨x, hx⟩ ^ 2 = f ⟨x ^ 2, h⟩ := by
    rw [← hf, ← hf, ← map_pow]
  have := congrArg (Polynomial.coeff · 2) e
  simp [f, Polynomial.monomial_pow, Polynomial.coeff_monomial] at this
  exact hφ this

/-- Value: the series of the faces of total collision begins with one twelfth of the theta
graph. -/
theorem component_one_framingAnomaly :
    GradedCompletion.component (Space.degreePart ℝ) 1 Manifold3.KKT.framingAnomaly =
      (1 / 12 : ℝ) • theta.cls ℝ := by
  classical
  have hset : Manifold3.KKT.connectedGraphs (2 * 1) = Finset.univ.image joined := by
    ext D
    rw [Manifold3.KKT.mem_connectedGraphs, Finset.mem_image]
    constructor
    · rintro ⟨hD, -⟩
      obtain ⟨π, rfl⟩ := (loopless_eq_thetas.1 ▸ hD : D ∈ Set.range joined)
      exact ⟨π, Finset.mem_univ _, rfl⟩
    · rintro ⟨π, -, rfl⟩
      exact ⟨hasNoLoop_joined π, connected_joined π⟩
  have hterm : ∀ π, Manifold3.KKT.graphCoefficient (joined π) • Space.of ℝ 2 (joined π) =
      (1 / (64 * Real.pi ^ 2)) • Space.of ℝ 2 (joined 1) := fun π => by
    rw [FurtherTheory.ThetaFace.graphCoefficient_eq (π := π)
      fun i => by simp [slotPair_joined, joinedSlots], of_joined π, smul_smul]
    congr 1
    rw [div_mul_eq_mul_div, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  rw [Manifold3.KKT.framingAnomaly, map_smul, Manifold3.KKT.component_anomalySeries,
    Manifold3.KKT.gradedPart, hset, Finset.sum_image fun _ _ _ _ h => loopless_eq_thetas.2 h,
    Finset.sum_congr rfl fun π _ => hterm π, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul,
    smul_smul, cls_theta, namingCount_one.1, smul_neg, ← neg_smul]
  congr 1
  have hπ := Real.pi_ne_zero
  norm_num [Nat.factorial]
  field_simp
  norm_num

open _root_.Manifold.PropagatorSanity (sphereForm_isPropagator S)
attribute [local instance] _root_.Manifold.PropagatorWitnesses.chartedSpace
  _root_.Manifold.PropagatorWitnesses.isManifold

/-- **Example with integrals**: for a framing of the three-sphere turned in a ball some propagator
gives the theta graph the integral one, and the term of degree two of its series is no combination
of connected graphs. -/
theorem exists_series_turned :
    ∃ (η : (p : S × S) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ)
      (Z : Space.Completed ℝ),
      Space.IsConfigurationSeries _root_.Manifold.PropagatorWitnesses.orientation η Z ∧
        theta.IsConfigurationIntegral _root_.Manifold.PropagatorWitnesses.orientation η 1 ∧
        GradedCompletion.component (Space.degreePart ℝ) 2 Z ∉ connSubmodule ℝ Empty := by
  obtain ⟨-, η, Z, -, hZ, hlog, -⟩ := Manifold3.KKTInvariantWitnesses.exists_turned
    (M := ⟨S, _root_.Manifold.PropagatorWitnesses.orientation⟩) sphereForm_isPropagator
    series_sphere
  obtain ⟨I, hI, -⟩ := hZ 1
  have hr := hI (joined 1) (hasNoLoop_joined 1)
  have hθ := of_theta_ne_zero
  have h1 := component_one_theta hZ hr
  rw [← GradedCompletion.component_one_log, hlog, GradedCompletion.log_one, zero_add,
    component_one_framingAnomaly, cls_theta, smul_neg, ← neg_smul] at h1
  have h2 := smul_left_injective ℝ hθ h1
  rw [show I (joined 1) = -1 by linarith] at hr
  refine ⟨η, Z, hZ, ?_, fun h => ?_⟩
  · have := integral_joined (Equiv.swap 1 2) hr
    rw [← theta_eq_joined, Equiv.Perm.sign_swap (by decide)] at this
    simpa using this
  · refine sq_notMem (Submodule.subset_span ⟨2, _, connected_joined 1, rfl⟩) hθ ?_
    convert Submodule.smul_mem _ (-288 : ℝ) (sub_mem (component_two_theta hZ hr) h) using 1
    module

end Turned

end Jacobi.ConfigurationSeriesSanity

end
