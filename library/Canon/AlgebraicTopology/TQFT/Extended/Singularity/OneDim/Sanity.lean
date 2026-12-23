import Canon.AlgebraicTopology.TQFT.Extended.Singularity.OneDim
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Calculus.Deriv.Mul

universe u

open CategoryTheory Set Topology Bundle Manifold Simplicial
open scoped ContDiff Manifold

noncomputable section

namespace Manifold.OneDimSanity

/-- The automorphism `2 · id` of the line `ℚ`, a morphism of the groupoid `fVect_ℚ`. -/
def twice :
    (⟨FGModuleCat.of ℚ ℚ⟩ : Core (FGModuleCat ℚ)) ⟶ ⟨FGModuleCat.of ℚ ℚ⟩ :=
  ⟨(LinearEquiv.smulOfNeZero ℚ ℚ 2 two_ne_zero).toFGModuleCatIso⟩

/-- The duality functor sends `2 · id` on `ℚ` to `2⁻¹ · id` on `ℚ^∨` (`f ↦ (f*)⁻¹`).
Catalogue: qt-def-dual-vector-space-functor. -/
theorem dualityFunctor_map_twice (φ : Module.Dual ℚ ℚ) :
    (show Module.Dual ℚ ℚ from
      ((FGModuleCat.dualityFunctor ℚ).map twice).iso.hom.hom.hom φ) 1 = φ 2⁻¹ := by
  change φ ((LinearEquiv.smulOfNeZero ℚ ℚ 2 two_ne_zero).symm 1) = φ 2⁻¹
  congr 1
  simp only [LinearEquiv.smulOfNeZero_symm_apply, Units.smul_def, Units.val_inv_eq_inv_val,
    Units.val_mk0, smul_eq_mul, mul_one]

/-- The identification `V ≅ V^∨∨` of the `ℤ/2`-action is evaluation `v ↦ (φ ↦ φ v)`.
Catalogue: qt-def-dual-vector-space-functor. -/
theorem dualityFunctorSqIso_hom_app (K : Type u) [Field K] (V : Core (FGModuleCat K)) (v : V.of) :
    ((FGModuleCat.dualityFunctorSqIso K).hom.app V).iso.hom.hom.hom v = Module.Dual.eval K V.of v :=
  rfl

/-- The `ℤ/2`-action coherence `D(η_V) = η_{D V}`: the duality functor applied to the evaluation
`V ≅ V^∨∨` is the evaluation `V^∨ ≅ V^∨∨∨`.
Catalogue: qt-def-dual-vector-space-functor. -/
theorem dualityFunctor_map_dualityFunctorSqIso_hom_app (K : Type u) [Field K]
    (V : Core (FGModuleCat K)) :
    (FGModuleCat.dualityFunctor K).map ((FGModuleCat.dualityFunctorSqIso K).hom.app V) =
      (FGModuleCat.dualityFunctorSqIso K).hom.app ((FGModuleCat.dualityFunctor K).obj V) := by
  ext φ : 4
  apply LinearMap.ext
  intro ξ
  obtain ⟨v, rfl⟩ := (Module.evalEquiv K V.of).surjective ξ
  exact congrArg (DFunLike.coe (F := Module.Dual K V.of) φ)
    ((Module.evalEquiv K V.of).symm_apply_apply v)

/-- `‖x‖ = |x₀|` on `ℝ¹`. -/
theorem norm_eq_abs_proj (x : EuclideanSpace ℝ (Fin 1)) :
    ‖x‖ = |EuclideanSpace.proj (0 : Fin 1) x| := by
  have : ‖x‖ = |x 0| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  exact this

/-- The unit vector `+1` of the trivial line over the point. -/
def vPlus :
    TotalSpace (EuclideanSpace ℝ (Fin 1)) (Bundle.Trivial Unit (EuclideanSpace ℝ (Fin 1))) :=
  ⟨(), (PiLp.single 2 (0 : Fin 1) (1 : ℝ) : EuclideanSpace ℝ (Fin 1))⟩

theorem norm_vPlus : ‖vPlus.2‖ = 1 := by
  change ‖(PiLp.single 2 (0 : Fin 1) (1 : ℝ) : EuclideanSpace ℝ (Fin 1))‖ = 1
  rw [PiLp.norm_single, norm_one]

/-- The datum `X₀ = pt`, `ζ₀ = ℝ`, `X₁ = {true, false}`, `E = {0, 1, 2}` over
`true, true, false`, labelled `+1, +1, -1`. -/
def lineDatum : OneDimSingularityDatum where
  X₀ := Unit
  ζ := Bundle.Trivial Unit (EuclideanSpace ℝ (Fin 1))
  X₁ := Bool
  E := Fin 3
  p := ![true, true, false]
  isCoveringMap := IsCoveringMap.of_discreteTopology _
  finite_fiber _ := inferInstance
  label := ![vPlus, vPlus, ⟨(), -vPlus.2⟩]
  norm_label e := by
    fin_cases e
    · exact norm_vPlus
    · exact norm_vPlus
    · exact (norm_neg _).trans norm_vPlus
  continuous_label := continuous_of_discreteTopology

/-- The point `+1` of `X̃₀ = {±1}` for `lineDatum`. -/
def plus : lineDatum.DoubleCover := ⟨vPlus, norm_vPlus⟩

/-- On `lineDatum`, `v` and `-v` lie in different path components of `X̃₀ = {±1}`. -/
theorem not_joined_neg (w : lineDatum.DoubleCover) : ¬ Joined (lineDatum.doubleCoverNeg w) w := by
  rintro ⟨γ⟩
  let f : lineDatum.DoubleCover → ℝ := fun z => EuclideanSpace.proj (0 : Fin 1) z.1.2
  have hfc : Continuous f := (EuclideanSpace.proj (0 : Fin 1)).continuous.comp
    (continuous_snd.comp ((Bundle.Trivial.isInducing_toProd Unit
      (EuclideanSpace ℝ (Fin 1))).continuous.comp continuous_subtype_val))
  have hn : ∀ z, |f z| = 1 := fun z => (norm_eq_abs_proj z.1.2).symm.trans z.2
  have hneg : f (lineDatum.doubleCoverNeg w) = -f w := map_neg (EuclideanSpace.proj (0 : Fin 1)) _
  have hg : Continuous (f ∘ γ) := hfc.comp γ.continuous
  obtain ⟨t, ht⟩ : (0 : ℝ) ∈ range (f ∘ γ) := by
    rcases le_total (f w) 0 with h | h
    · exact mem_range_of_exists_le_of_exists_ge hg
        ⟨1, by simp only [Function.comp_apply, γ.target, h]⟩
        ⟨0, by simp only [Function.comp_apply, γ.source, hneg, Left.nonneg_neg_iff, h]⟩
    · exact mem_range_of_exists_le_of_exists_ge hg
        ⟨0, by simp only [Function.comp_apply, γ.source, hneg, Left.neg_nonpos_iff, h]⟩
        ⟨1, by simp only [Function.comp_apply, γ.target, h]⟩
  have := hn (γ t)
  simp only [Function.comp_apply] at ht
  rw [ht, abs_zero] at this
  exact zero_ne_one this

/-- For `ζ₀` the trivial line over a point, no particle is its own antiparticle (`P` is
`{p, p̄}` with `p ≠ p̄`).
Catalogue: qt-def-particles-and-antiparticles-of-a-1-dimensional-singularity-d. -/
theorem antiparticle_ne_self (q : lineDatum.Particle) : lineDatum.antiparticle q ≠ q := by
  obtain ⟨w, rfl⟩ := ZerothHomotopy.mk_surjective q
  intro h
  have h' : ZerothHomotopy.mk (lineDatum.doubleCoverNeg w) = ZerothHomotopy.mk w := h
  exact not_joined_neg w (Quotient.exact h')

/-- The antiparticle map is an involution: `p̄̄ = p`.
Catalogue: qt-def-particles-and-antiparticles-of-a-1-dimensional-singularity-d. -/
theorem antiparticle_antiparticle (X : OneDimSingularityDatum) (q : X.Particle) :
    X.antiparticle (X.antiparticle q) = q := by
  obtain ⟨w, rfl⟩ := ZerothHomotopy.mk_surjective q
  change ZerothHomotopy.mk (X.doubleCoverNeg (X.doubleCoverNeg w)) = ZerothHomotopy.mk w
  congr 1
  apply Subtype.ext
  change (⟨w.1.proj, - -w.1.2⟩ : TotalSpace (EuclideanSpace ℝ (Fin 1)) X.ζ) = w.1
  rw [neg_neg]

/-- The empty datum: `X₀ = X₁ = E = ∅`. -/
def emptyDatum : OneDimSingularityDatum where
  X₀ := Empty
  ζ := Bundle.Trivial Empty (EuclideanSpace ℝ (Fin 1))
  X₁ := Empty
  E := Empty
  p := id
  isCoveringMap := IsCoveringMap.of_isEmpty _
  finite_fiber x := x.elim
  label e := e.elim
  norm_label e := e.elim
  continuous_label := continuous_of_discreteTopology

/-- Degenerate case: over `X₀ = ∅` there are no particles.
Catalogue: qt-def-particles-and-antiparticles-of-a-1-dimensional-singularity-d. -/
theorem isEmpty_particle_emptyDatum : IsEmpty emptyDatum.Particle :=
  ⟨fun q => by
    obtain ⟨w, -⟩ := ZerothHomotopy.mk_surjective q
    exact w.1.proj.elim⟩

/-- The projection `E → X₁` of a datum is a local homeomorphism (it is a covering).
Catalogue: qt-def-particles-and-antiparticles-of-a-1-dimensional-singularity-d. -/
theorem isLocalHomeomorph_p (X : OneDimSingularityDatum) : IsLocalHomeomorph X.p :=
  X.isCoveringMap.isLocalHomeomorph

/-- The interaction `true` of `lineDatum` has the two slots `E_true = {0, 1}`.
Catalogue: qt-def-interactions-of-a-1-dimensional-singularity-datum. -/
theorem card_interactionFiber_true : Nat.card (lineDatum.InteractionFiber true) = 2 := by
  change Nat.card {e : Fin 3 // ![true, true, false] e = true} = 2
  rw [Nat.card_eq_fintype_card]
  decide

/-- `σ_x(e)` is the path component of the label of `e`: slot `0` of `true`, labelled `+1`, carries
the particle of `+1`, and slot `2` of `false`, labelled `-1`, its antiparticle.
Catalogue: qt-def-interactions-of-a-1-dimensional-singularity-datum. -/
theorem interactionParticle_lineDatum :
    lineDatum.interactionParticle true ⟨(0 : Fin 3), rfl⟩ = lineDatum.particleOf plus ∧
      lineDatum.interactionParticle false ⟨(2 : Fin 3), rfl⟩ =
        lineDatum.antiparticle (lineDatum.particleOf plus) :=
  ⟨rfl, rfl⟩

/-- Reversing the orientation of an edge changes its label (for `lineDatum`, where `p ≠ p̄`).
Catalogue: qt-def-feynman-diagram. -/
theorem FeynmanDiagram.label_neg_ne (D : lineDatum.FeynmanDiagram) (v) :
    D.label ⟨⟨v.1.proj, -v.1.2⟩, neg_ne_zero.2 v.2⟩ ≠ D.label v := by
  rw [D.label_neg]
  exact antiparticle_ne_self _

/-- The edge `{e} × (0,1)` oriented towards its vertex carries `σ_x(e)`, not its antiparticle.
Catalogue: qt-def-feynman-diagram. -/
theorem FeynmanDiagram.label_edge_ne (D : lineDatum.FeynmanDiagram) (g : D.G₀)
    (e : lineDatum.InteractionFiber (D.vertexLabel g)) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
    D.label ⟨⟨D.edge g e s, mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (D.edge g e) s (1 : ℝ)⟩,
      D.mfderiv_edge_ne_zero g e s hs⟩ ≠
        lineDatum.antiparticle (lineDatum.interactionParticle (D.vertexLabel g) e) := by
  rw [D.label_edge g e s hs]
  exact (antiparticle_ne_self _).symm

/-- Non-instance: a vertex with a nonempty `E_x` has edges leaving it, so in a one-point diagram
every vertex is labelled by an interaction with `E_x = ∅`.
Catalogue: qt-def-feynman-diagram. -/
theorem FeynmanDiagram.isEmpty_of_subsingleton {X : OneDimSingularityDatum}
    (D : X.FeynmanDiagram) [Subsingleton D.G] (g : D.G₀) :
    IsEmpty (X.InteractionFiber (D.vertexLabel g)) :=
  ⟨fun e => D.cone_notMem g ⟨1 / 2, by norm_num, by norm_num⟩ e (by norm_num) (by
    rw [Subsingleton.elim (D.cone g _) (g : D.G)]; exact g.2)⟩

variable {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ} [NeZero n]
  {V : Submodule ℝ W} [FiniteDimensional ℝ V]

/-- The empty long manifold with any `t₀ ≤ ⋯ ≤ t_k` is a simplex of `PreCob(n)^V`. -/
theorem exists_preCob_empty {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    {t : Fin (k + 1) → ℝ} (ht : Monotone t) :
    ∃ x : HigherBord.PreCobPoint E n k, x.1.1 = t ∧ x.1.manifold = ∅ := by
  let M : HigherBord.ClosedSubmanifold (univ : Set (E × ℝ)) n :=
    ⟨∅, empty_subset _, by simp, fun _ hx => hx.elim⟩
  have : CompactSpace (HigherBord.PreCobPair.manifold
      ((t, M) : HigherBord.PreCobPair E n k)) := isCompact_iff_compactSpace.1 isCompact_empty
  exact ⟨⟨(t, M), ht, (continuous_snd.comp continuous_subtype_val).isProperMap,
    fun _ _ hx => hx.elim⟩, rfl, rfl⟩

/-- `Cob^un_t(n)_V` has an object: the image of the empty `(n-1)`-manifold in `V`.
Catalogue: qt-con-embedded-bordism-categories-cob-un-t-n-v-and-the-direct-limi. -/
theorem nonempty_obj_zero_cobUnorientedIn {hX : (HigherBord.preCob V n).IsSegalSpace}
    (C : cobUnorientedIn W n V hX) : Nonempty (C.obj _⦋0⦌) := by
  obtain ⟨x, -⟩ := exists_preCob_empty (E := V) (n := n) (t := fun _ : Fin 1 => (0 : ℝ))
    monotone_const
  exact ⟨C.map.app _ x⟩

/-- Every object of `Cob^un_t(n)_V` lies in the path component of the image of an
`(n-1)`-manifold embedded in `V` (Dwyer–Kan surjectivity, then completeness).
Catalogue: qt-con-embedded-bordism-categories-cob-un-t-n-v-and-the-direct-limi. -/
theorem exists_joined_map_of_cobUnorientedIn {hX : (HigherBord.preCob V n).IsSegalSpace}
    (C : cobUnorientedIn W n V hX) (y : C.obj _⦋0⦌) :
    ∃ x : (HigherBord.preCob V n) _⦋0⦌, Joined (C.map.app _ x) y := by
  obtain ⟨x, e, he, h₁, h₀⟩ := C.isDwyerKanEquivalence.2 y
  obtain ⟨-, _, hw⟩ := C.isCompleteSegalSpace
  unfold DeltaGenerated.weakHomotopyEquivalences at hw
  obtain ⟨c, hc⟩ := hw.1.2 (ZerothHomotopy.mk
    ((WithGeneratedByTopology.equiv (X := fun k : ℕ => Fin k → ℝ)).symm
      (⟨e, he⟩ : C.obj.invertibles)))
  induction c with
  | mk w =>
  set w' : C.obj _⦋0⦌ := WithGeneratedByTopology.equiv (X := fun k : ℕ => Fin k → ℝ) w
  have hJ : Joined _ _ := Quotient.exact hc
  have j₁ : Joined (C.obj.δ 1 (C.obj.σ 0 w')) (C.obj.δ 1 e) :=
    hJ.map ((C.obj.δ 1).hom.continuous.comp
      (continuous_subtype_val.comp
        (WithGeneratedByTopology.continuous_equiv (X := fun k : ℕ => Fin k → ℝ))))
  have j₀ : Joined (C.obj.δ 0 (C.obj.σ 0 w')) (C.obj.δ 0 e) :=
    hJ.map ((C.obj.δ 0).hom.continuous.comp
      (continuous_subtype_val.comp
        (WithGeneratedByTopology.continuous_equiv (X := fun k : ℕ => Fin k → ℝ))))
  have e₁ : C.obj.δ 1 (C.obj.σ 0 w') = w' :=
    ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_succ C.obj (i := (0 : Fin 1))) w'
  have e₀ : C.obj.δ 0 (C.obj.σ 0 w') = w' :=
    ConcreteCategory.congr_hom (SimplicialObject.δ_comp_σ_self C.obj (i := (0 : Fin 1))) w'
  rw [e₁] at j₁
  rw [e₀] at j₀
  exact ⟨x, h₁.symm.trans (j₁.symm.trans (j₀.trans h₀))⟩

/-- The empty Feynman diagram over `lineDatum`: `G = ∅`, no vertices, no edges. Degenerate: every
field is vacuous (left unlabelled; the genuine instance is the loop `S¹` of the witness module). -/
def emptyDiagram : lineDatum.FeynmanDiagram where
  G := Empty
  G₀ := ∅
  chartedSpace :=
    haveI : IsEmpty ↥(((∅ : Finset Empty) : Set Empty)ᶜ) := ⟨fun x => x.1.elim⟩
    ChartedSpace.empty (EuclideanSpace ℝ (Fin 1)) _
  isManifold :=
    haveI : IsEmpty ↥(((∅ : Finset Empty) : Set Empty)ᶜ) := ⟨fun x => x.1.elim⟩
    letI : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ↥(((∅ : Finset Empty) : Set Empty)ᶜ) :=
      ChartedSpace.empty (EuclideanSpace ℝ (Fin 1)) _
    IsManifold.empty _
  label v := v.1.proj.1.elim
  isLocallyConstant_label := (IsLocallyConstant.iff_eventually_eq _).2 fun v => v.1.proj.1.elim
  label_neg v := v.1.proj.1.elim
  vertexLabel g := g.1.elim
  cone g := g.1.elim
  cone_one g := g.1.elim
  cone_notMem g := g.1.elim
  isOpenEmbedding_cone g := g.1.elim
  isOpen_range g := g.1.elim
  isQuotientMap g := g.1.elim
  edge g := g.1.elim
  edge_eq g := g.1.elim
  contMDiffOn_edge g := g.1.elim
  mfderiv_edge_ne_zero g := g.1.elim
  label_edge g := g.1.elim

namespace PropagatorPrep

/-- The vertices `G₀ = {0, 1}` of `[0,1]`. -/
def vertices : Finset unitInterval := {0, 1}

/-- The smooth part `G ∖ G₀`. -/
abbrev Edge : Type := ↥((vertices : Set unitInterval)ᶜ)

/-- `ℝ¹ ≅ ℝ`, `x ↦ x₀`. -/
def coord : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
  (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)

/-- The chart `(0,1) → ℝ¹`. -/
def ψ (m : Edge) : EuclideanSpace ℝ (Fin 1) := coord.symm m.1.1

theorem mem_edge_iff (x : unitInterval) : x ∈ (vertices : Set unitInterval)ᶜ ↔
    (x : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨x, h0, h1⟩ := x
  simp only [vertices, Finset.coe_insert, Finset.coe_singleton, mem_compl_iff, mem_insert_iff,
    mem_singleton_iff, not_or, mem_Ioo]
  constructor
  · rintro ⟨a, b⟩
    refine ⟨lt_of_le_of_ne h0 fun h => a (Subtype.ext h.symm), lt_of_le_of_ne h1 fun h => b
      (Subtype.ext h)⟩
  · rintro ⟨a, b⟩
    exact ⟨fun h => a.ne' (congrArg Subtype.val h), fun h => b.ne (congrArg Subtype.val h)⟩

theorem isOpenEmbedding_ψ : IsOpenEmbedding ψ := by
  have h1 : IsOpenEmbedding fun m : Edge => (m.1.1 : ℝ) := by
    refine ⟨⟨IsInducing.subtypeVal.comp IsInducing.subtypeVal,
      fun a b h => Subtype.ext (Subtype.ext h)⟩, ?_⟩
    convert (isOpen_Ioo : IsOpen (Ioo (0 : ℝ) 1)) using 1
    ext y
    constructor
    · rintro ⟨m, rfl⟩
      exact (mem_edge_iff _).1 m.2
    · intro hy
      exact ⟨⟨⟨y, Ioo_subset_Icc_self hy⟩, (mem_edge_iff _).2 hy⟩, rfl⟩
  exact coord.symm.toHomeomorph.isOpenEmbedding.comp h1

instance instNonemptyEdge : Nonempty Edge :=
  ⟨⟨⟨1 / 2, by norm_num, by norm_num⟩, (mem_edge_iff _).2 ⟨by norm_num, by norm_num⟩⟩⟩

instance instChartedSpaceEdge : ChartedSpace (EuclideanSpace ℝ (Fin 1)) Edge :=
  isOpenEmbedding_ψ.singletonChartedSpace

instance instIsManifoldEdge : IsManifold (𝓡 1) ∞ Edge := isOpenEmbedding_ψ.isManifold_singleton

/-- The coordinate of a tangent vector of `(0,1)` depends continuously on it. -/
theorem continuous_coord_snd :
    Continuous fun v : {v : TangentBundle (𝓡 1) Edge // v.2 ≠ 0} => coord v.1.2 := by
  let x : Edge := Classical.arbitrary _
  let e := trivializationAt (EuclideanSpace ℝ (Fin 1)) (TangentSpace (𝓡 1)) x
  have hsrc : ∀ y : Edge, (chartAt (EuclideanSpace ℝ (Fin 1)) y).source = univ := fun _ =>
    IsOpenEmbedding.toOpenPartialHomeomorph_source _ _
  have hs : e.source = univ := by
    simp only [e, TangentBundle.trivializationAt_source, hsrc, preimage_univ]
  have h : ContinuousOn (fun v => (e v).2) univ :=
    hs ▸ continuous_snd.comp_continuousOn e.continuousOn
  have ht : Continuous fun v : TangentBundle (𝓡 1) Edge => (v.2 : EuclideanSpace ℝ (Fin 1)) :=
    (continuousOn_univ.1 h).congr fun v => tangentCoordChange_self (I := 𝓡 1) (x := x)
      (z := v.1) (v := v.2) (by rw [extChartAt_source, hsrc]; trivial)
  exact coord.continuous.comp (ht.comp continuous_subtype_val)

theorem coord_snd_ne_zero (v : {v : TangentBundle (𝓡 1) Edge // v.2 ≠ 0}) : coord v.1.2 ≠ 0 :=
  coord.map_ne_zero_iff.2 v.2

/-- The cone coordinate towards the vertex `1` (`b = true`), `t ↦ (1 + t)/2`, or towards the
vertex `0` (`b = false`), `t ↦ (1 - t)/2`. -/
def aff (b : Bool) (t : ℝ) : ℝ :=
  match b with
  | true => (1 + t) / 2
  | false => (1 - t) / 2

/-- The inverse of `aff b`. -/
def affInv (b : Bool) (x : ℝ) : ℝ :=
  match b with
  | true => 2 * x - 1
  | false => 1 - 2 * x

/-- The velocity of `aff b`. -/
def slope (b : Bool) : ℝ :=
  match b with
  | true => 1 / 2
  | false => -(1 / 2)

theorem aff_affInv (b : Bool) (x : ℝ) : aff b (affInv b x) = x := by
  cases b <;> simp only [aff, affInv] <;> ring

theorem affInv_aff (b : Bool) (t : ℝ) : affInv b (aff b t) = t := by
  cases b <;> simp only [aff, affInv] <;> ring

theorem contDiff_aff (b : Bool) : ContDiff ℝ ∞ (aff b) := by
  cases b
  · exact (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => (1 - t) / 2)
  · exact (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => (1 + t) / 2)

theorem continuous_aff (b : Bool) : Continuous (aff b) :=
  (contDiff_aff b).continuous

theorem continuous_affInv (b : Bool) : Continuous (affInv b) := by
  cases b
  · exact (by fun_prop : Continuous fun x : ℝ => 1 - 2 * x)
  · exact (by fun_prop : Continuous fun x : ℝ => 2 * x - 1)

theorem hasDerivAt_aff (b : Bool) (t : ℝ) : HasDerivAt (aff b) (slope b) t := by
  cases b
  · change HasDerivAt (fun t : ℝ => (1 - t) / 2) (-(1 / 2)) t
    exact (((hasDerivAt_id' t).const_sub 1).div_const 2).congr_deriv (by norm_num)
  · change HasDerivAt (fun t : ℝ => (1 + t) / 2) (1 / 2) t
    exact (((hasDerivAt_id' t).const_add 1).div_const 2).congr_deriv (by norm_num)

theorem aff_mem_Icc (b : Bool) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : aff b t ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := ht
  cases b <;> simp only [aff, mem_Icc] <;> constructor <;> linarith

theorem aff_mem_Ioo (b : Bool) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : aff b t ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := ht
  cases b <;> simp only [aff, mem_Ioo] <;> constructor <;> linarith

/-- The vertex `1` (`b = true`) or `0` (`b = false`). -/
def vtx (b : Bool) : unitInterval :=
  match b with
  | true => 1
  | false => 0

theorem aff_one (b : Bool) : aff b 1 = vtx b := by
  cases b <;> simp [aff, vtx]

/-- The interaction at a vertex: `true` at `1`, `false` at `0`. -/
def vertexLabel (g : vertices) : Bool := if (g : unitInterval) = 1 then true else false

theorem vtx_vertexLabel (g : vertices) : vtx (vertexLabel g) = g := by
  obtain ⟨g, hg⟩ := g
  simp only [vertices, Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl
  · simp [vtx, vertexLabel]
  · simp [vtx, vertexLabel]

/-- `aff b` as a self-homeomorphism of `ℝ`. -/
def affHomeo (b : Bool) : ℝ ≃ₜ ℝ where
  toFun := aff b
  invFun := affInv b
  left_inv := affInv_aff b
  right_inv := aff_affInv b
  continuous_toFun := continuous_aff b
  continuous_invFun := continuous_affInv b

theorem affInv_le_one (b : Bool) (x : unitInterval) : affInv b x ≤ 1 := by
  obtain ⟨x, h0, h1⟩ := x
  cases b
  · change 1 - 2 * x ≤ 1; linarith
  · change 2 * x - 1 ≤ 1; linarith

theorem affInv_vtx (b : Bool) : affInv b (vtx b) = 1 := by
  cases b <;> norm_num [affInv, vtx]

/-- The datum `X₀ = pt`, `ζ₀ = ℝ`, `X₁ = E = {true, false}`, `p = id`, the slot of `true`
labelled `+1` and that of `false` labelled `-1`. -/
def propDatum : OneDimSingularityDatum where
  X₀ := Unit
  ζ := Bundle.Trivial Unit (EuclideanSpace ℝ (Fin 1))
  X₁ := Bool
  E := Bool
  p := id
  isCoveringMap := IsCoveringMap.of_discreteTopology _
  finite_fiber _ := inferInstance
  label b := if b then vPlus else ⟨(), -vPlus.2⟩
  norm_label b := by
    cases b
    · exact (norm_neg _).trans norm_vPlus
    · exact norm_vPlus
  continuous_label := continuous_of_discreteTopology

instance instUniqueInteractionFiber (b : Bool) : Unique (propDatum.InteractionFiber b) where
  default := ⟨b, rfl⟩
  uniq e := Subtype.ext e.2

/-- The particle `p⁺`, the path component of `+1`. -/
def pPlus : propDatum.Particle := propDatum.particleOf ⟨vPlus, norm_vPlus⟩

theorem interactionParticle_eq (b : Bool) (e : propDatum.InteractionFiber b) :
    propDatum.interactionParticle b e = if b then pPlus else propDatum.antiparticle pPlus := by
  rw [Unique.eq_default e]
  cases b <;> rfl

/-- The cone chart `f_g : (0,1] × E_x → [0,1]`. -/
def cone (g : vertices) (w : ↥(Ioc (0 : ℝ) 1) × propDatum.InteractionFiber (vertexLabel g)) :
    unitInterval :=
  ⟨aff (vertexLabel g) w.1.1, aff_mem_Icc _ w.1.2⟩

open scoped Classical in
/-- The edge `s ↦ f_g(s, e)`, extended by the midpoint off `(0,1)`. -/
def edge (g : vertices) (_ : propDatum.InteractionFiber (vertexLabel g)) (s : ℝ) : Edge :=
  if hs : s ∈ Ioo (0 : ℝ) 1 then
    ⟨⟨aff (vertexLabel g) s, Ioo_subset_Icc_self (aff_mem_Ioo _ hs)⟩,
      (mem_edge_iff _).2 (aff_mem_Ioo _ hs)⟩
  else Classical.arbitrary _

theorem ψ_edge (g : vertices) (e) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ψ (edge g e s) = coord.symm (aff (vertexLabel g) s) := by
  simp only [edge, dif_pos hs, ψ]

theorem contMDiffOn_edge (g : vertices) (e) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 1) ∞ (edge g e) (Ioo 0 1) := by
  have hψ := contMDiffOn_isOpenEmbedding_symm (I := 𝓡 1) (n := ∞) isOpenEmbedding_ψ
  have hA : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun s => coord.symm (aff (vertexLabel g) s))
      (Ioo 0 1) := by
    rw [contMDiffOn_iff_contDiffOn]
    exact (coord.symm.contDiff.comp (contDiff_aff _)).contDiffOn
  refine (hψ.comp hA fun s hs => ?_).congr fun s hs => ?_
  · exact ⟨edge g e s, ψ_edge g e hs⟩
  · simp only [Function.comp_apply, ← ψ_edge g e hs]
    exact (isOpenEmbedding_ψ.toOpenPartialHomeomorph_left_inv _).symm

theorem mfderiv_edge (g : vertices) (e) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (edge g e) s (1 : ℝ) = coord.symm (slope (vertexLabel g)) := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (edge g e) s :=
    ((contMDiffOn_edge g e).contMDiffAt (Ioo_mem_nhds hs.1 hs.2)).mdifferentiableAt (by simp)
  rw [hd.mfderiv]
  have heq : writtenInExtChartAt 𝓘(ℝ, ℝ) (𝓡 1) s (edge g e) =ᶠ[𝓝 s]
      fun s => coord.symm (aff (vertexLabel g) s) := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
      Function.comp_apply, chartAt_self_eq]
    exact ψ_edge g e ht
  have hf : HasFDerivAt (fun s => coord.symm (aff (vertexLabel g) s))
      ((coord.symm : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (slope (vertexLabel g)))) s :=
    (coord.symm : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)).hasFDerivAt.comp s
      (hasDerivAt_aff _ s).hasFDerivAt
  simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ, extChartAt_self_apply]
  change (fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, ℝ) (𝓡 1) s (edge g e)) s) (1 : ℝ) = _
  rw [heq.fderiv_eq, hf.fderiv]
  simp

theorem mfderiv_edge_ne_zero (g : vertices) (e) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (edge g e) s (1 : ℝ) ≠ 0 := by
  rw [mfderiv_edge g e hs]
  exact coord.symm.map_ne_zero_iff.2 (by cases vertexLabel g <;> norm_num [slope])

theorem continuous_cone (g : vertices) : Continuous (cone g) :=
  ((continuous_aff _).comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _

theorem range_sumElim_cone (g : vertices) :
    range (Sum.elim (cone g) fun _ : Unit => (g : unitInterval)) =
      Set.ofPred fun x : unitInterval => 0 < affInv (vertexLabel g) (x : ℝ) := by
  ext x
  constructor
  · rintro ⟨w | w, rfl⟩
    · change 0 < affInv _ (aff _ _)
      rw [affInv_aff]
      exact w.1.2.1
    · change 0 < affInv _ ((g : unitInterval) : ℝ)
      rw [← vtx_vertexLabel g, affInv_vtx]
      exact one_pos
  · intro hx
    refine ⟨Sum.inl (⟨affInv (vertexLabel g) x, hx, affInv_le_one _ x⟩, default), ?_⟩
    exact Subtype.ext (aff_affInv _ _)

open scoped Classical in
/-- The particle of an oriented edge: `p⁺` when it points towards `1`, `p⁻` towards `0`. -/
def edgeLabel (v : {v : TangentBundle (𝓡 1) Edge // v.2 ≠ 0}) : propDatum.Particle :=
  if 0 < coord v.1.2 then pPlus else propDatum.antiparticle pPlus

theorem isLocallyConstant_edgeLabel : IsLocallyConstant edgeLabel := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun v => ?_
  rcases (coord_snd_ne_zero v).lt_or_gt with h | h
  · filter_upwards [continuous_coord_snd.continuousAt.eventually (gt_mem_nhds h)] with w hw
    simp only [edgeLabel, if_neg (not_lt.2 hw.le), if_neg (not_lt.2 h.le)]
  · filter_upwards [continuous_coord_snd.continuousAt.eventually (lt_mem_nhds h)] with w hw
    simp only [edgeLabel, if_pos hw, if_pos h]

theorem edgeLabel_neg (v : {v : TangentBundle (𝓡 1) Edge // v.2 ≠ 0}) :
    edgeLabel ⟨⟨v.1.proj, -v.1.2⟩, neg_ne_zero.2 v.2⟩ =
      propDatum.antiparticle (edgeLabel v) := by
  have hneg : coord (-v.1.2 : EuclideanSpace ℝ (Fin 1)) = -coord v.1.2 := map_neg coord _
  simp only [edgeLabel, hneg, Left.neg_pos_iff]
  rcases (coord_snd_ne_zero v).lt_or_gt with h | h
  · rw [if_pos h, if_neg (not_lt.2 h.le), antiparticle_antiparticle]
  · rw [if_neg (not_lt.2 h.le), if_pos h]

theorem edgeLabel_edge (g : vertices) (e) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
    edgeLabel ⟨⟨edge g e s, mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (edge g e) s (1 : ℝ)⟩,
      mfderiv_edge_ne_zero g e hs⟩ = propDatum.interactionParticle (vertexLabel g) e := by
  have h : coord (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (edge g e) s (1 : ℝ)) = slope (vertexLabel g) := by
    rw [mfderiv_edge g e hs, ContinuousLinearEquiv.apply_symm_apply]
  rw [interactionParticle_eq]
  simp only [edgeLabel]
  rw [h]
  cases vertexLabel g <;> norm_num [slope]

end PropagatorPrep

open PropagatorPrep in
/-- The propagator: `G = [0,1]`, `G₀ = {0, 1}`, the edge `(0,1)` carrying the particle `p⁺`
towards the vertex `1` (interaction `true`, slot `+1`) and the antiparticle `p⁻` towards the
vertex `0` (interaction `false`, slot `-1`); the cone charts are `t ↦ (1 ± t)/2`. Two univalent
vertices joined by one edge, with `p⁺ ≠ p⁻`.
See more: Lurie, On the classification of topological field theories, Example 4.3.21, prose.
Catalogue: qt-def-feynman-diagram. -/
def propagator_prepWitness : propDatum.FeynmanDiagram where
  G := unitInterval
  G₀ := vertices
  label := edgeLabel
  isLocallyConstant_label := isLocallyConstant_edgeLabel
  label_neg := edgeLabel_neg
  vertexLabel := vertexLabel
  cone := cone
  cone_one g e := Subtype.ext ((aff_one _).trans (congrArg Subtype.val (vtx_vertexLabel g)))
  cone_notMem g t e ht h :=
    (mem_edge_iff _).2 (aff_mem_Ioo _ ⟨t.2.1, ht⟩) (Finset.mem_coe.2 h)
  isOpenEmbedding_cone g := by
    let F : ↥(Ioo (0 : ℝ) 1) × propDatum.InteractionFiber (vertexLabel g) → unitInterval :=
      fun w => cone g (⟨w.1.1, Ioo_subset_Ioc_self w.1.2⟩, w.2)
    have hF : Continuous F :=
      (continuous_cone g).comp ((continuous_subtype_val.comp continuous_fst).subtype_mk _
        |>.prodMk continuous_snd)
    have hemb : IsEmbedding F := by
      refine IsEmbedding.of_comp hF continuous_subtype_val ?_
      have h : IsEmbedding fun w : ↥(Ioo (0 : ℝ) 1) ×
          propDatum.InteractionFiber (vertexLabel g) => aff (vertexLabel g) w.1.1 :=
        (affHomeo (vertexLabel g)).isEmbedding.comp (IsEmbedding.subtypeVal.comp
          (Homeomorph.prodUnique _ _).isEmbedding)
      exact h
    refine ⟨hemb, ?_⟩
    convert (isOpen_Ioo.preimage ((continuous_affInv (vertexLabel g)).comp
      continuous_subtype_val) :
        IsOpen (Set.ofPred fun x : unitInterval => affInv (vertexLabel g) x ∈ Ioo 0 1))
      using 1
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      show affInv (vertexLabel g) (aff (vertexLabel g) w.1.1) ∈ Ioo 0 1
      rw [affInv_aff]
      exact w.1.2
    · intro hx
      exact ⟨(⟨_, hx⟩, default), Subtype.ext (aff_affInv _ _)⟩
  isOpen_range g := by
    rw [range_sumElim_cone]
    exact isOpen_lt continuous_const ((continuous_affInv _).comp continuous_subtype_val)
  isQuotientMap g := by
    have hmem : ∀ x : range (Sum.elim (cone g) fun _ : Unit => (g : unitInterval)),
        affInv (vertexLabel g) x.1 ∈ Ioc (0 : ℝ) 1 := fun x => by
      have := (range_sumElim_cone g).subset x.2
      exact ⟨this, affInv_le_one _ _⟩
    refine IsQuotientMap.of_inverse (f := fun x => Sum.inl (⟨_, hmem x⟩, default)) ?_ ?_ ?_
    · exact continuous_inl.comp ((((continuous_affInv _).comp (continuous_subtype_val.comp
        continuous_subtype_val)).subtype_mk _).prodMk continuous_const)
    · exact (((continuous_cone g).sumElim continuous_const)).rangeFactorization
    · intro x
      exact Subtype.ext (Subtype.ext (aff_affInv _ _))
  edge := edge
  edge_eq g e s hs := by simp only [edge, dif_pos hs]; rfl
  contMDiffOn_edge := contMDiffOn_edge
  mfderiv_edge_ne_zero g e s hs := mfderiv_edge_ne_zero g e hs
  label_edge := edgeLabel_edge

end Manifold.OneDimSanity

namespace Manifold.OneDimSanity

/-- A self-map of a space that is pointwise the identity is a weak homotopy equivalence. -/
theorem weakHomotopyEquivalences_map_ofHom_of_apply_eq {A : Type u} [TopologicalSpace A]
    (g : C(A, A)) (hg : ∀ a, g a = a) :
    DeltaGenerated.weakHomotopyEquivalences (TopCat.toDeltaGenerated.map (TopCat.ofHom g)) := by
  obtain rfl : g = ContinuousMap.id A := ContinuousMap.ext hg
  refine ⟨?_, fun k x => ?_⟩
  · convert Function.bijective_id
    funext q
    obtain ⟨a, rfl⟩ := ZerothHomotopy.mk_surjective q
    rfl
  · refine ⟨fun a b h => ?_, fun b => ⟨b, ?_⟩⟩
    · induction a using Quotient.inductionOn
      induction b using Quotient.inductionOn
      exact h
    · induction b using Quotient.inductionOn
      rfl

/-- If `PreCob(n)^V` is already complete (a hypothesis on the input `V`, `n`), then
`Cob^un_t(n)_V` contains `PreCob(n)^V` itself, with the identity as Dwyer–Kan map: the type of
completions is not the empty junk type. (Mathematically the hypothesis holds for `V = 0`,
`n ≥ 2`, where every level is a space of monotone sequences; not proved here.)
Catalogue: qt-con-embedded-bordism-categories-cob-un-t-n-v-and-the-direct-limi. -/
theorem cobUnorientedIn_obj_eq_of_isComplete {W : Type u} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {n : ℕ} [NeZero n] {V : Submodule ℝ W} [FiniteDimensional ℝ V]
    {hX : (HigherBord.preCob V n).IsSegalSpace} (hc : (HigherBord.preCob V n).IsComplete) :
    ∃ C : cobUnorientedIn W n V hX, C.obj = HigherBord.preCob V n := by
  refine ⟨⟨HigherBord.preCob V n, ⟨hX, hc⟩, 𝟙 _, ⟨fun x y => ?_,
    fun y => ⟨y, (HigherBord.preCob V n).σ 0 y, hc.1 y, ?_, ?_⟩⟩⟩, rfl⟩
  · exact weakHomotopyEquivalences_map_ofHom_of_apply_eq
      (SimplicialObject.mapMappingSpace (𝟙 (HigherBord.preCob V n)) x y) fun _ => rfl
  · exact ConcreteCategory.congr_hom
      (SimplicialObject.δ_comp_σ_succ (HigherBord.preCob V n) (i := (0 : Fin 1))) y ▸ Joined.refl _
  · exact ConcreteCategory.congr_hom
      (SimplicialObject.δ_comp_σ_self (HigherBord.preCob V n) (i := (0 : Fin 1))) y ▸ Joined.refl _

end Manifold.OneDimSanity
