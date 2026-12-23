/-
Cutting a closed decorated cobordism along a surface which misses its graph.
-/
import Canon.CGP.CobordismGluing
import Canon.Lemmas.CGP.ClosedCobordism
import Canon.Lemmas.CGP.VoidGraph
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Cutting a closed decorated cobordism along a surface

Let a connected closed bordism be a gluing of two bordisms `B₁` and `B₂` along a connected
surface, and let a ribbon graph be drawn in it away from `B₂`.  For a decorated surface on this
surface without marked points, with the zero class and without first real cohomology, `B₁` with
the graph and `B₂` without ribbons are decorated cobordisms which glue to the closed decorated
cobordism.

## Main results

* `BordismB.IsGluing.exists_outEnd_mem_connectedComponent`,
  `BordismB.IsGluing.exists_inEnd_mem_connectedComponent`: in a connected gluing every component
  of each piece meets the seam.
* `CGP.DecoratedCobordism.exists_isGluing_ofClosed`: the two pieces of a closed decorated
  cobordism.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB CategoryTheory Set

noncomputable section

namespace BordismB

variable {m : ℕ} {M N P : ClosedOrientedManifold m} {W₁ : BordismB M N} {W₂ : BordismB N P}
  {X : BordismB M P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}

/-- In a connected gluing along a surface with a point, every component of the first piece meets
the seam. -/
theorem IsGluing.exists_outEnd_mem_connectedComponent (h : IsGluing W₁ W₂ X j₁ j₂)
    [PreconnectedSpace X.carrier] [Nonempty N.carrier] (w : W₁.carrier) :
    ∃ y, W₁.outEnd y ∈ connectedComponent w := by
  have : LocallyConnectedSpace W₁.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (m + 1)) W₁.carrier
  obtain ⟨⟨hc₁, -⟩, ⟨hi₁, -⟩, -, hloc, -⟩ := h
  by_contra hno
  push Not at hno
  have hopen : IsOpen (j₁ '' connectedComponent w) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨u, hu, rfl⟩
    have hu' : u ∉ W₁.outCollar '' {p | p.1.1 0 = 0} := by
      rintro ⟨⟨t, y⟩, ht, rfl⟩
      have he : t = Manifold.halfLineMk 0 := by
        rw [← Manifold.halfLineMk_coord t]
        exact congrArg Manifold.halfLineMk ht
      subst he
      exact hno y hu
    have hd := (hloc u hu').1
    have hev : ∀ᶠ z in 𝓝 (j₁ u), z ∈ hd.localInverse.source ∧
        hd.localInverse z ∈ connectedComponent w :=
      Filter.Eventually.and (hd.localInverse.open_source.mem_nhds hd.localInverse_mem_source)
        ((hd.localInverse_isLocalDiffeomorphAt.contMDiffAt.continuousAt).preimage_mem_nhds
          (by
            rw [hd.localInverse_left_inv hd.localInverse_mem_target]
            exact isOpen_connectedComponent.mem_nhds hu))
    filter_upwards [hev] with z hz
    exact ⟨_, hz.2, hd.localInverse_right_inv hz.1⟩
  have hclosed : IsClosed (j₁ '' connectedComponent w) :=
    (isClosed_connectedComponent.isCompact.image hc₁).isClosed
  obtain ⟨y⟩ := (inferInstance : Nonempty N.carrier)
  obtain ⟨u, hu, he⟩ : j₁ (W₁.outEnd y) ∈ j₁ '' connectedComponent w := by
    rw [IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨j₁ w, w, mem_connectedComponent, rfl⟩]
    trivial
  exact hno y (hi₁ he ▸ hu)

/-- In a connected gluing along a surface with a point, every component of the second piece
meets the seam. -/
theorem IsGluing.exists_inEnd_mem_connectedComponent (h : IsGluing W₁ W₂ X j₁ j₂)
    [PreconnectedSpace X.carrier] [Nonempty N.carrier] (w : W₂.carrier) :
    ∃ y, W₂.inEnd y ∈ connectedComponent w := by
  have : LocallyConnectedSpace W₂.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (m + 1)) W₂.carrier
  obtain ⟨⟨-, hc₂⟩, ⟨-, hi₂⟩, -, -, hloc, -⟩ := h
  by_contra hno
  push Not at hno
  have hopen : IsOpen (j₂ '' connectedComponent w) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨u, hu, rfl⟩
    have hu' : u ∉ W₂.inCollar '' {p | p.1.1 0 = 0} := by
      rintro ⟨⟨t, y⟩, ht, rfl⟩
      have he : t = Manifold.halfLineMk 0 := by
        rw [← Manifold.halfLineMk_coord t]
        exact congrArg Manifold.halfLineMk ht
      subst he
      exact hno y hu
    have hd := (hloc u hu').1
    have hev : ∀ᶠ z in 𝓝 (j₂ u), z ∈ hd.localInverse.source ∧
        hd.localInverse z ∈ connectedComponent w :=
      Filter.Eventually.and (hd.localInverse.open_source.mem_nhds hd.localInverse_mem_source)
        ((hd.localInverse_isLocalDiffeomorphAt.contMDiffAt.continuousAt).preimage_mem_nhds
          (by
            rw [hd.localInverse_left_inv hd.localInverse_mem_target]
            exact isOpen_connectedComponent.mem_nhds hu))
    filter_upwards [hev] with z hz
    exact ⟨_, hz.2, hd.localInverse_right_inv hz.1⟩
  have hclosed : IsClosed (j₂ '' connectedComponent w) :=
    (isClosed_connectedComponent.isCompact.image hc₂).isClosed
  obtain ⟨y⟩ := (inferInstance : Nonempty N.carrier)
  obtain ⟨u, hu, he⟩ : j₂ (W₂.inEnd y) ∈ j₂ '' connectedComponent w := by
    rw [IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨j₂ w, w, mem_connectedComponent, rfl⟩]
    trivial
  exact hno y (hi₂ he ▸ hu)

end BordismB

namespace CGP

/-- Cancellation of a linear equivalence which carries one orientation to another. -/
private theorem orientation_cancel {U V W : Type*} [AddCommMonoid U] [Module ℝ U]
    [AddCommMonoid V] [Module ℝ V] [AddCommMonoid W] [Module ℝ W] {a b c : ℕ}
    (hab : a = b) (hbc : b = c) (hac : a = c) (A₁ : V ≃ₗ[ℝ] W) (A₂ : U ≃ₗ[ℝ] W)
    (o : Orientation ℝ U (Fin a)) (o₁ : Orientation ℝ V (Fin b)) (o₂ : Orientation ℝ W (Fin c))
    (h₁ : Orientation.reindex ℝ W (finCongr hbc) (Orientation.map (Fin b) A₁ o₁) = o₂)
    (h₂ : Orientation.reindex ℝ W (finCongr hac) (Orientation.map (Fin a) A₂ o) = o₂) :
    Orientation.reindex ℝ V (finCongr hab)
      (Orientation.map (Fin a) (A₂.trans A₁.symm) o) = o₁ := by
  subst hab
  subst hbc
  have e : ∀ h : a = a, finCongr h = Equiv.refl (Fin a) := fun _ => Equiv.ext fun _ => rfl
  simp only [e, Orientation.reindex_refl, Equiv.refl_apply] at h₁ h₂ ⊢
  have key : ∀ o : Orientation ℝ U (Fin a), Orientation.map (Fin a) (A₂.trans A₁.symm) o =
      Orientation.map (Fin a) A₁.symm (Orientation.map (Fin a) A₂ o) := by
    intro o
    induction o using Module.Ray.ind with
    | _ v hv =>
      first
        | rfl
        | (simp only [Orientation.map_apply]; done)
        | (simp only [Orientation.map_apply]; rfl)
        | (simp only [Orientation.map_apply]; congr 1)
  have hs : Orientation.map (Fin a) A₁.symm = (Orientation.map (Fin a) A₁).symm := by
    first
      | rfl
      | simp
  rw [key, h₂, ← h₁, hs, Equiv.symm_apply_apply]

variable {r : ℕ}

/-- The image of a figure of space only depends on the germs of the map at its points and on the
map on its squares. -/
theorem ManifoldFigure.ofChart_congr {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] {φ ψ : ℝ × ℝ × ℝ → X}
    {F : Figure (WeightModuleB r)} (h₁ : ∀ z ∈ F.1, φ =ᶠ[𝓝 z.1] ψ)
    (h₂ : ∀ w ∈ F.2, φ ∘ w.1 = ψ ∘ w.1) :
    ManifoldFigure.ofChart φ F = ManifoldFigure.ofChart ψ F := by
  refine Prod.ext (image_congr fun z hz => ?_) (image_congr fun w hw => by rw [h₂ w hw])
  have he := (h₁ z hz).self_of_nhds
  have hd : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ z.1 =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ψ z.1 := (h₁ z hz).mfderiv_eq
  rw [hd]
  exact Sigma.ext he HEq.rfl

variable [NeZero r]

namespace DecoratedCobordism

/-- **The two pieces of a closed decorated cobordism.**  A closed decorated cobordism with the
zero class whose manifold is a connected gluing of `B₁` and `B₂` along a connected surface, and
whose graph is drawn away from `B₂`, is a gluing of `B₁` with the graph and `B₂` without ribbons
along this surface decorated by no marked point and the zero class, when the surface has no
first real cohomology. -/
theorem exists_isGluing_ofClosed {E E' S : DecoratedSurface r} [IsEmpty E.surface.carrier]
    [IsEmpty E'.surface.carrier] (hm : S.marks = ∅) (hω : S.cohomologyClass = 0)
    [PreconnectedSpace S.surface.carrier] [Nonempty S.surface.carrier]
    [Subsingleton (singularCohomologyB ℝ S.surface.carrier ℝ 1)]
    {B₁ : BordismB E.surface S.surface} {B₂ : BordismB S.surface E'.surface}
    {X : BordismB E.surface E'.surface} [PreconnectedSpace X.carrier]
    {j₁ : B₁.carrier → X.carrier} {j₂ : B₂.carrier → X.carrier}
    (hB : BordismB.IsGluing B₁ B₂ X j₁ j₂)
    (P : InManifold.Drawing (WeightModuleB r) X.orientation)
    (hP : ∀ p ∈ P.nhd, P.chart p ∉ range j₂)
    (hdeg : ∀ ρ, WeightModuleB.hasDegree r 0 (P.diagram.colouring.ribbon ρ))
    (hadm : ∀ x : X.carrier, ∃ (ρ : Fin P.diagram.graph.ribbons) (s : ℝ), s ∈ Ioo (0 : ℝ) 1 ∧
      P.chart (P.diagram.strand ρ s) ∈ connectedComponent x ∧
      Projective (P.diagram.colouring.ribbon ρ)) (n : ℤ) :
    ∃ (W : DecoratedCobordism E S) (N : DecoratedCobordism S E'),
      W.IsGluing N (ofClosed X P hdeg hadm n) ∧ W.weight = n := by
  obtain ⟨y₀⟩ := (inferInstance : Nonempty S.surface.carrier)
  have hB' := hB
  obtain ⟨⟨hc₁, hc₂⟩, ⟨hi₁, hi₂⟩, ⟨hcov, hseam⟩, hloc, hloc₂, -, -, -⟩ := hB
  have : Nonempty B₁.carrier := ⟨B₁.outEnd y₀⟩
  -- the seam
  have hends : ∀ y, j₁ (B₁.outEnd y) = j₂ (B₂.inEnd y) := fun y =>
    (hseam _ _).2 ⟨y, rfl, rfl⟩
  -- the chart of the first piece
  set φ : ℝ × ℝ × ℝ → B₁.carrier := Function.invFun j₁ ∘ P.chart with hφdef
  have hφ : ∀ p ∈ P.nhd, j₁ (φ p) = P.chart p := fun p hp => by
    refine Function.invFun_eq ?_
    rcases (hcov.symm ▸ mem_univ (P.chart p) : P.chart p ∈ range j₁ ∪ range j₂) with h | h
    exacts [h, absurd h (hP p hp)]
  have hφend : ∀ p ∈ P.nhd, φ p ∉ B₁.outCollar '' {q | q.1.1 0 = 0} := by
    rintro p hp ⟨⟨t, y⟩, ht, he⟩
    have he' : t = Manifold.halfLineMk 0 := by
      rw [← Manifold.halfLineMk_coord t]
      exact congrArg Manifold.halfLineMk ht
    subst he'
    refine hP p hp ⟨B₂.inEnd y, ?_⟩
    rw [← hends y, ← hφ p hp, ← he]
    rfl
  have hev : ∀ p ∈ P.nhd, j₁ ∘ φ =ᶠ[𝓝 p] P.chart := fun p hp => by
    filter_upwards [P.isOpen_nhd.mem_nhds hp] with q hq using hφ q hq
  have hsm : ∀ p ∈ P.nhd, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ φ p := fun p hp => by
    have hd := (hloc _ (hφend p hp)).1
    have hP' : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ P.chart p :=
      P.contMDiffOn_chart.contMDiffAt (P.isOpen_nhd.mem_nhds hp)
    have hi : ContMDiffAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ hd.localInverse (P.chart p) := by
      rw [← hφ p hp]
      exact hd.localInverse_isLocalDiffeomorphAt.contMDiffAt
    refine (hi.comp p hP').congr_of_eventuallyEq ?_
    have hmem : ∀ᶠ q in 𝓝 p, P.chart q ∈ hd.localInverse.source :=
      hP'.continuousAt.preimage_mem_nhds (hd.localInverse.open_source.mem_nhds
        (hφ p hp ▸ hd.localInverse_mem_source))
    filter_upwards [hmem, hev p hp] with q hq hq'
    exact hi₁ (hq'.trans (hd.localInverse_right_inv hq).symm)
  have hmd : ∀ p ∈ P.nhd, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ p :=
    fun p hp => (hsm p hp).mdifferentiableAt (by simp)
  have hjd : ∀ p ∈ P.nhd, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₁ (φ p) :=
    fun p hp => (hloc _ (hφend p hp)).1.contMDiffAt.mdifferentiableAt (by simp)
  -- the graph of the first piece
  let T : CobordismGraph (S := E) (S' := S) B₁ :=
    { bottom := Boundary.empty
      top := Boundary.empty
      diagram := P.diagram
      nhd := P.nhd
      chart := fun _ => φ
      isOpen_nhd := P.isOpen_nhd
      support_subset_nhd := inter_subset_left.trans P.support_subset_nhd
      contMDiffOn_chart := fun _ p hp => (hsm p hp).contMDiffWithinAt
      injOn_chart := fun _ p hp q hq he =>
        P.injOn_chart hp hq (by rw [← hφ p hp, ← hφ q hq, he])
      preservesAt_chart := fun _ p hp => by
        have h₁ := (hloc _ (hφend p hp)).2
        have h₂ := (P.preservesAt_chart p hp).congr_of_eventuallyEq (hev p hp).symm
        have h₃ := mfderiv_comp p (hjd p hp) (hmd p hp)
        unfold Manifold.Orientation.PreservesAt at h₁ h₂ ⊢
        rw [h₃] at h₂
        delta Function.comp at h₂
        obtain ⟨A₁, hA₁, ho₁⟩ := h₁
        obtain ⟨A₂, hA₂, ho₂⟩ := h₂
        refine ⟨A₂.trans A₁.symm, fun v => ?_, orientation_cancel _ _ _ A₁ A₂ _ _ _ ho₁ ho₂⟩
        have hv := hA₂ v
        have hw := hA₁ (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ p v)
        exact A₁.symm_apply_eq.2 (hv.trans hw.symm)
      bottom_end := fun a ha => by
        rw [Boundary.empty_pts] at ha
        exact ha.elim
      marks_bottom := fun p _ => isEmptyElim p.pt
      top_end := fun a ha => by
        rw [Boundary.empty_pts] at ha
        exact ha.elim
      marks_top := fun p hp => by rw [hm] at hp; exact (Set.notMem_empty p hp).elim }
  have hTsupp : T.support = ⋃ _ : P.nhd.Nonempty, φ '' (P.diagram.support ∩ openCube) := by
    rw [CobordismGraph.support, E.marks_eq_empty_of_isEmpty, hm]
    simp only [image_empty, union_empty]
    rfl
  have hTsub : T.support ⊆ φ '' P.nhd := by
    rw [hTsupp]
    exact iUnion_subset fun _ => image_mono (inter_subset_left.trans P.support_subset_nhd)
  have hXsupp : (CobordismGraph.ofDrawing (E := E) (E' := E') X P).support = j₁ '' T.support := by
    rw [CobordismGraph.support, E.marks_eq_empty_of_isEmpty, E'.marks_eq_empty_of_isEmpty, hTsupp,
      image_iUnion]
    simp only [image_empty, union_empty]
    refine iUnion_congr fun _ => ?_
    rw [image_image]
    exact image_congr fun p hp =>
      (hφ p (P.support_subset_nhd hp.1)).symm
  have hTout : ∀ y, B₁.outEnd y ∉ T.support := fun y hy => by
    obtain ⟨p, hp, he⟩ := hTsub hy
    exact hφend p hp ⟨(Manifold.halfLineMk 0, y), Manifold.halfLineCoord_mk_of_nonneg le_rfl,
      he.symm⟩
  -- the components of the pieces
  have hcomp : ∀ x : B₁.carrier, connectedComponent x = connectedComponent (B₁.outEnd y₀) := by
    intro x
    obtain ⟨y, hy⟩ := hB'.exists_outEnd_mem_connectedComponent x
    rw [connectedComponent_eq hy]
    exact (connectedComponent_eq ((isPreconnected_range B₁.outEnd.continuous).subset_connectedComponent
      (mem_range_self y) (mem_range_self y₀))).symm ▸ rfl
  obtain ⟨ρ₀, s₀, hs₀, -, hproj⟩ := hadm (j₁ (B₁.outEnd y₀))
  have hne : P.nhd.Nonempty := ⟨_, P.support_subset_nhd
    (Or.inl (mem_iUnion.2 ⟨ρ₀, s₀, ⟨hs₀.1.le, hs₀.2.le⟩, rfl⟩))⟩
  let W : DecoratedCobordism E S :=
    { toBordismB := B₁
      graph := T
      cohomologyClass := 0
      restrict_in := ⟨⟨fun x => isEmptyElim x.1, continuous_of_discreteTopology⟩,
        fun x _ => isEmptyElim x.1, fun x => isEmptyElim x.1,
        by rw [map_zero, E.cohomologyClass_eq_zero_of_isEmpty]⟩
      restrict_out := ⟨⟨fun x => ⟨B₁.outEnd x.1, hTout x.1⟩,
          (B₁.outEnd.continuous.comp continuous_subtype_val).subtype_mk _⟩,
        fun x hx => Or.inr ⟨x.1, hx, rfl⟩, fun _ => rfl, by rw [map_zero, hω]⟩
      compatible := fun ρ => by
        obtain ⟨p, u, v, hdisc, hnhd⟩ :=
          P.diagram.exists_isMeridianDisc ρ P.isOpen_nhd P.support_subset_nhd
        obtain ⟨μ, -, hμ⟩ := P.exists_isMeridian_of_isMeridianDisc hdisc hnhd
        have hp : p ∈ P.nhd := by simpa using hnhd 0 0 (by norm_num)
        have hon : ∀ z : Circle, p + (z : ℂ).re • u + (z : ℂ).im • v ∈ P.nhd := fun z => by
          refine hnhd _ _ (le_of_eq ?_)
          have := Circle.normSq_coe z
          rw [Complex.normSq_apply] at this
          rw [← this]; ring
        have hmem : ∀ z : Circle, φ (p + (z : ℂ).re • u + (z : ℂ).im • v) ∈ (T.support)ᶜ :=
          fun z hz => (μ z).2 (by
            have h1 : P.chart (p + (z : ℂ).re • u + (z : ℂ).im • v) ∈ j₁ '' T.support :=
              ⟨_, hz, hφ _ (hon z)⟩
            rw [← hXsupp, CobordismGraph.support_ofDrawing] at h1
            rwa [← hμ z] at h1)
        let μ₁ : C(Circle, ↥(T.support)ᶜ) := ⟨fun z => ⟨_, hmem z⟩, by
          refine Continuous.subtype_mk ?_ _
          refine ContinuousOn.comp_continuous (g := φ) (s := P.nhd)
            (f := fun z : Circle => p + (z : ℂ).re • u + (z : ℂ).im • v)
            (fun q hq => (hsm q hq).continuousAt.continuousWithinAt) ?_ hon
          fun_prop⟩
        refine ⟨⟨p, hp⟩, p, u, v, μ₁ 1, FundamentalGroup.circleLoop μ₁, hdisc, hnhd, fun t => ?_, ?_⟩
        · show φ _ = φ _
          rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
        · rw [map_zero, neg_zero]
          exact hdeg ρ
      weight := n
      admissible := fun x _ => Or.inr ⟨hne, ρ₀, s₀, hs₀,
        by rw [hcomp x, ← hcomp (φ (P.diagram.strand ρ₀ s₀))]; exact mem_connectedComponent,
        hproj⟩ }
  have hW2 : ∀ x : B₂.carrier, ¬ Disjoint (connectedComponent x) (range B₂.inEnd) := fun x hx => by
    obtain ⟨y, hy⟩ := hB'.exists_inEnd_mem_connectedComponent x
    exact disjoint_left.1 hx hy (mem_range_self y)
  let N : DecoratedCobordism S E' := ofVoid hm E'.marks_eq_empty_of_isEmpty hω
    E'.cohomologyClass_eq_zero_of_isEmpty B₂ hW2 0
  have hin : ∀ z ∈ P.diagram.figure.1, z.1 ∈ P.nhd := by
    rintro _ ⟨ρ, s, hs, a, -, b, -, c, rfl⟩
    exact P.support_subset_nhd (Or.inl (mem_iUnion.2 ⟨ρ, s, hs, rfl⟩))
  have hTfig : T.figure.map j₁ = ManifoldFigure.ofChart P.chart P.diagram.figure := by
    have hfilter : ({z ∈ P.diagram.figure.1 | z.1 ∈ openCube}, P.diagram.figure.2) =
        P.diagram.figure := by
      refine Prod.ext (Set.ext fun z => ⟨fun hz => hz.1, fun hz => ⟨hz, ?_⟩⟩) rfl
      obtain ⟨ρ, s, hs, a, -, b, -, c, rfl⟩ := hz
      exact P.diagram.support_subset_openCube (Or.inl (mem_iUnion.2 ⟨ρ, s, hs, rfl⟩))
    have hT : T.figure = ManifoldFigure.ofChart φ P.diagram.figure :=
      (iSup_pos (f := fun h' => ManifoldFigure.ofChart (T.chart h')
        ({z ∈ P.diagram.figure.1 | z.1 ∈ openCube}, P.diagram.figure.2)) hne).trans
          (congrArg (ManifoldFigure.ofChart φ) hfilter)
    rw [hT, ManifoldFigure.map_ofChart j₁ φ _ (fun z hz => hjd _ (hin z hz))
      fun z hz => hmd _ (hin z hz)]
    refine ManifoldFigure.ofChart_congr (fun z hz => hev _ (hin z hz)) ?_
    rintro _ ⟨c, rfl⟩
    funext q
    exact hφ _ (P.support_subset_nhd (Or.inr (mem_iUnion.2 ⟨c, q, q.2, rfl⟩)))
  obtain ⟨β, hβ, -⟩ := S.isLagrangian
  refine ⟨W, N, ⟨j₁, j₂, hB', ?_, ?_, ?_, ⟨0, ?_, ?_, ?_⟩, β, hβ, ?_⟩, rfl⟩
  · show (CobordismGraph.ofDrawing (E := E) (E' := E') X P).support =
      j₁ '' T.support ∪ j₂ '' (CobordismGraph.void hm E'.marks_eq_empty_of_isEmpty B₂).support
    rw [CobordismGraph.support_void, Set.image_empty, Set.union_empty]
    exact hXsupp
  · show {z ∈ (CobordismGraph.ofDrawing (E := E) (E' := E') X P).figure.1 |
        z.1 ∉ range (j₁ ∘ B₁.outEnd)} =
      (T.figure.map j₁).1 ∪ ((CobordismGraph.void hm E'.marks_eq_empty_of_isEmpty B₂).figure.map j₂).1
    have hN1 : ((CobordismGraph.void hm E'.marks_eq_empty_of_isEmpty B₂).figure.map j₂).1 = ∅ := by
      rw [CobordismGraph.figure_void]
      exact Set.image_empty _
    rw [hN1, Set.union_empty, hTfig, CobordismGraph.figure_ofDrawing X P hne]
    refine sep_eq_self_iff_mem_true.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨y, hy⟩
    exact hP _ (hin z hz) ⟨B₂.inEnd y, (hends y).symm.trans hy⟩
  · show (CobordismGraph.ofDrawing (E := E) (E' := E') X P).figure.2 =
      (T.figure.map j₁).2 ∪ ((CobordismGraph.void hm E'.marks_eq_empty_of_isEmpty B₂).figure.map j₂).2
    have hN2 : ((CobordismGraph.void hm E'.marks_eq_empty_of_isEmpty B₂).figure.map j₂).2 = ∅ := by
      rw [CobordismGraph.figure_void]
      exact Set.image_empty _
    rw [hN2, Set.union_empty, hTfig, CobordismGraph.figure_ofDrawing X P hne]
  · exact ⟨⟨fun x => ⟨j₁ x.1, fun hx => by
        rw [show (ofClosed X P hdeg hadm n).graph.support = j₁ '' T.support from hXsupp] at hx
        exact x.2 (hi₁.mem_set_image.1 hx)⟩,
      (hc₁.comp continuous_subtype_val).subtype_mk _⟩,
      fun x hx => by
        rcases hx with ⟨e, -, -⟩ | ⟨y, hy, he⟩
        · exact isEmptyElim e
        · exact Or.inr ⟨y, hy, congrArg j₁ he⟩,
      fun _ => rfl, map_zero _⟩
  · exact ⟨⟨fun x => ⟨j₂ x.1, fun hx => by
        rw [show (ofClosed X P hdeg hadm n).graph.support = j₁ '' T.support from hXsupp] at hx
        obtain ⟨u, hu, he⟩ := hx
        obtain ⟨p, hp, rfl⟩ := hTsub hu
        exact hP p hp ⟨x.1, (hφ p hp ▸ he).symm⟩⟩,
      (hc₂.comp continuous_subtype_val).subtype_mk _⟩,
      fun x hx => by
        rcases hx with ⟨e, ⟨i, rfl⟩, he⟩ | ⟨e, -, -⟩
        · exact Or.inr ⟨S.base i, mem_range_self i, (hends _).trans (congrArg j₂ he)⟩
        · exact isEmptyElim e,
      fun _ => rfl, map_zero _⟩
  · exact ⟨ContinuousMap.id _, fun x hx => Or.inl hx, fun _ => rfl, map_zero _⟩
  · rw [LinearMap.BilinForm.maslovIndex_of_subsingleton]
    show n = n + 0 - 0
    omega

end DecoratedCobordism

end CGP
