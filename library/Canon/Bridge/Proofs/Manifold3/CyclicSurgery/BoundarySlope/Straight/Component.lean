/-
The straight split of a separating component of a proper surface of one boundary slope.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Straight.ComponentSides
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Straight.PushCollar
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Straight.Sides
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Straight.TorusCircles
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.LeftHomotopyInverse
import Canon.Lemmas.Topology.LineOrCircle
import Canon.Lemmas.Topology.TorusLoop
import Canon.Manifold3.Incompressible

/-!
# The split of a component

In a manifold bounded by a torus, a component of a proper surface whose complement is disconnected
and whose simple closed curves on the torus all have the one slope `(a, b)` gives a flat split with
path connected surface and pieces.  The slope of its torus is `±(a, b)`, and its surface, the
component pulled back along a retraction, is π₁-injective where the component is.

## Main results

* `CyclicSurgery.exists_circleFamily`: the circles of a surface on the torus.
* `CyclicSurgery.isPathConnected_preimage_section`, `isPi1Injective_preimage_section`: sets pulled
  back along a retraction whose fibres are crossed by a deformation onto a section.
* `CyclicSurgery.exists_split_of_component`: the split.
-/

open Set Metric Topology Real
open scoped unitInterval NNReal

noncomputable section

namespace CyclicSurgery

universe u

variable {M : Type*} [TopologicalSpace M]

/-- A closed set that boundary charts show as the last coordinate zero meets the torus in finitely
many disjoint circles. -/
theorem exists_circleFamily [T2Space M] {τ : Circle × Circle → M} (hτ : IsEmbedding τ)
    (hbd : range τ = TopManifold.boundary 3 M) {F : Set M} (hF : IsClosed F)
    (hchart : ∀ x ∈ F, x ∈ range τ → ∃ Φ : OpenPartialHomeomorph M (EuclideanHalfSpace 3),
      x ∈ Φ.source ∧ (Φ x).1 0 = 0 ∧ ∀ y ∈ Φ.source, y ∈ F ↔ (Φ y).1 2 = 0) :
    ∃ (ι : Type) (_ : Finite ι) (γ : ι → C(Circle, Circle × Circle)),
      (∀ i, Function.Injective (γ i)) ∧ Pairwise (fun i j => Disjoint (range (γ i)) (range (γ j))) ∧
      (⋃ i, range (γ i)) = τ ⁻¹' F := by
  set Z : Set (Circle × Circle) := τ ⁻¹' F with hZdef
  have : CompactSpace Z :=
    isCompact_iff_compactSpace.1 (hF.preimage hτ.continuous).isCompact
  have harc : ∀ z : Z, ∃ g : ℝ → Z, IsOpenEmbedding g ∧ z ∈ range g := by
    intro z
    obtain ⟨Φ, hzΦ, hz0, hΦ⟩ := hchart (τ z) z.2 (mem_range_self _)
    have hz2 : (Φ (τ z)).1 2 = 0 := (hΦ _ hzΦ).1 z.2
    set t₀ := (Φ (τ z)).1 1
    obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 Φ.open_target
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO (Φ (τ z)).1
      (hOe.symm.subset (Φ.map_source hzΦ))
    let s : OpenPartialHomeomorph ℝ ℝ := OpenPartialHomeomorph.univBall t₀ ε
    have hst : ∀ t, s t ∈ ball t₀ ε := fun t => by
      rw [← OpenPartialHomeomorph.univBall_target t₀ hε]
      exact s.map_source ((OpenPartialHomeomorph.univBall_source t₀ ε).symm ▸ mem_univ t)
    let line : ℝ → EuclideanHalfSpace 3 := fun t =>
      ⟨(Φ (τ z)).1 + (s t - t₀) • EuclideanSpace.single 1 1, by simp [hz0]⟩
    have hline : ∀ t, line t ∈ Φ.target := fun t => hOe.subset (hball (by
      rw [mem_ball, dist_eq_norm]
      simpa [line, norm_smul, Real.dist_eq] using hst t))
    have hsrc : ∀ t, Φ.symm (line t) ∈ Φ.source := fun t => Φ.map_target (hline t)
    have hrange : ∀ t, Φ.symm (line t) ∈ range τ := fun t => hbd.symm ▸
      ⟨Φ, hsrc t, by rw [Φ.right_inv (hline t)]; simp [line, hz0]⟩
    let g : ℝ → Z := fun t => ⟨hτ.toHomeomorph.symm ⟨_, hrange t⟩, by
      show τ (hτ.toHomeomorph.symm ⟨_, hrange t⟩) ∈ F
      have e : τ (hτ.toHomeomorph.symm ⟨_, hrange t⟩) = Φ.symm (line t) :=
        congrArg Subtype.val (hτ.toHomeomorph.apply_symm_apply ⟨_, hrange t⟩)
      rw [e, hΦ _ (hsrc t), Φ.right_inv (hline t)]
      simp [line, hz2]⟩
    have hg : ∀ t, τ (g t) = Φ.symm (line t) := fun t =>
      congrArg Subtype.val (hτ.toHomeomorph.apply_symm_apply ⟨_, hrange t⟩)
    have hscont : Continuous s := OpenPartialHomeomorph.continuous_univBall t₀ ε
    have hlc : Continuous line := Continuous.subtype_mk
      (continuous_const.add ((hscont.sub continuous_const).smul continuous_const)) _
    have hgc : Continuous g := (hτ.toHomeomorph.symm.continuous.comp
      ((Φ.continuousOn_symm.comp_continuous hlc hline).subtype_mk _)).subtype_mk _
    have hcoord : ∀ t, (Φ (τ (g t))).1 1 = s t := fun t => by
      rw [hg, Φ.right_inv (hline t)]
      simp [line, t₀]
    have hginj : Function.Injective g := fun u v huv => by
      have := congrArg (fun w : Z => (Φ (τ w)).1 1) huv
      simp only [hcoord] at this
      exact s.injOn ((OpenPartialHomeomorph.univBall_source t₀ ε).symm ▸ mem_univ u)
        ((OpenPartialHomeomorph.univBall_source t₀ ε).symm ▸ mem_univ v) this
    refine ⟨g, .of_continuous_injective_isOpenMap hgc hginj fun V hV => ?_, ?_⟩
    · have hsV : IsOpen (s '' V) := s.isOpen_image_of_subset_source hV
        ((OpenPartialHomeomorph.univBall_source t₀ ε).symm ▸ subset_univ V)
      have hin : IsOpen (Φ.source ∩ Φ ⁻¹' (Subtype.val ⁻¹'
          ({v : EuclideanSpace ℝ (Fin 3) | v 1 ∈ s '' V}))) :=
        Φ.isOpen_inter_preimage ((hsV.preimage (by fun_prop)).preimage continuous_subtype_val)
      have e : g '' V = (fun w : Z => τ w) ⁻¹' (Φ.source ∩ Φ ⁻¹' (Subtype.val ⁻¹'
          ({v : EuclideanSpace ℝ (Fin 3) | v 1 ∈ s '' V}))) := by
        ext w
        constructor
        · rintro ⟨t, ht, rfl⟩
          exact ⟨show τ (g t) ∈ Φ.source by rw [hg]; exact hsrc t,
            show (Φ (τ (g t))).1 1 ∈ s '' V by rw [hcoord]; exact mem_image_of_mem _ ht⟩
        · rintro ⟨(hwΦ : τ w ∈ Φ.source), t, ht, (hts : s t = (Φ (τ w)).1 1)⟩
          refine ⟨t, ht, Subtype.ext (hτ.injective ?_)⟩
          rw [hg]
          have hw0 : (Φ (τ w)).1 0 = 0 :=
            (TopManifold.mem_boundary_iff_of_mem_source Φ hwΦ).1 (hbd ▸ mem_range_self _)
          have hw2 : (Φ (τ w)).1 2 = 0 := (hΦ _ hwΦ).1 w.2
          conv_rhs => rw [← Φ.left_inv hwΦ]
          refine congrArg Φ.symm (Subtype.ext (PiLp.ext fun i => ?_))
          fin_cases i
          · simp [line, hz0, hw0]
          · simp [line, t₀, hts]
          · simp [line, hz2, hw2]
      rw [e]
      exact hin.preimage (hτ.continuous.comp continuous_subtype_val)
    · refine ⟨0, Subtype.ext (hτ.injective ?_)⟩
      rw [hg]
      conv_rhs => rw [← Φ.left_inv hzΦ]
      refine congrArg Φ.symm (Subtype.ext ?_)
      simp [line, s, OpenPartialHomeomorph.univBall_apply_zero]
  -- the components are open, so there are finitely many
  have hopen : ∀ z : Z, IsOpen (connectedComponent z) := fun z => by
    refine isOpen_iff_forall_mem_open.2 fun w hw => ?_
    obtain ⟨g, hg, hwg⟩ := harc w
    exact ⟨range g, connectedComponent_eq hw ▸
      (isPreconnected_range hg.continuous).subset_connectedComponent hwg, hg.isOpen_range, hwg⟩
  have : DiscreteTopology (ConnectedComponents Z) := discreteTopology_iff_isOpen_singleton.2
    fun i => by
      obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe i
      rw [← ConnectedComponents.isQuotientMap_coe.isOpen_preimage,
        connectedComponents_preimage_singleton]
      exact hopen z
  have hfin : Finite (ConnectedComponents Z) := finite_of_compact_of_discrete
  choose rep hrep using ConnectedComponents.surjective_coe (α := Z)
  have hcirc : ∀ i, Nonempty (connectedComponent (rep i) ≃ₜ Circle) := fun i => by
    set C : Set Z := connectedComponent (rep i)
    have : ConnectedSpace C := Subtype.connectedSpace isConnected_connectedComponent
    have : CompactSpace C := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
    rcases OpenArc.nonempty_homeomorph_real_or_circle (X := C) (fun w => by
      obtain ⟨g, hg, hwg⟩ := harc w
      have hsub : range g ⊆ C :=
        ((isPreconnected_range hg.continuous).subset_connectedComponent hwg).trans
          (connectedComponent_eq w.2).symm.subset
      refine ⟨Set.codRestrict g C fun t => hsub (mem_range_self t), ?_, ?_⟩
      · exact IsOpenEmbedding.of_comp _ (hopen _).isOpenEmbedding_subtypeVal hg
      · obtain ⟨t, ht⟩ := hwg
        exact ⟨t, Subtype.ext ht⟩) with ⟨⟨φ⟩⟩ | h
    · exact absurd φ.compactSpace (not_compactSpace_iff.2 inferInstance)
    · exact h
  let φ := fun i => (hcirc i).some
  refine ⟨ConnectedComponents Z, hfin, fun i =>
    ⟨fun u => (((φ i).symm u : Z) : Circle × Circle), by fun_prop⟩,
    fun i u v h => (φ i).symm.injective (Subtype.ext (Subtype.ext h)), fun i j hij => ?_, ?_⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    refine hij ?_
    have h1 : ((φ j).symm v : Z) = ((φ i).symm u : Z) := Subtype.ext hv
    have hu : ((φ i).symm u : Z) ∈ connectedComponent (rep i) := ((φ i).symm u).2
    have hv' : ((φ j).symm v : Z) ∈ connectedComponent (rep j) := ((φ j).symm v).2
    rw [← hrep i, ← hrep j, ConnectedComponents.coe_eq_coe']
    rw [h1] at hv'
    rw [connectedComponent_eq hv', ← connectedComponent_eq hu]
    exact mem_connectedComponent
  · ext w
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, u, rfl⟩
      exact ((φ i).symm u : Z).2
    · intro hw
      have hmem : (⟨w, hw⟩ : Z) ∈ connectedComponent (rep (ConnectedComponents.mk ⟨w, hw⟩)) := by
        rw [← ConnectedComponents.coe_eq_coe', hrep]
      refine mem_iUnion.2 ⟨ConnectedComponents.mk ⟨w, hw⟩, φ _ ⟨_, hmem⟩, ?_⟩
      show (((φ _).symm (φ _ ⟨_, hmem⟩) : Z) : Circle × Circle) = w
      rw [Homeomorph.symm_apply_apply]

/-- A loop of a primitive class on the torus is not null-homotopic. -/
theorem not_nullhomotopic_of_homotopic_zpow {f : C(Circle, Circle × Circle)} {a b : ℤ}
    (hab : IsCoprime a b)
    (hf : f.Homotopic ⟨fun z => (z ^ a, z ^ b), by fun_prop⟩) : ¬ f.Nullhomotopic := by
  intro hn
  have h := (Torus.loopClass_eq_of_homotopic hf).symm.trans (Torus.loopClass_eq_zero_iff.2 hn)
  have ha : a = 0 := (Circle.degree_zpow a).symm.trans (congrFun h 0)
  have hb : b = 0 := (Circle.degree_zpow b).symm.trans (congrFun h 1)
  subst ha hb
  exact not_isUnit_zero (IsCoprime.isUnit_of_dvd' hab dvd_rfl dvd_rfl)

/-- A path connected set stays so when pulled back along a map with a section onto which every
point is moved inside its fibre. -/
theorem isPathConnected_preimage_section {R e : C(M, M)} (hRe : ∀ x, R (e x) = x)
    {H : C(I × M, M)} (hH0 : ∀ x, H (0, x) = x) (hH1 : ∀ x, H (1, x) = e (R x))
    (hRH : ∀ t x, R (H (t, x)) = R x) {A : Set M} (hA : IsPathConnected A) :
    IsPathConnected (R ⁻¹' A) := by
  obtain ⟨x, hx⟩ := hA.nonempty
  have hsub : e '' A ⊆ R ⁻¹' A := by
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_preimage, hRe]; exact hz
  refine ⟨e x, hsub ⟨x, hx, rfl⟩, fun {y} hy => ?_⟩
  have h1 : JoinedIn (R ⁻¹' A) (e x) (e (R y)) :=
    (((hA.image e.continuous).joinedIn _ ⟨x, hx, rfl⟩ _ ⟨R y, hy, rfl⟩)).mono hsub
  refine h1.trans (JoinedIn.symm ⟨⟨⟨fun t => H (t, y), by fun_prop⟩, hH0 y, hH1 y⟩, fun t => ?_⟩)
  show R (H (t, y)) ∈ A
  rw [hRH]; exact hy

/-- A π₁-injective set stays so when pulled back along a map with a section onto which every
point is moved inside its fibre. -/
theorem isPi1Injective_preimage_section {R e : C(M, M)} (hRe : ∀ x, R (e x) = x)
    {H : C(I × M, M)} (hH0 : ∀ x, H (0, x) = x) (hH1 : ∀ x, H (1, x) = e (R x))
    (hRH : ∀ t x, R (H (t, x)) = R x) {A : Set M} (hA : Manifold3.IsPi1Injective A) :
    Manifold3.IsPi1Injective (R ⁻¹' A) := by
  intro x
  let ι' : C(R ⁻¹' A, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let G : C(R ⁻¹' A, A) := ⟨fun z => ⟨R z, z.2⟩, by fun_prop⟩
  let E : C(A, R ⁻¹' A) := ⟨fun z => ⟨e z, by rw [mem_preimage, hRe]; exact z.2⟩, by fun_prop⟩
  have hEG : (E.comp G).Homotopic (ContinuousMap.id _) := ⟨({
    toFun := fun z => ⟨H (z.1, z.2), by rw [mem_preimage, hRH]; exact z.2.2⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun z => Subtype.ext (hH0 z)
    map_one_left := fun z => Subtype.ext (hH1 z) } :
      (ContinuousMap.id (R ⁻¹' A)).Homotopy (E.comp G)).symm⟩
  have hcomp : Function.Injective (FundamentalGroup.map
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(A, M)).comp G) x) := fun u v huv => by
    simp only [FundamentalGroup.map_comp_apply] at huv
    exact FundamentalGroup.map_injective_of_homotopic_id hEG x (hA _ huv)
  have heq : (⟨Subtype.val, continuous_subtype_val⟩ : C(A, M)).comp G = R.comp ι' :=
    ContinuousMap.ext fun _ => rfl
  have hR : Function.Injective (FundamentalGroup.map (R.comp ι') x) := heq ▸ hcomp
  intro u v huv
  refine hR ?_
  simp only [FundamentalGroup.map_comp_apply]
  exact congrArg _ huv

/-- **The split of a component.** A component of a proper surface with disconnected complement,
meeting the torus in circles of slope `±(a, b)` only, gives a flat split. -/
theorem exists_split_of_component {M : Type u} [TopologicalSpace M] [CompactSpace M]
    [ConnectedSpace M] (hM : TopManifold.IsTopologicalManifold 3 M)
    {τ : Circle × Circle → M} (hτ : IsEmbedding τ) (hbd : range τ = TopManifold.boundary 3 M)
    {S : Set M} (hS : TopManifold.IsProperSubmanifold 3 2 S) {p : M} (hp : p ∈ S)
    (hpT : p ∈ range τ) {a b : ℤ} (hab : IsCoprime a b)
    (hslope : ∀ f : C(Circle, Circle × Circle), Function.Injective f → (∀ z, τ (f z) ∈ S) →
      f.Homotopic ⟨fun z => (z ^ a, z ^ b), by fun_prop⟩ ∨
        f.Homotopic ⟨fun z => (z ^ (-a), z ^ (-b)), by fun_prop⟩)
    (hsep : ¬ IsPreconnected (connectedComponentIn S p)ᶜ) :
    ∃ (P : Split M) (R : C(M, M)) (Ψ : Circle × Circle ≃ₜ Circle × Circle),
      (∀ q, P.torus q = τ (Ψ q)) ∧
      (((Ψ : C(Circle × Circle, Circle × Circle)).comp ⟨fun u => (u, 1), by fun_prop⟩).Homotopic
          ⟨fun z => (z ^ a, z ^ b), by fun_prop⟩ ∨
        ((Ψ : C(Circle × Circle, Circle × Circle)).comp ⟨fun u => (u, 1), by fun_prop⟩).Homotopic
          ⟨fun z => (z ^ (-a), z ^ (-b)), by fun_prop⟩) ∧
      P.surface = R ⁻¹' connectedComponentIn S p ∧ (∀ q, R (τ q) = τ q) ∧
      R.HomotopicRel (ContinuousMap.id M) (range τ) ∧ (∃ e : C(M, M), ∀ y, R (e y) = y) ∧
      range P.torus = TopManifold.boundary 3 M ∧
      IsPathConnected P.surface ∧ IsPathConnected P.pieceOne ∧ IsPathConnected P.pieceTwo ∧
      ((∀ x : connectedComponentIn S p, Function.Injective (FundamentalGroup.map
          (⟨Subtype.val, continuous_subtype_val⟩ : C(connectedComponentIn S p, M)) x)) →
        Manifold3.IsPi1Injective P.surface) ∧
      ∀ n ∈ P.surface, n ∉ range P.collar →
        ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
          ∀ y ∈ Φ.source, (y ∈ P.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ P.pieceTwo ↔ (Φ y).2 ≤ 0) := by
  have := hM.t2Space
  obtain ⟨A₁, A₂, h₁, h₂, hu, hint, hpc₁, hpc₂, hpcF, hbch, hflat⟩ := exists_sides hM hS hp hsep
  set F := connectedComponentIn S p with hFdef
  obtain ⟨ι, _, γ, hinj, hdis, hU⟩ := exists_circleFamily hτ hbd
    (hint ▸ h₁.inter h₂) fun x hx hxT => by
      obtain ⟨Φ, hxΦ, h0, hΦ⟩ := hbch x hx (hbd ▸ hxT)
      refine ⟨Φ, hxΦ, h0, fun y hy => ?_⟩
      rw [← hint, mem_inter_iff, (hΦ y hy).1, (hΦ y hy).2.1, le_antisymm_iff, and_comm]
  obtain ⟨q₀, hq₀⟩ := hpT
  have : Nonempty ι := by
    obtain ⟨i, -⟩ := mem_iUnion.1 (hU.symm.subset
      (show q₀ ∈ τ ⁻¹' F by rw [mem_preimage, hq₀]; exact mem_connectedComponentIn hp))
    exact ⟨i⟩
  have hess : ∀ i, ¬ (γ i).Nullhomotopic := fun i => by
    rcases hslope (γ i) (hinj i) (fun z => connectedComponentIn_subset S p
      (hU.subset (mem_iUnion.2 ⟨i, z, rfl⟩))) with h | h
    · exact not_nullhomotopic_of_homotopic_zpow hab h
    · exact not_nullhomotopic_of_homotopic_zpow hab.neg_neg h
  obtain ⟨n, h, hn, hh⟩ := exists_homeomorph_parallelCircles γ hinj hdis hess
  rw [hU] at hh
  have hτh : IsEmbedding (τ ∘ h) := hτ.comp h.isEmbedding
  have hbdh : range (τ ∘ h) = TopManifold.boundary 3 M := by
    rw [EquivLike.range_comp, hbd]
  have hcharts : ∀ x ∈ A₁ ∩ A₂, x ∈ TopManifold.boundary 3 M →
      ∃ Φ : OpenPartialHomeomorph M (EuclideanHalfSpace 3), x ∈ Φ.source ∧ (Φ x).1 0 = 0 ∧
        ∀ y ∈ Φ.source, (y ∈ A₁ ↔ 0 ≤ (Φ y).1 2) ∧ (y ∈ A₂ ↔ (Φ y).1 2 ≤ 0) := fun x hx hxb => by
    obtain ⟨Φ, hxΦ, h0, hΦ⟩ := hbch x (hint ▸ hx) hxb
    exact ⟨Φ, hxΦ, h0, fun y hy => ⟨(hΦ y hy).1, (hΦ y hy).2.1⟩⟩
  obtain ⟨m, c, hm, -, hside⟩ := exists_turn_alternating hτh hbdh h₁ h₂ hu
    (fun x hx hxT => hcharts x hx (hbdh ▸ hxT)) hn (by
      rw [hint, preimage_comp, ← hh, preimage_image_eq _ h.injective])
  let Ψ : Circle × Circle ≃ₜ Circle × Circle :=
    ((Homeomorph.refl Circle).prodCongr (Homeomorph.mulLeft c)).trans h
  have hbdΨ : range (τ ∘ Ψ) = TopManifold.boundary 3 M := by
    rw [EquivLike.range_comp, hbd]
  obtain ⟨P, e, R, H, hnum, htorus, hP₁, hP₂, hRe, hH0, hH1, hRH, hRτ,
      ⟨K, hK0, hK1, hKτ⟩, hPflat⟩ :=
    exists_split_of_straight hM (hτ.comp Ψ.isEmbedding) hbdΨ h₁ h₂ hu hm
      (fun q => hside q.1 q.2) (fun x hx hxT => hcharts x hx (hbdΨ ▸ hxT))
      (fun x hx hxT => hflat x (hint ▸ hx) (hbdΨ ▸ hxT))
  have hsurf : P.surface = R ⁻¹' F := by
    rw [Split.surface, hP₁, hP₂, ← preimage_inter, hint]
  have hpc : ∀ A : Set M, IsPathConnected A → IsPathConnected (R ⁻¹' A) := fun A hA =>
    isPathConnected_preimage_section hRe hH0 hH1 hRH hA
  refine ⟨P, R, Ψ, fun q => htorus q, hslope _ ?_ fun z => ?_, hsurf, fun q => ?_, ?_,
    ⟨⟨e, e.continuous⟩, hRe⟩, ?_,
    hsurf ▸ hpc F hpcF,
    hP₁ ▸ hpc A₁ hpc₁, hP₂ ▸ hpc A₂ hpc₂, fun hι x => ?_, hPflat⟩
  · exact fun u v huv => congrArg Prod.fst (Ψ.injective huv)
  · show τ (h (z, c * 1)) ∈ S
    refine connectedComponentIn_subset S p (hint.subset ?_)
    exact ⟨(hside z 1).1.2 (by simp), (hside z 1).2.2 (by simp)⟩
  · simpa using hRτ (Ψ.symm q)
  · refine ⟨{ toContinuousMap := K, map_zero_left := hK0, map_one_left := hK1, prop' := ?_ }⟩
    rintro t _ ⟨q, rfl⟩
    show K (t, τ q) = R (τ q)
    have hq := hKτ t (Ψ.symm q)
    have hq' := hRτ (Ψ.symm q)
    simp only [Function.comp_apply, Homeomorph.apply_symm_apply] at hq hq'
    rw [hq, hq']
  · rw [show (P.torus : Circle × Circle → M) = τ ∘ Ψ from funext htorus, hbdΨ]
  · revert x
    show Manifold3.IsPi1Injective P.surface
    rw [hsurf]
    exact isPi1Injective_preimage_section hRe hH0 hH1 hRH hι

end CyclicSurgery
