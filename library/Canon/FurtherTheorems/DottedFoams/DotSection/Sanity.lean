/-
Tests for the sections of the line bundles of dots and for the maps of chains that they cut down.
-/
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Marking
import Canon.Lemmas.GaugeAnalysis.WebObstructed.Cobordism
import Canon.Lemmas.FurtherTheorems.DottedFoams.EmptyCylinder
import Canon.Lemmas.FurtherTheorems.DottedFoams.FacetPoints
import Canon.Lemmas.FurtherTheorems.DottedFoams.FewerDots
import Canon.Lemmas.FurtherTheorems.DottedFoams.InducedMap
import Canon.Lemmas.FurtherTheorems.DottedFoams.PlaneHolonomy
import Canon.Lemmas.FurtherTheorems.DottedFoams.ZeroSection
import Canon.Lemmas.FurtherProofs.EmbeddedBridge.Data
import Canon.FurtherTheorems.DottedFoams.DotSection

/-!
# Tests for sections at dots

The trace of the holonomy around a facet is a section of the line bundle of a dot on it.  At a point
of a plane every section vanishes at the flat connection, whose automorphisms exchange the two
second markings, and that one does not vanish everywhere.  Its region surrounds the plane.

Without dots there is nothing to cut down: the maps are those of the cobordism, such as the identity
for the cylinder over no points, and an irregular instanton is still excluded.  An instanton at
which some sections vanish has at least their number as its index.  Over a web with an embedded
bridge there are no instantons, and dots at different times have sections that cut down nothing.

There is at most one map on homology, and exactly one if the map of chains commutes with the
differentials.  It is zero if no instanton has as many dimensions as there are dots.
-/

noncomputable section

namespace DotSectionSanity

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonWeb InstantonWeb.FlatModel FurtherTheorems.DottedFoams
open InstantonFloer.Admissible (TorusModel.metric TorusModel.atlas TorusModel.Torus)
open GaugeAnalysis.BifoldConnection (isCompatible_mono isCompatible_refl)
open FarTopology.Excision.PlaneModel hiding pt pt_0 pt_1 pt_2 pt_3

/-! ### The trace of the holonomy as a section -/

section Section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  {S U w : Set M} {A : BifoldAtlas 4 I M S}

/-- The trace of the holonomy around a loop that links the facet is a section of the line bundle of
the dot. -/
def holonomySection [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] {B : Set M}
    (hB : IsOpen B) (h : ↥(Metric.ball (0 : Coord 4) 1) ≃ₜ ↥B)
    (hS : ∀ z, (h z : M) ∈ S ↔ z.1 2 = 0 ∧ z.1 3 = 0)
    (hU : DeterminesLifts A (ballShell hB h hS) (U \ (S ∪ w)))
    {c : ℝ → offDisc hB h hS} (hc : ContMDiff 𝓘(ℝ) I ∞ c) (hper : c (2 * Real.pi) = c 0)
    (hl : LinksDisc hB h hS c) (hcs : ∀ t, (c t : M) ∈ ballShell hB h hS) :
    DotSection A U w (h ⟨0, Metric.mem_ball_self one_pos⟩ : M) where
  ball := B
  isDotBall := ⟨hB, h, rfl, hS⟩
  region := ballShell hB h hS
  isOpen_region := isOpen_ballShell hB h hS
  isConnected_region := isConnected_ballShell hB h hS
  isCompact_closure := (isCompact_closure_ballShell hB h hS).1
  disjoint_closure := disjoint_left.2 fun _ hm => ((isCompact_closure_ballShell hB h hS).2 hm).2
  determines_marking := hU
  determines_ball _ _ _ := isCompatible_of_ballShell hB h hS
  value d N := loopTrace N d.form fun t => (c t : M)
  value_neg d _ _ := loopTrace_eq_neg d.isConnection hc hper hl
  value_eq d d' _ _ _ hτ hN := loopTrace_eq_of_iso (O := ⟨_, isOpen_ballShell hB h hS⟩)
    d.isConnection d'.isConnection
    (disjoint_left.2 fun _ hm =>
      ((isCompact_closure_ballShell hB h hS).2 (subset_closure hm)).2)
    (offDisc hB h hS).isOpen hτ.1 hτ.2.1 hτ.2.2.1 hN (contMDiff_subtype_val.comp hc)
    (congrArg _ hper) hcs (fun t => (c t).2) fun t => (c t).2
  contDiff_value _ _ _ _ hB hs := contDiff_loopTrace hB hs (contMDiff_subtype_val.comp hc)
    (congrArg _ hper) fun t => (c t).2

/-- The dot lies in the ball. -/
theorem mem_ball {δ : M} (s : DotSection A U w δ) : δ ∈ s.ball := by
  obtain ⟨-, h, h0, -⟩ := s.isDotBall
  exact h0.subst (motive := (· ∈ s.ball)) (h _).2

/-- There is no section at a point off the singular surface. -/
theorem isEmpty_of_notMem {δ : M} (hδ : δ ∉ S) : IsEmpty (DotSection A U w δ) := by
  refine ⟨fun s => hδ ?_⟩
  obtain ⟨-, h, h0, hS⟩ := s.isDotBall
  exact h0.subst (motive := (· ∈ S)) ((hS _).2 ⟨rfl, rfl⟩)

/-- The identity is an isomorphism over every set. -/
theorem isIsoOver_one (X : Set M) (c : MarkedConnection A U w) : IsIsoOver X c c fun _ _ => 1 := by
  refine ⟨fun _ => contDiffOn_const, fun i x _ _ => ⟨isRotation_one, fun μ => ?_⟩,
    fun _ _ _ _ _ _ _ _ => by rw [mul_one, one_mul], isCompatible_refl _⟩
  simp [pderiv]

/-- There are at most two second markings: of three, two are isomorphic. -/
theorem isCompatible_or [FiniteDimensional ℝ E] [IsManifold I ∞ M] {δ : M}
    (s : DotSection A U w δ) {P : BifoldBundle A} (N N' N'' : SpinLift P (s.ball \ S)) :
    (N.IsCompatible N' (s.ball \ S) fun _ _ => 1) ∨
      (N'.IsCompatible N'' (s.ball \ S) fun _ _ => 1) ∨
        N.IsCompatible N'' (s.ball \ S) fun _ _ => 1 := by
  obtain ⟨hB, h, -, hS⟩ := s.isDotBall
  exact isCompatible_or_of_ball hB h hS N N' N''

/-- The values at the second markings of one connection are equal up to sign. -/
theorem value_eq_or_neg {δ : M} (s : DotSection A U w δ) (c : MarkedConnection A U w)
    (N N' : SpinLift c.bundle (s.ball \ S)) :
    s.value c N' = s.value c N ∨ s.value c N' = -s.value c N := by
  by_cases h : N.IsCompatible N' (s.ball \ S) fun _ _ => 1
  · exact Or.inl (s.value_eq c c _ N N' (isIsoOver_one _ c)
      (isCompatible_mono inter_subset_right h)).symm
  · exact Or.inr (s.value_neg c N N' h)

/-- A zero can be seen at every second marking. -/
theorem vanishes_iff {δ : M} (s : DotSection A U w δ) (c : MarkedConnection A U w)
    (N : SpinLift c.bundle (s.ball \ S)) : s.Vanishes c ↔ s.value c N = 0 := by
  refine ⟨fun ⟨N', h⟩ => ?_, fun h => ⟨N, h⟩⟩
  rcases value_eq_or_neg s c N' N with e | e <;> simp [e, h]

end Section

/-! ### A dot on a plane -/

/-- The trace of the holonomy around the plane is a section at the origin. -/
def planeSection : DotSection planeAtlas (∅ : Set (Coord 4)) ∅ 0 :=
  holonomySection Metric.isOpen_ball (Homeomorph.refl _) (fun _ => Iff.rfl)
    (fun _ _ _ => isCompatible_mono fun _ h => h.1.elim) contMDiff_ballLoop
    (Subtype.ext (linkingLoop_two_pi _)) linksDisc_ballLoop ballLoop_mem_ballShell

/-- Its values at the two second markings of a connection. -/
theorem planeSection_value (a : ℝ) (σ : ℤˣ) :
    planeSection.value (planeConnection a) (planeLift Metric.isOpen_ball σ) =
      -(σ * Real.sin (Real.pi * a * (3 / 4) ^ 2 / 2)) :=
  loopTrace_windForm Metric.isOpen_ball (by norm_num) (fun t => (ballLoop t).2.1) σ a

/-- The region of a section at the origin does not lie on one side of the plane. -/
theorem not_region_subset (s : DotSection planeAtlas (∅ : Set (Coord 4)) ∅ 0) :
    ¬ s.region ⊆ {p | 0 < p 2} := fun h =>
  not_isCompatible_planeLift s.isDotBall.1 (mem_ball s) 1 (s.determines_ball _ _ _
    (isCompatible_planeLift_of_side s.isDotBall.1 fun _ hm => h hm.1))

/-- The region of a section at the origin is not compact. -/
theorem not_isCompact_region (s : DotSection planeAtlas (∅ : Set (Coord 4)) ∅ 0) :
    ¬ IsCompact s.region := fun h => by
  rcases isClopen_iff.1 ⟨h.isClosed, s.isOpen_region⟩ with e | e
  · exact s.isConnected_region.nonempty.ne_empty e
  · exact disjoint_left.1 s.disjoint_closure (subset_closure (e ▸ mem_univ (0 : Coord 4)))
      ⟨rfl, rfl⟩

/-- Every section at the origin vanishes at the flat connection: an automorphism exchanges the
second markings. -/
theorem vanishes_flat (s : DotSection planeAtlas (∅ : Set (Coord 4)) ∅ 0) :
    s.Vanishes (planeConnection 0) := by
  have hB := s.isDotBall.1
  have h1 := s.value_eq (planeConnection 0) (planeConnection 0) (fun _ _ => flip) (planeLift hB 1)
    (planeLift hB (-1))
    ⟨fun _ => contDiffOn_const, fun _ x _ _ => ⟨isBundleIso_flip.2.1 () x (mem_univ x), fun μ => by
      simp [planeConnection, windForm, pderiv, zero_smul_end]⟩,
      fun _ _ x y _ _ _ _ => transition_mul_flip x y,
      ⟨fun _ _ _ _ => 1, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim⟩⟩
    (isCompatible_flip hB 1 _)
  have h2 := s.value_neg (planeConnection 0) (planeLift hB 1) (planeLift hB (-1))
    (not_isCompatible_planeLift hB (mem_ball s) 1)
  exact ⟨planeLift hB 1, by linarith⟩

/-- A section at the origin need not vanish at a connection with other holonomy. -/
theorem exists_not_vanishes : ∃ s : DotSection planeAtlas (∅ : Set (Coord 4)) ∅ 0,
    ¬ s.Vanishes (planeConnection (16 / 9)) := by
  refine ⟨planeSection, fun h => ?_⟩
  have := (planeSection_value (16 / 9) 1).symm.trans
    ((vanishes_iff planeSection _ (planeLift Metric.isOpen_ball 1)).1 h)
  rw [show Real.pi * (16 / 9) * (3 / 4) ^ 2 / 2 = Real.pi / 2 by ring] at this
  simp at this

/-! ### No dots -/

section Cut

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  {S U w S' U' w' : Set M} {S₄ U₄ w₄ : Set (ℝ × M)} {A₃ : BifoldAtlas 3 I M S}
  {A₃' : BifoldAtlas 3 I M S'} {g₀ : BifoldMetric A₃} {π₀ : Perturbation A₃ U w}
  {g₁ : BifoldMetric A₃'} {π₁ : Perturbation A₃' U' w'}
  {X : CylinderCobordism g₀ π₀ g₁ π₁ S₄ U₄ w₄} {ι κ : Type} {δ : ι → ℝ × M}

/-- The dots of a cobordism do not interfere with those of the next one: a unit of time later its
regions are elsewhere. -/
theorem disjoint_later [Finite ι] [Finite κ] {δ' : κ → ℝ × M} (D : DotCut X δ) (D' : DotCut X δ')
    (i : ι) (j : κ) : Disjoint (closure (D.dotSection i).region)
      ((fun p : ℝ × M => (p.1 + 1, p.2)) '' closure (D'.dotSection j).region) := by
  refine disjoint_left.2 fun _ hp => ?_
  rintro ⟨q, hq, rfl⟩
  have h1 : q.1 + 1 < 1 := (D.region_inner i _ hp).2
  linarith [(D'.region_inner j q hq).1]

/-- Different dots have different regions. -/
theorem injective_region [Finite ι] (D : DotCut X δ) :
    Function.Injective fun i => (D.dotSection i).region := fun i j h => by
  by_contra hij
  obtain ⟨p, hp⟩ := (D.dotSection i).isConnected_region.nonempty
  exact disjoint_left.1 (D.disjoint_region hij) (subset_closure hp)
    (subset_closure (h.subset hp))

/-- Without dots transversality is regularity of the moduli spaces of dimension at most one. -/
theorem nonempty_dotCut_iff [IsEmpty ι] : Nonempty (DotCut X δ) ↔ X.IsGoodUpTo 1 :=
  FurtherTheorems.DottedFoams.nonempty_dotCut_iff

end Cut

/-- On the cylinder over the flat torus without marking the product connection is an irregular
instanton of negative index: no sections cut down the moduli spaces, even without dots. -/
theorem isEmpty_torusCut : IsEmpty (DotCut (GaugeAnalysis.WebProductCylinder.cobordism
    GaugeAnalysis.WebObstructed.isOriented_atlas GaugeAnalysis.WebObstructed.convex_domain_atlas
      TorusModel.metric ([] : Perturbation TorusModel.atlas ∅ ∅))
    (Empty.elim : Empty → ℝ × TorusModel.Torus)) :=
  not_nonempty_iff.1 fun h =>
    GaugeAnalysis.WebObstructed.not_isGoodUpTo (by norm_num) (nonempty_dotCut_iff.1 h)

section NoDots

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  {S U w S' U' w' : Set M} {S₄ U₄ w₄ : Set (ℝ × M)}
  {a : FloerData I S U w} {b : FloerData I S' U' w'}
  {X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄}
  {ι : Type} [IsEmpty ι] {δ : ι → ℝ × M}

/-- Without dots the map of chains is that of the cobordism. -/
theorem chainMap_eq (D : DotCut X δ) : D.chainMap = X.chainMap :=
  FurtherTheorems.DottedFoams.chainMap_eq D

/-- Without dots the map on homology is that of the cobordism, if the count is a chain map. -/
theorem inducesMap_iff (D : DotCut X δ)
    (h : X.chainMap ∘ₗ a.differential = b.differential ∘ₗ X.chainMap)
    {f : a.homology →ₗ[ZMod 2] b.homology} : D.InducesMap f ↔ X.InducesMap f :=
  FurtherTheorems.DottedFoams.inducesMap_iff D h

end NoDots

/-! ### The map on homology -/

section Homology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  {S U w S' U' w' : Set M} {S₄ U₄ w₄ : Set (ℝ × M)}
  {a : FloerData I S U w} {b : FloerData I S' U' w'}
  {X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄}
  {ι : Type} [Finite ι] {δ : ι → ℝ × M} (D : DotCut X δ)

/-- A cobordism with dots has at most one map on homology. -/
theorem inducesMap_unique {f f' : a.homology →ₗ[ZMod 2] b.homology} (h : D.InducesMap f)
    (h' : D.InducesMap f') : f = f' :=
  h.eq h'

/-- It has one if the map of chains commutes with the differentials. -/
theorem existsUnique_inducesMap
    (h : D.chainMap ∘ₗ a.differential = b.differential ∘ₗ D.chainMap) : ∃! f, D.InducesMap f :=
  DotCut.existsUnique_inducesMap h

/-- It is zero if the index of no instanton is the number of dots. -/
theorem inducesMap_iff_eq_zero (h : ∀ T, X.IsInstanton T → ¬ X.HasIndex T (Nat.card ι))
    {f : a.homology →ₗ[ZMod 2] b.homology} : D.InducesMap f ↔ f = 0 :=
  DotCut.inducesMap_iff_eq_zero h

end Homology

/-! ### The cylinder over no points -/

section Empty

open EmptyModel

/-- On the cylinder over no points there is nothing to cut down. -/
theorem exists_emptyCut : Nonempty (DotCut emptyCylinder (Empty.elim : Empty → ℝ × NoPoints)) :=
  nonempty_dotCut_iff.2 fun T _ _ _ _ => emptyCylinder_isRegular T

/-- The map of chains there is the identity: one instanton runs from the generator to itself. -/
theorem emptyCut_chainMap (D : DotCut emptyCylinder (Empty.elim : Empty → ℝ × NoPoints)) :
    D.chainMap = LinearMap.id := by
  have hs : ∀ x y : baseData.CriticalClass, x = y := fun x y =>
    (class_eq x).trans (class_eq y).symm
  have hM : ∀ x y, Nat.card (D.CutModuliSpace x y) = 1 := fun x y => by
    let T : emptyCylinder.Triple := (GaugeAnalysis.WebProductCylinder.marked critical.1, critical.1,
      critical.1)
    have : Nonempty (D.CutModuliSpace x y) := ⟨Quot.mk _ ⟨T, emptyCylinder_isInstanton T,
      (emptyCylinder_hasIndex_iff T _).2 (by simp), isEmptyElim, hs _ _, hs _ _⟩⟩
    have : Subsingleton (D.CutModuliSpace x y) := ⟨fun p q => Quot.induction_on₂ p q fun T T' =>
      Quot.sound (emptyCylinder_exists_isIso _ _)⟩
    exact Nat.card_unique
  refine Finsupp.lhom_ext fun x v => ?_
  rw [DotCut.chainMap, Finsupp.linearCombination_single,
    finsum_eq_single _ x fun y h => absurd (hs y x) h, hM]
  simp

/-- So it induces the identity, and not zero. -/
theorem emptyCut_inducesMap (D : DotCut emptyCylinder (Empty.elim : Empty → ℝ × NoPoints)) :
    D.InducesMap LinearMap.id ∧ ¬ D.InducesMap 0 := by
  have he : ∀ z : baseData.Chain, D.chainMap z = z := fun z => by
    rw [emptyCut_chainMap]
    rfl
  refine ⟨fun x y => ⟨?_, ?_⟩, fun h => ?_⟩
  · rintro rfl
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact ⟨z, z, he z, rfl, rfl⟩
  · rintro ⟨z, z', h, rfl, rfl⟩
    obtain rfl : z = z' := Subtype.ext ((he z).symm.trans h)
    rfl
  · obtain ⟨z, hz⟩ := exists_cycle
    exact hz ((Submodule.Quotient.mk_eq_zero _).1 ((h _ _).2 ⟨z, z, he z, rfl, rfl⟩).symm)

end Empty

/-! ### Dots -/

section Index

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {S U w S' U' w' : Set M} {S₄ U₄ w₄ : Set (ℝ × M)}
  {A₃ : BifoldAtlas 3 I M S} {A₃' : BifoldAtlas 3 I M S'} {g₀ : BifoldMetric A₃}
  {π₀ : Perturbation A₃ U w} {g₁ : BifoldMetric A₃'} {π₁ : Perturbation A₃' U' w'}
  {X : CylinderCobordism g₀ π₀ g₁ π₁ S₄ U₄ w₄} {ι : Type} [Finite ι] {δ : ι → ℝ × M}

open GaugeAnalysis GaugeAnalysis.WebCobordismIndex

/-- An instanton at which some sections vanish has at least their number as its index. -/
theorem ncard_le_index (D : DotCut X δ) {T : X.Triple} (hT : X.IsInstanton T) {d : ℤ}
    (hd : X.HasIndex T d) {J : Set ι} (hJ : ∀ i ∈ J, (D.dotSection i).Vanishes T.1) :
    (J.ncard : ℤ) ≤ d := by
  by_contra hlt
  obtain ⟨hr, N, hv⟩ := D.isTransverseAt T hT J hJ d (by omega) hd
  obtain ⟨hL, k, m, u, z, hkm, -, hker, hspan, hz, hex⟩ := hd
  have hm : m = 0 := by
    by_contra h
    obtain ⟨c, -, hc⟩ := hex 0 (zero_mem_obstructions X)
    have any : ∀ c₁ : Fin m → ℝ, c₁ = c := fun c₁ => hc c₁ <| (image X hL).sub_mem (zero_mem _)
      (sum_mem fun j _ => Submodule.smul_mem _ _ (hr (z j) (hz j)))
    have := congrFun ((any 1).trans (any 0).symm) ⟨0, Nat.pos_of_ne_zero h⟩
    simp at this
  -- the sections along the connections that differ from `T` by the kernel
  let B : Coord k → FrameOneForm X.atlas := fun t => T.1.form + ∑ j, t j • u j
  have hB : ∀ t, T.1.bundle.IsConnection (B t) := fun t => isConnection_add T.1.isConnection
    (isOneForm_sum _ fun j _ => isOneForm_smul (t j) (hker j).1.1)
  let F : ι → Coord k → ℝ := fun i t => (D.dotSection i).value (withForm T.1 (B t) (hB t)) (N i)
  have hF : ∀ i, ContDiff ℝ ∞ (F i) := fun i => (D.dotSection i).contDiff_value T.1 (N i) k B hB
    fun j μ => by
      have e : (fun p : Coord k × Coord 4 => B p.1 j p.2 μ) = fun p =>
          T.1.form j p.2 μ + ∑ l, p.1 l • u l j p.2 μ := by
        funext p
        simp [B, Finset.sum_apply]
      rw [e]
      have hc : MapsTo (Prod.snd : Coord k × Coord 4 → Coord 4) (univ ×ˢ X.atlas.domain j)
        (X.atlas.domain j) := fun p hp => hp.2
      exact ((T.1.isConnection.1 j μ).comp contDiff_snd.contDiffOn hc).add
        (ContDiffOn.sum fun l _ => ((EuclideanSpace.proj (𝕜 := ℝ) l).contDiff.comp
          contDiff_fst).contDiffOn.smul (((hker l).1.1.1 j μ).comp contDiff_snd.contDiffOn hc))
  have hs : Function.Surjective (LinearMap.pi fun i : J => (fderiv ℝ (F i) 0).toLinearMap) := by
    classical
    intro v
    obtain ⟨u', hu', hu0, hder⟩ := hv fun i => if h : i ∈ J then v ⟨i, h⟩ else 0
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hspan u' hu' hu0)
    refine ⟨WithLp.toLp 2 c, funext fun i => ?_⟩
    have h1 := hder i i.2
    have h2 : HasDerivAt (fun r : ℝ => F i (r • WithLp.toLp 2 c))
        (fderiv ℝ (F i) 0 (WithLp.toLp 2 c)) 0 := by
      have h0 : HasFDerivAt (F i) (fderiv ℝ (F i) 0) ((0 : ℝ) • WithLp.toLp 2 c) := by
        rw [zero_smul]
        exact ((hF i).differentiable (by simp) 0).hasFDerivAt
      exact (h0.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).smul_const _)).congr_deriv
        (by rw [one_smul])
    have e : ∀ r : ℝ, T.1.form + r • u' = B (r • WithLp.toLp 2 c) := fun r => by
      simp [B, ← hc, Finset.smul_sum, mul_smul]
    have hw : ∀ {B₁ B₂ : FrameOneForm X.atlas} (h₁ : T.1.bundle.IsConnection B₁)
        (h₂ : T.1.bundle.IsConnection B₂), B₁ = B₂ →
          (D.dotSection i).value (withForm T.1 B₁ h₁) (N i) =
            (D.dotSection i).value (withForm T.1 B₂ h₂) (N i) := by
      rintro _ _ _ _ rfl
      rfl
    have h3 := h2.unique (h1.congr_of_eventuallyEq (Eventually.of_forall fun r =>
      hw _ _ (e r).symm))
    simpa using h3
  have hrk := LinearMap.finrank_range_le (LinearMap.pi fun i : J => (fderiv ℝ (F i) 0).toLinearMap)
  have := Fintype.ofFinite J
  rw [LinearMap.range_eq_top.2 hs, finrank_top, Module.finrank_fintype_fun_eq_card,
    finrank_euclideanSpace_fin, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hrk
  omega

end Index

/-- **Dots over a web with an embedded bridge.**  On its cylinder, which has no instantons, dots
over edges at different times have sections that cut down the moduli spaces. -/
theorem exists_bridgeCut {K : Web} {e : K.Edge} (h : K.IsEmbeddedBridge e) {ι : Type} [Finite ι]
    {δ : ι → SpaceTime} (hδ : Function.Injective fun i => (δ i).1)
    (hK : ∀ i, (δ i).1 ∈ Ioo 0 1 ∧ (δ i).2 ∈ K.carrier \ K.vertices) :
    ∃ (r : ℝ) (d : FloerData (𝓡 3) (sharpSet K r) (markedBall r) (hopfArc r))
      (X : CylinderCobordism d.metric d.perturbation d.metric d.perturbation
        (foamSharpSet (Foam.cylinder K) fun _ => r) (markedTube fun _ => r) (hopfBand fun _ => r))
      (D : DotCut X fun i => ((δ i).1, toSphere (δ i).2)), D.InducesMap 0 := by
  obtain ⟨r, hr, hd⟩ := FurtherProofs.EmbeddedBridge.exists_floerData h
  obtain ⟨d, -, hD, -, hempty, -⟩ := hd (markedBall r) (hopfArc r)
  have hS : univ ×ˢ sharpSet K r = foamSharpSet (Foam.cylinder K) fun _ => r := by
    ext ⟨t, p⟩
    rw [mem_prod, and_iff_right (mem_univ t)]
    refine or_congr_left (iff_of_eq (congrArg (fun A : Set Space => p ∈ toSphere '' A) (Set.ext
      fun x => ⟨fun h => ?_, fun h => ?_⟩)))
    · by_cases h0 : t < 0
      · exact Or.inr (Or.inl ⟨h0, h⟩)
      · by_cases h1 : 1 < t
        · exact Or.inr (Or.inr ⟨h1, h⟩)
        · exact Or.inl ⟨⟨not_lt.1 h0, not_lt.1 h1⟩, h⟩
    · rcases h with h | h | h
      exacts [h.2, h.2, h.2]
  have hU : (univ ×ˢ markedBall r : Set (ℝ × ThreeSphere)) = markedTube fun _ => r := by
    ext; simp [markedTube]
  have hw : (univ ×ˢ hopfArc r : Set (ℝ × ThreeSphere)) = hopfBand fun _ => r := by
    ext; simp [hopfBand]
  let X := GaugeAnalysis.WebProductCylinder.cobordism d.isOriented hD d.metric d.perturbation
  rw [hS, hU, hw] at X
  have hρ : IsBallPath (Foam.cylinder K) r r fun _ => r :=
    ⟨contDiff_const, fun _ => hr.1, fun _ _ => rfl, fun _ _ => rfl, fun _ _ hx =>
      disjoint_left.1 hr.2 (mem_image_of_mem _ hx.2)⟩
  obtain ⟨D, -⟩ := exists_zeroCut hρ X (fun T hT => hempty.elim (Quot.mk _ ⟨T.2.1, hT.1⟩)) hδ
    (fun i => ⟨(hK i).1.1, (hK i).1.2, cylinder_facet (hK i).2 (hK i).1⟩) one_pos
  exact ⟨r, d, X, D, (D.inducesMap_iff_eq_zero fun T hT =>
    (hempty.false (Quot.mk _ ⟨T.2.1, hT.1⟩)).elim).2 rfl⟩

end DotSectionSanity

end
