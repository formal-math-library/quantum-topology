import Mathlib.Analysis.Normed.Module.Connected
import Canon.AlgebraicTopology.HQFT.PiSystem
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.CWComplex.Classical.Finite

open Set Metric Topology Topology.CWComplex

universe u v

namespace Topology.CWComplex.PiSystemSanity

variable {X : Type*} [TopologicalSpace X] {C : Set X} [CWComplex C] {π : Type*} [Group π]

/-- The vertices of a discrete space with its CW structure (all points 0-cells) are all points. -/
theorem vertices_discrete (Y : Type*) [TopologicalSpace Y] [DiscreteTopology Y] :
    vertices (univ : Set Y) = univ := by
  refine eq_univ_of_forall fun p ↦ mem_iUnion.2 ⟨⟨p, trivial⟩, ?_⟩
  exact ⟨0, by simp, rfl⟩

/-- For Hausdorff `X`, `vertices C` is Mathlib's 0-skeleton `skeleton C 0`. -/
theorem vertices_eq_skeleton_zero [T2Space X] : vertices C = (skeleton C 0 : Set X) := by
  have h := skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ (C := C) 0
  rw [Nat.cast_zero, CWComplex.skeletonLT_zero_eq_empty, empty_union] at h
  exact h

/-- With no base vertices, every map `Vert(T) → π` is a gauge transformation. -/
theorem gaugeGroup_empty : gaugeGroup C π ∅ = ⊤ :=
  eq_top_iff.2 fun _ _ _ hv ↦ hv.elim

/-- A face whose attaching circle lands in the vertices (e.g. `S² = e⁰ ∪ e²`) has no sides. -/
theorem isEmpty_side_of_mapsTo_vertices (Δ : cell C 2)
    (h : MapsTo (map 2 Δ) (sphere 0 1) (vertices C)) : IsEmpty (Side Δ) :=
  ⟨fun c ↦ by
    obtain ⟨z, -⟩ := ConnectedComponents.surjective_coe c
    exact z.2.2 (h z.2.1)⟩

/-- A face whose attaching circle meets no vertex has exactly one side (the whole circle). -/
theorem subsingleton_side_of_disjoint (Δ : cell C 2)
    (h : ∀ z ∈ sphere (0 : Fin 2 → ℝ) 1, map 2 Δ z ∉ vertices C) : Subsingleton (Side Δ) := by
  have hs : sphere (0 : Fin 2 → ℝ) 1 \ map 2 Δ ⁻¹' vertices C = sphere 0 1 :=
    Set.ext fun z ↦ ⟨fun hz ↦ hz.1, fun hz ↦ ⟨hz, h z hz⟩⟩
  have hc : IsConnected (sphere (0 : Fin 2 → ℝ) 1 \ map 2 Δ ⁻¹' vertices C) := by
    rw [hs]
    refine isConnected_sphere ?_ 0 zero_le_one
    simp
  have := isConnected_iff_connectedSpace.1 hc
  exact ConnectedComponents.subsingleton

/-- A discrete space (no faces) is regular: regularity constrains only faces. -/
theorem hasRegularFaces_discrete (Y : Type*) [TopologicalSpace Y] [DiscreteTopology Y] :
    HasRegularFaces (univ : Set Y) :=
  fun Δ ↦ PEmpty.elim Δ

/-- A face with no edges to cross is not Turaev-regular (e.g. `S² = e⁰ ∪ e²`). -/
theorem not_hasRegularFaces_of_isEmpty [IsEmpty (cell C 1)] [Nonempty (cell C 2)] :
    ¬ HasRegularFaces C := by
  intro h
  obtain ⟨w, hw, -⟩ := h (Classical.arbitrary _)
  obtain ⟨ε, -⟩ := List.exists_mem_of_ne_nil w hw
  exact isEmptyElim ε.1

/-- The edge coordinate `Φₑ⁻¹(δ s)` of a monotone traversal of `e` fills `(-1, 1)`. -/
lemma image_edgeCoord_of_traversesEdge {x y : X} {δ : Path x y} {e : cell C 1} {up : Bool}
    (h : TraversesEdge δ e up) :
    (fun s ↦ (map 1 e).symm (δ s) 0) '' Ioo 0 1 = Ioo (-1) 1 := by
  ext c
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨u, hu, hus⟩ : δ s ∈ openCell 1 e := h.1 ▸ mem_image_of_mem δ hs
    show (map 1 e).symm (δ s) 0 ∈ _
    rw [← hus, (map 1 e).left_inv (by rwa [source_eq])]
    rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one] at hu
    exact abs_lt.1 (hu 0)
  · intro hc
    have hu : (fun _ ↦ c : Fin 1 → ℝ) ∈ ball 0 1 := by
      rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]
      exact fun _ ↦ abs_lt.2 hc
    obtain ⟨s, hs, hsu⟩ : map 1 e (fun _ ↦ c) ∈ δ '' Ioo 0 1 := h.1 ▸ mem_image_of_mem _ hu
    refine ⟨s, hs, ?_⟩
    simp only [hsu, (map 1 e).left_inv (by rwa [source_eq] : _ ∈ (map 1 e).source)]

open Filter in
/-- A step crossing `(e, up)` runs from `i_{(e, up)}` to `t_{(e, up)}`. -/
lemma endpoints_of_traversesEdge [T2Space X] {x y : X} {δ : Path x y} {e : cell C 1}
    {up : Bool} (h : TraversesEdge δ e up) :
    (OrientedEdge.src (e, up) : X) = x ∧ (OrientedEdge.tgt (e, up) : X) = y := by
  set ψ : unitInterval → ℝ := fun s ↦ (map 1 e).symm (δ s) 0 with hψ
  have him : ψ '' Ioo 0 1 = Ioo (-1) 1 := image_edgeCoord_of_traversesEdge h
  have hδ : ∀ s ∈ Ioo (0 : unitInterval) 1, δ s = map 1 e (fun _ ↦ ψ s) := by
    intro s hs
    obtain ⟨u, hu, hus⟩ : δ s ∈ openCell 1 e := h.1 ▸ mem_image_of_mem δ hs
    have hu' : (fun _ ↦ ψ s : Fin 1 → ℝ) = u := by
      funext i
      rw [Subsingleton.elim i 0, hψ]
      simp only [← hus, (map 1 e).left_inv (by rwa [source_eq] : u ∈ (map 1 e).source)]
    rw [hu', hus]
  have key : ∀ (l : Filter unitInterval) [l.NeBot] (s₀ : unitInterval) (a : ℝ), |a| ≤ 1 →
      l ≤ 𝓝 s₀ → Ioo 0 1 ∈ l → Tendsto ψ l (𝓝 a) → δ s₀ = map 1 e (fun _ ↦ a) := by
    intro l _ s₀ a ha hl hI hlim
    have h1 : Tendsto δ l (𝓝 (δ s₀)) := (δ.continuous.tendsto s₀).mono_left hl
    have hΨ : Tendsto (fun s ↦ (fun _ ↦ ψ s : Fin 1 → ℝ)) l
        (𝓝[closedBall 0 1] (fun _ ↦ a)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨tendsto_pi_nhds.2 fun _ ↦ hlim, ?_⟩
      filter_upwards [hI] with s hs
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      have hs' : ψ s ∈ Ioo (-1) 1 := him ▸ mem_image_of_mem ψ hs
      exact fun _ ↦ (abs_lt.2 hs').le
    have h2 : Tendsto δ l (𝓝 (map 1 e (fun _ ↦ a))) := by
      refine (((RelCWComplex.continuousOn (C := C) 1 e) _ ?_).tendsto.comp hΨ).congr' ?_
      · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
        exact fun _ ↦ ha
      · filter_upwards [hI] with s hs
        exact (hδ s hs).symm
    exact tendsto_nhds_unique h1 h2
  have h01 : (0 : unitInterval) < 1 := by
    rw [← Subtype.coe_lt_coe]
    norm_num
  have hne : (Ioo (0 : unitInterval) 1).Nonempty := ⟨⟨1 / 2, by norm_num, by norm_num⟩,
    by rw [mem_Ioo, ← Subtype.coe_lt_coe, ← Subtype.coe_lt_coe]; norm_num⟩
  have hGT : Ioo (0 : unitInterval) 1 ∈ 𝓝[>] (0 : unitInterval) := Ioo_mem_nhdsGT h01
  have hLT : Ioo (0 : unitInterval) 1 ∈ 𝓝[<] (1 : unitInterval) := Ioo_mem_nhdsLT h01
  have : (𝓝[>] (0 : unitInterval)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, h01⟩
  have : (𝓝[<] (1 : unitInterval)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h01⟩
  have bA : BddAbove (ψ '' Ioo 0 1) := him ▸ bddAbove_Ioo
  have bB : BddBelow (ψ '' Ioo 0 1) := him ▸ bddBelow_Ioo
  cases up
  · have hA : AntitoneOn ψ (Ioo 0 1) := (h.2 : StrictAntiOn ψ (Ioo 0 1)).antitoneOn
    have t0 := hA.tendsto_nhdsWithin_Ioo_right hne bA
    have t1 := hA.tendsto_nhdsWithin_Ioo_left hne bB
    rw [him, csSup_Ioo (by norm_num)] at t0
    rw [him, csInf_Ioo (by norm_num)] at t1
    constructor
    · rw [← δ.source, key _ 0 1 (by norm_num) nhdsWithin_le_nhds hGT t0]
      rfl
    · rw [← δ.target, key _ 1 (-1) (by norm_num) nhdsWithin_le_nhds hLT t1]
      rfl
  · have hM : MonotoneOn ψ (Ioo 0 1) := (h.2 : StrictMonoOn ψ (Ioo 0 1)).monotoneOn
    have t0 := hM.tendsto_nhdsWithin_Ioo_right hne bB
    have t1 := hM.tendsto_nhdsWithin_Ioo_left hne bA
    rw [him, csInf_Ioo (by norm_num)] at t0
    rw [him, csSup_Ioo (by norm_num)] at t1
    constructor
    · rw [← δ.source, key _ 0 (-1) (by norm_num) nhdsWithin_le_nhds hGT t0]
      rfl
    · rw [← δ.target, key _ 1 1 (by norm_num) nhdsWithin_le_nhds hLT t1]
      rfl

/-- Along an edgepath from `x` to `z` crossing `e₁, …, eₙ`, the vertex lists
`x, t(e₁), …, t(eₙ)` and `i(e₁), …, i(eₙ), z` agree. -/
lemma edgepath_incidence [T2Space X] {x z : X} (P : Edgepath C x z) :
    x :: P.steps.map (fun ε ↦ (OrientedEdge.tgt ε : X)) =
      P.steps.map (fun ε ↦ (OrientedEdge.src ε : X)) ++ [z] := by
  induction P with
  | nil x hx => rfl
  | cons δ e up h p ih =>
    obtain ⟨h1, h2⟩ := endpoints_of_traversesEdge h
    simp only [Edgepath.steps, List.map_cons, List.cons_append, h1, h2, ih]

/-- Boundary words are cyclically incident: for `w = e₁ ⋯ eₙ` there is a point `p` with
`p, t(e₁), …, t(eₙ)` equal to `i(e₁), …, i(eₙ), p`, so `t(eₖ) = i(eₖ₊₁)` and `t(eₙ) = i(e₁)`. -/
theorem isBoundaryWord_incidence [T2Space X] {Δ : cell C 2} {w : List (OrientedEdge C)}
    (hw : IsBoundaryWord Δ w) : ∃ p : X, p :: w.map (fun ε ↦ (ε.tgt : X)) =
      w.map (fun ε ↦ (ε.src : X)) ++ [p] := by
  obtain ⟨-, p, P, -, -, -, -, -, rfl⟩ := hw
  exact ⟨p, edgepath_incidence P⟩

/-- The constant assignment `g_e = 1` is a π-system. -/
theorem exists_piSystem_one : ∃ g : PiSystem C π, ∀ ε, g ε = 1 :=
  ⟨⟨fun _ ↦ 1, fun _ ↦ by simp, fun _ w _ ↦ by simp⟩, fun _ ↦ rfl⟩

/-- An assignment with `g_{e⁻¹} = g_e` and `g_e² ≠ 1` is not a π-system. -/
theorem not_piSystem_of_rev_eq (e : cell C 1) (a : π) (ha : a * a ≠ 1) :
    ¬ ∃ g : PiSystem C π, g (e, true) = a ∧ g (e, false) = a := by
  rintro ⟨g, h₁, h₂⟩
  have h := g.map_rev (e, true)
  simp only [OrientedEdge.rev, Bool.not_true] at h
  have h' : a = a⁻¹ := calc
    a = g (e, false) := h₂.symm
    _ = (g (e, true))⁻¹ := h
    _ = a⁻¹ := by rw [h₁]
  exact ha (by rw [show a * a = a⁻¹ * a by rw [← h']]; exact inv_mul_cancel a)

/-- Without faces, every assignment with `g_{e⁻¹} = g_e⁻¹` is a π-system. -/
theorem exists_piSystem_of_isEmpty [IsEmpty (cell C 2)] (f : OrientedEdge C → π)
    (hf : ∀ ε, f ε.rev = (f ε)⁻¹) : ∃ g : PiSystem C π, ⇑g = f :=
  ⟨⟨f, hf, fun Δ ↦ isEmptyElim Δ⟩, rfl⟩

/-- With every vertex a base vertex, the gauge group is trivial. -/
theorem gaugeGroup_univ : gaugeGroup C π univ = ⊥ :=
  eq_bot_iff.2 fun _ hγ ↦ Subgroup.mem_bot.2 (funext fun v ↦ hγ v trivial)

/-- The gauge action preserves `g_{e⁻¹} = g_e⁻¹`. -/
theorem gauge_smul_rev (B : BaseVertices C) (γ : gaugeGroup C π B) (g : OrientedEdge C → π)
    (hg : ∀ ε, g ε.rev = (g ε)⁻¹) (ε : OrientedEdge C) : (γ • g) ε.rev = ((γ • g) ε)⁻¹ := by
  obtain ⟨e, b⟩ := ε
  show (γ : vertices C → π) (OrientedEdge.src (e, !b)) * g (e, !b) *
      ((γ : vertices C → π) (OrientedEdge.src (e, !!b)))⁻¹ =
    ((γ : vertices C → π) (OrientedEdge.src (e, b)) * g (e, b) *
      ((γ : vertices C → π) (OrientedEdge.src (e, !b)))⁻¹)⁻¹
  rw [Bool.not_not, show g (e, !b) = (g (e, b))⁻¹ from hg (e, b)]
  simp [mul_assoc]

/-- Homotopy of π-systems is an equivalence relation. -/
theorem isHomotopic_equivalence (B : BaseVertices C) :
    Equivalence (PiSystem.IsHomotopic (π := π) B) where
  refl g := ⟨1, one_smul _ _⟩
  symm := fun ⟨γ, h⟩ ↦ ⟨γ⁻¹, by rw [← h, inv_smul_smul]⟩
  trans := fun ⟨γ, h⟩ ⟨δ, h'⟩ ↦ ⟨δ * γ, by rw [mul_smul, h, h']⟩

/-- With every vertex a base vertex, homotopic π-systems are equal. -/
theorem isHomotopic_univ_iff (g g' : PiSystem C π) :
    g.IsHomotopic univ g' ↔ ⇑g = ⇑g' := by
  refine ⟨fun ⟨γ, h⟩ ↦ ?_, fun h ↦ ⟨1, by rw [one_smul, h]⟩⟩
  have hγ : γ = 1 := Subtype.ext (funext fun v ↦ γ.2 v trivial)
  rw [← h, hγ, one_smul]

/-- A complex without faces has no flags. -/
theorem isEmpty_flag [IsEmpty (cell C 2)] : IsEmpty (Flag C) :=
  ⟨fun f ↦ isEmptyElim f.1⟩

/-- A face whose attaching circle lands in the vertices carries no flag. -/
theorem isEmpty_flag_fst (Δ : cell C 2) (h : MapsTo (map 2 Δ) (sphere 0 1) (vertices C)) :
    IsEmpty {f : Flag C // f.1 = Δ} :=
  ⟨fun ⟨⟨Δ', s⟩, hΔ⟩ ↦ by
    subst hΔ
    exact (isEmpty_side_of_mapsTo_vertices Δ' h).false s⟩

variable {T : Type*} [TopologicalSpace T] [CWComplex (univ : Set T)] {Y : Type*}
  [TopologicalSpace Y] {y : Y}

/-- The class of a constant loop, in Turaev's convention, is `1`. -/
lemma op_fromPath_eq_one (p : Path y y) (hp : ∀ t, p t = y) :
    MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) = 1 := by
  obtain rfl : p = Path.refl y := Path.ext (funext hp)
  rfl

/-- The constant map at the base point is a map `g̃` for the trivial system. -/
theorem isAssociatedMap_const (g : PiSystem (univ : Set T) (FundamentalGroup Y y)ᵐᵒᵖ)
    (hg : ∀ ε, g ε = 1) : g.IsAssociatedMap (ContinuousMap.const T y) :=
  ⟨fun _ ↦ rfl, fun ε ↦ (hg ε).trans (op_fromPath_eq_one _ fun _ ↦ rfl).symm⟩

/-- The constant map is not a map `g̃` for a system with a nontrivial holonomy. -/
theorem not_isAssociatedMap_const (g : PiSystem (univ : Set T) (FundamentalGroup Y y)ᵐᵒᵖ)
    (ε : OrientedEdge (univ : Set T)) (hε : g ε ≠ 1) :
    ¬ g.IsAssociatedMap (ContinuousMap.const T y) := fun ⟨_, h⟩ ↦
  hε ((h ε).trans (op_fromPath_eq_one _ fun _ ↦ rfl))

end Topology.CWComplex.PiSystemSanity

namespace HQFT.PiSystemSanity

variable {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ}

/-- A CW-decomposition of a nonempty X-manifold has a vertex (its base points are vertices). -/
theorem vertices_nonempty (W : XManifold.{u} X x n) [CWComplex (univ : Set W.M)]
    (hT : W.IsCWDecomposition) [Nonempty W.M] : (vertices (univ : Set W.M)).Nonempty := by
  obtain ⟨p, ⟨hp, -⟩, -⟩ := W.existsUnique_basepoint (Classical.arbitrary W.M)
  exact ⟨p, hT.basepoints_subset hp⟩

/-- For a CW-decomposition of an X-cobordism, `∂W` is closed (it is a subcomplex). -/
theorem isClosed_boundary (W : XCobordism.{u} X x n) [CWComplex (univ : Set W.W)]
    (hT : W.IsCWDecomposition) : IsClosed (range W.incl₀ ∪ range W.incl₁) := by
  obtain ⟨E, hE⟩ := hT.boundary_subcomplex
  rw [← hE]
  exact E.closed'

/-- If the characteristic map is constant, the trivial system is characteristic. -/
theorem isCharacteristic_one_of_const (W : XManifold.{u} X x n) [CWComplex (univ : Set W.M)]
    (hW : W.charMap = ContinuousMap.const W.M x)
    (g : PiSystem (univ : Set W.M) (FundamentalGroup X x)ᵐᵒᵖ) (hg : ∀ ε, g ε = 1) :
    W.IsCharacteristic g :=
  ⟨_, Topology.CWComplex.PiSystemSanity.isAssociatedMap_const g hg, by
    rw [hW]; exact ContinuousMap.HomotopicRel.refl _⟩

/-- On the empty X-manifold every system is characteristic. -/
theorem isCharacteristic_of_isEmpty (W : XManifold.{u} X x n) [CWComplex (univ : Set W.M)]
    [IsEmpty W.M] (g : PiSystem (univ : Set W.M) (FundamentalGroup X x)ᵐᵒᵖ) :
    W.IsCharacteristic g :=
  ⟨W.charMap, ⟨fun v ↦ isEmptyElim v.1, fun ε ↦ (isEmptyElim (ε.src.1 : W.M) : False).elim⟩,
    ContinuousMap.HomotopicRel.refl _⟩

end HQFT.PiSystemSanity

namespace HQFT.PiSystemSanity

open scoped Manifold

noncomputable section

variable {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ}

instance : ChartedSpace (EuclideanSpace ℝ (Fin n)) PEmpty := ChartedSpace.empty _ _

instance : ChartedSpace (EuclideanHalfSpace (n + 1)) PEmpty := ChartedSpace.empty _ _

variable (X x n) in
/-- The empty X-manifold. -/
def emptyXManifold : XManifold.{0} X x n where
  M := PEmpty
  orientation := ⟨fun p => p.elim, fun p => p.elim⟩
  basepoints := ∅
  existsUnique_basepoint m := m.elim
  charMap := ⟨fun p => p.elim, continuous_of_const fun a => a.elim⟩
  charMap_basepoint _ hp := hp.elim

instance : IsEmpty (emptyXManifold X x n).M := inferInstanceAs (IsEmpty PEmpty.{1})

/-- A map out of an empty space is a closed embedding. -/
theorem isClosedEmbedding_isEmptyDomain {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [IsEmpty α] (f : α → β) : Topology.IsClosedEmbedding f :=
  Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    (continuous_iff_continuousAt.2 isEmptyElim) (fun a => isEmptyElim a) fun s _ => by
      rw [Set.eq_empty_of_isEmpty s, Set.image_empty]
      exact isClosed_empty

variable (X x n) in
/-- The empty X-cobordism `(∅, ∅, ∅)`, with the empty X-manifold as both bases. -/
def emptyXCob : XCobordism.{0} X x n where
  W := PEmpty.{1}
  orientation := ⟨fun p => p.elim, fun p => p.elim⟩
  base₀ := (emptyXManifold X x n).toPointedClosedManifold
  base₁ := (emptyXManifold X x n).toPointedClosedManifold
  incl₀ p := isEmptyElim p
  incl₁ p := isEmptyElim p
  isClosedEmbedding₀ := isClosedEmbedding_isEmptyDomain _
  isClosedEmbedding₁ := isClosedEmbedding_isEmptyDomain _
  contMDiff₀ p := isEmptyElim p
  contMDiff₁ p := isEmptyElim p
  disjoint_range := Set.disjoint_left.2 fun p => p.elim
  range_union := Set.ext fun p => p.elim
  orientation₀ p := isEmptyElim p
  orientation₁ p := isEmptyElim p
  charMap := ⟨fun p => p.elim, continuous_of_const fun a => a.elim⟩
  charMap_basepoint₀ p := isEmptyElim p
  charMap_basepoint₁ p := isEmptyElim p

instance : IsEmpty (emptyXCob X x n).W := inferInstanceAs (IsEmpty PEmpty.{1})

instance : DiscreteTopology (emptyXCob X x n).W :=
  inferInstanceAs (DiscreteTopology PEmpty.{1})

/-- The discrete CW structure (all points 0-cells) on the empty X-cobordism. -/
instance : CWComplex (univ : Set (emptyXCob X x n).W) := CWComplex.ofDiscreteTopology

/-- The discrete CW structure on the empty X-cobordism is a CW-decomposition: no faces
to be regular, the empty boundary is the empty subcomplex, no base points. -/
theorem emptyXCob_isCWDecomposition : (emptyXCob X x n).IsCWDecomposition where
  hasRegularFaces Δ := PEmpty.elim Δ
  boundary_subcomplex :=
    ⟨⟨∅, fun _ => ∅, isClosed_empty, Set.ext fun p => isEmptyElim p⟩,
      Set.ext fun p => isEmptyElim p⟩
  basepoints_subset p _ := isEmptyElim p

/-- Degenerate witness: the empty `(ℝ, 1)`-surface (`n = 1`) with its discrete CW structure is a
CW-decomposition. It shows the fields of `XCobordism.IsCWDecomposition` are jointly satisfiable
and clears nothing else. -/
theorem emptyXCobReal_isCWDecomposition : (emptyXCob ℝ 1 1).IsCWDecomposition :=
  emptyXCob_isCWDecomposition

end

end HQFT.PiSystemSanity

namespace HQFT.PiSystemSanity.CircleModel

open Filter Bundle
open scoped Manifold ContDiff

noncomputable section

/-- The coordinate of a vector of `ℝ¹`. -/
def coord (v : EuclideanSpace ℝ (Fin 1)) : ℝ := v 0

theorem smul_single_eq (w : EuclideanSpace ℝ (Fin 1)) :
    w 0 • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) = w := by
  conv_rhs => rw [← (EuclideanSpace.basisFun (Fin 1) ℝ).sum_repr w]
  rw [Fin.sum_univ_one, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]

theorem eq_zero_of_coord {w : EuclideanSpace ℝ (Fin 1)} (h : coord w = 0) : w = 0 := by
  have h' : w 0 = 0 := h
  rw [← smul_single_eq w, h', zero_smul]

theorem coord_ne_zero {w : EuclideanSpace ℝ (Fin 1)} (hw : w ≠ 0) : coord w ≠ 0 :=
  fun h => hw (eq_zero_of_coord h)

theorem continuous_coord : Continuous coord :=
  (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0 :
    Continuous fun v : EuclideanSpace ℝ (Fin 1) => v 0)

/-- In dimension one a linear map is multiplication by its determinant. -/
theorem coord_apply_eq_det_mul
    (T : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) (w : EuclideanSpace ℝ (Fin 1)) :
    coord (T w) =
      LinearMap.det (T : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) * coord w := by
  have hdet : LinearMap.det (T : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) =
      T (EuclideanSpace.single 0 1) 0 := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis, Matrix.det_unique,
      LinearMap.toMatrix_apply, Fin.default_eq_zero, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
    rfl
  rw [hdet, coord, coord]
  conv_lhs => rw [← smul_single_eq w]
  rw [map_smul, PiLp.smul_apply, smul_eq_mul, mul_comm]

/-- The sign bookkeeping of the coherence condition, over `ℝ`. -/
theorem sign_aux {a b c d : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hb : b = d * c)
    (hac : 0 < a * c) :
    0 < (if 0 < a then (1 : ℝ) else -1) * (if 0 < b then (1 : ℝ) else -1) * d := by
  subst hb
  rcases lt_or_gt_of_ne ha with ha | ha <;> rcases lt_or_gt_of_ne hc with hc | hc <;>
    rcases lt_or_gt_of_ne hd with hd | hd <;> split_ifs with h1 h2 <;> nlinarith

theorem cast_ite_sign (p : Prop) [Decidable p] :
    ((((if p then (1 : ℤˣ) else -1) : ℤˣ) : ℤ) : ℝ) = if p then (1 : ℝ) else -1 := by
  split_ifs <;> simp

/-- A nonzero vector of the Lie algebra of `S¹`: `e₁ ∈ T₁S¹ = ℝ¹`. -/
def circleGen : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1

theorem circleGen_ne_zero : circleGen ≠ 0 := fun h => by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h
  simp [circleGen] at h0

/-- The left-invariant vector field `g ↦ d(L_g)₁ e₁` of `S¹`, as a vector of `T_g S¹ = ℝ¹`. -/
def circleField (g : Circle) : EuclideanSpace ℝ (Fin 1) :=
  mulInvariantVectorField (I := 𝓡 1) (G := Circle) circleGen g

/-- The left-invariant vector field is nowhere zero: `d(L_{g⁻¹})_g` inverts `d(L_g)₁`. -/
theorem circleField_ne_zero (g : Circle) : circleField g ≠ 0 := by
  intro h
  have hd : ∀ a x : Circle, MDifferentiableAt (𝓡 1) (𝓡 1) (a * ·) x := fun a x =>
    (contMDiff_mul_left (I := 𝓡 1) (n := 1) (G := Circle) (a := a)).mdifferentiableAt one_ne_zero
  have h1 : HasMFDerivAt (𝓡 1) (𝓡 1) ((g⁻¹ * ·) ∘ (g * ·)) (1 : Circle)
      ((mfderiv (𝓡 1) (𝓡 1) (g⁻¹ * ·) (g * 1)).comp (mfderiv (𝓡 1) (𝓡 1) (g * ·) 1)) :=
    HasMFDerivAt.comp (1 : Circle) (hd g⁻¹ (g * 1)).hasMFDerivAt (hd g 1).hasMFDerivAt
  have h2 : HasMFDerivAt (𝓡 1) (𝓡 1) id (1 : Circle)
      ((mfderiv (𝓡 1) (𝓡 1) (g⁻¹ * ·) (g * 1)).comp (mfderiv (𝓡 1) (𝓡 1) (g * ·) 1)) :=
    h1.congr_of_eventuallyEq (Eventually.of_forall fun x => (inv_mul_cancel_left g x).symm)
  have h3 := h2.mfderiv
  rw [mfderiv_id] at h3
  have h4 := DFunLike.congr_fun h3 circleGen
  simp only [ContinuousLinearMap.coe_id', id_eq] at h4
  have h5 : mfderiv (𝓡 1) (𝓡 1) (g * ·) (1 : Circle) circleGen = 0 := h
  have h6 : mfderiv (𝓡 1) (𝓡 1) (g⁻¹ * ·) (g * 1)
      (mfderiv (𝓡 1) (𝓡 1) (g * ·) (1 : Circle) circleGen) = 0 := by
    rw [h5]
    exact map_zero _
  exact circleGen_ne_zero (h4.trans h6)

/-- The left-invariant vector field as a section of the tangent bundle. -/
def fieldSection (h : Circle) : TangentBundle (𝓡 1) Circle :=
  TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) h (circleField h)

/-- The vector field at `h`, read in the preferred chart at `g`. -/
def fieldIn (g h : Circle) : EuclideanSpace ℝ (Fin 1) :=
  tangentCoordChange (𝓡 1) h g h (circleField h)

theorem fieldIn_self (g : Circle) : fieldIn g g = circleField g :=
  tangentCoordChange_self (mem_extChartAt_source (I := 𝓡 1) g)

theorem fieldIn_comp {g h : Circle} (hh : h ∈ (extChartAt (𝓡 1) g).source) :
    tangentCoordChange (𝓡 1) g h h (fieldIn g h) = circleField h := by
  rw [fieldIn, tangentCoordChange_comp ⟨⟨mem_extChartAt_source (I := 𝓡 1) h, hh⟩,
    mem_extChartAt_source (I := 𝓡 1) h⟩,
    tangentCoordChange_self (mem_extChartAt_source (I := 𝓡 1) h)]

/-- Read in the chart at `g`, the vector field is continuous near `g`. -/
theorem continuousAt_fieldIn (g : Circle) : ContinuousAt (fieldIn g) g := by
  have hV : Continuous fieldSection :=
    (contMDiff_mulInvariantVectorField (I := 𝓡 1) (G := Circle) circleGen).continuous
  have hmem : fieldSection g ∈
      (trivializationAt (EuclideanSpace ℝ (Fin 1)) (TangentSpace (𝓡 1)) g).source := by
    rw [Trivialization.mem_source]
    exact mem_chart_source _ _
  have hT : ContinuousAt
      ((trivializationAt (EuclideanSpace ℝ (Fin 1)) (TangentSpace (𝓡 1)) g) ∘ fieldSection) g := by
    refine ContinuousAt.comp (f := fieldSection) (x := g) ?_ hV.continuousAt
    exact (Trivialization.continuousOn _).continuousAt
      ((trivializationAt _ _ g).open_source.mem_nhds hmem)
  have heq : fieldIn g = Prod.snd ∘
      ((trivializationAt (EuclideanSpace ℝ (Fin 1)) (TangentSpace (𝓡 1)) g) ∘ fieldSection) := rfl
  rw [heq]
  exact continuous_snd.continuousAt.comp hT

/-- The sign of the preferred chart at `g`: the sign of the left-invariant vector field read in
that chart. -/
def circleSign (g : Circle) : ℤˣ := if 0 < coord (circleField g) then 1 else -1

/-- The counterclockwise orientation of the unit circle `S¹ ⊂ ℂ`, as chart signs. -/
def circleOrientation : HQFT.ManifoldOrientation (𝓡 1) Circle where
  sign := circleSign
  eventually_coherent g := by
    have ha : coord (circleField g) ≠ 0 := coord_ne_zero (circleField_ne_zero g)
    have hpos : 0 < coord (circleField g) * coord (fieldIn g g) := by
      rw [fieldIn_self]
      exact mul_self_pos.2 ha
    have hcont : ContinuousAt (fun h => coord (circleField g) * coord (fieldIn g h)) g :=
      continuousAt_const.mul (continuous_coord.continuousAt.comp (continuousAt_fieldIn g))
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 1) g, hcont.eventually (lt_mem_nhds hpos)]
      with h hh hac
    have hb : coord (circleField h) =
        LinearMap.det (tangentCoordChange (𝓡 1) g h h :
          EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) * coord (fieldIn g h) := by
      rw [← fieldIn_comp hh]
      exact coord_apply_eq_det_mul _ _
    have hc : coord (fieldIn g h) ≠ 0 := fun h0 =>
      coord_ne_zero (circleField_ne_zero h) (by rw [hb, h0, mul_zero])
    have hd : LinearMap.det (tangentCoordChange (𝓡 1) g h h :
        EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1)) ≠ 0 := fun h0 =>
      coord_ne_zero (circleField_ne_zero h) (by rw [hb, h0, zero_mul])
    simp only [circleSign, Units.val_mul, Int.cast_mul, cast_ite_sign]
    exact sign_aux ha hc hd hb hac

/-- The oriented circle `S¹` with base point `1`: a pointed closed oriented `1`-manifold. -/
def pointedCircle : HQFT.PointedClosedManifold.{0} 1 where
  M := Circle
  orientation := circleOrientation
  basepoints := {1}
  existsUnique_basepoint m :=
    ⟨1, ⟨Set.mem_singleton 1, by
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      exact Set.mem_univ 1⟩, fun p hp => hp.1⟩

/-- The circle `S¹` with the identity characteristic map `S¹ → S¹ = K(ℤ, 1)`. -/
def circleX : HQFT.XManifold.{0} Circle 1 1 :=
  { pointedCircle with
    charMap := ContinuousMap.id Circle
    charMap_basepoint := fun _ hp => hp }

/-- The norm of a vector of `Fin 1 → ℝ` (sup norm) is the absolute value of its coordinate. -/
theorem norm_fin_one (s : Fin 1 → ℝ) : ‖s‖ = |s 0| := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i => ?_
    rw [Subsingleton.elim i 0, Real.norm_eq_abs]
  · rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm s 0

theorem mem_ball_fin_one {s : Fin 1 → ℝ} : s ∈ ball (0 : Fin 1 → ℝ) 1 ↔ |s 0| < 1 := by
  rw [mem_ball_zero_iff, norm_fin_one]

theorem mem_closedBall_fin_one {s : Fin 1 → ℝ} :
    s ∈ closedBall (0 : Fin 1 → ℝ) 1 ↔ |s 0| ≤ 1 := by
  rw [mem_closedBall_zero_iff, norm_fin_one]

theorem mem_sphere_fin_one {s : Fin 1 → ℝ} : s ∈ sphere (0 : Fin 1 → ℝ) 1 ↔ |s 0| = 1 := by
  rw [mem_sphere_zero_iff_norm, norm_fin_one]

/-- The edge chart `t ↦ exp(π(t + 1))`, once round `S¹` from `1` back to `1`. -/
def edgeMap (t : Fin 1 → ℝ) : Circle := Circle.exp (Real.pi * (t 0 + 1))

/-- The inverse of the edge chart on `S¹ ∖ {1}`: `z ↦ arg(exp(π) z) / π ∈ (-1, 1)`. -/
def edgeInv (z : Circle) : Fin 1 → ℝ := fun _ =>
  Complex.arg ((Circle.exp Real.pi * z : Circle) : ℂ) / Real.pi

theorem continuous_edgeMap : Continuous edgeMap :=
  Circle.exp.continuous.comp (by fun_prop)

/-- The endpoints `t = ±1` of the edge go to the vertex `1`. -/
theorem edgeMap_eq_one {s : Fin 1 → ℝ} (hs : |s 0| = 1) : edgeMap s = 1 := by
  show Circle.exp (Real.pi * (s 0 + 1)) = 1
  rcases (abs_eq zero_le_one).1 hs with h | h
  · rw [h, show Real.pi * (1 + 1) = 2 * Real.pi by ring, Circle.exp_two_pi]
  · rw [h, show Real.pi * (-1 + 1) = 0 by ring, Circle.exp_zero]

/-- The open edge misses the vertex. -/
theorem edgeMap_ne_one {t : Fin 1 → ℝ} (ht : |t 0| < 1) : edgeMap t ≠ 1 := by
  intro h
  obtain ⟨h1, h2⟩ := abs_lt.1 ht
  have hpi := Real.pi_pos
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h
  have hm0 : (0 : ℝ) < m := by nlinarith
  have hm1 : (m : ℝ) < 1 := by nlinarith
  have hm0' : (0 : ℤ) < m := Int.cast_pos.1 hm0
  have hm1' : m < 1 := by exact_mod_cast hm1
  omega

theorem arg_ne_pi_of_ne_one {z : Circle} (hz : z ≠ 1) :
    Complex.arg ((Circle.exp Real.pi * z : Circle) : ℂ) ≠ Real.pi := by
  intro h
  have h1 := Circle.exp_arg (Circle.exp Real.pi * z)
  rw [h] at h1
  exact hz (mul_left_cancel (h1.symm.trans (mul_one _).symm))

theorem abs_edgeInv_lt_one {z : Circle} (hz : z ≠ 1) : |edgeInv z 0| < 1 := by
  have hpi := Real.pi_pos
  show |Complex.arg ((Circle.exp Real.pi * z : Circle) : ℂ) / Real.pi| < 1
  rw [abs_div, abs_of_pos hpi, div_lt_one hpi, abs_lt]
  exact ⟨Complex.neg_pi_lt_arg _,
    lt_of_le_of_ne (Complex.arg_le_pi _) (arg_ne_pi_of_ne_one hz)⟩

theorem edgeInv_edgeMap {t : Fin 1 → ℝ} (ht : |t 0| < 1) : edgeInv (edgeMap t) = t := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ht
  have hpi := Real.pi_pos
  funext i
  rw [Subsingleton.elim i 0]
  show Complex.arg ((Circle.exp Real.pi * Circle.exp (Real.pi * (t 0 + 1)) : Circle) : ℂ) /
    Real.pi = t 0
  rw [← Circle.exp_add, show Real.pi + Real.pi * (t 0 + 1) = Real.pi * t 0 + 2 * Real.pi by ring,
    Circle.exp_add_two_pi, Circle.arg_exp (by nlinarith) (by nlinarith),
    mul_div_cancel_left₀ _ hpi.ne']

theorem edgeMap_edgeInv (z : Circle) : edgeMap (edgeInv z) = z := by
  have hpi := Real.pi_pos
  show Circle.exp (Real.pi * (Complex.arg ((Circle.exp Real.pi * z : Circle) : ℂ) / Real.pi + 1))
    = z
  rw [mul_add, mul_div_cancel₀ _ hpi.ne', mul_one, Circle.exp_add, Circle.exp_arg,
    mul_comm (Circle.exp Real.pi) z, mul_assoc, ← Circle.exp_add,
    show Real.pi + Real.pi = 2 * Real.pi by ring, Circle.exp_two_pi, mul_one]

/-- `exp(π) z` lies in the slit plane when `z ≠ 1`: its argument is not `π`. -/
theorem mem_slitPlane_of_ne_one {z : Circle} (hz : z ≠ 1) :
    ((Circle.exp Real.pi * z : Circle) : ℂ) ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff_arg.2 ⟨arg_ne_pi_of_ne_one hz, Circle.coe_ne_zero _⟩

theorem continuousOn_edgeInv : ContinuousOn edgeInv {z : Circle | z ≠ 1} := by
  intro z hz
  apply ContinuousAt.continuousWithinAt
  refine continuousAt_pi.2 fun _ => ?_
  show ContinuousAt
    (fun w : Circle => Complex.arg ((Circle.exp Real.pi * w : Circle) : ℂ) / Real.pi) z
  refine ContinuousAt.div_const ?_ _
  exact ContinuousAt.comp (f := fun w : Circle => ((Circle.exp Real.pi * w : Circle) : ℂ))
    (Complex.continuousAt_arg (mem_slitPlane_of_ne_one hz))
    (continuous_subtype_val.comp (continuous_const.mul continuous_id)).continuousAt

/-- The edge chart as a partial equivalence: source the open interval, target `S¹ ∖ {1}`. -/
def edgeChart : PartialEquiv (Fin 1 → ℝ) Circle where
  toFun := edgeMap
  invFun := edgeInv
  source := ball 0 1
  target := {z | z ≠ 1}
  map_source' _ ht := edgeMap_ne_one (mem_ball_fin_one.1 ht)
  map_target' _ hz := mem_ball_fin_one.2 (abs_edgeInv_lt_one hz)
  left_inv' _ ht := edgeInv_edgeMap (mem_ball_fin_one.1 ht)
  right_inv' z _ := edgeMap_edgeInv z

/-- The vertex chart: the point `1` as a `0`-cell. -/
def vertexChart : PartialEquiv (Fin 0 → ℝ) Circle where
  toFun _ := 1
  invFun _ := 0
  source := ball 0 1
  target := {1}
  map_source' _ _ := Set.mem_singleton 1
  map_target' _ _ := mem_ball_self zero_lt_one
  left_inv' t _ := Subsingleton.elim _ t
  right_inv' _ hz := (Set.mem_singleton_iff.1 hz).symm

/-- The cells of the circle: one vertex (dimension `0`), one edge (dimension `1`), nothing else. -/
def circleCell : ℕ → Type
  | 0 => Unit
  | 1 => Unit
  | _ + 2 => PEmpty

/-- The characteristic maps: the vertex chart and the edge chart. -/
def circleMap : (n : ℕ) → circleCell n → PartialEquiv (Fin n → ℝ) Circle
  | 0, _ => vertexChart
  | 1, _ => edgeChart
  | _ + 2, i => PEmpty.elim i

theorem eventually_isEmpty_circleCell : ∀ᶠ n in Filter.atTop, IsEmpty (circleCell n) :=
  Filter.eventually_atTop.2 ⟨2, fun n hn => by
    rcases n with _ | _ | n
    · exact absurd hn (by omega)
    · exact absurd hn (by omega)
    · exact ⟨fun i => PEmpty.elim i⟩⟩

theorem finite_circleCell (n : ℕ) : Finite (circleCell n) := by
  rcases n with _ | _ | n
  · exact inferInstanceAs (Finite Unit)
  · exact inferInstanceAs (Finite Unit)
  · exact inferInstanceAs (Finite PEmpty)

theorem circleMap_source (n : ℕ) (i : circleCell n) : (circleMap n i).source = ball 0 1 := by
  rcases n with _ | _ | n
  · rfl
  · rfl
  · exact PEmpty.elim i

theorem circleMap_continuousOn (n : ℕ) (i : circleCell n) :
    ContinuousOn (circleMap n i) (closedBall 0 1) := by
  rcases n with _ | _ | n
  · exact continuousOn_const
  · exact continuous_edgeMap.continuousOn
  · exact PEmpty.elim i

theorem circleMap_continuousOn_symm (n : ℕ) (i : circleCell n) :
    ContinuousOn (circleMap n i).symm (circleMap n i).target := by
  rcases n with _ | _ | n
  · exact continuousOn_const
  · exact continuousOn_edgeInv
  · exact PEmpty.elim i

/-- The open vertex `{1}` and the open edge `S¹ ∖ {1}` are disjoint. -/
theorem disjoint_vertex_edge (i : circleCell 0) (j : circleCell 1) :
    Disjoint (circleMap 0 i '' ball 0 1) (circleMap 1 j '' ball 0 1) := by
  rw [Set.disjoint_left]
  rintro z ⟨t, -, rfl⟩ ⟨s, hs, hz⟩
  exact edgeMap_ne_one (mem_ball_fin_one.1 hs) hz

theorem circleMap_pairwiseDisjoint : (univ : Set (Σ n, circleCell n)).PairwiseDisjoint
    fun ni => circleMap ni.1 ni.2 '' ball 0 1 := by
  rintro ⟨_ | _ | n, i⟩ - ⟨_ | _ | m, j⟩ - hne
  · have h : i = j := Subsingleton.elim (α := Unit) i j
    exact absurd (congrArg (Sigma.mk _) h) hne
  · exact disjoint_vertex_edge i j
  · exact PEmpty.elim j
  · exact (disjoint_vertex_edge j i).symm
  · have h : i = j := Subsingleton.elim (α := Unit) i j
    exact absurd (congrArg (Sigma.mk _) h) hne
  · exact PEmpty.elim j
  · exact PEmpty.elim i
  · exact PEmpty.elim i
  · exact PEmpty.elim i

/-- The edge is attached to the vertex: both endpoints `t = ±1` go to `1`. -/
theorem circleMap_mapsTo (n : ℕ) (i : circleCell n) : MapsTo (circleMap n i) (sphere 0 1)
    (⋃ (m < n) (j : circleCell m), circleMap m j '' closedBall 0 1) := by
  rcases n with _ | _ | n
  · rw [sphere_eq_empty_of_subsingleton one_ne_zero]
    exact mapsTo_empty _ _
  · intro s hs
    refine mem_iUnion₂.2 ⟨0, by omega, mem_iUnion.2 ⟨(), ?_⟩⟩
    exact ⟨0, mem_closedBall_self zero_le_one, (edgeMap_eq_one (mem_sphere_fin_one.1 hs)).symm⟩
  · exact PEmpty.elim i

/-- The closed edge is the whole circle. -/
theorem circleMap_union :
    ⋃ (n : ℕ) (j : circleCell n), circleMap n j '' closedBall 0 1 = univ := by
  refine eq_univ_of_forall fun z => mem_iUnion₂.2 ⟨1, (), ?_⟩
  by_cases hz : z = 1
  · refine ⟨fun _ => 1, mem_closedBall_fin_one.2 abs_one.le, ?_⟩
    rw [hz]
    exact edgeMap_eq_one (s := fun _ => 1) abs_one
  · exact ⟨edgeInv z, mem_closedBall_fin_one.2 (abs_edgeInv_lt_one hz).le, edgeMap_edgeInv z⟩

/-- `S¹` as a finite CW complex with one vertex `1` and one edge, no faces. -/
instance circleCW : CWComplex (univ : Set Circle) :=
  CWComplex.mkFinite univ circleCell circleMap eventually_isEmpty_circleCell finite_circleCell
    circleMap_source circleMap_continuousOn circleMap_continuousOn_symm
    circleMap_pairwiseDisjoint circleMap_mapsTo circleMap_union

/-- The base point `1` of the circle is its vertex. -/
theorem one_mem_vertices : (1 : Circle) ∈ vertices (univ : Set Circle) :=
  mem_iUnion.2 ⟨(), ⟨0, mem_closedBall_self zero_le_one, rfl⟩⟩

/-- The circle's CW structure, keyed on the carrier of the X-manifold `circleX`. -/
instance circleXCW : CWComplex (univ : Set circleX.M) := circleCW

end

end HQFT.PiSystemSanity.CircleModel

namespace HQFT.PiSystemSanity

open CircleModel

/-- Witness: the ℤ-system on the one-vertex, one-edge circle with holonomy the generator,
`g_e = 1 ∈ ℤ` (written multiplicatively), `g_{e⁻¹} = -1`: the combinatorial form of the
generator loop of `π₁(S¹) = ℤ`. There are no faces, so (ii) is vacuous.
Catalogue: qt-def-combinatorial-holonomy-system-turaev-s-term. -/
def circleSystem_prepWitness :
    Topology.CWComplex.PiSystem (univ : Set Circle) (Multiplicative ℤ) where
  toFun ε := if ε.2 then Multiplicative.ofAdd 1 else Multiplicative.ofAdd (-1)
  map_rev := by
    rintro ⟨e, b⟩
    cases b <;> simp [OrientedEdge.rev]
  prod_boundary Δ _ _ := PEmpty.elim Δ

/-- The witness is not the trivial system: the edge carries the generator.
Catalogue: qt-def-combinatorial-holonomy-system-turaev-s-term. -/
theorem circleSystem_prepWitness_ne_one (e : cell (univ : Set Circle) 1) :
    circleSystem_prepWitness (e, true) ≠ 1 := by
  show Multiplicative.ofAdd (1 : ℤ) ≠ 1
  simp

/-- Witness: the one-vertex, one-edge CW structure is a CW-decomposition of the degree-one
`(S¹, 1)`-manifold `S¹ → S¹`: no faces, and the base point `1` is the vertex.
Catalogue: qt-def-cw-decomposition-of-an-x-cobordism. -/
theorem circleX_isCWDecomp_prepWitness : circleX.IsCWDecomposition where
  hasRegularFaces Δ := PEmpty.elim Δ
  basepoints_subset p hp := by
    obtain rfl : p = (1 : Circle) := hp
    exact one_mem_vertices

variable {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ}

/-- In a CW-decomposition every base point is a vertex, so the base points embed in `Vert(T)`.
Catches a `XManifold.IsCWDecomposition` that drops the base-point condition.
Catalogue: qt-def-cw-decomposition-of-an-x-cobordism. -/
theorem basepointToVertex_injective (W : XManifold.{u} X x n) [CWComplex (univ : Set W.M)]
    (hT : W.IsCWDecomposition) :
    Function.Injective fun p : W.basepoints ↦
      (⟨p, hT.basepoints_subset p.2⟩ : vertices (univ : Set W.M)) :=
  fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)

/-- The empty complex has no vertices: no subset of its `Vert(T)` is nonempty.
Catalogue: qt-def-base-vertices-of-a-cw-complex. -/
@[simp]
theorem not_nonempty_vertices_emptyXCob
    (s : Set (vertices (univ : Set (emptyXCob ℝ 1 1).W))) : ¬ s.Nonempty :=
  fun ⟨v, _⟩ ↦ isEmptyElim v.1

/-- Base vertices are a possibly EMPTY subset of `Vert(T)`: even a complex with no vertices has
a choice of base vertices (the empty one). Catches `BaseVertices` requiring a nonempty set.
Catalogue: qt-def-base-vertices-of-a-cw-complex. -/
theorem nonempty_baseVertices_emptyXCob :
    Nonempty (BaseVertices (univ : Set (emptyXCob ℝ 1 1).W)) :=
  ⟨∅⟩

end HQFT.PiSystemSanity

namespace Topology.CWComplex.PiSystemSanity

variable {X : Type*} [TopologicalSpace X] {C : Set X} [CWComplex C] {π : Type*} [Group π]

/-- `F_T` is a group: a gauge transformation is undone by its inverse, `γ⁻¹(γg) = g`.
Catches a gauge ⸢group⸣ recorded without inverses.
Catalogue: qt-con-the-gauge-group-f-t-and-its-action-on-systems. -/
theorem gauge_inv_smul_smul (B : BaseVertices C) (γ : gaugeGroup C π B)
    (g : OrientedEdge C → π) : γ⁻¹ • γ • g = g :=
  inv_smul_smul γ g

end Topology.CWComplex.PiSystemSanity

namespace Topology.CWComplex.PiSystemSanity

variable {X : Type*} [TopologicalSpace X] {C : Set X} [CWComplex C] {π : Type*} [Group π]

/-- With no base vertices, the gauge group of the one-point complex is every map
`Vert(T) → ℤ/2`: a gauge transformation may be nontrivial at a vertex that is not a base vertex.
Catches a gauge group asking `γ = 1` off the base vertices instead of on them.
Catalogue: qt-con-the-gauge-group-f-t-and-its-action-on-systems. -/
theorem gaugeGroup_unit_empty :
    gaugeGroup (univ : Set Unit) (Multiplicative (ZMod 2)) ∅ = ⊤ :=
  gaugeGroup_empty

/-- Base vertices are a possibly EMPTY subset of `Vert(T)`: the empty complex still has a choice
of base vertices, the empty one. Catches `BaseVertices` requiring a nonempty subset.
Catalogue: qt-def-base-vertices-of-a-cw-complex. -/
theorem nonempty_baseVertices_empty : Nonempty (BaseVertices (univ : Set Empty)) :=
  ⟨∅⟩

/-- Agreement of `PiSystem` with Turaev's definition (§7.2): an assignment `f` on oriented edges
is the holonomy of a π-system iff (i) `f(e⁻¹) = f(e)⁻¹` and (ii) `f(e₁) ⋯ f(eₙ) = 1` whenever
`e₁, …, eₙ` (`n ≥ 1`) is a boundary of a face. This is the statement of
`Topology.CWComplex.PiSystem.exists_coe_eq_iff` without its regularity hypothesis (the empty word
has product `1`), proved on every CW complex.
Catalogue: qt-def-combinatorial-holonomy-system-turaev-s-term. -/
theorem exists_coe_eq_iff (f : OrientedEdge C → π) :
    (∃ g : PiSystem C π, ⇑g = f) ↔ (∀ ε, f ε.rev = (f ε)⁻¹) ∧
      ∀ (Δ : cell C 2) (w : List (OrientedEdge C)), w ≠ [] → IsBoundaryWord Δ w →
        (w.map f).prod = 1 := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g.map_rev, fun Δ w _ hw ↦ g.prod_boundary Δ w hw⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨⟨f, h₁, fun Δ w hw ↦ ?_⟩, rfl⟩
    rcases eq_or_ne w [] with rfl | hne
    · simp
    · exact h₂ Δ w hne hw

end Topology.CWComplex.PiSystemSanity

