/-
Examples of graph claspers: the empty one, images under orientation-preserving embeddings, and
the Y-clasper in the 3-sphere.
-/
import Canon.Clasper.Graph
import Canon.Lemmas.Clasper.SurgeryTube
import Canon.Lemmas.Clasper.FlatY
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.OrientedSurgery
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.RightInverseCorners

/-!
# Examples and transport of graph claspers

* `Clasper.GraphClasper.empty o γ`: the graph clasper without constituents.
* `Clasper.IsAtlas.map`, `Clasper.GraphClasper.map`: the image of a graph clasper under a
  smooth injective map which preserves orientation, such as an open embedding.
* `Clasper.GraphClasper.IsSurgeryTube.map`, `Clasper.GraphClasper.IsSurgeryMap.map`: the solid
  tori of the framed link and a surgery map are carried along, also into the interior of a
  manifold with boundary.
* `Clasper.IsTubeExchange`: a map and new solid tori which realise inside the manifold the
  surgery along a family of solid tori; `Clasper.IsTubeExchange.map`: its transport.
* `Clasper.modelToSphere`: an orientation-preserving embedding of the model space `ℝ × ℂ` of
  the star charts into the 3-sphere.
* `Clasper.sphereY`: the Y-clasper in the 3-sphere, a graph clasper for the empty link with one
  node, three leaves and three edges, the image of the flat Y-clasper `Clasper.flatY`.
* `Clasper.TubeSurgery.emptyLink`, `Clasper.TubeSurgery.emptyTube`,
  `Clasper.TubeSurgery.isOrientedDehnSurgery_emptyTube`, `Clasper.GraphClasper.isSurgeryTube_empty`:
  the empty system of solid tori of the empty graph clasper, and the surgery along it.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Clasper

section Map

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' 1 M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'} {γ : Set M} {γ' : Set M'}

/-- The image of an atlas of star charts under a smooth injective map `j` which preserves
orientation and takes its values in the interior: the charts `j ∘ χ c` form an atlas of the
images of the pieces, in standard position with respect to every set `γ'` which `j` pulls back
to `γ`. -/
theorem IsAtlas.map {nl nd nn ne : ℕ} {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M}
    {node : Fin nn → Set M} {edge : Fin ne → Set M}
    {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
    {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) {j : M → M'}
    (hj : ContMDiff I I' ∞ j) (hinj : Function.Injective j) (hor : o.Preserves o' j)
    (hint : ∀ x, j x ∈ I'.interior M') (hγ : ∀ x, j x ∈ γ' ↔ x ∈ γ) :
    IsAtlas o' γ' (fun l => j '' leaf l) (fun d => j '' diskLeaf d) (fun v => j '' node v)
      (fun e => j '' edge e) ends twist (fun c => j ∘ χ c) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨fun c => hj.comp_contMDiffOn (h1 c), fun c p hp => ⟨hint _, ?_⟩, fun l => ?_,
    fun d => ?_, fun v => ?_, fun x => ?_,
    fun c c' p p' hp hp' => hinj.eq_iff.trans (h7 c c' p p' hp hp'),
    fun l p hp => (hγ _).not.2 (h8 l p hp), fun v p hp => (hγ _).not.2 (h9 v p hp),
    fun d => ?_⟩
  · exact Manifold.Orientation.PreservesAt.comp (hor _) (h2 c p hp).2
      (hj.mdifferentiableAt (by simp))
      (((h1 c).contMDiffAt ((isOpen_chartDomain c).mem_nhds hp)).mdifferentiableAt (by simp))
  · change j '' leaf l = _
    rw [h3 l, image_image]
    rfl
  · change j '' diskLeaf d = _
    rw [h4 d, image_image]
    rfl
  · change j '' node v = _
    rw [h5 v, image_image]
    rfl
  · change j '' edge (ends x).1 = _
    rw [h6 x, image_image]
    rfl
  · obtain ⟨F, hF1, hF2⟩ := h10 d
    exact ⟨F, hF1, fun p hp => (hγ _).trans (hF2 p hp)⟩

namespace GraphClasper

/-- The empty graph clasper: no leaves, no disk-leaves, no nodes, no edges. -/
def empty (o : Manifold.Orientation I M) (γ : Set M) : GraphClasper o γ where
  numLeaves := 0
  numDiskLeaves := 0
  numNodes := 0
  numEdges := 0
  leaf i := i.elim0
  diskLeaf i := i.elim0
  node i := i.elim0
  edge i := i.elim0
  exists_atlas' := ⟨Equiv.equivOfIsEmpty _ _, fun i => i.elim0, fun c => isEmptyElim c,
    fun c => isEmptyElim c, fun c => isEmptyElim c, fun l => l.elim0, fun d => d.elim0,
    fun v => v.elim0, fun x => isEmptyElim x, fun c => isEmptyElim c, fun l => l.elim0,
    fun v => v.elim0, fun d => d.elim0⟩

/-- The empty graph clasper has no leaves. -/
@[simp] theorem numLeaves_empty (o : Manifold.Orientation I M) (γ : Set M) :
    (empty o γ).numLeaves = 0 := rfl

/-- The empty graph clasper has no disk-leaves. -/
@[simp] theorem numDiskLeaves_empty (o : Manifold.Orientation I M) (γ : Set M) :
    (empty o γ).numDiskLeaves = 0 := rfl

/-- The empty graph clasper has no nodes. -/
@[simp] theorem numNodes_empty (o : Manifold.Orientation I M) (γ : Set M) :
    (empty o γ).numNodes = 0 := rfl

/-- The empty graph clasper has no edges. -/
@[simp] theorem numEdges_empty (o : Manifold.Orientation I M) (γ : Set M) :
    (empty o γ).numEdges = 0 := rfl

/-- The surface of the empty graph clasper is empty. -/
@[simp] theorem carrier_empty (o : Manifold.Orientation I M) (γ : Set M) :
    (empty o γ).carrier = ∅ := by
  ext x
  simp only [carrier, Set.mem_union, Set.mem_iUnion, Set.mem_empty_iff_false, iff_false]
  rintro (((⟨i, -⟩ | ⟨i, -⟩) | ⟨i, -⟩) | ⟨i, -⟩) <;> exact i.elim0

/-- The image of a graph clasper under a smooth injective map `j` which preserves orientation
and takes its values in the interior, as a graph clasper for a set `γ'` which `j` pulls back to
`γ`.  Its pieces are the images of the pieces. -/
def map (G : GraphClasper o γ) (o' : Manifold.Orientation I' M') (γ' : Set M') (j : M → M')
    (hj : ContMDiff I I' ∞ j) (hinj : Function.Injective j) (hor : o.Preserves o' j)
    (hint : ∀ x, j x ∈ I'.interior M') (hγ : ∀ x, j x ∈ γ' ↔ x ∈ γ) : GraphClasper o' γ' where
  numLeaves := G.numLeaves
  numDiskLeaves := G.numDiskLeaves
  numNodes := G.numNodes
  numEdges := G.numEdges
  leaf l := j '' G.leaf l
  diskLeaf d := j '' G.diskLeaf d
  node v := j '' G.node v
  edge e := j '' G.edge e
  exists_atlas' := by
    obtain ⟨ends, twist, χ, h⟩ := G.exists_atlas'
    exact ⟨ends, twist, fun c => j ∘ χ c, h.map hj hinj hor hint hγ⟩

variable (G : GraphClasper o γ) {j : M → M'} (hj : ContMDiff I I' ∞ j)
  (hinj : Function.Injective j) (hor : o.Preserves o' j) (hint : ∀ x, j x ∈ I'.interior M')
  (hγ : ∀ x, j x ∈ γ' ↔ x ∈ γ)

/-- The image of a graph clasper has as many leaves. -/
@[simp] theorem numLeaves_map : (G.map o' γ' j hj hinj hor hint hγ).numLeaves = G.numLeaves :=
  rfl

/-- The image of a graph clasper has as many disk-leaves. -/
@[simp] theorem numDiskLeaves_map :
    (G.map o' γ' j hj hinj hor hint hγ).numDiskLeaves = G.numDiskLeaves := rfl

/-- The image of a graph clasper has as many nodes. -/
@[simp] theorem numNodes_map : (G.map o' γ' j hj hinj hor hint hγ).numNodes = G.numNodes := rfl

/-- The image of a graph clasper has as many edges. -/
@[simp] theorem numEdges_map : (G.map o' γ' j hj hinj hor hint hγ).numEdges = G.numEdges := rfl

/-- The surface of the image of a graph clasper is the image of its surface. -/
theorem carrier_map : (G.map o' γ' j hj hinj hor hint hγ).carrier = j '' G.carrier := by
  simp only [carrier, image_union, image_iUnion]
  rfl

/-- The image of a system of solid tori of a graph clasper under a map `j` as in
`GraphClasper.map` is a system of solid tori of the image of the clasper, in the image of the
neighbourhood. -/
theorem IsSurgeryTube.map {G : GraphClasper o γ} {N : Set M}
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → M} (h : G.IsSurgeryTube N κ) :
    (G.map o' γ' j hj hinj hor hint hγ).IsSurgeryTube (j '' N) (fun x => j ∘ κ x) := by
  obtain ⟨ends, twist, χ, hχ, hN, hκ⟩ := h
  refine ⟨ends, twist, fun c => j ∘ χ c, hχ.map hj hinj hor hint hγ, ?_, fun x t w hw => ?_⟩
  · rw [hN, image_iUnion]
    exact iUnion_congr fun c => (image_comp j (χ c) _).symm
  · exact congrArg j (hκ x t w hw)

/-- The cores of a system of solid tori of a graph clasper form a compact set. -/
theorem IsSurgeryTube.isCompact_tubeCores {G : GraphClasper o γ} {N : Set M}
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → M} (h : G.IsSurgeryTube N κ) :
    IsCompact (tubeCores κ) := by
  obtain ⟨ends, twist, χ, hχ, -, hκ⟩ := h
  unfold tubeCores
  refine isCompact_iUnion fun y => ?_
  obtain ⟨x, rfl⟩ := ends.surjective y
  have hper : Function.Periodic (fun t : ℝ => κ (ends x) (t, 0)) (2 * Real.pi) := fun t => by
    simp only [hκ x _ 0 (by simp), stdTube_add_two_pi]
  have himg := hper.image_Icc Real.two_pi_pos 0
  rw [← himg]
  refine isCompact_Icc.image_of_continuousOn ?_
  have heq : (fun t : ℝ => κ (ends x) (t, 0)) = χ (endConstituent x) ∘
      fun t : ℝ => slotRot (endSlot x) (stdTube (t, 0)) := funext fun t => hκ x t 0 (by simp)
  rw [heq]
  have hc : Continuous fun t : ℝ => slotRot (endSlot x) (stdTube (t, 0)) :=
    ((contDiff_slotRot _).continuous.comp contDiff_stdTube.continuous).comp
      (continuous_id.prodMk continuous_const)
  exact ((hχ.1 _).continuousOn.comp hc.continuousOn fun t _ =>
    slotRot_stdTube_mem_chartDomain_of_norm_le_two x t (by simp)).mono (subset_univ _)

omit [TopologicalSpace M] [TopologicalSpace M'] in
/-- The cores of the images of a family of solid tori are the images of the cores. -/
theorem tubeCores_comp {ι : Type*} (κ : ι → ℝ × ℂ → M) (j : M → M') :
    tubeCores (fun x => j ∘ κ x) = j '' tubeCores κ := by
  simp only [tubeCores, image_iUnion]
  exact iUnion_congr fun x => range_comp j _

end GraphClasper

end Map

section Exchange

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- The map `f : M → M` and the solid tori `ν x` realise inside the oriented manifold `(M, o)`
the surgery along the solid tori `κ x`: the manifold itself, with `f` and the `ν x`, is the
manifold reglued along the solid tori in the sense of `Clasper.IsTubeRegluing`.  So on the complement of the
cores of the `κ x` the map `f` is smooth, injective and orientation preserving; the maps `ν x`
are smooth, orientation preserving and jointly injective, up to the period of the angle, on the
open solid torus `‖v‖ < 1`; their cores are not in the image of `f`, which together with the
new solid tori covers `M`; and `f` carries the punctured solid torus of `κ x` onto that of
`ν x` with the two angular coordinates exchanged,
`f (κ x (t, r e^{iφ})) = ν x (-φ, r e^{it})` for `0 < r < 1`. -/
def IsTubeExchange {ι : Type*} (o : Manifold.Orientation I M) (κ ν : ι → ℝ × ℂ → M)
    (f : M → M) : Prop :=
  IsTubeRegluing o κ o f ν

/-- A map realises surgery on a graph clasper when, for some system of solid tori of the clasper
in the neighbourhood covered by an atlas, it is the identity outside a compact subset of the
neighbourhood and realises the surgery along the solid tori. -/
theorem GraphClasper.isSurgeryMap_iff_exists_isTubeExchange {o : Manifold.Orientation I M}
    {γ : Set M} {G : GraphClasper o γ} {f : M → M} :
    G.IsSurgeryMap f ↔ ∃ (N : Set M) (κ ν : Fin G.numEdges × Bool → ℝ × ℂ → M),
      G.IsSurgeryTube N κ ∧ (∃ K, IsCompact K ∧ K ⊆ N ∧ ∀ p, p ∉ K → f p = p) ∧
        IsTubeExchange o κ ν f :=
  ⟨fun ⟨N, κ, ν, hκ, hK, h⟩ => ⟨N, κ, ν, hκ, hK, h.2⟩,
    fun ⟨N, κ, ν, hκ, hK, h⟩ => ⟨N, κ, ν, hκ, hK, hκ.isFramedTubes, h⟩⟩

end Exchange

section MapSurgery

open Function Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'}
  {M' : Type*} [TopologicalSpace M'] [T2Space M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  {o : Manifold.Orientation 𝓘(ℝ, E) M} {o' : Manifold.Orientation I' M'} {γ : Set M}
  {γ' : Set M'}

omit [T2Space M] in
/-- Transport of a surgery realised inside a manifold.  Let `f` and the solid tori `ν x` realise
inside `M` the surgery along the solid tori `κ x`, whose cores form a closed set, let `f` be the
identity outside a compact set, and let `j : M → M'` be a smooth injective map which preserves
orientation, from a manifold without boundary into a Hausdorff manifold, with or without
boundary.  Then the map of `M'` which is `j ∘ f ∘ j⁻¹` on the image of `j` and the identity
elsewhere, with the solid tori `j ∘ ν x`, realises inside `M'` the surgery along the solid tori
`j ∘ κ x`. -/
theorem IsTubeExchange.map {ι : Type*} {κ ν : ι → ℝ × ℂ → M} {f : M → M}
    (h : IsTubeExchange o κ ν f) (hc : IsClosed (GraphClasper.tubeCores κ)) {K : Set M}
    (hK : IsCompact K) (hfK : ∀ p, p ∉ K → f p = p) {j : M → M'}
    (hj : ContMDiff 𝓘(ℝ, E) I' ∞ j) (hinj : Injective j) (hor : o.Preserves o' j) :
    IsTubeExchange o' (fun x => j ∘ κ x) (fun x => j ∘ ν x) (extend j (j ∘ f) id) := by
  obtain ⟨hsm, hfinj, hfor, hνs, hνo, hνinj, hcore, hcov, hglue⟩ := h
  set f' : M' → M' := extend j (j ∘ f) id
  have hf'j : ∀ q, f' (j q) = j (f q) := fun q => hinj.extend_apply _ _ q
  have hf'out : ∀ y, y ∉ range j → f' y = y := fun y hy => extend_apply' _ _ _ hy
  have hcores : GraphClasper.tubeCores (fun x : ι => j ∘ κ x) = j '' GraphClasper.tubeCores κ :=
    GraphClasper.tubeCores_comp κ j
  have hmemc : ∀ q, j q ∈ (j '' GraphClasper.tubeCores κ)ᶜ ↔ q ∈ (GraphClasper.tubeCores κ)ᶜ :=
    fun q => by simp only [mem_compl_iff, hinj.mem_set_image]
  have hopenc : IsOpen (GraphClasper.tubeCores κ)ᶜ := hc.isOpen_compl
  have hball : IsOpen ((univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1) :=
    isOpen_univ.prod Metric.isOpen_ball
  have hjbij : ∀ q, Bijective (mfderiv 𝓘(ℝ, E) I' j q) := fun q =>
    Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hor q)
  -- `f'` is the identity near every point outside the image of `j`
  have hnear : ∀ y, y ∉ range j → f' =ᶠ[𝓝 y] id := by
    intro y hy
    have hcl : IsClosed (j '' K) := (hK.image hj.continuous).isClosed
    have hyK : y ∈ (j '' K)ᶜ := fun ⟨q, _, hq⟩ => hy ⟨q, hq⟩
    filter_upwards [hcl.isOpen_compl.mem_nhds hyK] with z hz
    by_cases hzr : z ∈ range j
    · obtain ⟨q, rfl⟩ := hzr
      have hq : q ∉ K := fun hq => hz ⟨q, hq, rfl⟩
      rw [hf'j, hfK q hq]
      rfl
    · exact hf'out z hzr
  have hfAt : ∀ q ∈ (GraphClasper.tubeCores κ)ᶜ, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f q :=
    fun q hq => hsm.contMDiffAt (hopenc.mem_nhds hq)
  have hf'At : ∀ y ∈ (j '' GraphClasper.tubeCores κ)ᶜ,
      ContMDiffAt I' I' ∞ f' y := by
    intro y hy
    by_cases hyr : y ∈ range j
    · obtain ⟨q, rfl⟩ := hyr
      have hq := (hmemc q).1 hy
      exact Manifold.contMDiffAt_of_comp_eventuallyEq_of_corners (f := j) (f' := j ∘ f) (by simp) (hj q)
        (hjbij q) ((hj (f q)).comp q (hfAt q hq)) (Eventually.of_forall fun z => hf'j z)
    · exact contMDiffAt_id.congr_of_eventuallyEq (hnear y hyr)
  refine ⟨?_, ?_, ?_, fun x => hj.comp_contMDiffOn (hνs x), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcores]
    exact fun y hy => (hf'At y hy).contMDiffWithinAt
  · rw [hcores]
    intro y hy y' hy' hyy'
    by_cases hyr : y ∈ range j
    · obtain ⟨q, rfl⟩ := hyr
      by_cases hyr' : y' ∈ range j
      · obtain ⟨q', rfl⟩ := hyr'
        rw [hf'j, hf'j] at hyy'
        rw [hfinj ((hmemc q).1 hy) ((hmemc q').1 hy') (hinj hyy')]
      · rw [hf'j, hf'out y' hyr'] at hyy'
        exact absurd ⟨_, hyy'⟩ hyr'
    · by_cases hyr' : y' ∈ range j
      · obtain ⟨q', rfl⟩ := hyr'
        rw [hf'j, hf'out y hyr] at hyy'
        exact absurd ⟨_, hyy'.symm⟩ hyr
      · rwa [hf'out y hyr, hf'out y' hyr'] at hyy'
  · rw [hcores]
    intro y hy
    by_cases hyr : y ∈ range j
    · obtain ⟨q, rfl⟩ := hyr
      have hq := (hmemc q).1 hy
      have d1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) f q := (hfAt q hq).mdifferentiableAt (by simp)
      have d2 : MDifferentiableAt 𝓘(ℝ, E) I' j (f q) := hj.mdifferentiableAt (by simp)
      have d3 : MDifferentiableAt 𝓘(ℝ, E) I' j q := hj.mdifferentiableAt (by simp)
      have p1 : o.PreservesAt o' (j ∘ f) q :=
        Manifold.Orientation.PreservesAt.comp (hor (f q)) (hfor q hq) d2 d1
      have p2 : o.PreservesAt o' (f' ∘ j) q :=
        p1.congr_of_eventuallyEq (Eventually.of_forall fun z => (hf'j z).symm)
      exact Manifold.Orientation.PreservesAt.of_comp_right (hor q) p2
        ((hf'At _ hy).mdifferentiableAt (by simp)) d3
    · exact (Manifold.Orientation.preservesAt_id o' y).congr_of_eventuallyEq (hnear y hyr).symm
  · intro x q hq
    exact Manifold.Orientation.PreservesAt.comp (hor _) (hνo x q hq)
      (hj.mdifferentiableAt (by simp))
      (((hνs x).contMDiffAt (hball.mem_nhds hq)).mdifferentiableAt (by simp))
  · intro x x' q hq q' hq'
    exact ⟨fun hqq' => (hνinj x x' q hq q' hq').1 (hinj hqq'),
      fun hqq' => congrArg j ((hνinj x x' q hq q' hq').2 hqq')⟩
  · rw [hcores]
    rintro x s ⟨y, hy, hys⟩
    by_cases hyr : y ∈ range j
    · obtain ⟨q, rfl⟩ := hyr
      rw [hf'j] at hys
      exact hcore x s ⟨q, (hmemc q).1 hy, hinj hys⟩
    · rw [hf'out y hyr] at hys
      exact hyr ⟨_, hys.symm⟩
  · rw [hcores]
    refine eq_univ_of_forall fun y => ?_
    by_cases hyr : y ∈ range j
    · obtain ⟨q, rfl⟩ := hyr
      have hq : q ∈ f '' (GraphClasper.tubeCores κ)ᶜ ∪
          ⋃ x, ν x '' (univ ×ˢ Metric.ball (0 : ℂ) 1) := by
        rw [hcov]
        exact mem_univ q
      rcases hq with ⟨q', hq', rfl⟩ | hq
      · exact Or.inl ⟨j q', (hmemc q').2 hq', hf'j q'⟩
      · obtain ⟨x, p, hp, rfl⟩ := mem_iUnion.1 hq
        exact Or.inr (mem_iUnion.2 ⟨x, p, hp, rfl⟩)
    · exact Or.inl ⟨y, fun ⟨q, _, hq⟩ => hyr ⟨q, hq⟩, hf'out y hyr⟩
  · intro x t φ r hr
    change f' (j (κ x _)) = j (ν x _)
    rw [hf'j, hglue x t φ r hr]

/-- Transport of a surgery map.  Let `f` realise surgery on the graph clasper `G` inside `M`, and
let `j : M → M'` be a smooth injective map which preserves orientation, as in
`GraphClasper.map`, from a Hausdorff manifold without boundary into a Hausdorff manifold, with
or without boundary.  Then the map of `M'` which is `j ∘ f ∘ j⁻¹` on the image of `j` and the
identity elsewhere realises surgery on the image of `G`: it is the identity outside the image of
the compact set outside which `f` is. -/
theorem GraphClasper.IsSurgeryMap.map {G : GraphClasper o γ} {f : M → M}
    (hf : G.IsSurgeryMap f) {j : M → M'} (hj : ContMDiff 𝓘(ℝ, E) I' ∞ j) (hinj : Injective j)
    (hor : o.Preserves o' j) (hint : ∀ x, j x ∈ I'.interior M')
    (hγ : ∀ x, j x ∈ γ' ↔ x ∈ γ) :
    (G.map o' γ' j hj hinj hor hint hγ).IsSurgeryMap (extend j (j ∘ f) id) := by
  obtain ⟨N, κ, ν, hκ, ⟨K, hK, hKN, hid⟩, h⟩ :=
    GraphClasper.isSurgeryMap_iff_exists_isTubeExchange.1 hf
  refine GraphClasper.isSurgeryMap_iff_exists_isTubeExchange.2 ⟨j '' N, fun x => j ∘ κ x,
    fun x => j ∘ ν x, hκ.map hj hinj hor hint hγ,
    ⟨j '' K, hK.image hj.continuous, Set.image_mono hKN, ?_⟩,
    IsTubeExchange.map h hκ.isCompact_tubeCores.isClosed hK hid hj hinj hor⟩
  intro y hy
  by_cases hyr : y ∈ range j
  · obtain ⟨q, rfl⟩ := hyr
    have hq : q ∉ K := fun hq => hy ⟨q, hq, rfl⟩
    rw [hinj.extend_apply, Function.comp_apply, hid q hq]
  · exact extend_apply' _ _ _ hyr

end MapSurgery

section Sphere

open Metric

/-- The linear coordinates `(t, w) ↦ (t, Re w, Im w)` on the model space `ℝ × ℂ` of the star
charts. -/
def modelToEuclidean : (ℝ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (Manifold3.realComplexBasis.equiv (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (Equiv.refl _)).toContinuousLinearEquiv

/-- The linear coordinates carry the basis `(1, 0)`, `(0, 1)`, `(0, i)` to the standard basis. -/
theorem modelToEuclidean_basis (i : Fin 3) :
    modelToEuclidean (Manifold3.realComplexBasis i) =
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i := by
  simp [modelToEuclidean]

/-- The linear coordinates carry the standard orientation of `ℝ × ℂ` to the standard orientation
of Euclidean space. -/
theorem preserves_modelToEuclidean :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
      (Manifold.Orientation.euclidean 3) modelToEuclidean := by
  intro x
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3)
    Manifold3.finrank_real_prod_complex finrank_euclideanSpace_fin Manifold3.realComplexBasis
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis Manifold3.stdOrientationRealComplex_eq ?_ ?_
  · exact (Module.Basis.orientation_reindex _ _).symm
  · have h : (fun i => mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) modelToEuclidean x
        (Manifold3.realComplexBasis i)) = (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis := by
      funext i
      rw [mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv]
      exact modelToEuclidean_basis i
    have h0 : (0 : ℝ) < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis := by
      rw [Module.Basis.det_self]
      exact one_pos
    exact h ▸ h0

/-- An embedding of the model space `ℝ × ℂ` of the star charts into the 3-sphere: the linear
coordinates `(t, w) ↦ (t, Re w, Im w)` followed by the inverse stereographic projection. -/
def modelToSphere (p : ℝ × ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Knot.stereoInv (modelToEuclidean p)

/-- The embedding of the model space into the 3-sphere is smooth. -/
theorem contMDiff_modelToSphere : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ modelToSphere :=
  Knot.contMDiff_stereoInv.comp modelToEuclidean.contDiff.contMDiff

/-- The embedding of the model space into the 3-sphere is injective. -/
theorem injective_modelToSphere : Function.Injective modelToSphere :=
  Knot.stereoInv_injective.comp modelToEuclidean.injective

/-- The embedding of the model space into the 3-sphere preserves orientation. -/
theorem preserves_modelToSphere :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
      (Manifold.sphereOrientation 3) modelToSphere := fun x =>
  Manifold.Orientation.PreservesAt.comp (Knot.preserves_stereoInv _)
    (preserves_modelToEuclidean x) ((Knot.contMDiff_stereoInv _).mdifferentiableAt (by simp))
    ((modelToEuclidean.contDiff.contMDiff (n := ∞) x).mdifferentiableAt (by simp))

/-- The Y-clasper in the 3-sphere: the image of the flat Y-clasper, a graph clasper for the empty
link with one node, three leaves and three edges. -/
def sphereY : GraphClasper (Manifold.sphereOrientation 3)
    (∅ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
  (flatY ∅ (fun _ _ _ => id) (fun _ _ => id)).map (Manifold.sphereOrientation 3) ∅ modelToSphere
    contMDiff_modelToSphere injective_modelToSphere preserves_modelToSphere
    (fun x => by rw [ModelWithCorners.interior_eq_univ]; exact mem_univ _)
    (fun _ => Iff.rfl)

/-- The Y-clasper in the 3-sphere has one node. -/
@[simp] theorem numNodes_sphereY : sphereY.numNodes = 1 := rfl

/-- The Y-clasper in the 3-sphere has three leaves. -/
@[simp] theorem numLeaves_sphereY : sphereY.numLeaves = 3 := rfl

/-- The Y-clasper in the 3-sphere has no disk-leaves. -/
@[simp] theorem numDiskLeaves_sphereY : sphereY.numDiskLeaves = 0 := rfl

/-- The Y-clasper in the 3-sphere has three edges. -/
@[simp] theorem numEdges_sphereY : sphereY.numEdges = 3 := rfl

/-- The surface of the Y-clasper in the 3-sphere is connected. -/
theorem isConnected_sphereY_carrier : IsConnected sphereY.carrier := by
  rw [sphereY, GraphClasper.carrier_map]
  exact isConnected_flatY_carrier.image _ contMDiff_modelToSphere.continuous.continuousOn

end Sphere

section EmptySurgery

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

namespace TubeSurgery

/-- The link without components. -/
def emptyLink (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [T2Space M] : Knot.Link (𝓡 3) M 0 where
  toFun i := i.elim0
  contMDiff' i := i.elim0
  periodic' i := i.elim0
  mfderiv_ne_zero' i := i.elim0
  injective' i := i.elim0

/-- The tube of the link without components. -/
def emptyTube (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [T2Space M] : Knot.Tube (emptyLink M) where
  toFun i := i.elim0
  contMDiff' i := i.elim0
  periodic' i := i.elim0
  mfderiv_injective' i := i.elim0
  injective' i := i.elim0
  core' i := i.elim0

omit [IsManifold (𝓡 3) ∞ M] in
/-- The complement of a link without components is the whole manifold. -/
theorem complement_eq_top (L : Knot.Link (𝓡 3) M 0) : L.complement = ⊤ := by
  ext x
  simp [Knot.Link.mem_complement]

/-- Surgery along the tube of the link without components, with any coefficients, gives the
oriented manifold back. -/
theorem isOrientedDehnSurgery_emptyTube (oM : Manifold.Orientation (𝓡 3) M) (p q : Fin 0 → ℤ) :
    Manifold3.IsOrientedDehnSurgery oM (emptyTube M) p q oM := by
  refine ⟨inferInstance, fun j => j.elim0, Subtype.val, fun j => j.elim0, fun _ => 0,
    fun _ => 0, ?_, ?_, ?_, fun j => j.elim0, fun j => j.elim0, ?_, fun j => j.elim0,
    fun j => j.elim0⟩
  · exact (emptyLink M).complement.isOpen.isOpenEmbedding_subtypeVal
  · exact contMDiff_subtype_val
  · exact ⟨oM.restrictOpens _, Manifold.Orientation.restrictOpens_preserves oM _,
      Manifold.Orientation.restrictOpens_preserves oM _⟩
  · ext x
    simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
    exact Or.inl ⟨⟨x, by rw [complement_eq_top]; trivial⟩, rfl⟩

end TubeSurgery

omit [T2Space M] in
/-- The graph clasper without constituents has a system of solid tori around its framed link:
the empty system, in the empty neighbourhood. -/
theorem GraphClasper.isSurgeryTube_empty (o : Manifold.Orientation (𝓡 3) M) (γ : Set M) :
    (GraphClasper.empty o γ).IsSurgeryTube ∅ fun x => x.1.elim0 := by
  have h1 : IsEmpty (Fin (GraphClasper.empty o γ).numLeaves ⊕
      Fin (GraphClasper.empty o γ).numDiskLeaves ⊕ Fin (GraphClasper.empty o γ).numNodes × Fin 3) :=
    inferInstanceAs (IsEmpty (Fin 0 ⊕ Fin 0 ⊕ Fin 0 × Fin 3))
  have h2 : IsEmpty (Fin (GraphClasper.empty o γ).numLeaves ⊕
      Fin (GraphClasper.empty o γ).numDiskLeaves ⊕ Fin (GraphClasper.empty o γ).numNodes) :=
    inferInstanceAs (IsEmpty (Fin 0 ⊕ Fin 0 ⊕ Fin 0))
  have h3 : IsEmpty (Fin (GraphClasper.empty o γ).numEdges × Bool) :=
    inferInstanceAs (IsEmpty (Fin 0 × Bool))
  refine ⟨Equiv.equivOfIsEmpty _ _, fun i => i.elim0, fun c => isEmptyElim c, ?_, ?_,
    fun x => isEmptyElim x⟩
  · exact ⟨fun c => isEmptyElim c, fun c => isEmptyElim c, fun l => l.elim0,
      fun d => d.elim0, fun v => v.elim0, fun x => isEmptyElim x, fun c => isEmptyElim c,
      fun l => l.elim0, fun v => v.elim0, fun d => d.elim0⟩
  · ext x
    simp only [Set.mem_empty_iff_false, Set.mem_iUnion, false_iff, not_exists]
    exact fun c => isEmptyElim c

end EmptySurgery

end Clasper
