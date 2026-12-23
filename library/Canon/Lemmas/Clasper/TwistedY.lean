/-
The Y-clasper of the 3-sphere whose three leaves carry one twist.
-/
import Canon.Lemmas.Clasper.AtlasConnected
import Canon.Lemmas.Clasper.TwistedYLeaf
import Canon.Lemmas.Clasper.YSurgery
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed

/-!
# The Y-clasper with twisted leaves

Composing the chart of each leaf with a map of the chart domain into itself which fixes the band
gives a new atlas, of a clasper with other leaves.  For the flat Y-clasper and the twist
`Clasper.leafTwist` this gives a Y-clasper whose three leaves are unknots with framing of
absolute value `1`, unlinked and bounding discs which miss the node; it is carried into the
3-sphere by `Clasper.modelToSphere`.

## Main definitions and results

* `Clasper.leafAdjust`, `Clasper.IsAtlas.precomp_leaves`: the change of the leaves of an atlas.
* `Clasper.twistedY`: the Y-clasper with twisted leaves in the 3-sphere.
* `Clasper.isConnected_twistedY_carrier`: it is connected.
* `Clasper.exists_isSurgeryResult_twistedY`: it has a closed oriented surgery result, obtained
  along the solid tori of its atlas.
-/

open Set Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

/-- The change of coordinates in the chart of each constituent which is `θ` for a leaf and the
identity for the other constituents. -/
def leafAdjust {nl nd nn : ℕ} (θ : ℝ × ℂ → ℝ × ℂ) : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → ℝ × ℂ :=
  Sum.elim (fun _ => θ) fun _ => id

/-- Composing the charts of the leaves with an orientation preserving smooth embedding `θ` of the
chart domain of a leaf into itself which fixes the box around the band gives an atlas, of the
surface with the leaves changed. -/
theorem IsAtlas.precomp_leaves {M : Type*} [TopologicalSpace M] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I 1 M]
    {o : Manifold.Orientation I M} {γ : Set M} {nl nd nn ne : ℕ} {leaf : Fin nl → Set M}
    {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M} {edge : Fin ne → Set M}
    {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
    {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) {θ : ℝ × ℂ → ℝ × ℂ}
    (hmem : MapsTo θ leafDomain leafDomain)
    (hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ θ leafDomain) (hinj : InjOn θ leafDomain)
    (hor : ∀ p ∈ leafDomain, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex) θ p)
    (hfix : ∀ p ∈ stdStrip, θ p = p) :
    IsAtlas o γ (fun l => χ (Sum.inl l) '' (θ '' stdAnnulus)) diskLeaf node edge ends twist
      fun c => χ c ∘ leafAdjust θ c := by
  obtain ⟨h1, h2, -, h4, h5, h6, h7, h8, h9, h10⟩ := h
  have hmaps : ∀ c : Fin nl ⊕ Fin nd ⊕ Fin nn,
      MapsTo (leafAdjust θ c) (chartDomain c) (chartDomain c) := by
    rintro (l | c) p hp
    · exact hmem hp
    · exact hp
  have hinjc : ∀ c : Fin nl ⊕ Fin nd ⊕ Fin nn, InjOn (leafAdjust θ c) (chartDomain c) := by
    rintro (l | c)
    · exact hinj
    · exact injOn_id _
  -- the adjustment fixes the points of the overlaps and of the bands
  have hslot : ∀ x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3, ∀ q ∈ stdStrip,
      leafAdjust θ (endConstituent x) (slotRot (endSlot x) q) = slotRot (endSlot x) q := by
    rintro (l | x) q hq
    · have h0 : slotRot (endSlot (Sum.inl l : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3)) q = q :=
        slotRot_zero q
      rw [h0]
      exact hfix q hq
    · rcases x with d | ⟨v, k⟩ <;> rfl
  have hband : stdBand ⊆ stdStrip := fun p hp =>
    ⟨by rw [hp.1]; norm_num, by linarith [hp.2.1], by linarith [hp.2.2.1],
      hp.2.2.2.trans_lt (by norm_num)⟩
  have hover : stdOverlap ⊆ stdStrip := fun p hp =>
    ⟨hp.1, by linarith [hp.2.1], hp.2.2.1, hp.2.2.2⟩
  refine ⟨?_, ?_, fun l => (image_comp _ _ _).symm, h4, h5, fun x => ?_, ?_, fun l p hp => ?_,
    h9, h10⟩
  · rintro (l | c)
    · exact (h1 _).comp hsm hmem
    · exact h1 _
  · rintro (l | c) p hp
    · refine ⟨(h2 _ _ (hmem hp)).1,
        (h2 _ _ (hmem hp)).2.comp (hor p hp) ?_ ?_⟩
      · exact (((h1 (Sum.inl l)) _ (hmem hp)).contMDiffAt
          ((isOpen_leafDomain).mem_nhds (hmem hp))).mdifferentiableAt (by simp)
      · exact ((hsm p hp).contMDiffAt (isOpen_leafDomain.mem_nhds hp)).mdifferentiableAt
          (by simp)
    · exact h2 _ p hp
  · rw [h6 x]
    show _ = χ (endConstituent x) ∘ leafAdjust θ (endConstituent x) '' _
    rw [image_comp]
    congr 1
    rw [image_image]
    exact image_congr fun q hq => (hslot x q (hband hq)).symm
  · intro c c' p p' hp hp'
    show χ c (leafAdjust θ c p) = χ c' (leafAdjust θ c' p') ↔ _
    rw [h7 c c' _ _ (hmaps c hp) (hmaps c' hp')]
    constructor
    · rintro (⟨rfl, heq⟩ | ⟨x, y, hxy, he, hx, hy, q, hq, hpq, hpq'⟩)
      · exact Or.inl ⟨rfl, hinjc c hp hp' heq⟩
      · refine Or.inr ⟨x, y, hxy, he, hx, hy, q, hq, ?_, ?_⟩
        · subst hx
          refine hinjc _ hp ?_ (hpq.trans (hslot x q (hover hq)).symm)
          rw [← hpq]
          exact hmaps _ hp
        · subst hy
          refine hinjc _ hp' ?_
            (hpq'.trans (hslot y _ (hover (stdOverlap_stdFlip_mem _ hq))).symm)
          rw [← hpq']
          exact hmaps _ hp'
    · rintro (⟨rfl, rfl⟩ | ⟨x, y, hxy, he, hx, hy, q, hq, rfl, rfl⟩)
      · exact Or.inl ⟨rfl, rfl⟩
      · subst hx hy
        exact Or.inr ⟨x, y, hxy, he, rfl, rfl, q, hq, hslot x q (hover hq),
          hslot y _ (hover (stdOverlap_stdFlip_mem _ hq))⟩
  · exact h8 l _ (hmem hp)

/-! ### The clasper -/

/-- The star charts of the Y-clasper with twisted leaves in the model space: those of the flat
Y-clasper, composed with the twist on each leaf. -/
def twistedYChart (c : Fin 3 ⊕ Fin 0 ⊕ Fin 1) : ℝ × ℂ → ℝ × ℂ :=
  flatYChart c ∘ leafAdjust leafTwist c

/-- The charts of the Y-clasper with twisted leaves form an atlas in the model space. -/
theorem isAtlas_twistedYChart :
    IsAtlas (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      (∅ : Set (ℝ × ℂ))
      (fun k : Fin 3 => flatYChart (Sum.inl k) '' (leafTwist '' stdAnnulus))
      (fun d : Fin 0 => d.elim0) (fun _ : Fin 1 => stdDisc)
      (fun k : Fin 3 => slotRot k '' stdBand) flatYEnds (fun _ => false) twistedYChart :=
  (isAtlas_flatY ∅ (fun _ _ _ => id) fun _ _ => id).precomp_leaves
    (fun _ hp => (leafTwist_mem hp).1) contMDiffOn_leafTwist injOn_leafTwist
    (fun _ hp => preservesAt_leafTwist hp) fun _ hp => leafTwist_of_mem_stdStrip hp

/-- The Y-clasper with twisted leaves in the 3-sphere, a graph clasper for the empty link: a
node, three straight edges and three leaves which are unknots with a framing of absolute value
`1`. -/
def twistedY : GraphClasper (Manifold.sphereOrientation 3)
    (∅ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
  ({ numLeaves := 3
     numDiskLeaves := 0
     numNodes := 1
     numEdges := 3
     leaf := fun k => flatYChart (Sum.inl k) '' (leafTwist '' stdAnnulus)
     diskLeaf := fun d => d.elim0
     node := fun _ => stdDisc
     edge := fun k => slotRot k '' stdBand
     exists_atlas' := ⟨flatYEnds, fun _ => false, twistedYChart, isAtlas_twistedYChart⟩ } :
    GraphClasper (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      (∅ : Set (ℝ × ℂ))).map (Manifold.sphereOrientation 3) ∅ modelToSphere
    contMDiff_modelToSphere injective_modelToSphere preserves_modelToSphere
    (fun x => by rw [ModelWithCorners.interior_eq_univ]; exact mem_univ _) (fun _ => Iff.rfl)

/-- The Y-clasper with twisted leaves has one node. -/
@[simp] theorem twistedY_numNodes : twistedY.numNodes = 1 := rfl

/-- The Y-clasper with twisted leaves has no disk-leaf. -/
@[simp] theorem twistedY_numDiskLeaves : twistedY.numDiskLeaves = 0 := rfl

/-- The atlas of the Y-clasper with twisted leaves in the 3-sphere. -/
theorem isAtlas_twistedY :
    IsAtlas (Manifold.sphereOrientation 3) (∅ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      twistedY.leaf twistedY.diskLeaf twistedY.node twistedY.edge flatYEnds (fun _ => false)
      (fun c => modelToSphere ∘ twistedYChart c) :=
  isAtlas_twistedYChart.map contMDiff_modelToSphere injective_modelToSphere
    preserves_modelToSphere
    (fun x => by rw [ModelWithCorners.interior_eq_univ]; exact mem_univ _) (fun _ => Iff.rfl)

/-- The surface of the Y-clasper with twisted leaves is connected: each twisted leaf is connected
and contains the end of its band, as the leaf of the flat Y-clasper does. -/
theorem isConnected_twistedY_carrier : IsConnected twistedY.carrier := by
  have hc : ∀ c, IsJoined flatYEnds (Sum.inr (Sum.inr 0)) c := by decide
  refine ⟨⟨modelToSphere (0, 0), Or.inl (Or.inr (mem_iUnion.2 ⟨(0 : Fin 1), (0, 0),
    show ((0 : ℝ), (0 : ℂ)) ∈ stdDisc from ⟨rfl, by norm_num, fun k => by simp⟩, rfl⟩))⟩, ?_⟩
  exact isAtlas_twistedY.isPreconnected_carrier _ fun c => Relation.ReflTransGen.single (hc c)

/-- The Y-clasper with twisted leaves has no basic component. -/
theorem isAllowable_twistedY : twistedY.IsAllowable :=
  (GraphClasper.isAllowable_iff_of_isConnected isConnected_twistedY_carrier).2
    ⟨rfl, Nat.one_pos⟩

/-- The Y-clasper with twisted leaves has a closed oriented surgery result: a manifold obtained
from the 3-sphere by surgery along the tube of the six solid tori of its atlas, framed by the
parallels. -/
theorem exists_isSurgeryResult_twistedY :
    ∃ (N : BordismB.ClosedOrientedManifold 3) (c : ℕ) (e : Fin c ≃ Fin 3 × Bool)
      (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) c) (T : Knot.Tube L),
      (∀ j, T j = placeTube (fun a => modelToSphere ∘ twistedYChart a) discCompress
        (flatYEnds.symm (e j))) ∧
      Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => 0) (fun _ => 1)
        N.orientation ∧
      twistedY.IsSurgeryResult N.orientation := by
  obtain ⟨c, e, L, T, hT, hTo⟩ := isAtlas_twistedY.exists_tube isDiscCompression_discCompress
  obtain ⟨N, hN⟩ := Manifold3.exists_closed_isOrientedDehnSurgery
    ({ carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
       orientation := Manifold.sphereOrientation 3 } : BordismB.ClosedOrientedManifold 3) T hTo
    (p := fun _ => 0) (q := fun _ => 1) fun _ => isCoprime_zero_left.2 isUnit_one
  refine ⟨N, c, e, L, T, hT, hN, ⋃ a, (modelToSphere ∘ twistedYChart a) '' chartDomain a,
    fun y => placeTube (fun a => modelToSphere ∘ twistedYChart a) discCompress
      (flatYEnds.symm y),
    ⟨flatYEnds, fun _ => false, _, isAtlas_twistedY, rfl, fun x t w hw => ?_⟩,
    c, e, L, T, hT, hN⟩
  exact (congrArg (fun z => placeTube (fun a => modelToSphere ∘ twistedYChart a) discCompress z
    (t, w)) (flatYEnds.symm_apply_apply x)).trans
      (placeTube_of_norm_le_one _ isDiscCompression_discCompress x t hw)

end Clasper
