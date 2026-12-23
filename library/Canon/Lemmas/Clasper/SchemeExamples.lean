/-
Graph claspers for the empty link in `ℝ × ℂ` that serve as members of schemes.
-/
import Canon.Lemmas.Clasper.EdgeTree
import Canon.Lemmas.Clasper.LeafEdge
import Canon.Lemmas.Clasper.GraphTransport

/-!
# Claspers for the empty link, and a translate

* `Clasper.freeEdgeTree`: the edge between two disk-leaves, as a graph clasper for the empty
  link; it is connected and strict.
* `Clasper.freeLeafEdge`: the edge from a leaf to a disk-leaf, as a graph clasper for the empty
  link; it is connected and admissible and has a leaf.  It shares the standard band with
  `Clasper.freeEdgeTree`.
* `Clasper.shiftedEdgeTree`: the translate of `Clasper.freeEdgeTree` by `20` in the plane; it
  is connected and strict, and disjoint from `Clasper.freeEdgeTree`, and the union of the two
  surfaces is not connected.
* `Clasper.stdTree_isSimple`: the strict tree clasper of degree one for two lines is simple.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Clasper

/-- The edge between two disk-leaves, as a graph clasper for the empty link in `ℝ × ℂ`. -/
def freeEdgeTree : GraphClasper stdOr (∅ : Set (ℝ × ℂ)) :=
  edgeTree ∅ fun _ => ⟨∅, by simp, by simp⟩

/-- The surface of `freeEdgeTree`. -/
theorem freeEdgeTree_carrier :
    freeEdgeTree.carrier = stdDisc ∪ stdFlip false '' stdDisc ∪ stdBand :=
  edgeTree_carrier _ _

/-- The surface of `freeEdgeTree` is connected. -/
theorem isConnected_freeEdgeTree_carrier : IsConnected freeEdgeTree.carrier :=
  isConnected_edgeTree_carrier _ _

/-- `freeEdgeTree` is strict. -/
theorem isStrict_freeEdgeTree : freeEdgeTree.IsStrict := isStrict_edgeTree _ _

/-- The edge from a leaf to a disk-leaf, as a graph clasper for the empty link in `ℝ × ℂ`. -/
def freeLeafEdge : GraphClasper stdOr (∅ : Set (ℝ × ℂ)) :=
  leafEdge ∅ (fun _ _ h => h) ⟨∅, by simp, by simp⟩

/-- The surface of `freeLeafEdge`. -/
theorem freeLeafEdge_carrier :
    freeLeafEdge.carrier = stdAnnulus ∪ stdFlip false '' stdDisc ∪ stdBand :=
  leafEdge_carrier

/-- The surface of `freeLeafEdge` is connected. -/
theorem isConnected_freeLeafEdge_carrier : IsConnected freeLeafEdge.carrier :=
  isConnected_leafEdge_carrier

/-- `freeLeafEdge` is admissible. -/
theorem isAdmissible_freeLeafEdge : freeLeafEdge.IsAdmissible := isAdmissible_leafEdge

/-- `freeLeafEdge` has one leaf. -/
theorem numLeaves_freeLeafEdge : freeLeafEdge.numLeaves = 1 := rfl

/-- `freeEdgeTree` and `freeLeafEdge` are different claspers: only the second has a leaf. -/
theorem freeEdgeTree_ne_freeLeafEdge : freeEdgeTree ≠ freeLeafEdge := fun h => by
  have h' : freeEdgeTree.numLeaves = freeLeafEdge.numLeaves := congrArg _ h
  exact absurd h' (by show (0 : ℕ) ≠ 1; decide)

/-- `freeEdgeTree` and `freeLeafEdge` share a point of the standard band. -/
theorem not_disjoint_freeEdgeTree_freeLeafEdge :
    ¬ Disjoint freeEdgeTree.carrier freeLeafEdge.carrier := fun h => by
  have hx : ((0 : ℝ), (2 : ℂ)) ∈ freeEdgeTree.carrier := by
    rw [freeEdgeTree_carrier]
    exact Or.inr two_mem_stdBand
  have hy : ((0 : ℝ), (2 : ℂ)) ∈ freeLeafEdge.carrier := by
    rw [freeLeafEdge_carrier]
    exact Or.inr two_mem_stdBand
  exact Set.disjoint_left.1 h hx hy

/-- The translation of `ℝ × ℂ` by `20` in the plane. -/
def planeShift (p : ℝ × ℂ) : ℝ × ℂ := (p.1, p.2 + 20)

/-- The translation is smooth. -/
theorem contMDiff_planeShift : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ planeShift :=
  (contDiff_fst.prodMk (contDiff_snd.add contDiff_const)).contMDiff

/-- The translation is injective. -/
theorem injective_planeShift : Function.Injective planeShift := fun p q h => by
  have h1 : (planeShift p).1 = (planeShift q).1 := congrArg Prod.fst h
  have h2 : (planeShift p).2 = (planeShift q).2 := congrArg Prod.snd h
  exact Prod.ext h1 (add_right_cancel (b := (20 : ℂ)) h2)

/-- The translation preserves the standard orientation of `ℝ × ℂ`. -/
theorem preserves_planeShift : stdOr.Preserves stdOr planeShift := fun z => by
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  have h : planeShift = fun p : ℝ × ℂ => p + ((0 : ℝ), (20 : ℂ)) := by
    funext p
    exact Prod.ext (add_zero _).symm rfl
  rw [h, fderiv_add_const, fderiv_fun_id]
  have : ((ContinuousLinearMap.id ℝ (ℝ × ℂ) : ℝ × ℂ →L[ℝ] ℝ × ℂ) : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ) =
      LinearMap.id := rfl
  rw [ContinuousLinearMap.det, this, LinearMap.det_id]
  exact one_pos

/-- The translate of `freeEdgeTree` by `20` in the plane, a graph clasper for the empty link. -/
def shiftedEdgeTree : GraphClasper stdOr (∅ : Set (ℝ × ℂ)) :=
  freeEdgeTree.map stdOr ∅ planeShift contMDiff_planeShift injective_planeShift
    preserves_planeShift
    (fun x => by rw [ModelWithCorners.interior_eq_univ]; exact mem_univ _) fun _ => Iff.rfl

/-- The surface of the translate is the translate of the surface. -/
theorem shiftedEdgeTree_carrier : shiftedEdgeTree.carrier = planeShift '' freeEdgeTree.carrier :=
  GraphClasper.carrier_map _ _ _ _ _ _

/-- The surface of the translate is connected. -/
theorem isConnected_shiftedEdgeTree_carrier : IsConnected shiftedEdgeTree.carrier := by
  rw [shiftedEdgeTree_carrier]
  exact isConnected_freeEdgeTree_carrier.image _ contMDiff_planeShift.continuous.continuousOn

/-- The translate is strict: its surface is connected and contains a disk-leaf, and it has no
leaf. -/
theorem isStrict_shiftedEdgeTree : shiftedEdgeTree.IsStrict := by
  refine ⟨fun x hx => ⟨(0 : Fin 2), ?_⟩, rfl⟩
  rw [isConnected_shiftedEdgeTree_carrier.isPreconnected.connectedComponentIn hx]
  exact fun p hp => Or.inl (Or.inl (Or.inr (Set.mem_iUnion.2 ⟨_, hp⟩)))

/-- The surface of `freeEdgeTree` lies over the strip `-3 ≤ Re ζ ≤ 9`. -/
theorem re_mem_of_mem_freeEdgeTree_carrier {p : ℝ × ℂ} (hp : p ∈ freeEdgeTree.carrier) :
    -3 ≤ p.2.re ∧ p.2.re ≤ 9 := by
  rw [freeEdgeTree_carrier] at hp
  have key : ∀ q ∈ stdDisc, |q.2.re| ≤ 29 / 10 := fun q hq =>
    (Complex.abs_re_le_norm q.2).trans hq.2.1
  rcases hp with (hp | ⟨q, hq, rfl⟩) | hp
  · have := abs_le.1 (key p hp)
    constructor <;> linarith [this.1, this.2]
  · have := abs_le.1 (key q hq)
    rw [stdFlip_false]
    simp only [Complex.sub_re]
    norm_num
    constructor <;> linarith [this.1, this.2]
  · exact ⟨by linarith [hp.2.1], by linarith [hp.2.2.1]⟩

/-- The surface of the translate lies over the strip `17 ≤ Re ζ ≤ 29`. -/
theorem re_mem_of_mem_shiftedEdgeTree_carrier {p : ℝ × ℂ} (hp : p ∈ shiftedEdgeTree.carrier) :
    17 ≤ p.2.re ∧ p.2.re ≤ 29 := by
  rw [shiftedEdgeTree_carrier] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  have h := re_mem_of_mem_freeEdgeTree_carrier hq
  have h3 : (planeShift q).2.re = q.2.re + 20 := by simp [planeShift]
  constructor <;> linarith [h.1, h.2]

/-- `freeEdgeTree` and its translate are disjoint. -/
theorem disjoint_freeEdgeTree_shiftedEdgeTree :
    Disjoint freeEdgeTree.carrier shiftedEdgeTree.carrier :=
  Set.disjoint_left.2 fun _ hp hq => by
    linarith [(re_mem_of_mem_freeEdgeTree_carrier hp).2,
      (re_mem_of_mem_shiftedEdgeTree_carrier hq).1]

/-- The union of the surfaces of `freeEdgeTree` and of its translate is not connected: no point
of it lies over `Re ζ = 10`. -/
theorem not_isConnected_freeEdgeTree_union_shiftedEdgeTree :
    ¬ IsConnected (freeEdgeTree.carrier ∪ shiftedEdgeTree.carrier) := fun h => by
  have hf : Continuous fun p : ℝ × ℂ => p.2.re := Complex.continuous_re.comp continuous_snd
  have himg := h.isPreconnected.image _ hf.continuousOn
  have h0 : ((0 : ℝ), (0 : ℂ)) ∈ freeEdgeTree.carrier := by
    rw [freeEdgeTree_carrier]
    exact Or.inl (Or.inl zero_mem_stdDisc)
  have h20 : planeShift ((0 : ℝ), (0 : ℂ)) ∈ shiftedEdgeTree.carrier := by
    rw [shiftedEdgeTree_carrier]
    exact Set.mem_image_of_mem _ h0
  have m0 : (0 : ℝ) ∈ (fun p : ℝ × ℂ => p.2.re) '' (freeEdgeTree.carrier ∪
      shiftedEdgeTree.carrier) := ⟨_, Or.inl h0, by simp⟩
  have m20 : (20 : ℝ) ∈ (fun p : ℝ × ℂ => p.2.re) '' (freeEdgeTree.carrier ∪
      shiftedEdgeTree.carrier) := ⟨_, Or.inr h20, by simp [planeShift]⟩
  obtain ⟨p, hp, hp10⟩ := himg.Icc_subset m0 m20 (show (10 : ℝ) ∈ Set.Icc 0 20 by
    constructor <;> norm_num)
  have hp10' : p.2.re = 10 := hp10
  rcases hp with hp | hp
  · linarith [(re_mem_of_mem_freeEdgeTree_carrier hp).2]
  · linarith [(re_mem_of_mem_shiftedEdgeTree_carrier hp).1]

/-- The strict tree clasper of degree one for two lines, two disk-leaves joined by an edge, is
simple: each disk-leaf meets one of the lines once. -/
theorem stdTree_isSimple : stdTree.IsSimple := by
  have h0 : ∀ p ∈ diskLeafDomain, p ∈ stdLines ↔ p.2 = 0 := by
    intro p hp
    refine ⟨fun h => h.resolve_right fun h' => ?_, fun h => Or.inl h⟩
    rcases hp with hp | hp
    · have : ‖p.2‖ < 3 := hp.2
      rw [h'] at this
      norm_num at this
    · have : p.2.re < 7 / 2 := hp.2.2.1
      rw [h'] at this
      norm_num at this
  have h1 : ∀ p ∈ diskLeafDomain, stdFlip false p ∈ stdLines ↔ p.2 = 0 := by
    intro p hp
    rw [stdFlip_false]
    constructor
    · rintro (h | h)
      · exfalso
        have h' : p.2 = 26 / 5 := by
          have : (26 / 5 : ℂ) - p.2 = 0 := h
          linear_combination -this
        rcases hp with hp | hp
        · have : ‖p.2‖ < 3 := hp.2
          rw [h'] at this
          norm_num at this
        · have : p.2.re < 7 / 2 := hp.2.2.1
          rw [h'] at this
          norm_num at this
      · have : (26 / 5 : ℂ) - p.2 = 26 / 5 := h
        linear_combination -this
    · intro h
      exact Or.inr (by show (26 / 5 : ℂ) - p.2 = 26 / 5; rw [h, sub_zero])
  exact isSimple_edgeTree h0 h1

end Clasper

end
