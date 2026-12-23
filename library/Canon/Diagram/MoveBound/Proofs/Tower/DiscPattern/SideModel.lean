/-
A small model of one piece of a cut space.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.CutManifold
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.EndClassCount
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.RelabelledClasses
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.SideBand
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.ChartFibre
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.BandTarget
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.ClassNumbers
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.CutModel
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.RelabelledSides
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.TargetLinks
import Canon.Lemmas.LowDimensionalTopology.Tower.SideNumerals
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.BaseModelExists
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.ComponentList
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.FlatClasses
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.FlatEuler
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.PartModel

/-!
# A small model of one piece of a cut space

One piece of the space cut along numbers is the image of a list of tetrahedra as many as a tower
of height three in the tetrahedra and the counts of the classes of band ends, under a map one to
one whose pieces are that times a power of the numbers.  The band's edge in the piece is made of
faces of the list, and for numbers carrying a two-sided pattern so is each of its sides, whatever
the order of the corners.

## Main results

* `LowDimensionalTopology.Tower.exists_componentModel`: the model of a piece.
* `LowDimensionalTopology.Tower.exists_sideModel`: the model with a side as faces.

This file contains auxiliary lemmas only.
-/

open Set Function Topology
open Canon Manifold3 AbstractSimplicialComplex NormalSurface NormalSurfaces NormalSurfaces.Haken
open NormalSurfaces.Retriangulate NormalSurfaces.Knottedness NormalSurfaces.Haken.Hierarchy
open NormalSurfaces.Knottedness.PatternedComplex
open Diagram

noncomputable section

namespace LowDimensionalTopology.Tower

section

variable {d : ℕ × List (List ℕ)} {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
  {x : Fin (tetraList d).length × Fin 10 → ℕ} {w c : ℕ}

/-- A simplex of the chains has a label whose centre is off the band: the faces of the ends below
one another are of three kinds. -/
theorem exists_centreOf_notMem_band
    (hl : IsCellListing positionSides positionPoint
      (fun p : Σ t, Position x t => placeMap V p.1) (cutCells d (coordinateList x))
      (keyPoint (d.1 + 1)) fun _ => sideCode)
    (hx : IsLabelledNumbers V x) (hd : IsTetrahedronList (cutChains d x)) {m : List ℕ}
    (hm : m ∈ (cutChains d x).2) :
    ∃ i : Fin ((cutChains d x).1 + 1), (i : ℕ) ∈ m ∧ centreOf (IsCellListing.labelFace
      (cutCells d (coordinateList x)) (keyPoint (d.1 + 1)) i) ∉
        placedBand V x {r | |r| ≤ 1 / 4} := by
  obtain ⟨hlen4, hnd, -⟩ := hd m hm
  obtain ⟨_, hfaces, hnest⟩ := exists_cell_of_member hl hm
  by_contra! g
  choose a ha hface using fun i : Fin 4 => hfaces (m[(i : ℕ)]'(hlen4.symm ▸ i.isLt))
    (List.getElem_mem _)
  choose k hk using fun i => exists_mem_endFaces hx ⟨_, ⟨_, hface i⟩⟩
    (g (a i) (ha i ▸ List.getElem_mem _))
  obtain ⟨i, j, hij, hkk⟩ := Fintype.exists_ne_map_eq_of_card_lt k (by simp)
  refine hij (Fin.ext (hnd.getElem_inj_iff.1 ((ha i).symm.trans (Eq.trans ?_ (ha j)))))
  refine congrArg Fin.val (hl.labelFace_spec.1 ?_)
  rcases hnest (a i) (a j) (ha i ▸ List.getElem_mem _) (ha j ▸ List.getElem_mem _) with h | h
  exacts [(eq_of_endFaces_subset hx (hk i) (hk j) h).2 hkk,
    ((eq_of_endFaces_subset hx (hk j) (hk i) h).2 hkk.symm).symm]

/-- **A small model of one piece of a cut space.** -/
theorem exists_componentModel (hd : IsTetrahedronList d)
    (hman : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d))
    (hV : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b)
    (hx : IsLabelledNumbers V x) (hw : ∀ t, ∑ k : Fin 10, x (t, k) ≤ w)
    (hc : ∀ C : EndClass V x,
      ({E ∈ endFaces V x 1 | ∃ D : endFaces V x 2, Quotient.mk _ D = C ∧ E ⊆ D.1}.ncard -
        ({E ∈ endFaces V x 0 | ∃ D : endFaces V x 2, Quotient.mk _ D = C ∧ E ⊆ D.1}.ncard : ℤ) -
        {D : endFaces V x 2 | Quotient.mk _ D = C}.ncard).natAbs ≤ c + 2)
    {z₀ : Fin (d.1 + 1) → ℝ} (hz₀ : z₀ ∈ cutComplement V x) :
    let T := iteratedExp 3 ((tetraList d).length + d.1 + c + 10)
    let Z := connectedComponentIn (cutComplement V x) z₀
    ∃ (d₂ : ℕ × List (List ℕ)) (g : (Fin (d₂.1 + 1) → ℝ) → Fin (d.1 + 1) → ℝ)
      (g' : (Fin (d.1 + 1) → ℝ) → Fin (d₂.1 + 1) → ℝ) (G : Finset (Finset (Fin (d₂.1 + 1)))),
      IsTetrahedronList d₂ ∧ (tetraList d₂).length ≤ T ∧ d₂.1 ≤ T ∧
      HasPiecesOn (T * (w + 2) ^ 70) g (tetrahedraSpace d₂) ∧
      ContinuousOn g (tetrahedraSpace d₂) ∧
      IsPiecewiseAffineOn g' (g '' tetrahedraSpace d₂) ∧ LeftInvOn g' g (tetrahedraSpace d₂) ∧
      g '' tetrahedraSpace d₂ = Z ∧ (∀ f ∈ G, f.card ≤ 3) ∧
      ⋃ f ∈ G, closedFace f =
        tetrahedraSpace d₂ ∩ g ⁻¹' placedBand V x {r | |r| ≤ 1 / 4} := by
  classical
  intro T Z
  have htwo := isTriangleAtMostTwo_of_manifold hd hV hman
  have hlink := isEdgeLinked_of_manifold hd hV hman
  have hl := IsLabelledNumbers.isCellListing (x := x) hV
  obtain ⟨φ, L, q, hcentre, hd', -, -, hφ, -, hsupp, -, -, -, -, -, -, hqband⟩ :=
    exists_chainList_retriangulation hV hx hw
  set P := baseLabels hl hx htwo
  have hpart := isPartOf_baseLabels hl hx htwo hlink
  have hP : P.IsSeparatedPart (cutChains d x).2 := isSeparatedPart_baseLabels hl hx htwo hlink
  -- the piece
  set y₀ := φ.symm ⟨z₀, hz₀⟩
  obtain ⟨m₀, hm₀, hy₀⟩ := mem_tetrahedraSpace_iff.1 y₀.2
  obtain ⟨v₀, hv₀⟩ : ∃ v, (y₀ : Fin ((cutChains d x).1 + 1) → ℝ) v ≠ 0 := by
    by_contra! g
    simpa [g] using hy₀.1.2
  have hmem : ∀ v, (y₀ : Fin ((cutChains d x).1 + 1) → ℝ) v ≠ 0 → (v : ℕ) ∈ m₀ := fun v hv =>
    by_contra fun g => hv (hy₀.2 v (by simp [memberFace, g]))
  set U := Bundle.linkedLabels (cutChains d x).2 v₀
  have hU := Bundle.isSaturated_linkedLabels (cutChains d x).2 v₀
  have hcomp := Bundle.connectedComponentIn_eq_membersIn (U := U) hd' rfl hm₀ (hmem v₀ hv₀)
    (x := (y₀ : Fin ((cutChains d x).1 + 1) → ℝ)) y₀.2 fun v hv =>
      .rel _ _ ⟨m₀, hm₀, hmem v₀ hv₀, hmem v hv⟩
  have hLinj : InjOn L (tetrahedraSpace (cutChains d x)) := fun a ha b hb e =>
    congrArg Subtype.val (φ.injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩)
      (Subtype.ext (by rw [hφ, hφ]; exact e)))
  have hLim : L '' tetrahedraSpace (cutChains d x) = cutComplement V x := Subset.antisymm
    (image_subset_iff.2 fun a ha => by rw [mem_preimage, ← hφ ⟨a, ha⟩]; exact (φ _).2)
    fun z hz => ⟨_, (φ.symm ⟨z, hz⟩).2, by rw [← hφ]; simp⟩
  have : CompactSpace (tetrahedraSpace (cutChains d x)) :=
    compactSpace_tetrahedraSpace
  have hZ : L '' tetrahedraSpace ((cutChains d x).1, Bundle.membersIn (cutChains d x).2 U) = Z := by
    rw [← hcomp, image_connectedComponentIn_of_bijOn (isCompact_iff_compactSpace.2 this)
      L.continuous_of_finiteDimensional.continuousOn hLinj.bijOn_image y₀.2, hLim, ← hφ]
    simp [y₀, Z]
  -- the base over the piece
  have hspec : {φ | ∃ k, P.IsSpecial (cutChains d x).2 k φ}.ncard ≤
      2 ^ 21 * (tetraList d).length ^ 2 :=
    (ncard_special_le hl hx htwo).trans_eq (by rw [Fintype.card_fin])
  have hout : {m | m ∈ (cutChains d x).2 ∧ ∃ j ∈ m, ∀ i ∈ P.range, (i : ℕ) ≠ j}.ncard ≤
      2 ^ 79 * (tetraList d).length :=
    (ncard_outside_le hl hx htwo).trans_eq (by rw [Fintype.card_fin])
  let B₁ := hpart.partSurface hU
  let _ : Fintype {φ // P.IsOver U φ} := Fintype.ofFinite _
  let _ : Fintype B₁.CellPoint := Fintype.ofFinite _
  let _ : DecidableEq B₁.CellPoint := Classical.decEq _
  obtain ⟨s, K, M, hs, hK, hM, -⟩ := Bundle.exists_baseModel (hP.partLabels hU)
    (hpart.special_part_boundary hU fun φ k =>
      exists_across_eq_self_of_special hl hx htwo hlink)
  have hcard : Fintype.card {φ // P.IsOver U φ} ≤ 64 * ((tetraList d).length * w) := by
    rw [← Nat.card_eq_fintype_card]
    exact (Nat.card_le_card_of_injective _ Subtype.val_injective).trans ((card_roomFlag_le hx).trans
      (Nat.mul_le_mul_left _ ((Finset.sum_le_sum fun t _ => hw t).trans_eq (by simp))))
  have hcompcard : Nat.card B₁.Component ≤ 2 ^ 21 * (tetraList d).length ^ 2 + 1 :=
    hP.card_component_part_le.trans (Nat.add_le_add_right hspec 1)
  have hdef : B₁.eulerDefect.toNat ≤ (Nat.card B₁.Component + 2 ^ 21 * (tetraList d).length ^ 2) *
      (c + 2 + 2 ^ 26 * (tetraList d).length + 2) := by
    have := eulerDefect_part_le hx htwo hl hlink hc hU
    rw [Fintype.card_fin] at this
    exact Int.toNat_le.2 (this.trans_eq (by push_cast; ring))
  obtain ⟨hsmall, hpieces⟩ := sideModel_numerals (b := d.1)
    ((hpart.ncard_special_part_le hU).trans hspec) hcompcard hdef hout hcard hs
    (hK.trans (Nat.pow_le_pow_left (le_refl _) _))
  -- the model
  obtain ⟨d₂, g, g', hd₂, hlen, hlab, hgc, hgK, hg', hinv, hgim, hmark⟩ :=
    Bundle.exists_partModel hd' hP hU M hM (A := L) (hLinj.mono fun a ha => by
      obtain ⟨m, hm, ham⟩ := mem_tetrahedraSpace_iff.1 ha
      exact mem_tetrahedraSpace_iff.2 ⟨m, (Bundle.mem_membersIn.1 hm).1, ham⟩)
  have hends : ∀ φ k l,
      L (Pi.single (P.lab φ k l) 1) ∈ placedBand V x {r | |r| ≤ 1 / 4} ↔ l ≠ none := fun φ k l => by
    rw [hcentre, show IsCellListing.labelFace (cutCells d (coordinateList x)) (keyPoint (d.1 + 1))
      (P.lab φ k l) = φ.overFace V k l from φ.labelFace_label hl hx k l]
    exact centreOf_overFace_mem_band_iff hx φ k l
  obtain ⟨G, hG, hGim⟩ := hmark (fun v => L (Pi.single v 1) ∈ placedBand V x {r | |r| ≤ 1 / 4})
    (fun φ k l _ => hends φ k l) fun m hm => by
      simp only [hcentre]
      exact exists_centreOf_notMem_band hl hx hd' (Bundle.mem_membersIn.1 hm).1
  have h4 : 4 * d₂.2.length ≤ T := (Nat.mul_le_mul_left 4 hlen).trans hsmall
  have hlen' : d₂.2.length ≤ T ∧ d₂.1 ≤ T := ⟨by omega, hlab.trans h4⟩
  have hsub₂ : ⋃ f ∈ G, closedFace f ⊆ tetrahedraSpace d₂ := fun u hu => by
    obtain ⟨f, hf, huf⟩ := mem_iUnion₂.1 hu
    obtain ⟨m, hm, hfm⟩ := (hG f hf).2
    exact mem_tetrahedraSpace_iff.2 ⟨m, hm, huf.1, fun i hi => huf.2 i fun hif => hi (by
      simp [memberFace, hfm i hif])⟩
  refine ⟨d₂, g, g', G, hd₂, (length_tetraList_le d₂).trans hlen'.1, hlen'.2,
    hgK.mono hpieces, hgc, hg', hinv, hgim.trans hZ,
    fun f hf => (hG f hf).1, ?_⟩
  have hbandiff : ∀ a ∈ tetrahedraSpace (cutChains d x),
      L a ∈ placedBand V x {r | |r| ≤ 1 / 4} ↔
        ∀ v, a v ≠ 0 → L (Pi.single v 1) ∈ placedBand V x {r | |r| ≤ 1 / 4} := fun a ha => by
    have hp := (hl.tetrahedraSpace_chainList hx.isCellFamily).subset ha
    rw [linearMap_eq_chainPoint hcentre a, chainPoint_mem_band_iff hx hp]
    simp only [hcentre]
  have hincl : tetrahedraSpace ((cutChains d x).1, Bundle.membersIn (cutChains d x).2 U) ⊆
      tetrahedraSpace (cutChains d x) := hcomp ▸ connectedComponentIn_subset _ _
  refine Subset.antisymm (fun u hu => ⟨hsub₂ hu, ?_⟩) ?_
  · obtain ⟨a, ⟨ha, hab⟩, e⟩ := hGim.subset (mem_image_of_mem g hu)
    rw [mem_preimage, ← e, hbandiff a (hincl ha)]
    exact hab
  · rintro u ⟨hu, hub⟩
    obtain ⟨a, ha, e⟩ := hgim.subset (mem_image_of_mem g hu)
    rw [mem_preimage, ← e] at hub
    obtain ⟨u', hu', e'⟩ := hGim.superset ⟨a, ⟨ha, (hbandiff a (hincl ha)).1 hub⟩, e⟩
    rwa [hinv.injOn hu (hsub₂ hu') e'.symm]

/-- **The small model of the piece of a loop on a side.** The side of a coorientation in one piece
of the cut space is faces of a list of tetrahedra as many as a tower in the list and the
complexity of the pattern, mapped onto the piece with pieces a power of the numbers times that. -/
theorem exists_sideModel (hd : IsTetrahedronList d)
    (hman : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d))
    (hemb : ∃ e : tetrahedraSpace d → EuclideanSpace ℝ (Fin 3), IsEmbedding e)
    (hV : ∀ t, ∃ σ : Equiv.Perm (Fin 4), ∀ a, (V t a : ℕ) = cornerLabel (tetraList d) t (σ a))
    {h : IsStageData V} {Q : h.simplicialComplex.Pattern}
    (hx : CarriesPattern x Q) {s : Point Q.count → Bool} (hs : Q.IsCoorientation s)
    (hw : ∀ t, ∑ k : Fin 10, x (t, k) ≤ w) (b : Bool)
    {z₀ : Fin (d.1 + 1) → ℝ} (hz₀ : z₀ ∈ cutComplement V x) :
    let T := iteratedExp 3 ((tetraList d).length + d.1 + Q.complexity + 10)
    let Z := connectedComponentIn (cutComplement V x) z₀
    ∃ (d₂ : ℕ × List (List ℕ)) (g : (Fin (d₂.1 + 1) → ℝ) → Fin (d.1 + 1) → ℝ)
      (g' : (Fin (d.1 + 1) → ℝ) → Fin (d₂.1 + 1) → ℝ) (G : Finset (Finset (Fin (d₂.1 + 1)))),
      IsTetrahedronList d₂ ∧ (tetraList d₂).length ≤ T ∧ d₂.1 ≤ T ∧
      IsOrientableManifold 3 (tetrahedraSpace d₂) ∧ IsConnected (tetrahedraSpace d₂) ∧
      HasPiecesOn (T * (w + 2) ^ 70) g (tetrahedraSpace d₂) ∧
      ContinuousOn g (tetrahedraSpace d₂) ∧
      IsPiecewiseAffineOn g' (g '' tetrahedraSpace d₂) ∧ LeftInvOn g' g (tetrahedraSpace d₂) ∧
      g '' tetrahedraSpace d₂ = Z ∧
      (∀ f ∈ G, f.card ≤ 3) ∧
      g '' (Subtype.val '' scarSet d₂ G) = closedSide (P := Q) x s b ∩ Z := by
  classical
  intro T Z
  -- the corners in increasing order
  obtain ⟨hx', hQ⟩ : ∃ hx', Q = h.numbersPattern hx' := ⟨hx.1, hx.eq_numbersPattern⟩
  subst hQ
  choose σ hσ using hV
  let V₀ : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1) := fun t a => V t ((σ t).symm a)
  have hV₀ : ∀ (t : Fin (tetraList d).length) (b : Fin 4),
      cornerLabel (tetraList d) t b = V₀ t b := fun t b => by simp [V₀, hσ]
  have hlink : IsEdgeLinked V := (isEdgeLinked_of_manifold hd hV₀ hman).perm (ρ := σ)
    fun t a => by simp [V₀]
  obtain ⟨τ, hτ⟩ := h.exists_sideSign_eq hx' hs
  obtain ⟨x₀, ν₀, hx₀, hν₀, -, hsum, hbands, hcutEq, -⟩ :=
    exists_relabelledSides (ρ := fun t => (σ t).symm) (V' := V₀) hx' (fun _ _ => rfl)
      (h.isEdgeSideChoice_of_sideSign hlink hx' (hτ ▸ hs))
  have hband : placedBand V₀ x₀ {r | |r| ≤ 1 / 4} = placedBand V x {r | |r| ≤ 1 / 4} :=
    hbands _ fun r hr => by simpa using hr
  have hrange : ∀ t, range (V₀ t) = range (V t) := fun t => (σ t).symm.surjective.range_comp _
  have hc : ∀ C : EndClass V₀ x₀,
      ((classFaces C 1).ncard - ((classFaces C 0).ncard : ℤ) -
        {D : endFaces V₀ x₀ 2 | Quotient.mk _ D = C}.ncard).natAbs ≤
        (h.numbersPattern hx').complexity + 2 :=
    natAbs_classFaces_le_of_bands hx' hx₀ hrange hcutEq hband fun C =>
      natAbs_endClass_le_complexity h hx' hs hlink hτ C
  obtain ⟨d₂, g, g', G, hd₂, hlen, hlab, hpieces, hgc, hg', hinv, hgim, hcard, hG⟩ :=
    exists_componentModel hd hman hV₀ hx₀ (fun t => (hsum t).trans_le (hw t)) hc
      (hcutEq.symm ▸ hz₀)
  simp only [hcutEq] at hgim
  rw [hband] at hG
  have hZV : Z ⊆ cutComplement V x := connectedComponentIn_subset _ _
  -- the piece is a manifold
  have := compactSpace_tetrahedraSpace (d := d)
  have : Nonempty (tetrahedraSpace d) := by
    obtain ⟨V₁, hV₁, -, -, -, -, hspace⟩ := exists_cornerLabels hd
    obtain rfl : V₁ = V₀ := funext₂ fun t a => Fin.ext ((hV₁ t a).symm.trans (hV₀ t a))
    obtain ⟨t, y, -, hy⟩ := mem_iUnion.1 (hcutEq.symm ▸ hz₀ : z₀ ∈ cutComplement V₀ x₀)
    exact ⟨⟨z₀, hspace.superset (mem_iUnion.2 ⟨t, y, mem_univ _, hy⟩)⟩⟩
  obtain ⟨-, horient, -⟩ :=
    exists_flatStage hd (isOrientableManifold_of_embedding hman hemb) hV₀ hx₀ hν₀
  obtain ⟨e⟩ := IsLabelledNumbers.nonempty_homeomorph_cutList hV₀ hx₀
  rw [hcutEq] at e
  have hM := horient.of_homeomorph e
  have := hM.1.locallyPathConnectedSpace
  have : CompactSpace (tetrahedraSpace d₂) := compactSpace_tetrahedraSpace
  have hopen : IsOpenEmbedding (inclusion hZV) := by
    refine ⟨IsEmbedding.inclusion hZV, ?_⟩
    have : range (inclusion hZV) = connectedComponent (⟨z₀, hz₀⟩ : cutComplement V x) := by
      rw [range_inclusion]
      ext p
      simp [Z, connectedComponentIn_eq_image hz₀]
    rw [this]
    exact isOpen_connectedComponent
  let φ : tetrahedraSpace d₂ ≃ₜ Z := (Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn g _ hinv.injOn)
    ((hgc.domRestrict).subtype_mk fun p => mem_image_of_mem g p.2)).trans
      (Homeomorph.setCongr hgim)
  have : ConnectedSpace Z :=
    isConnected_iff_connectedSpace.1 (isConnected_connectedComponentIn_iff.2 hz₀)
  have : ConnectedSpace (tetrahedraSpace d₂) := φ.symm.surjective.connectedSpace φ.symm.continuous
  -- the faces of the side
  have hmaps : MapsTo g (⋃ f ∈ G, closedFace f)
      (cutComplement V x ∩ placedBand V x {r | |r| ≤ 1 / 4}) := fun u hu => by
    obtain ⟨hu, hub⟩ := hG.subset hu
    exact ⟨hZV (hgim.subset (mem_image_of_mem g hu)), hub⟩
  obtain ⟨G', hG', hside⟩ := exists_faces_of_side hx s b hlink hs G
    (hgc.mono (hG ▸ inter_subset_left)) hmaps
  have hscar : Subtype.val '' scarSet d₂ G' = ⋃ f ∈ G', closedFace f := by
    ext u
    constructor
    · rintro ⟨p, ⟨f, hf, hpf⟩, rfl⟩
      obtain ⟨m, -, hpm⟩ := mem_tetrahedraSpace_iff.1 p.2
      exact mem_biUnion hf ⟨hpm.1, fun i hi => by_contra fun hn => hi (hpf i hn)⟩
    · intro hu
      obtain ⟨f, hf, huf⟩ := mem_iUnion₂.1 hu
      have hsp := (hG.subset (mem_biUnion (hG' hf) huf)).1
      exact ⟨⟨u, hsp⟩, ⟨f, hf, fun i hi => by_contra fun hn => hi (huf.2 i hn)⟩, rfl⟩
  refine ⟨d₂, g, g', G', hd₂, hlen, hlab, (hM.of_isOpenEmbedding hopen).of_homeomorph φ.symm,
    isConnected_iff_connectedSpace.2 ‹_›, hpieces, hgc, hg', hinv, hgim,
    fun f hf => hcard f (hG' hf), ?_⟩
  rw [hscar, hside, hG]
  ext z
  constructor
  · rintro ⟨u, ⟨⟨hu, -⟩, hus⟩, rfl⟩
    exact ⟨hus, hgim.subset (mem_image_of_mem g hu)⟩
  · rintro ⟨hzs, hzZ⟩
    obtain ⟨u, hu, rfl⟩ := hgim.superset hzZ
    exact ⟨u, ⟨⟨hu, ((closedSide_union_eq hx s b).subset (Or.inl hzs)).2⟩, hzs⟩, rfl⟩

end

end LowDimensionalTopology.Tower
