/-
A bounded disc beside a surface into which discs do not retreat.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.BoundaryNull
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.DiscCarry
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.FaceDisc
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.Producer
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.RimDisc
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.RimCircles
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.SideBound
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.SideChoice
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.SideLoop
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.SideModel
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.SpaceTorsion
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.KeptNumbers
import Canon.Lemmas.LowDimensionalTopology.Tower.Compression.Complexity

/-!
# A bounded disc beside a surface

When discs do not retreat into the numbers of a surface, a loop of one side dies in the space cut
along them and not in the side.  In a small model of its component a bounded disc has its rim in
the side, essential there, and the map of the model carries the disc to the cut space.

## Main results

* `LowDimensionalTopology.Tower.plBoundary_inter_isOpen`: the boundary of a relatively open part.
* `LowDimensionalTopology.Tower.exists_bounded_side_disc`: the disc.

This file contains auxiliary lemmas only.
-/

open Set Filter Function Topology Canon Manifold3
open NormalSurface TetrahedralGluing NormalSurfaces NormalSurfaces.Retriangulate
open NormalSurfaces.Knottedness NormalSurfaces.Knottedness.PatternedComplex
open NormalSurfaces.Knottedness.Simplicial (far)
open NormalSurfaces.Haken (isPLManifoldSet_tetrahedraSpace)
open Chartwise Diagram

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The boundary of a relatively open part of a polyhedral manifold. -/
theorem plBoundary_inter_isOpen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    [NeZero n] {X W : Set E} (hW : IsOpen W) :
    plBoundary n (X ∩ W) = plBoundary n X ∩ W := by
  have hid : ∀ s : Set E, IsPiecewiseAffineOn (id : E → E) s := fun s =>
    isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ E) s
  have h₁ : X ∩ W ∩ univ = X ∩ W := inter_univ _
  ext y
  constructor
  · rintro ⟨⟨hyX, hyW⟩, U, f, hf, hyU, h0⟩
    obtain ⟨O, hO, hOe⟩ := hf.transfer (X := X) (W := W) (W' := univ) (g := id) (h := id) hW
      isOpen_univ (hid _) continuousOn_id (by rw [h₁]; exact fun _ h => h)
      (by rw [h₁]; exact fun _ h => h) (fun _ _ => rfl) fun _ _ => rfl
    exact ⟨⟨hyX, O, f ∘ id, hO, (hOe.superset ⟨⟨hyX, hyW⟩, hyU⟩).2, h0⟩, hyW⟩
  · rintro ⟨⟨hyX, U, f, hf, hyU, h0⟩, hyW⟩
    obtain ⟨O, hO, hOe⟩ := hf.transfer (X := X ∩ W) (W := univ) (W' := W) (g := id) (h := id)
      isOpen_univ hW (hid _) continuousOn_id (by rw [h₁]; exact fun _ h => h)
      (by rw [h₁]; exact fun _ h => h) (fun _ _ => rfl) fun _ _ => rfl
    exact ⟨⟨hyX, hyW⟩, O, f ∘ id, hO,
      (hOe.superset ⟨⟨⟨hyX, hyW⟩, mem_univ y⟩, hyU⟩).2, h0⟩

/-- A component of a polyhedral three-manifold is relatively open. -/
theorem exists_isOpen_component {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Set E} (hX : IsPLManifoldSet 3 X) {x : E} (hx : x ∈ X) :
    ∃ W, IsOpen W ∧ connectedComponentIn X x = X ∩ W := by
  have := (isTopologicalManifoldWithBoundary_of_isPLManifoldSet hX).locallyPathConnectedSpace
  obtain ⟨W, hW, he⟩ := isOpen_induced_iff.1 (isOpen_connectedComponent (x := (⟨x, hx⟩ : X)))
  refine ⟨W, hW, ?_⟩
  rw [connectedComponentIn_eq_image hx, ← he, Subtype.image_preimage_coe]

/-- The cut space of labels that are those of the list up to order lies in the space. -/
theorem cutComplement_subset_space_of_perm {d : ℕ × List (List ℕ)} (hd : IsTetrahedronList d)
    {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
    (hV : ∀ t, ∃ σ : Equiv.Perm (Fin 4), ∀ a, (V t a : ℕ) = cornerLabel (tetraList d) t (σ a))
    (x : Fin (tetraList d).length × Fin 10 → ℕ) : cutComplement V x ⊆ tetrahedraSpace d := by
  rw [← iUnion_placeMap_eq_space_of_perm hd hV]
  exact iUnion_mono fun t => by
    rintro _ ⟨y, -, rfl⟩
    exact mem_image_of_mem _ y.2

/-- **A bounded disc beside a surface.**  When discs do not retreat into the numbers of a
two-sided surface in a list in space, an essential disc beside it has boundedly many cells. -/
theorem exists_bounded_side_disc {d : ℕ × List (List ℕ)} (hd : IsTetrahedronList d)
    (hman : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d))
    (hemb : ∃ e : tetrahedraSpace d → EuclideanSpace ℝ (Fin 3), IsEmbedding e)
    {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
    (hV : ∀ t, ∃ σ : Equiv.Perm (Fin 4), ∀ a, (V t a : ℕ) = cornerLabel (tetraList d) t (σ a))
    {h : IsStageData V} {Q : h.simplicialComplex.Pattern}
    {x : Fin (tetraList d).length × Fin 10 → ℕ}
    (hx : CarriesPattern x Q) (hpl : IsPLManifoldSet 3 (cutComplement V x))
    {s : Point Q.count → Bool} (hs : Q.IsCoorientation s)
    (hnot : ¬ DiscsRetreat (tetrahedraSpace d) (placedBand V x {0})) :
    ∃ (b : Bool) (j : (Fin 2 → ℝ) → Fin (d.1 + 1) → ℝ) (m : ℕ)
      (tri : Fin m → Finset (Fin (d.1 + 1) → ℝ)),
      (IsPLDiscIn (cutComplement V x) (sideRegion (P := Q) x s b) j ∨
        IsPiecewiseAffineOn j (plBall 2) ∧ InjOn j (plBall 2) ∧
          j '' plBall 2 ⊆ plBoundary 3 (cutComplement V x)) ∧
      IsEssential (sideRegion (P := Q) x s b)
        (⟨inclusion (sideRegion_subset_closedSide hx.1 hx.2.1 hx.2.2 hpl),
          continuous_inclusion _⟩ : C(sideRegion (P := Q) x s b, closedSide (P := Q) x s b))
        (j '' plSphere 1) ∧
      j '' plBall 2 = ⋃ i, convexHull ℝ (tri i : Set (Fin (d.1 + 1) → ℝ)) ∧
      m ≤ iteratedExp 9 ((tetraList d).length + d.1 + Q.complexity + 10) *
        (Fintype.card (Point Q.count) + 2) ^ 2000 := by
  classical
  obtain ⟨b, hsub, hcut, γ, hess, hnull⟩ := exists_side_loop hd hman hemb hV hx hs hnot
  obtain ⟨d₂, g, g', G, hd₂, hlen, hnum, hX, hconn, hg, hgc, hg', hinv, hgZ, hG, hgG⟩ :=
    exists_sideModel hd hman hemb hV hx hs (w := 10 * Fintype.card (Point Q.count)) (fun t => by
      obtain ⟨hx', hQ⟩ : ∃ hx', Q = h.numbersPattern hx' := ⟨hx.1, hx.eq_numbersPattern⟩
      subst hQ
      exact (sum_le_card_point (h := h) hx' t).trans (Nat.le_mul_of_pos_left _ (by norm_num)))
      b (hcut (γ 1).2)
  set S := cutComplement V x
  set Z := connectedComponentIn S (γ 1 : Fin (d.1 + 1) → ℝ)
  have : ConnectedSpace (tetrahedraSpace d₂) := isConnected_iff_connectedSpace.1 hconn
  have : CompactSpace (tetrahedraSpace d₂) := compactSpace_tetrahedraSpace
  obtain ⟨W, hW, hWZ⟩ : ∃ W, IsOpen W ∧ Z = S ∩ W :=
    exists_isOpen_component hpl (hcut (γ 1).2)
  have hgmem : MapsTo g (tetrahedraSpace d₂) Z := hgZ ▸ mapsTo_image g _
  have hg'mem : MapsTo g' Z (tetrahedraSpace d₂) := fun y hy => by
    obtain ⟨p, hp, rfl⟩ := hgZ.superset hy
    rwa [hinv hp]
  have hgg : ∀ y ∈ Z, g (g' y) = y := fun y hy => by
    obtain ⟨p, hp, rfl⟩ := hgZ.superset hy
    rw [hinv hp]
  have hg'c : ContinuousOn g' Z := hgZ ▸ hg'.1
  -- the boundary
  have hbdZ : g '' plBoundary 3 (tetrahedraSpace d₂) = plBoundary 3 S ∩ W := by
    rw [← plBoundary_inter_isOpen hW, ← hWZ, ← hgZ]
    exact (isPLManifoldSet_image (isPLManifoldSet_tetrahedraSpace hX.1)
      (hg.isPiecewiseAffineOn hgc) hg' hinv).2.symm
  have hside : closedSide (P := Q) x s b ⊆ plBoundary 3 S :=
    closedSide_subset_plBoundary hx.1 hx.2.1 hx.2.2 hpl b
  have hbd : scarSet d₂ G ⊆ manifoldBoundary 3 (tetrahedraSpace d₂) := fun p hp => by
    obtain ⟨hpc, hpZ⟩ := hgG.subset ⟨_, mem_image_of_mem _ hp, rfl⟩
    obtain ⟨q, hq, hqp⟩ := hbdZ.superset ⟨hside hpc, (hWZ.subset hpZ).2⟩
    rw [hinv.injOn hq.1 p.2 hqp, plBoundary_tetrahedraSpace hX.1] at hq
    exact Subtype.val_injective.mem_set_image.1 hq
  -- the open part
  obtain ⟨hclos, hint, k, r, hr, hrd, hrims'⟩ := exists_rim_circles hd hman hV hx hpl hs b
  obtain ⟨U, hU, hUe⟩ := exists_isOpen_sideRegion (s := s) (b := b) hx.1 hx.2.1 hx.2.2
  rw [placedSpace_cutPos hx.1 hx.2.1 hx.2.2] at hUe
  have hIto : ∀ p ∈ faceInterior d₂ G, g p ∈ sideRegion (P := Q) x s b := by
    rintro _ ⟨p, ⟨hp, hnhd⟩, rfl⟩
    obtain ⟨hpc, hpZ⟩ := hgG.subset ⟨_, mem_image_of_mem _ hp, rfl⟩
    refine hint _ hpc ?_
    obtain ⟨O, hO, hOsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hnhd
    obtain ⟨O', hO', hOO⟩ := (mem_nhds_induced _ _ _).1 hO
    have hlim : Tendsto g' (𝓝[Z] g p) (𝓝 (p : Fin (d₂.1 + 1) → ℝ)) := by
      simpa [hinv p.2] using (hg'c (g p) hpZ).tendsto
    have hev : ∀ᶠ z in 𝓝 (g p), z ∈ W ∧ (z ∈ Z → g' z ∈ O') :=
      Filter.Eventually.and (hW.mem_nhds (hWZ.subset hpZ).2)
        (eventually_nhdsWithin_iff.1 (hlim.eventually hO'))
    rw [eventually_nhdsWithin_iff]
    filter_upwards [hev] with z hz hzb
    have hzZ : z ∈ Z := hWZ.superset ⟨hzb.1, hz.1⟩
    obtain ⟨q, hq, hqz⟩ := hbdZ.superset ⟨hzb, hz.1⟩
    rw [plBoundary_tetrahedraSpace hX.1] at hq
    obtain ⟨q, hq, rfl⟩ := hq
    have hqO : q ∈ O := hOO (by
      show (q : Fin (d₂.1 + 1) → ℝ) ∈ O'
      rw [show (q : Fin (d₂.1 + 1) → ℝ) = g' z by rw [← hqz, hinv q.2]]
      exact hz.2 hzZ)
    exact (hgG.subset ⟨_, mem_image_of_mem _ (hOsub ⟨hqO, hq⟩), hqz⟩).1
  have hIfrom : ∀ y ∈ sideRegion (P := Q) x s b ∩ Z, g' y ∈ faceInterior d₂ G := by
    rintro y ⟨hy, hyZ⟩
    obtain ⟨q, hq, hqy⟩ := hgG.superset ⟨hsub hy, hyZ⟩
    obtain ⟨p, hp, rfl⟩ := hq
    refine ⟨p, ⟨hp, ?_⟩, by rw [← hqy, hinv p.2]⟩
    have hyU : g p ∈ U := hqy ▸ (hUe.subset hy).2
    have hev : ∀ᶠ q : tetrahedraSpace d₂ in 𝓝 p, g q ∈ U :=
      (hgc.comp_continuous continuous_subtype_val fun q => q.2).continuousAt.eventually
        (hU.mem_nhds hyU)
    refine (eventually_nhdsWithin_iff).2 (hev.mono fun q hq hqb => ?_)
    have hqS : g q ∈ plBoundary 3 S ∩ W := hbdZ.subset ⟨q,
      (plBoundary_tetrahedraSpace hX.1).superset (mem_image_of_mem _ hqb), rfl⟩
    obtain ⟨q', ⟨q'', hq'', rfl⟩, he⟩ :=
      hgG.superset ⟨hsub (hUe.superset ⟨hqS.1, hq⟩), hgmem q.2⟩
    rwa [← show q'' = q from Subtype.ext (hinv.injOn q''.2 q.2 he)]
  -- the loop in the model
  have hγZ : ∀ z, (γ z : Fin (d.1 + 1) → ℝ) ∈ Z := fun z =>
    (isPreconnected_range (continuous_subtype_val.comp γ.continuous)).subset_connectedComponentIn
      ⟨1, rfl⟩ (range_subset_iff.2 fun z => hcut (γ z).2) ⟨z, rfl⟩
  let γ₂ : C(Circle, faceInterior d₂ G) := ⟨fun z => ⟨g' (γ z), hIfrom _ ⟨(γ z).2, hγZ z⟩⟩,
    (hg'c.comp_continuous (continuous_subtype_val.comp γ.continuous) hγZ).subtype_mk _⟩
  have hess₂ : ¬ ((⟨inclusion faceInterior_subset, continuous_inclusion _⟩ :
      C(faceInterior d₂ G, Subtype.val '' scarSet d₂ G)).comp γ₂).Nullhomotopic := fun hn => by
    refine hess ?_
    let γ' : C(Subtype.val '' scarSet d₂ G, closedSide (P := Q) x s b) :=
      ⟨fun q => ⟨g q, (hgG.subset (mem_image_of_mem g q.2)).1⟩,
        (hgc.comp_continuous continuous_subtype_val fun q => image_val_subset q.2).subtype_mk _⟩
    convert hn.comp_right γ' using 1
    exact ContinuousMap.ext fun z => Subtype.ext (hgg _ (hγZ z)).symm
  have hnull₂ : ((⟨inclusion faceInterior_subset_space, continuous_inclusion _⟩ :
      C(faceInterior d₂ G, tetrahedraSpace d₂)).comp γ₂).Nullhomotopic := by
    obtain ⟨F, hF⟩ := exists_disc_extension_of_nullhomotopic hnull
    let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
    have hmem : ∀ z : Circle, Complex.orthonormalBasisOneI.repr (z : ℂ) ∈ B := fun z =>
      mem_closedBall_zero_iff.2 (by rw [LinearIsometryEquiv.norm_map, Circle.norm_coe])
    have hball : Convex ℝ B := convex_closedBall _ _
    have : PreconnectedSpace B := Subtype.preconnectedSpace hball.isPreconnected
    have : ContractibleSpace B := hball.contractibleSpace ⟨0, by simp [B]⟩
    have hFZ : ∀ q, (F q : Fin (d.1 + 1) → ℝ) ∈ Z := fun q =>
      (isPreconnected_range (continuous_subtype_val.comp F.continuous)).subset_connectedComponentIn
        ⟨⟨_, hmem 1⟩, congrArg Subtype.val (hF 1 _)⟩ (range_subset_iff.2 fun q => (F q).2) ⟨q, rfl⟩
    let J : C(B, tetrahedraSpace d₂) := ⟨fun q => ⟨g' (F q), hg'mem (hFZ q)⟩,
      (hg'c.comp_continuous (continuous_subtype_val.comp F.continuous) hFZ).subtype_mk _⟩
    let ι : C(Circle, B) := ⟨fun z => ⟨_, hmem z⟩, by fun_prop⟩
    convert ((id_nullhomotopic B).comp_right J).comp_left ι using 1
    refine ContinuousMap.ext fun z => Subtype.ext ?_
    exact congrArg g' (congrArg Subtype.val (hF z _)).symm
  have hno₂ : ∀ (p : tetrahedraSpace d₂) (a : FundamentalGroup (tetrahedraSpace d₂) p),
      a * a = 1 → a = 1 := by
    obtain ⟨e, he⟩ := hemb
    have hin : ∀ p : tetrahedraSpace d₂, g p ∈ tetrahedraSpace d := fun p =>
      cutComplement_subset_space_of_perm hd hV x (connectedComponentIn_subset _ _ (hgmem p.2))
    let i : C(tetrahedraSpace d₂, tetrahedraSpace d) :=
      ⟨fun p => ⟨g p, hin p⟩,
        (hgc.comp_continuous continuous_subtype_val fun q => q.2).subtype_mk _⟩
    exact eq_one_of_mul_self_in_space (TopManifold.IsTopologicalManifold.ofOther hX.1) ⟨e ∘ i,
      he.comp
      (i.continuous.isClosedEmbedding fun p q hpq =>
        Subtype.ext (hinv.injOn p.2 q.2 (congrArg Subtype.val hpq))).isEmbedding⟩
  -- the disc in the model
  have hfc : Subtype.val '' scarSet d₂ G ⊆ closure (faceInterior d₂ G) := fun q hq => by
    obtain ⟨hqc, hqZ⟩ := hgG.subset (mem_image_of_mem g hq)
    have hq₀ : q ∈ tetrahedraSpace d₂ := image_val_subset hq
    have hcl : g q ∈ closure (sideRegion (P := Q) x s b ∩ Z) := by
      have hsW : sideRegion (P := Q) x s b ∩ W ⊆ sideRegion (P := Q) x s b ∩ Z :=
        fun z hz => ⟨hz.1, hWZ.superset ⟨hcut hz.1, hz.2⟩⟩
      refine closure_mono hsW ?_
      rw [mem_closure_iff_nhds]
      intro O hO
      obtain ⟨z, hzO, hz⟩ := mem_closure_iff_nhds.1 (hclos hqc) _
        (inter_mem hO (hW.mem_nhds (hWZ.subset hqZ).2))
      exact ⟨z, hzO.1, hz, hzO.2⟩
    have h₁ := ((hg'c (g q) hqZ).mono inter_subset_right).mem_closure_image hcl
    rw [hinv hq₀] at h₁
    exact closure_mono (image_subset_iff.2 fun y hy => hIfrom y hy :
      g' '' (sideRegion (P := Q) x s b ∩ Z) ⊆ faceInterior d₂ G) h₁
  have hcirc : ∃ (k : ℕ) (r : Fin k → C(Circle, Fin (d₂.1 + 1) → ℝ)),
      (∀ i, IsEmbedding (r i)) ∧ Pairwise (fun i j => Disjoint (range (r i)) (range (r j))) ∧
      Subtype.val '' scarSet d₂ G \ faceInterior d₂ G = ⋃ i, range (r i) := by
    let I := {i : Fin k // ∀ z, r i z ∈ Z}
    let e := Fintype.equivFin I
    let r' : Fin (Fintype.card I) → C(Circle, Fin (d₂.1 + 1) → ℝ) := fun i =>
      ⟨fun z => g' (r (e.symm i).1 z),
        hg'c.comp_continuous (r (e.symm i).1).continuous (e.symm i).2⟩
    refine ⟨_, r', fun i => ((r' i).continuous.isClosedEmbedding fun a b hab =>
      (hr _).injective (by
        rw [← hgg _ ((e.symm i).2 a), ← hgg _ ((e.symm i).2 b)]
        exact congrArg g hab)).isEmbedding, fun i j hij => disjoint_left.2 ?_, ?_⟩
    · rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
      refine disjoint_left.1 (hrd fun h => hij (e.symm.injective (Subtype.ext h)))
        ⟨a, rfl⟩ ⟨b, ?_⟩
      rw [← hgg _ ((e.symm i).2 a), ← hgg _ ((e.symm j).2 b)]
      exact congrArg g hb
    ext q
    simp only [mem_iUnion, Set.mem_range]
    constructor
    · rintro ⟨hq, hqI⟩
      obtain ⟨hqc, hqZ⟩ := hgG.subset (mem_image_of_mem g hq)
      have hq₀ : q ∈ tetrahedraSpace d₂ := image_val_subset hq
      obtain ⟨i, a, ha⟩ := mem_iUnion.1 (hrims'.subset
        ⟨hqc, fun h => hqI (hinv hq₀ ▸ hIfrom _ ⟨h, hqZ⟩)⟩)
      have hi : ∀ z, r i z ∈ Z := fun z => by
        have hsubS : range (r i) ⊆ S := fun y hy =>
          (hside (hrims'.superset (mem_iUnion_of_mem i hy)).1).1
        have := (isPreconnected_range (r i).continuous).subset_connectedComponentIn ⟨a, ha⟩
          hsubS (mem_range_self z)
        rwa [← connectedComponentIn_eq hqZ] at this
      exact ⟨e ⟨i, hi⟩, a, by simp [r', ha, hinv hq₀]⟩
    · rintro ⟨i, a, rfl⟩
      have hm := (e.symm i).2 a
      obtain ⟨hc, hnot'⟩ := hrims'.superset (mem_iUnion_of_mem (e.symm i).1 (mem_range_self a))
      obtain ⟨p, hp, hpe⟩ := hgG.superset ⟨hc, hm⟩
      refine ⟨?_, fun hI => hnot' ?_⟩
      · show g' _ ∈ _
        rw [← hpe, hinv (image_val_subset hp)]
        exact hp
      · have := hIto _ hI
        rwa [show g (r' i a) = r (e.symm i).1 a from hgg _ hm] at this
  obtain ⟨j₀, m₀, Q₀, hj₀, hess₀, hQ₀, hm₀⟩ : ∃ (j : (Fin 2 → ℝ) → Fin (d₂.1 + 1) → ℝ) (m : ℕ)
      (Q : Fin m → Fin 4 → Fin (d₂.1 + 1) → ℝ),
      IsPLDiscIn (tetrahedraSpace d₂) (faceInterior d₂ G) j ∧
      IsEssential (faceInterior d₂ G)
        (⟨inclusion faceInterior_subset, continuous_inclusion _⟩ :
          C(faceInterior d₂ G, Subtype.val '' scarSet d₂ G)) (j '' plSphere 1) ∧
      j '' plBall 2 = ⋃ i, convexHull ℝ (range (Q i)) ∧
      m ≤ iteratedExp 2 ((tetraList d₂).length + d₂.1 + 10) := by
    rcases exists_disc_or_null_rim hd₂ hX hno₂ hbd γ₂ hess₂ hnull₂ with
      ⟨j, m, Q', hj, he, hQ', hm⟩ | ⟨c, hc, hce, c', hcc, hn⟩
    · exact ⟨j, m, Q', hj, he, hQ', hm.trans (flat_disc_bound _ _)⟩
    exact exists_disc_of_boundary_null hX.1 hG hbd hfc hcirc c hc hce c' hcc hn
  -- carried to the cut space
  obtain ⟨m, tri, hm, hj, hQ⟩ := exists_disc_carry (isPLManifoldSet_tetrahedraSpace hX.1) hg hgc
    hg' hinv (R' := sideRegion (P := Q) x s b) (fun p hp => hIto p hp) hj₀ hQ₀
  rw [hgZ] at hj
  refine ⟨b, g ∘ j₀, m, tri, .inl ⟨hj.isPiecewiseAffineOn, hj.injOn,
    fun q hq => connectedComponentIn_subset _ _ (hj.mapsTo hq), ?_, hj.rim_subset⟩, ?_, hQ, ?_⟩
  · rw [← hj.inter_plBoundary]
    show _ = _ ∩ plBoundary 3 Z
    rw [hWZ, plBoundary_inter_isOpen hW]
    ext y
    refine ⟨fun hy => ⟨hy.1, hy.2, ?_⟩, fun hy => ⟨hy.1, hy.2.1⟩⟩
    exact (hWZ.subset (hj.mapsTo.image_subset hy.1)).2
  · refine ⟨hj.rim_subset, fun hn => ?_⟩
    obtain ⟨hrim₀, hne⟩ := hess₀
    refine hne ?_
    have htr : ∀ q : ↥(j₀ '' plSphere 1), g q ∈ (g ∘ j₀) '' plSphere 1 := fun q => by
      rw [image_comp]
      exact mem_image_of_mem g q.2
    let tr : C(j₀ '' plSphere 1, (g ∘ j₀) '' plSphere 1) :=
      ⟨fun q => ⟨g q, htr q⟩,
        (hgc.comp_continuous continuous_subtype_val fun q =>
          image_val_subset (faceInterior_subset (hrim₀ q.2))).subtype_mk htr⟩
    obtain ⟨hsub₁, hn₁⟩ : ∃ hsub₁ : (g ∘ j₀) '' plSphere 1 ⊆ closedSide (P := Q) x s b,
        (⟨inclusion hsub₁, continuous_inclusion _⟩ :
          C((g ∘ j₀) '' plSphere 1, closedSide (P := Q) x s b)).Nullhomotopic :=
      ⟨hj.rim_subset.trans hsub, hn⟩
    let c₁ : Subtype.val '' scarSet d₂ G := ⟨g' (γ 1), faceInterior_subset (γ₂ 1).2⟩
    have hback : ∀ q : closedSide (P := Q) x s b, (q : Fin (d.1 + 1) → ℝ) ∈ Z →
        g' q ∈ Subtype.val '' scarSet d₂ G := fun q hq => by
      obtain ⟨p, hp, hpe⟩ := hgG.superset ⟨q.2, hq⟩
      rwa [← hpe, hinv (image_val_subset hp)]
    let back : C(closedSide (P := Q) x s b, Subtype.val '' scarSet d₂ G) :=
      ⟨fun q => if hq : (q : Fin (d.1 + 1) → ℝ) ∈ Z then ⟨g' q, hback q hq⟩ else c₁, by
        have hopen : IsClopen {q : closedSide (P := Q) x s b | (q : Fin (d.1 + 1) → ℝ) ∈ Z} := by
          refine ⟨(hgZ ▸ ((isCompact_iff_compactSpace.2 ‹_›).image_of_continuousOn hgc
            ).isClosed : IsClosed Z).preimage continuous_subtype_val, ?_⟩
          rw [show {q : closedSide (P := Q) x s b | (q : Fin (d.1 + 1) → ℝ) ∈ Z} =
            Subtype.val ⁻¹' W from Set.ext fun q => ⟨fun hq => (hWZ.subset hq).2,
              fun hq => hWZ.superset ⟨(hside q.2).1, hq⟩⟩]
          exact hW.preimage continuous_subtype_val
        refine IsInducing.subtypeVal.continuous_iff.2 (continuous_iff_continuousAt.2 fun q => ?_)
        by_cases hq : (q : Fin (d.1 + 1) → ℝ) ∈ Z
        · have h₁ : ContinuousAt (fun q : closedSide (P := Q) x s b => g' q) q :=
            (((hg'c.comp continuous_subtype_val.continuousOn fun p hp => hp) :
              ContinuousOn (fun q : closedSide (P := Q) x s b => g' q)
                {q | (q : Fin (d.1 + 1) → ℝ) ∈ Z}).continuousAt (hopen.2.mem_nhds hq))
          refine h₁.congr ?_
          filter_upwards [hopen.2.mem_nhds hq] with p hp
          simp [show (p : Fin (d.1 + 1) → ℝ) ∈ Z from hp]
        · refine (continuousAt_const (y := (c₁ : Fin (d₂.1 + 1) → ℝ))).congr ?_
          filter_upwards [hopen.1.isOpen_compl.mem_nhds hq] with p hp
          simp [show (p : Fin (d.1 + 1) → ℝ) ∉ Z from hp]⟩
    convert (hn₁.comp_left tr).comp_right back using 1
    refine ContinuousMap.ext fun q => Subtype.ext ?_
    have hq₀ : (q : Fin (d₂.1 + 1) → ℝ) ∈ tetrahedraSpace d₂ :=
      faceInterior_subset_space (hrim₀ q.2)
    simp only [back, tr, ContinuousMap.comp_apply, ContinuousMap.coe_mk, inclusion_mk]
    rw [dif_pos (show g q ∈ Z from hgmem hq₀)]
    exact (hinv hq₀).symm
  · refine side_disc_bound hlen hnum hm₀ (hm.trans (le_of_eq ?_))
    simp [Module.finrank_fintype_fun_eq_card]

end LowDimensionalTopology.Tower
