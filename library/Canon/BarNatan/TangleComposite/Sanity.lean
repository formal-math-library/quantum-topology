/-
Tests for the records of composite tangle diagrams.
-/
import Canon.BarNatan.TangleComposite
import Canon.Lemmas.BarNatan.TangleComposite
import Canon.Lemmas.BarNatan.TangleActAssoc
import Canon.Lemmas.BarNatan.TangleActRadial
import Canon.BarNatan.TangleAlgebra.Sanity

namespace BarNatan.TangleCompositeSanity

open BarNatan TangleAlgebraSanity

/-! ### A strand closed up -/

/-- The numbering of the regions of a strand placed into the hole of `handle r`: the two regions
of `handle r` keep their numbers, and each region of the strand is the region of `handle r`
across the boundary of the hole. -/
def strandJ (r : Fin 2) : (handle r).PieceRegion (fun _ => arc) → Fin 2 :=
  Sum.elim id fun y => Fin.rev y.2

set_option synthInstance.maxSize 2048 in
/-- The map `strandJ` numbers the two regions of the closed strand. -/
theorem isRegionGluing_strandJ (r : Fin 2) :
    (handle r).IsRegionGluing (fun _ => arc) (strandJ r) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> revert r <;> decide

set_option synthInstance.maxSize 2048 in
theorem card_seamLoop_strand (r : Fin 2) :
    Fintype.card ((handle r).SeamLoop fun _ => arc) = 1 := by
  revert r
  decide

set_option synthInstance.maxSize 2048 in
/-- The only order of the only closed curve through the seam of the closed strand: the strand
and the arc of `handle r` make up exactly one closed curve. -/
def strandOrder (r : Fin 2) :
    Fin (Fintype.card ((handle r).SeamLoop fun _ => arc)) ≃ (handle r).SeamLoop fun _ => arc :=
  (finCongr (card_seamLoop_strand r)).trans
    { toFun := fun _ => ⟨⟦Sum.inl (Sum.inr ⟨0, 0⟩)⟧, by revert r; decide⟩
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun a => Subtype.ext (by revert a r; decide) }

/-- The record of a strand closed up by the arc of `handle r`. -/
def closedStrand (r : Fin 2) : OrientedTangleDiagram [] :=
  (handle r).composite (fun _ => arc) (strandJ r) (strandOrder r) (isRegionGluing_strandJ r)

set_option synthInstance.maxSize 2048 in
/-- The closed strand has no crossing, one closed curve and two regions. -/
theorem closedStrand_counts (r : Fin 2) :
    (closedStrand r).numCrossings = 0 ∧ (closedStrand r).arcs.loops = 1 ∧
      (closedStrand r).regions = 2 := by
  revert r
  decide

set_option synthInstance.maxSize 2048 in
/-- The closed curve of the closed strand separates its two regions. -/
theorem closedStrand_sides (r : Fin 2) :
    ∀ l, ((closedStrand r).sides l).map Fin.val = s(0, 1) := by
  revert r
  decide

set_option synthInstance.maxSize 2048 in
/-- The region `0`, which borders the piece of the boundary of the hole from its second marked
point to its first, is on the left of the closed strand: the strand enters the hole at its
first marked point, so the closing arc runs from the second marked point to the first. -/
theorem closedStrand_left (r : Fin 2) : ∀ l, ((closedStrand r).left l : ℕ) = 0 := by
  revert r
  decide

set_option synthInstance.maxSize 2048 in
/-- The base point of the closed strand lies in the region of the outer circle of
`handle r`. -/
theorem closedStrand_base (r : Fin 2) : ((closedStrand r).base none : ℕ) = r := by
  revert r
  decide

set_option synthInstance.maxSize 2048 in
/-- The closed strand is the circle `ring`, which runs counterclockwise iff the closing arc
passes on the side where the outer circle lies in the region `1`. -/
theorem closedStrand_iso (r : Fin 2) : (closedStrand r).Iso (ring (decide (r = 1))) := by
  refine ⟨finCongr (by decide +revert), fun c => 0, finCongr (by decide +revert),
    Equiv.swap (0 : Fin 2) r, ?_⟩
  revert r
  decide

/-- The two ways of closing a strand up give different diagrams: the closed curve has the
region of the base point on its left in one of them and on its right in the other. -/
theorem closedStrand_not_iso : ¬ (closedStrand 0).Iso (closedStrand 1) := by
  rintro ⟨e, ρ, eL, eR, -, -, -, -, hb, -, hl⟩
  have h0 : (closedStrand 1).left (eL ⟨0, by decide⟩) = eR ((closedStrand 0).left ⟨0, by decide⟩) :=
    hl _
  have h1 : ((closedStrand 1).left (eL ⟨0, by decide⟩) : ℕ) = 0 := closedStrand_left 1 _
  have h2 : ((closedStrand 1).base none : ℕ) = 1 := closedStrand_base 1
  have h3 : (closedStrand 0).left ⟨0, by decide⟩ = (closedStrand 0).base none :=
    Fin.ext ((closedStrand_left 0 _).trans (closedStrand_base 0).symm)
  rw [h3, ← hb] at h0
  exact absurd ((congrArg Fin.val h0).symm.trans h1) (by rw [h2]; decide)

/-! ### A curl closed up -/

/-- The numbering of the regions of a strand with a curl placed into the hole of `handle r`:
the two regions of `handle r` keep their numbers, the regions on the two sides of the strand
are the regions of `handle r` across the boundary of the hole, and the inside of the curl is
the region `2`. -/
def curlJ (r : Fin 2) (b : Bool) : (handle r).PieceRegion (fun _ => curl b) → Fin 3 :=
  Sum.elim Fin.castSucc fun y => ![1, 0, 2] y.2

set_option synthInstance.maxSize 2048 in
/-- The map `curlJ` numbers the three regions of the closed curl. -/
theorem isRegionGluing_curlJ (r : Fin 2) (b : Bool) :
    (handle r).IsRegionGluing (fun _ => curl b) (curlJ r b) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> revert r b <;> decide

set_option synthInstance.maxSize 2048 in
/-- The strand with a curl and the arc of `handle r` make up no closed curve without
crossings. -/
theorem card_seamLoop_curl (r : Fin 2) (b : Bool) :
    Fintype.card ((handle r).SeamLoop fun _ => curl b) = 0 := by
  revert r b
  decide

/-- The empty order of the closed curves through the seam of the closed curl, of which there
are none. -/
def curlOrder (r : Fin 2) (b : Bool) :
    Fin (Fintype.card ((handle r).SeamLoop fun _ => curl b)) ≃
      (handle r).SeamLoop fun _ => curl b :=
  (finCongr (card_seamLoop_curl r b)).trans
    (@Equiv.equivOfIsEmpty _ _ _ (Fintype.card_eq_zero_iff.1 (card_seamLoop_curl r b)))

/-- The record of a strand with a curl closed up by the arc of `handle r`. -/
def closedCurl (r : Fin 2) (b : Bool) : OrientedTangleDiagram [] :=
  (handle r).composite (fun _ => curl b) (curlJ r b) (curlOrder r b) (isRegionGluing_curlJ r b)

set_option synthInstance.maxSize 2048 in
/-- The closed curl has the crossing of the curl, with its over strand, no closed curve without
crossings and three regions. -/
theorem closedCurl_counts (r : Fin 2) (b : Bool) :
    (closedCurl r b).numCrossings = 1 ∧ (∀ c, (closedCurl r b).oddOver c = b) ∧
      (closedCurl r b).arcs.loops = 0 ∧ (closedCurl r b).regions = 3 := by
  revert r b
  decide

set_option synthInstance.maxSize 2048 in
/-- The strands of the closed curl leave its crossing at the darts `2` and `3`, as those of the
curl do. -/
theorem closedCurl_start (r : Fin 2) (b : Bool) :
    ∀ c p, (closedCurl r b).start (Sum.inr ⟨c, p⟩) = ![false, false, true, true] p := by
  revert r b
  decide

set_option synthInstance.maxSize 2048 in
/-- The arcs of the closed curl: the curl joins the darts `1` and `2`, and the closing arc
joins the darts `0` and `3` through the seam. -/
theorem closedCurl_pair (r : Fin 2) (b : Bool) :
    ∀ c p, (closedCurl r b).arcs.pair (Sum.inr ⟨c, p⟩) = Sum.inr ⟨c, Fin.rev p⟩ := by
  revert r b
  decide

set_option synthInstance.maxSize 2048 in
/-- The regions at the darts of the closed curl, and the region of its base point, which is
the region of the outer circle of `handle r`. -/
theorem closedCurl_region (r : Fin 2) (b : Bool) :
    (∀ c p, ((closedCurl r b).region (Sum.inr ⟨c, p⟩) : ℕ) = ![0, 1, 2, 1] p) ∧
      ((closedCurl r b).base none : ℕ) = r := by
  revert r b
  decide

set_option synthInstance.maxSize 2048 in
/-- The closed curl is the closed curve with one crossing `closedKink r b`: the figure eight
for `r = 1`. -/
theorem closedCurl_iso (r : Fin 2) (b : Bool) : (closedCurl r b).Iso (closedKink r b) := by
  refine ⟨finCongr (by decide +revert), fun c => 0, finCongr (by decide +revert),
    finCongr (by decide +revert), ?_⟩
  revert r b
  decide

set_option synthInstance.maxSize 2048 in
/-- The sign of the crossing of the closed curl is that of the crossing of the curl: the
directions and the over strand of the composite are those of its pieces. -/
theorem closedCurl_numNegative (r : Fin 2) (b : Bool) :
    (closedCurl r b).numNegative = (curl b).numNegative ∧
      (closedCurl r true).numNegative ≠ (closedCurl r false).numNegative := by
  revert r b
  decide

/-! ### Two curls on one strand -/

/-- A strand with a curl in each of the two holes of `joinHoles`. -/
abbrev twoCurls (b b' : Bool) : Fin 2 → OrientedTangleDiagram [true, false] :=
  fun i => ![curl b, curl b'] i

/-- The numbering of the regions of two curls placed into the holes of `joinHoles`: the regions
on the two sides of the strand are the regions `0` and `1`, the inside of the first curl is the
region `2` and the inside of the second curl is the region `3`. -/
def twoCurlsJ (b b' : Bool) : joinHoles.PieceRegion (twoCurls b b') → Fin 4 :=
  Sum.elim ![1, 0] fun y => ![![0, 1, 2], ![0, 1, 3]] y.1 (Fin.ofNat 3 y.2)

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 100000 in
/-- The map `twoCurlsJ` numbers the four regions of the strand with two curls. -/
theorem isRegionGluing_twoCurlsJ (b b' : Bool) :
    joinHoles.IsRegionGluing (twoCurls b b') (twoCurlsJ b b') := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> revert b b' <;> decide +kernel

set_option synthInstance.maxSize 2048 in
theorem card_seamLoop_twoCurls (b b' : Bool) :
    Fintype.card (joinHoles.SeamLoop (twoCurls b b')) = 0 := by
  revert b b'
  decide

/-- The empty order of the closed curves through the seams of the strand with two curls. -/
def twoCurlsOrder (b b' : Bool) :
    Fin (Fintype.card (joinHoles.SeamLoop (twoCurls b b'))) ≃
      joinHoles.SeamLoop (twoCurls b b') :=
  (finCongr (card_seamLoop_twoCurls b b')).trans
    (@Equiv.equivOfIsEmpty _ _ _ (Fintype.card_eq_zero_iff.1 (card_seamLoop_twoCurls b b')))

/-- The record of the strand with two curls. -/
def curledTwice (b b' : Bool) : OrientedTangleDiagram [true, false] :=
  joinHoles.composite (twoCurls b b') (twoCurlsJ b b') (twoCurlsOrder b b')
    (isRegionGluing_twoCurlsJ b b')

set_option synthInstance.maxSize 2048 in
/-- The crossings of a composite are those of the first piece, followed by those of the second:
the strand with two curls has the crossing of the first curl as its crossing `0` and that of
the second curl as its crossing `1`, each with its over strand. -/
theorem curledTwice_oddOver (b b' : Bool) :
    (curledTwice b b').numCrossings = 2 ∧
      ∀ c, (curledTwice b b').oddOver c = ![b, b'] (Fin.ofNat 2 c) := by
  revert b b'
  decide

set_option synthInstance.maxSize 2048 in
/-- The regions at the darts of the two crossings, at the two ends and at the base point of the
strand with two curls: the inside of each curl is a region of its own. -/
theorem curledTwice_region (b b' : Bool) :
    (∀ c p, ((curledTwice b b').region (Sum.inr ⟨c, p⟩) : ℕ) =
      ![![1, 0, 2, 0], ![1, 0, 3, 0]] (Fin.ofNat 2 c) p) ∧
    (∀ q, ((curledTwice b b').region (Sum.inl q) : ℕ) = ![0, 1] q) ∧
      ((curledTwice b b').base none : ℕ) = 1 := by
  revert b b'
  decide

/-! ### The order of the closed curves -/

/-- The disk with one hole whose two marked points are joined by an arc, as in `handle 1`, with
a closed arc beside the hole: the closed arc lies in the region `1`, where the outer circle is,
and encloses the region `2`. -/
def ringCode : PlanarArcCode (Fin 1) (fun _ => ([true, false] : List Bool).length)
    ([] : List Bool).length :=
  .mk { pair := Sum.map id fun y => ⟨y.1, Fin.rev y.2⟩, loops := 1 } 3
    (Sum.elim Fin.elim0 fun y => Fin.castSucc y.2) (fun c => c.elim 1 fun _ => 0)
    (fun _ => s(1, 2))

/-- The diagram `ringCode` with its arc directed as that of `handle 1` and its closed arc
directed counterclockwise, the region `2` that it encloses on its left. -/
def handleRing : OrientedPlanarArcCode (Fin 1) (fun _ => [true, false]) [] :=
  .mk ringCode (fun _ => (2 : Fin 3)) (fun _ => Sym2.mem_mk_right (1 : Fin 3) (2 : Fin 3))

/-- The numbering of the regions of a strand placed into the hole of `handleRing`: the three
regions of `handleRing` keep their numbers. -/
def ringJ : handleRing.PieceRegion (fun _ => arc) → Fin 3 :=
  Sum.elim id fun y => Fin.castSucc (Fin.rev y.2)

set_option synthInstance.maxSize 2048 in
/-- The map `ringJ` numbers the three regions of the closed strand beside a circle. -/
theorem isRegionGluing_ringJ : handleRing.IsRegionGluing (fun _ => arc) ringJ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

set_option synthInstance.maxSize 2048 in
theorem card_seamLoop_ring : Fintype.card (handleRing.SeamLoop fun _ => arc) = 1 := by
  decide

set_option synthInstance.maxSize 2048 in
/-- The only order of the only closed curve through the seam: the strand and the arc of
`handleRing` make up exactly one closed curve. -/
def ringOrder :
    Fin (Fintype.card (handleRing.SeamLoop fun _ => arc)) ≃ handleRing.SeamLoop fun _ => arc :=
  (finCongr card_seamLoop_ring).trans
    { toFun := fun _ => ⟨⟦Sum.inl (Sum.inr ⟨0, 0⟩)⟧, by decide⟩
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun a => Subtype.ext (by revert a; decide) }

/-- The record of a strand closed up beside a circle. -/
def strandBesideRing : OrientedTangleDiagram [] :=
  handleRing.composite (fun _ => arc) ringJ ringOrder isRegionGluing_ringJ

set_option synthInstance.maxSize 2048 in
/-- The closed curves without crossings of a composite are listed in this order: first the
closed arcs of the planar arc diagram, last the closed curves through the seams.  Here the
closed curve `0` is the closed arc of `handleRing`, between the regions `1` and `2` with the
region `2` on its left, and the closed curve `1` is the closed strand, between the regions `0`
and `1` with the region `0` on its left. -/
theorem strandBesideRing_loops :
    strandBesideRing.arcs.loops = 2 ∧
      (∀ l, (strandBesideRing.sides l).map Fin.val = ![s(1, 2), s(0, 1)] (Fin.ofNat 2 l)) ∧
      ∀ l, (strandBesideRing.left l : ℕ) = ![2, 0] (Fin.ofNat 2 l) := by
  decide

/-! ### Composite records and the relation of placing diagrams into holes -/

section General

variable {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}
  (D : OrientedPlanarArcCode (Fin d) ss s) (T : ∀ i, OrientedTangleDiagram (ss i))

/-- The regions of every composite diagram can be numbered, so every family of diagrams in the
holes of a planar arc diagram has composite records. -/
theorem exists_isRegionGluing :
    ∃ (m : ℕ) (J : D.PieceRegion T → Fin m), D.IsRegionGluing T J :=
  OrientedPlanarArcCode.exists_isRegionGluing D T

/-- **Composites exist.**  Whatever diagrams `T i` are placed into the holes of `D`, the regions
of the composite diagram can be numbered and its closed curves through the seams listed, so the
diagram has a composite record, and this record is a result of placing the `T i` into the
holes. -/
theorem exists_composite :
    ∃ (m : ℕ) (J : D.PieceRegion T → Fin m) (hJ : D.IsRegionGluing T J)
      (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T),
      D.IsActOriented T (D.composite T J ν hJ) := by
  obtain ⟨m, J, hJ⟩ := OrientedPlanarArcCode.exists_isRegionGluing D T
  exact ⟨m, J, hJ, (Fintype.equivFin _).symm,
    OrientedPlanarArcCode.isActOriented_composite hJ _⟩

variable {D T} {m m' : ℕ} {J : D.PieceRegion T → Fin m} {J' : D.PieceRegion T → Fin m'}

/-- The region `a` of `D` and the region `b` of a piece are joined across a seam or at the base
point of a hole. -/
def Joined (a b : D.PieceRegion T) : Prop :=
  (∃ i p, a = Sum.inl (D.toPlanarArcCode.region (Sum.inr ⟨i, p⟩)) ∧
    b = Sum.inr ⟨i, (T i).region
      (ArcDiagram.rotPerm (Fin (T i).numCrossings) _ (ss i).length (Sum.inl p))⟩) ∨
  ∃ i, a = Sum.inl (D.toPlanarArcCode.base (some i)) ∧ b = Sum.inr ⟨i, (T i).base none⟩

/-- A way to check a numbering of the regions of a composite diagram: the map `J` numbers them
if it uses every number, gives one number to regions joined across a seam or at a base point,
and if following, `n` times, a map `π` that sends every region to itself or to a region joined
to it leads regions with the same number to the same region. -/
theorem isRegionGluing_of_iterate (hs : Function.Surjective J)
    (hseam : ∀ i p, J (Sum.inl (D.toPlanarArcCode.region (Sum.inr ⟨i, p⟩))) = J (Sum.inr
      ⟨i, (T i).region (ArcDiagram.rotPerm (Fin (T i).numCrossings) _ (ss i).length (Sum.inl p))⟩))
    (hbase : ∀ i, J (Sum.inl (D.toPlanarArcCode.base (some i))) =
      J (Sum.inr ⟨i, (T i).base none⟩))
    (π : D.PieceRegion T → D.PieceRegion T) (hπ : ∀ a, π a = a ∨ Joined (π a) a) (n : ℕ)
    (hn : ∀ a b, J a = J b → π^[n] a = π^[n] b) : D.IsRegionGluing T J := by
  refine ⟨hs, hseam, hbase, fun f hseam hbase a b hab => ?_⟩
  have h1 : ∀ a b, Joined a b → f a = f b := by
    rintro a b (⟨i, p, rfl, rfl⟩ | ⟨i, rfl, rfl⟩)
    · exact hseam i p
    · exact hbase i
  have h2 : ∀ a, f (π a) = f a := fun a => (hπ a).elim (fun h => congrArg f h) (h1 _ _)
  have h3 : ∀ (k : ℕ) (a), f (π^[k] a) = f a := by
    intro k
    induction k with
    | zero => exact fun a => rfl
    | succ k ih => exact fun a => (ih (π a)).trans (h2 a)
  exact (h3 n a).symm.trans ((congrArg f (hn a b hab)).trans (h3 n b))

/-- The number of regions of a composite diagram does not depend on their numbering. -/
theorem regions_eq_of_isRegionGluing (hJ : D.IsRegionGluing T J) (hJ' : D.IsRegionGluing T J') :
    m = m' := by
  obtain ⟨e, -⟩ := hJ.exists_equiv
  obtain ⟨e', -⟩ := hJ'.exists_equiv
  simpa using Fintype.card_congr (e.symm.trans e')

/-- Two numberings of the regions of a composite diagram differ by a renumbering. -/
theorem exists_equiv_of_isRegionGluing (hJ : D.IsRegionGluing T J)
    (hJ' : D.IsRegionGluing T J') : ∃ e : Fin m ≃ Fin m', ∀ a, J' a = e (J a) := by
  obtain ⟨e, he⟩ := hJ.exists_equiv
  obtain ⟨e', he'⟩ := hJ'.exists_equiv
  exact ⟨e.symm.trans e', fun a => by rw [he, he', Equiv.trans_apply, Equiv.symm_apply_apply]⟩

/-- A composite record is a result of placing the diagrams into the holes, in the sense of the
relation `BarNatan.OrientedPlanarArcCode.IsActOriented`. -/
theorem isActOriented_composite (hJ : D.IsRegionGluing T J)
    (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T) :
    D.IsActOriented T (D.composite T J ν hJ) :=
  OrientedPlanarArcCode.isActOriented_composite hJ ν

/-- The numbering of the regions and the order of the closed curves through the seams do not
matter: the composite records for two choices are records of one diagram. -/
theorem composite_iso_composite (hJ : D.IsRegionGluing T J)
    (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T) (hJ' : D.IsRegionGluing T J')
    (ν' : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T) :
    (D.composite T J ν hJ).Iso (D.composite T J' ν' hJ') :=
  OrientedPlanarArcCode.composite_iso hJ ν hJ' ν'

/-- Every result of placing the diagrams into the holes is a record of the diagram of the
composite record. -/
theorem iso_composite_of_isActOriented {U : OrientedTangleDiagram s} (h : D.IsActOriented T U)
    (hJ : D.IsRegionGluing T J) (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T) :
    U.Iso (D.composite T J ν hJ) :=
  h.iso_composite hJ ν

/-- The crossing `c` of the piece `T i` is the crossing of the composite with the number of the
pair `(i, c)`, with its over strand and the directions of its strands, and the ends of the
composite are directed as the string `s` says. -/
theorem composite_crossing (hJ : D.IsRegionGluing T J)
    (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T) (i : Fin d)
    (c : Fin (T i).numCrossings) :
    (D.composite T J ν hJ).oddOver (finSigmaFinEquiv ⟨i, c⟩) = (T i).oddOver c ∧
      (∀ p, (D.composite T J ν hJ).start (Sum.inr ⟨finSigmaFinEquiv ⟨i, c⟩, p⟩) =
        (T i).start (Sum.inr ⟨c, p⟩)) ∧
      ∀ q, (D.composite T J ν hJ).start (Sum.inl q) = s.get q := by
  have key : ∀ x : Σ i, Fin (T i).numCrossings, x = ⟨i, c⟩ →
      (T x.1).oddOver x.2 = (T i).oddOver c ∧
        ∀ p, (T x.1).start (Sum.inr ⟨x.2, p⟩) = (T i).start (Sum.inr ⟨c, p⟩) := by
    rintro _ rfl
    exact ⟨rfl, fun _ => rfl⟩
  have h := key _ (finSigmaFinEquiv.symm_apply_apply (⟨i, c⟩ : Σ i, Fin (T i).numCrossings))
  exact ⟨h.1, h.2, fun q => rfl⟩

/-- The closed curves without crossings of a composite are the closed arcs of `D`, the closed
curves without crossings of the pieces and the closed curves through the seams. -/
theorem composite_loops (hJ : D.IsRegionGluing T J)
    (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T) :
    (D.composite T J ν hJ).arcs.loops = D.toPlanarArcCode.toArcDiagram.loops +
      ∑ i, (T i).arcs.loops + Fintype.card (D.SeamLoop T) :=
  rfl

end General

/-! ### A diagram made up of its crossings -/

/-- The four regions of a disk with four ends cut by four radial arcs into the hole: the region
`p` lies between the arcs at the ends `p` and `p + 1`, and the two base points lie between the
arcs at the ends `3` and `0`. -/
theorem isRegions_radial_four :
    (ArcDiagram.radial 4).IsRegions 4 (Sum.elim (fun q => q) fun y => y.2 - 1) (fun _ => 3)
      Fin.elim0 := by
  unfold BarNatan.ArcDiagram.IsRegions
  decide

/-- One crossing in a disk with four ends, the end `p` being joined to the dart `p` of the
crossing by a radial arc: the strand at the dart `p` is directed away from the crossing iff
`st p`, so it enters the disk at the end `p` iff not `st p`, and the strand through the darts
`1` and `3` passes over iff `o`.  The region `p` lies between the ends `p` and `p + 1`. -/
def crossingDisk (st : Fin 4 → Bool) (hst : ∀ p, st (p + 2) = !st p) (o : Bool) :
    OrientedTangleDiagram [!st 0, !st 1, !st 2, !st 3] where
  numCrossings := 1
  arcs := ArcDiagram.radial 4
  oddOver := fun _ => o
  regions := 4
  region := Sum.elim (fun q => q) fun y => y.2 - 1
  base := fun _ => 3
  sides := Fin.elim0
  isRegions := isRegions_radial_four
  start := Sum.elim (fun q => [!st 0, !st 1, !st 2, !st 3].get q) fun y => st y.2
  start_pair := by
    rintro (q | ⟨c, p⟩)
    · match q with
      | ⟨0, _⟩ => exact (Bool.not_not _).symm
      | ⟨1, _⟩ => exact (Bool.not_not _).symm
      | ⟨2, _⟩ => exact (Bool.not_not _).symm
      | ⟨3, _⟩ => exact (Bool.not_not _).symm
    · match p with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => rfl
      | ⟨3, _⟩ => rfl
  start_opp := fun _ p => hst p
  start_outer := fun _ => rfl
  left := Fin.elim0
  left_mem := fun l => l.elim0

section Crossings

variable {s : List Bool} (T : OrientedTangleDiagram s)

/-- The crossing `c` of the oriented tangle diagram `T` in a small disk around it: the four
strands at its darts, with their directions, and its over strand. -/
abbrev crossingAt (c : Fin T.numCrossings) :
    OrientedTangleDiagram [!T.start (Sum.inr ⟨c, 0⟩), !T.start (Sum.inr ⟨c, 1⟩),
      !T.start (Sum.inr ⟨c, 2⟩), !T.start (Sum.inr ⟨c, 3⟩)] :=
  crossingDisk (fun p => T.start (Sum.inr ⟨c, p⟩)) (T.start_opp c) (T.oddOver c)

/-- The oriented planar arc diagram obtained from the oriented tangle diagram `T` by deleting
small disks around its crossings: its holes are these disks, the hole of the crossing `c`
carrying the four darts of `c` as its marked points, and its arcs, its closed arcs and its
regions are those of `T`. -/
def crossingsDeleted :
    OrientedPlanarArcCode (Fin T.numCrossings)
      (fun c => [!T.start (Sum.inr ⟨c, 0⟩), !T.start (Sum.inr ⟨c, 1⟩),
        !T.start (Sum.inr ⟨c, 2⟩), !T.start (Sum.inr ⟨c, 3⟩)]) s :=
  .mk (.mk T.arcs T.regions T.region T.base T.sides T.isRegions) T.left T.left_mem
    T.outside.oriented

/-- The diagram `crossingsDeleted T` is the record of `T` outside its crossings that the proofs
about composite diagrams use, written out. -/
theorem crossingsDeleted_eq : crossingsDeleted T = T.outside :=
  rfl

/-- The numbering of the crossings of a diagram with `n` crossings made up of its crossings:
the crossing placed into the hole `c` is the crossing `c`. -/
def crossingsEquiv (n : ℕ) : Fin (∑ _ : Fin n, 1) ≃ Fin n :=
  finSigmaFinEquiv.symm.trans (Equiv.sigmaUnique (Fin n) fun _ => Fin 1)

/-- The relabelling of a diagram made up of its crossings, read on the marked points of the
diagram with radial diagrams in its holes. -/
theorem relabel_crossingsEquiv {k : ℕ} (n : ℕ)
    (x : ArcEnd (Fin (∑ _ : Fin n, 1)) (fun _ => 4) k) :
    TangleDiagram.relabel (crossingsEquiv n) (fun _ => 0) x =
      ArcDiagram.radialInProj
        (ArcDiagram.reindexEndSymm (ks := fun _ => 4) finSigmaFinEquiv x) := by
  rcases x with q | ⟨c, p⟩
  · rfl
  · change (Sum.inr ⟨crossingsEquiv n c, p + 0⟩ : ArcEnd (Fin n) (fun _ => 4) k) = _
    rw [add_zero]
    rfl

variable {T}

/-- A result of placing the crossings of a diagram into the holes that they leave in it is a
record of the diagram: outside its crossing, each of the pieces is a radial diagram, and
radial diagrams placed into all the holes of a planar arc diagram give it back. -/
theorem iso_of_isActOriented_crossingAt {U : OrientedTangleDiagram s}
    (h : (crossingsDeleted T).IsActOriented (crossingAt T) U) : U.Iso T := by
  obtain ⟨F, ⟨hw, J, g, hl⟩, rfl⟩ := h
  obtain ⟨-, J', g', hl'⟩ := OrientedPlanarArcCode.isSubst_radial_right (crossingsDeleted T)
    (fun c => (crossingAt T c).outside) (fun _ => rfl)
  obtain ⟨eLF, eRF, hJl, hJr, hS, hL⟩ :=
    OrientedPlanarArcCode.IsLeftGluing.exists_equiv_of_renaming g hl g' hl'
      (fun _ => Equiv.refl _) (fun _ => Equiv.refl _) (fun _ _ => rfl) (fun _ => rfl)
      (fun _ l => (congrFun Sym2.map_id' _).symm) (fun _ _ => rfl) (fun _ _ => Iff.rfl)
  have h1 : ∀ x : ArcEnd (Fin (∑ _ : Fin T.numCrossings, 1)) (fun _ => 4) s.length,
      T.arcs.pair (TangleDiagram.relabel (crossingsEquiv T.numCrossings) (fun _ => 0) x) =
        TangleDiagram.relabel (crossingsEquiv T.numCrossings) (fun _ => 0)
          (F.toPlanarArcCode.toArcDiagram.pair x) := by
    intro x
    rw [hw]
    change _ = TangleDiagram.relabel (crossingsEquiv T.numCrossings) (fun _ => 0)
      (ArcDiagram.reindexEnd finSigmaFinEquiv ((T.arcs.subst fun _ => ArcDiagram.radial 4).pair
        (ArcDiagram.reindexEndSymm finSigmaFinEquiv x)))
    rw [relabel_crossingsEquiv, relabel_crossingsEquiv, ArcDiagram.reindexEndSymm_reindexEnd,
      ArcDiagram.radialInProj_subst_pair]
  have h2 : ∀ c : Fin (∑ _ : Fin T.numCrossings, 1),
      T.oddOver (crossingsEquiv T.numCrossings c) =
        (T.oddOver (finSigmaFinEquiv.symm c).1 != decide ((0 : Fin 4) = 1 ∨ (0 : Fin 4) = 3)) := by
    intro c
    rw [show decide ((0 : Fin 4) = 1 ∨ (0 : Fin 4) = 3) = false from by decide, Bool.bne_false]
    rfl
  have h3 : ∀ (c : Fin (∑ _ : Fin T.numCrossings, 1)) (p : Fin 4),
      T.start (Sum.inr ⟨crossingsEquiv T.numCrossings c, p + 0⟩) =
        T.start (Sum.inr ⟨(finSigmaFinEquiv.symm c).1, p⟩) := by
    intro c p
    rw [add_zero]
    rfl
  have h4 : ∀ (c : Fin (∑ _ : Fin T.numCrossings, 1)) (p : Fin 4),
      T.region (Sum.inr ⟨crossingsEquiv T.numCrossings c, p + 0⟩) =
        eRF (F.toPlanarArcCode.region (Sum.inr ⟨c, p⟩)) := by
    intro c p
    rw [add_zero]
    exact (g'.region_hole (crossingsEquiv T.numCrossings c) p).trans
      ((hJr _ _).symm.trans (congrArg eRF (g.region_hole c p).symm))
  refine ⟨crossingsEquiv T.numCrossings, fun _ => 0, eLF, eRF, h1, h2, ?_, ?_,
    g'.base_outer.trans ((hJl _).symm.trans (congrArg eRF g.base_outer.symm)), hS, hL⟩
  · rintro (q | ⟨c, p⟩)
    · exact T.start_outer q
    · exact h3 c p
  · rintro (q | ⟨c, p⟩)
    · exact (g'.region_outer q).trans ((hJl _).symm.trans (congrArg eRF (g.region_outer q).symm))
    · exact h4 c p

variable (T)

/-- **A diagram is made up of its crossings.**  Deleting small disks around the crossings of
an oriented tangle diagram `T` leaves an oriented planar arc diagram, and the composite record
of the crossings of `T` placed into its holes is a record of the diagram of `T`, for every
numbering of the regions. -/
theorem composite_crossingAt_iso {m : ℕ}
    {J : (crossingsDeleted T).PieceRegion (crossingAt T) → Fin m}
    (hJ : (crossingsDeleted T).IsRegionGluing (crossingAt T) J)
    (ν : Fin (Fintype.card ((crossingsDeleted T).SeamLoop (crossingAt T))) ≃
      (crossingsDeleted T).SeamLoop (crossingAt T)) :
    ((crossingsDeleted T).composite (crossingAt T) J ν hJ).Iso T :=
  iso_of_isActOriented_crossingAt (OrientedPlanarArcCode.isActOriented_composite hJ ν)

end Crossings

/-! ### The curl made up of its crossing -/

/-- The numbering of the regions of the crossing of the curl placed into the hole that it
leaves in the curl: the three regions of the curl keep their numbers, and the four regions of
the crossing are the regions of the curl between its darts. -/
def curlCrossingJ (b : Bool) :
    (crossingsDeleted (curl b)).PieceRegion (crossingAt (curl b)) → Fin 3 :=
  Sum.elim id fun y => ![0, 2, 0, 1] y.2

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 100000 in
/-- The map `curlCrossingJ` numbers the three regions of the curl made up of its crossing. -/
theorem isRegionGluing_curlCrossingJ (b : Bool) :
    (crossingsDeleted (curl b)).IsRegionGluing (crossingAt (curl b)) (curlCrossingJ b) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> revert b <;> decide +kernel

set_option synthInstance.maxSize 2048 in
/-- The crossing and the arcs of the curl make up no closed curve without crossings. -/
theorem card_seamLoop_curlCrossing (b : Bool) :
    Fintype.card ((crossingsDeleted (curl b)).SeamLoop (crossingAt (curl b))) = 0 := by
  revert b
  decide

/-- The empty order of the closed curves through the seam of the curl made up of its
crossing. -/
def curlCrossingOrder (b : Bool) :
    Fin (Fintype.card ((crossingsDeleted (curl b)).SeamLoop (crossingAt (curl b)))) ≃
      (crossingsDeleted (curl b)).SeamLoop (crossingAt (curl b)) :=
  (finCongr (card_seamLoop_curlCrossing b)).trans
    (@Equiv.equivOfIsEmpty _ _ _ (Fintype.card_eq_zero_iff.1 (card_seamLoop_curlCrossing b)))

/-- The record of the crossing of the curl placed into the hole that it leaves in the curl: a
crossing, which has four ends, in a hole with four marked points, two of which are joined by
an arc. -/
def curlFromCrossing (b : Bool) : OrientedTangleDiagram [true, false] :=
  (crossingsDeleted (curl b)).composite (crossingAt (curl b)) (curlCrossingJ b)
    (curlCrossingOrder b) (isRegionGluing_curlCrossingJ b)

set_option synthInstance.maxSize 2048 in
/-- The curl made up of its crossing has the tables of the curl: one crossing with the over
strand of the curl, whose dart `0` is joined to the end `0`, the dart `1` to the dart `2` and
the dart `3` to the end `1`, the strands leaving the crossing at the darts `2` and `3`, and
three regions, which lie at the darts and at the ends as in the curl. -/
theorem curlFromCrossing_tables (b : Bool) :
    (curlFromCrossing b).numCrossings = 1 ∧ (∀ c, (curlFromCrossing b).oddOver c = b) ∧
      (curlFromCrossing b).arcs.loops = 0 ∧ (curlFromCrossing b).regions = 3 ∧
      (∀ c, (curlFromCrossing b).arcs.pair (Sum.inr ⟨c, 0⟩) = Sum.inl 0 ∧
        (curlFromCrossing b).arcs.pair (Sum.inr ⟨c, 1⟩) = Sum.inr ⟨c, 2⟩ ∧
        (curlFromCrossing b).arcs.pair (Sum.inr ⟨c, 3⟩) = Sum.inl 1) ∧
      (∀ c p, (curlFromCrossing b).start (Sum.inr ⟨c, p⟩) = ![false, false, true, true] p) ∧
      (∀ c p, ((curlFromCrossing b).region (Sum.inr ⟨c, p⟩) : ℕ) = ![1, 0, 2, 0] p) ∧
      (∀ q, ((curlFromCrossing b).region (Sum.inl q) : ℕ) = ![0, 1] q) ∧
      ((curlFromCrossing b).base none : ℕ) = 1 := by
  revert b
  decide

/-! ### A tangle beside a crossing -/

/-- The strings of the two holes of `beside`: a strand enters the first hole at its first
marked point and leaves it at the second, and two strands enter the second hole at its first
two marked points and leave it at the last two. -/
abbrev besideStrings : Fin 2 → List Bool := ![[true, false], [true, true, false, false]]

/-- The arc diagram with two holes side by side, the first with two marked points and the
second with four, and with six marked points on the outer circle: every marked point of a hole
is joined to the outer circle by a radial arc, the points of the first hole to the outer points
`0` and `1` and those of the second hole to the outer points `2` to `5`. -/
def besideArcs : ArcDiagram (Fin 2) (fun i => (besideStrings i).length) 6 where
  pair := Sum.elim
    (fun q => Sum.inr ((![⟨0, (0 : Fin 2)⟩, ⟨0, (1 : Fin 2)⟩, ⟨1, (0 : Fin 4)⟩, ⟨1, (1 : Fin 4)⟩,
      ⟨1, (2 : Fin 4)⟩, ⟨1, (3 : Fin 4)⟩] : Fin 6 → Σ i, Fin (besideStrings i).length) q))
    (fun y => Sum.inl (![![0, 1, 0, 0], ![2, 3, 4, 5]] y.1 (Fin.ofNat 4 y.2)))
  loops := 0

/-- A record of the planar arc diagram of two holes side by side.  The region `0` lies between
the holes and borders all the base points, the region `1` lies between the two arcs of the
first hole, and the regions `2`, `3` and `4` lie between the arcs of the second hole. -/
def besideCode : PlanarArcCode (Fin 2) (fun i => (besideStrings i).length)
    ([true, false, true, true, false, false] : List Bool).length :=
  .mk besideArcs 5
    (Sum.elim ![1, 0, 2, 3, 4, 0] fun y => ![![0, 1, 0, 0], ![0, 2, 3, 4]] y.1 (Fin.ofNat 4 y.2))
    (fun _ => 0) Fin.elim0

/-- The oriented planar arc diagram that puts a tangle with two ends and a tangle with four
ends side by side. -/
def beside : OrientedPlanarArcCode (Fin 2) besideStrings
    [true, false, true, true, false, false] :=
  .mk besideCode (fun l => l.elim0) (fun l => l.elim0) (by decide)

/-- A strand with a curl in the first hole of `beside` and a crossing in the second: the two
strands of the crossing run from its ends `0` and `1` to its ends `2` and `3`, and the strand
from the end `1` passes over iff `o`. -/
def besidePieces (b o : Bool) : ∀ i, OrientedTangleDiagram (besideStrings i)
  | 0 => curl b
  | 1 => crossingDisk ![false, false, true, true] (by decide) o

/-- The numbering of the regions of the curl beside the crossing: the five regions of `beside`
keep their numbers, the regions of the pieces along their boundaries are the regions of
`beside` across the seams, and the inside of the curl is the region `5`. -/
def besideJ (b o : Bool) : beside.PieceRegion (besidePieces b o) → Fin 6 :=
  Sum.elim Fin.castSucc fun y => ![![1, 0, 5, 0], ![2, 3, 4, 0]] y.1 (Fin.ofNat 4 y.2)

/-- The region of `beside` to which a region of the curl or of the crossing is joined across a
seam; the inside of the curl is joined to none. -/
def besideParent (b o : Bool) :
    beside.PieceRegion (besidePieces b o) → beside.PieceRegion (besidePieces b o) :=
  Sum.elim Sum.inl fun y => if y.1 = 0 ∧ (y.2 : ℕ) = 2 then Sum.inr y else
    Sum.inl ((![![1, 0, 0, 0], ![2, 3, 4, 0]] : Fin 2 → Fin 4 → Fin 5) y.1 (Fin.ofNat 4 y.2))

set_option synthInstance.maxSize 2048 in
set_option maxRecDepth 100000 in
/-- The map `besideJ` numbers the six regions of the curl beside the crossing. -/
theorem isRegionGluing_besideJ (b o : Bool) :
    beside.IsRegionGluing (besidePieces b o) (besideJ b o) := by
  refine isRegionGluing_of_iterate ?_ ?_ ?_ (besideParent b o) ?_ 1 ?_
  · revert b o
    decide +kernel
  · revert b o
    decide +kernel
  · revert b o
    decide +kernel
  · unfold Joined
    revert b o
    decide +kernel
  · revert b o
    decide +kernel

set_option synthInstance.maxSize 2048 in
/-- The curl, the crossing and the arcs of `beside` make up no closed curve without
crossings. -/
theorem card_seamLoop_beside (b o : Bool) :
    Fintype.card (beside.SeamLoop (besidePieces b o)) = 0 := by
  revert b o
  decide

/-- The empty order of the closed curves through the seams of the curl beside the crossing. -/
def besideOrder (b o : Bool) :
    Fin (Fintype.card (beside.SeamLoop (besidePieces b o))) ≃
      beside.SeamLoop (besidePieces b o) :=
  (finCongr (card_seamLoop_beside b o)).trans
    (@Equiv.equivOfIsEmpty _ _ _ (Fintype.card_eq_zero_iff.1 (card_seamLoop_beside b o)))

/-- The record of a strand with a curl and a crossing side by side. -/
def curlBesideCrossing (b o : Bool) :
    OrientedTangleDiagram [true, false, true, true, false, false] :=
  beside.composite (besidePieces b o) (besideJ b o) (besideOrder b o)
    (isRegionGluing_besideJ b o)

/-- A strand with a curl and, beside it, two strands that cross, given by the tables of its
arcs and of its regions: the strand with the curl runs from the end `0` to the end `1` through
the crossing `0`, and the two other strands run from the ends `2` and `3` through the crossing
`1` to the ends `4` and `5`.  The region `0` lies between the two pieces, the region `1` on the
other side of the strand with the curl, the region `5` inside the curl, and the regions `2`,
`3` and `4` between the ends `2` to `5`. -/
def curlAndCrossing (b o : Bool) :
    OrientedTangleDiagram [true, false, true, true, false, false] where
  toTangleDiagram := TangleDiagram.ofTable 6 2 ![6, 9, 10, 11, 12, 13, 0, 8, 7, 1, 2, 3, 4, 5]
    ![b, o] 6 ![1, 0, 2, 3, 4, 0, 0, 1, 5, 1, 0, 2, 3, 4] 0
  start := OrientedTangleDiagram.tableStart 6 2
    ![true, false, true, true, false, false, false, false, true, true, false, false, true, true]
  start_pair := by decide +revert
  start_opp := by decide +revert
  start_outer := by decide +revert
  left := Fin.elim0
  left_mem := fun l => l.elim0

set_option synthInstance.maxSize 2048 in
/-- **A tangle beside a crossing.**  The composite record of a strand with a curl and of a
crossing in the two holes of `beside` is a record of the diagram in which they lie side by
side. -/
theorem curlBesideCrossing_iso (b o : Bool) :
    (curlBesideCrossing b o).Iso (curlAndCrossing b o) := by
  refine ⟨finCongr (by decide +revert), fun c => 0, finCongr (by decide +revert),
    finCongr (by decide +revert), ?_⟩
  revert b o
  decide

set_option synthInstance.maxSize 2048 in
/-- The crossing of the tangle in the first hole is the crossing `0` of the composite and the
crossing in the second hole is its crossing `1`, each with its over strand. -/
theorem curlBesideCrossing_oddOver (b o : Bool) :
    (curlBesideCrossing b o).numCrossings = 2 ∧
      ∀ c, (curlBesideCrossing b o).oddOver c = ![b, o] (Fin.ofNat 2 c) := by
  revert b o
  decide

/-! ### The laws of the planar algebra on composite records -/

section Laws

variable {s : List Bool}

/-- **Radial diagrams are units.**  The composite record of a diagram `T` placed into the hole
of a radial diagram is a record of the diagram of `T`. -/
theorem composite_radial_iso {R : OrientedPlanarArcCode (Fin 1) (fun _ => s) s}
    (hR : R.toPlanarArcCode.toArcDiagram = ArcDiagram.radial s.length)
    (T : OrientedTangleDiagram s) {m : ℕ} {J : R.PieceRegion (fun _ => T) → Fin m}
    (hJ : R.IsRegionGluing (fun _ => T) J)
    (ν : Fin (Fintype.card (R.SeamLoop fun _ => T)) ≃ R.SeamLoop fun _ => T) :
    (R.composite (fun _ => T) J ν hJ).Iso T :=
  (OrientedPlanarArcCode.isActOriented_composite hJ ν).radial hR

variable {d : ℕ} {ss : Fin d → List Bool}

/-- **Composition is associative.**  Let `F` be a record of the planar arc diagram obtained by
placing the planar arc diagrams `E i` into the holes of `D`.  The composite record of the
diagrams `T i j` in the holes of `F` and the composite record, in the holes of `D`, of the
composite records of the `T i j` in the holes of the `E i` are records of one diagram. -/
theorem composite_assoc_iso {D : OrientedPlanarArcCode (Fin d) ss s} {e : Fin d → ℕ}
    {ts : ∀ i, Fin (e i) → List Bool} {E : ∀ i, OrientedPlanarArcCode (Fin (e i)) (ts i) (ss i)}
    {F : OrientedPlanarArcCode (Fin (∑ i, e i))
      (fun c => ts (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) s}
    (hF : D.IsSubst E finSigmaFinEquiv F) (T : ∀ i j, OrientedTangleDiagram (ts i j))
    {n : Fin d → ℕ} {K : ∀ i, (E i).PieceRegion (T i) → Fin (n i)}
    (hK : ∀ i, (E i).IsRegionGluing (T i) (K i))
    (κ : ∀ i, Fin (Fintype.card ((E i).SeamLoop (T i))) ≃ (E i).SeamLoop (T i)) {m m' : ℕ}
    {J : D.PieceRegion (fun i => (E i).composite (T i) (K i) (κ i) (hK i)) → Fin m}
    (hJ : D.IsRegionGluing (fun i => (E i).composite (T i) (K i) (κ i) (hK i)) J)
    (ν : Fin (Fintype.card (D.SeamLoop fun i => (E i).composite (T i) (K i) (κ i) (hK i))) ≃
      D.SeamLoop fun i => (E i).composite (T i) (K i) (κ i) (hK i))
    {J' : F.PieceRegion (fun c => T (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) →
      Fin m'}
    (hJ' : F.IsRegionGluing (fun c => T (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2)
      J')
    (ν' : Fin (Fintype.card
        (F.SeamLoop fun c => T (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2)) ≃
      F.SeamLoop fun c => T (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) :
    (F.composite (fun c => T (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2) J' ν'
      hJ').Iso (D.composite (fun i => (E i).composite (T i) (K i) (κ i) (hK i)) J ν hJ) :=
  OrientedPlanarArcCode.IsActOriented.assoc hF
    (fun i => OrientedPlanarArcCode.isActOriented_composite (hK i) (κ i))
    (OrientedPlanarArcCode.isActOriented_composite hJ ν)
    (OrientedPlanarArcCode.isActOriented_composite hJ' ν')

/-- A family `X i j` in the order of the holes of a substituted diagram: its hole `c` is the
hole `j` of the diagram placed into the hole `i`, where `(i, j)` is `finSigmaFinEquiv.symm c`. -/
def flat {e : Fin d → ℕ} {α : ∀ i, Fin (e i) → Type} (X : ∀ i j, α i j) (c : Fin (∑ i, e i)) :
    α (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2 :=
  X (finSigmaFinEquiv.symm c).1 (finSigmaFinEquiv.symm c).2

/-- The composite record of the diagrams `T i j` in the holes of `E i`, for each `i`. -/
def rowComposite {e : Fin d → ℕ} {ts : ∀ i, Fin (e i) → List Bool}
    (E : ∀ i, OrientedPlanarArcCode (Fin (e i)) (ts i) (ss i))
    (T : ∀ i j, OrientedTangleDiagram (ts i j)) {n : Fin d → ℕ}
    (K : ∀ i, (E i).PieceRegion (T i) → Fin (n i))
    (κ : ∀ i, Fin (Fintype.card ((E i).SeamLoop (T i))) ≃ (E i).SeamLoop (T i))
    (hK : ∀ i, (E i).IsRegionGluing (T i) (K i)) (i : Fin d) : OrientedTangleDiagram (ss i) :=
  (E i).composite (T i) (K i) (κ i) (hK i)

/-- **Composition is associative**, with the families named: the composite record of the
diagrams `flat T` in the holes of the substituted diagram `F` and the composite record of the
composite records `rowComposite E T K κ hK` in the holes of `D` are records of one diagram. -/
theorem composite_flat_iso {D : OrientedPlanarArcCode (Fin d) ss s} {e : Fin d → ℕ}
    {ts : ∀ i, Fin (e i) → List Bool} {E : ∀ i, OrientedPlanarArcCode (Fin (e i)) (ts i) (ss i)}
    {F : OrientedPlanarArcCode (Fin (∑ i, e i)) (flat ts) s}
    (hF : D.IsSubst E finSigmaFinEquiv F) (T : ∀ i j, OrientedTangleDiagram (ts i j))
    {n : Fin d → ℕ} {K : ∀ i, (E i).PieceRegion (T i) → Fin (n i)}
    (hK : ∀ i, (E i).IsRegionGluing (T i) (K i))
    (κ : ∀ i, Fin (Fintype.card ((E i).SeamLoop (T i))) ≃ (E i).SeamLoop (T i)) {m m' : ℕ}
    {J : D.PieceRegion (rowComposite E T K κ hK) → Fin m}
    (hJ : D.IsRegionGluing (rowComposite E T K κ hK) J)
    (ν : Fin (Fintype.card (D.SeamLoop (rowComposite E T K κ hK))) ≃
      D.SeamLoop (rowComposite E T K κ hK))
    {J' : F.PieceRegion (flat T) → Fin m'} (hJ' : F.IsRegionGluing (flat T) J')
    (ν' : Fin (Fintype.card (F.SeamLoop (flat T))) ≃ F.SeamLoop (flat T)) :
    (F.composite (flat T) J' ν' hJ').Iso (D.composite (rowComposite E T K κ hK) J ν hJ) :=
  composite_assoc_iso hF T hK κ hJ ν hJ' ν'

/-- **Composition descends to oriented tangles.**  If the diagrams `T i` and `T' i` draw the
same oriented tangle for every hole `i`, then so do their composite records. -/
theorem mk_composite_eq {D : OrientedPlanarArcCode (Fin d) ss s}
    {T T' : ∀ i, OrientedTangleDiagram (ss i)}
    (h : ∀ i, OrientedTangle.mk (T i) = OrientedTangle.mk (T' i)) {m m' : ℕ}
    {J : D.PieceRegion T → Fin m} (hJ : D.IsRegionGluing T J)
    (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T)
    {J' : D.PieceRegion T' → Fin m'} (hJ' : D.IsRegionGluing T' J')
    (ν' : Fin (Fintype.card (D.SeamLoop T')) ≃ D.SeamLoop T') :
    OrientedTangle.mk (D.composite T J ν hJ) = OrientedTangle.mk (D.composite T' J' ν' hJ') :=
  OrientedTangle.mk_eq_of_isActOriented (OrientedPlanarArcCode.isActOriented_composite hJ ν)
    (OrientedPlanarArcCode.isActOriented_composite hJ' ν') h

/-- **The composite records are the operations of an oriented planar algebra on the oriented
tangles**: there is an oriented planar algebra in which the oriented planar arc diagram with a
record `D` sends the oriented tangles drawn by diagrams `T i` to the oriented tangle drawn by
their composite record, whatever the numbering.  So composition descends to tangles, and on
tangles the radial diagrams act as identities and composition is associative. -/
theorem exists_op_mk_eq_mk_composite : ∃ C : OrientedPlanarAlgebra OrientedTangle,
    ∀ {d : ℕ} {ss : Fin d → List Bool} {s : List Bool} (D : OrientedPlanarArcCode (Fin d) ss s)
      (T : ∀ i, OrientedTangleDiagram (ss i)) {m : ℕ} (J : D.PieceRegion T → Fin m)
      (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T) (hJ : D.IsRegionGluing T J),
      C.op (OrientedPlanarArcDiagram.mk D) (fun i => OrientedTangle.mk (T i)) =
        OrientedTangle.mk (D.composite T J ν hJ) :=
  ⟨OrientedTangle.planarAlgebra, OrientedTangle.isPlanarAlgebra_planarAlgebra⟩

end Laws

/-! ### Maps that do not number the regions -/

/-- The closed strand has two regions: a map that gives all regions of the strand and of
`handle r` one number glues regions that no seam joins. -/
theorem not_isRegionGluing_const (r : Fin 2) :
    ¬ (handle r).IsRegionGluing (fun _ => arc) (fun _ => (0 : Fin 1)) :=
  fun h => absurd (regions_eq_of_isRegionGluing h (isRegionGluing_strandJ r)) (by decide)

/-- A map that keeps the regions of the strand apart from those of `handle r` does not glue
them across the seam. -/
theorem not_isRegionGluing_apart (r : Fin 2) :
    ¬ (handle r).IsRegionGluing (fun _ => arc)
      (Sum.elim (Fin.castAdd 2) fun y => Fin.natAdd 2 y.2 : _ → Fin (2 + 2)) :=
  fun h => absurd (h.2.1 0 0) (by clear h; revert r; decide)

/-- A numbering uses every number: the numbering `strandJ` with a third number that no region
gets does not number the regions. -/
theorem not_isRegionGluing_spare (r : Fin 2) :
    ¬ (handle r).IsRegionGluing (fun _ => arc) (fun a => Fin.castSucc (strandJ r a)) :=
  fun h => absurd (h.1 (Fin.last 2)) (by clear h; revert r; decide)

end BarNatan.TangleCompositeSanity
