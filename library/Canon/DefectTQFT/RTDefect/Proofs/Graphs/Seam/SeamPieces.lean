/-
Networks of the pieces of a glued sheet, read at its seams.
-/
import Canon.DefectTQFT.Proofs.RTDefect.Model
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.PieceCollar
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.SidePart
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.SheetNetwork
import Canon.DefectTQFT.RTDefect.Proofs.Topology.PieceUnion
import Canon.Lemmas.DefectTQFT.FRS.FrobeniusNetwork

/-!
# The networks of pieces at their seams

A sheet is a union of pieces with networks of the prescription.  Over a common circle each piece
has one field, whose leg is given up; the coupons over these circles are recorded as vertices and
have the shapes of waiting squares, those over the other circles keep their kinds.

## Main definitions

* `FieldTheoryResults.RTDefect.SeamPieces`: the pieces with their networks.
* `FieldTheoryResults.RTDefect.SeamPieces.sideKind`, `FieldTheoryResults.RTDefect.SeamPieces.side`: their parts.

## Main results

* `FieldTheoryResults.RTDefect.SeamPieces.depth_le_iff`: the collar of the sheet in a piece.
* `FieldTheoryResults.RTDefect.SeamPieces.kept_coupon_iff`: the coupons over the other circles.
-/

open Set Function CategoryTheory MonoidalCategory MonObj ComonObj
open DefectTQFT.FRS DefectTQFT.RTDefect
open RibbonGraphB (level unitSquare)

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A]

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] in
/-- The vertex on a segment of the regular module is the comultiplication. -/
theorem boundaryVertexMorphism_regular :
    boundaryVertexMorphism A (Mod.regular A).X = Δ[A] := by
  show (λ_ A).inv ≫ pairMorphism A ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] = Δ[A]
  have h : pairMorphism A = DefectTQFT.FrobeniusNetwork.copairing A := rfl
  rw [h, DefectTQFT.FrobeniusNetwork.copairing_whiskerRight_mul, Iso.inv_hom_id_assoc]

open scoped Manifold ContDiff

/-- A union of pieces with networks of the prescription and one field over each common circle. -/
structure SeamPieces (Y : WorldSheet k A) where
  /-- The pieces. -/
  Index : Type
  [finiteIndex : Finite Index]
  /-- The common circles. -/
  Seam : Type
  [finiteSeam : Finite Seam]
  /-- The sheets of the pieces. -/
  sheet : Index → WorldSheet k A
  /-- They are walls. -/
  wall : ∀ i, IsWallSheet (sheet i)
  /-- So is the whole sheet. -/
  wall' : IsWallSheet Y
  /-- Their union with collars. -/
  union : PieceUnion (Λ := Seam) Y.carrier fun i => (sheet i).carrier
  /-- The two sides of a circle are different pieces. -/
  own_ne : ∀ l, union.own l false ≠ union.own l true
  /-- The doubles. -/
  double : ∀ i, Double (sheet i)
  /-- The networks. -/
  net : ∀ i, Network (sheet i)
  /-- They follow the prescription. -/
  isFRS : ∀ i, (net i).IsFRS (double i)
  /-- Their boundaries are shifted into the collars. -/
  shifted : ∀ i, (net i).IsShiftedBoundary (union.depth i) (union.proj i)
  /-- Their faces are discs. -/
  faces : ∀ i, HasDiscFaces (union.depth i) (net i).shadow
  /-- The insertion over a common circle. -/
  port : ∀ l s, (sheet (union.own l s)).Bdry
  /-- It is at the point over `1`. -/
  bdryPt_port : ∀ l s, (sheet (union.own l s)).bdryPt (port l s) = union.rim l s 1
  /-- There is no other insertion over a common circle. -/
  port_cases : ∀ i b, (sheet i).bdryPt b ∈ union.kept i ∨
    ∃ l s, (⟨union.own l s, port l s⟩ : Σ i, (sheet i).Bdry) = ⟨i, b⟩
  /-- The insertions elsewhere are insertions of the whole. -/
  insertion : ∀ i b, (sheet i).bdryPt b ∈ union.kept i → Y.Bdry
  /-- They are at their points. -/
  bdryPt_insertion : ∀ i b h,
    Y.bdryPt (insertion i b h) = union.map i ((sheet i).bdryPt b)
  /-- Every insertion of the whole is one of them. -/
  exists_insertion : ∀ b', ∃ i b h, insertion i b h = b'
  /-- The maps are smooth. -/
  smooth : ∀ i x, ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (union.map i) x
  /-- They are immersions. -/
  immersion : ∀ i x, Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) (union.map i) x)
  /-- Inside they keep the orientation. -/
  preserves : ∀ i, ∀ x ∈ (𝓡∂ 2).interior (sheet i).carrier,
    (sheet i).orientation.PreservesAt Y.orientation (union.map i) x

namespace SeamPieces

variable {Y : WorldSheet k A} (S : SeamPieces Y)

instance : Finite S.Index := S.finiteIndex

instance : Finite S.Seam := S.finiteSeam

/-- A piece has no bulk insertion. -/
instance instIsEmptyBulk (i : S.Index) : IsEmpty (S.sheet i).Bulk := (S.wall i).isEmpty_bulk

/-- A point of the kept part has its circle in it. -/
theorem mem_kept_iff_of_component {i : S.Index} {p q : (S.sheet i).carrier}
    (h : p ∈ connectedComponentIn ((𝓡∂ 2).boundary (S.sheet i).carrier) q) :
    p ∈ S.union.kept i ↔ q ∈ S.union.kept i := by
  have key : ∀ {p q : (S.sheet i).carrier},
      p ∈ connectedComponentIn ((𝓡∂ 2).boundary (S.sheet i).carrier) q →
        q ∈ S.union.kept i → p ∈ S.union.kept i := fun {p q} h hq => by
    refine (S.union.mem_kept_iff i p).2 ⟨connectedComponentIn_subset _ _ h, fun l s z e => ?_⟩
    obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
    obtain rfl := eq_of_heq e
    have hcomp := (connectedComponentIn_eq h).trans
      (connectedComponentIn_eq ((S.union.range_rim l s).subset (mem_range_self z))).symm
    have hq' := mem_connectedComponentIn ((S.union.mem_kept_iff _ q).1 hq).1
    rw [hcomp, ← S.union.range_rim] at hq'
    obtain ⟨z', rfl⟩ := hq'
    exact ((S.union.mem_kept_iff _ _).1 hq).2 l s z' rfl
  refine ⟨fun hp => key ?_ hp, key h⟩
  rw [← connectedComponentIn_eq h]
  exact mem_connectedComponentIn (by
    by_contra hq
    rw [connectedComponentIn_eq_empty hq] at h
    exact h)

/-- Points inside a piece are on no common circle. -/
theorem ne_rim_of_interior {i : S.Index} {x : (S.sheet i).carrier}
    (hx : x ∈ (𝓡∂ 2).interior (S.sheet i).carrier) (l : S.Seam) (s : Bool) (z : Circle) :
    (⟨S.union.own l s, S.union.rim l s z⟩ : Σ i, (S.sheet i).carrier) ≠ ⟨i, x⟩ := fun e => by
  obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
  exact disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary hx
    (eq_of_heq e ▸ S.union.rim_mem_boundary l s z)

/-- The image of a kept boundary point is on the boundary. -/
theorem map_mem_boundary {i : S.Index} {x : (S.sheet i).carrier} (hx : x ∈ S.union.kept i) :
    S.union.map i x ∈ (𝓡∂ 2).boundary Y.carrier := by
  obtain ⟨hb, hne⟩ := (S.union.mem_kept_iff i x).1 hx
  exact ((S.union.isLocalDiffeomorphAt i x hne).isBoundaryPoint_iff (by simp)).1 hb

/-- A kept point which is no insertion goes to no insertion. -/
theorem map_notMem_range {i : S.Index} {x : (S.sheet i).carrier} (hx : x ∈ S.union.kept i)
    (hn : x ∉ range (S.sheet i).bdryPt) : S.union.map i x ∉ range Y.bdryPt := by
  rintro ⟨b', hb'⟩
  obtain ⟨j, b, h, rfl⟩ := S.exists_insertion b'
  rw [S.bdryPt_insertion] at hb'
  obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 (S.union.eq_of_map_eq (p := ⟨i, x⟩)
    (q := ⟨j, (S.sheet j).bdryPt b⟩) hb'.symm ((S.union.mem_kept_iff i x).1 hx).2)
  exact hn ⟨b, (eq_of_heq e).symm⟩

open Classical in
/-- The kind of a coupon of a piece in the whole. -/
def sideKind (i : S.Index) (c : Fin (S.net i).graph.coupons) : CouponKind Y :=
  match (S.net i).kind c with
  | .edge => .edge
  | .boundaryVertex y =>
      if h : y.1 ∈ S.union.kept i then
        .boundaryVertex ⟨_, S.map_mem_boundary h, S.map_notMem_range h y.2.2⟩
      else .vertex
  | .boundaryField b =>
      if h : (S.sheet i).bdryPt b ∈ S.union.kept i then .boundaryField (S.insertion i b h)
      else .vertex
  | _ => .vertex

/-- The leg over a common circle. -/
theorem exists_leg (l : S.Seam) (s : Bool) :
    ∃ r, (S.net _).IsBoundaryLeg (S.port l s) r := by
  obtain ⟨c, hc, -⟩ := (S.isFRS _).1.2.2.2.1 (S.port l s)
  obtain ⟨r, hr⟩ := (S.net _).exists_bottom ((S.isFRS _).1.1 c) (i := 1)
    (by rw [hc]; simp [CouponKind.bottom])
  exact ⟨r, c, hc, hr⟩

/-- The leg over a common circle. -/
def leg (l : S.Seam) (s : Bool) : Fin (S.net (S.union.own l s)).graph.ribbons :=
  (S.exists_leg l s).choose

/-- It is the leg of the field there. -/
theorem isBoundaryLeg_leg (l : S.Seam) (s : Bool) :
    (S.net _).IsBoundaryLeg (S.port l s) (S.leg l s) :=
  (S.exists_leg l s).choose_spec

/-- A leg determines its insertion and an insertion its leg. -/
theorem boundaryLeg_unique {i : S.Index} {b b' : (S.sheet i).Bdry}
    {r r' : Fin (S.net i).graph.ribbons} (h : (S.net i).IsBoundaryLeg b r)
    (h' : (S.net i).IsBoundaryLeg b' r') : b = b' ↔ r = r' := by
  obtain ⟨c, hc, hr⟩ := h
  obtain ⟨c', hc', hr'⟩ := h'
  constructor
  · rintro rfl
    obtain rfl := ((S.isFRS i).1.2.2.2.1 b).unique hc hc'
    exact congrArg Prod.fst (Option.some.inj (hr.symm.trans hr'))
  · rintro rfl
    obtain rfl := coupon_eq_of_mem_legs (List.mem_of_getElem? hr) (List.mem_of_getElem? hr')
    simpa using hc.symm.trans hc'

/-- The ports are different. -/
theorem port_injective {l l' : S.Seam} {s s' : Bool}
    (h : (⟨S.union.own l s, S.port l s⟩ : Σ i, (S.sheet i).Bdry) =
      ⟨S.union.own l' s', S.port l' s'⟩) : l = l' ∧ s = s' := by
  have h' := congrArg
    (fun p : Σ i, (S.sheet i).Bdry => (⟨p.1, (S.sheet p.1).bdryPt p.2⟩ : Σ i, (S.sheet i).carrier))
    h
  simp only [S.bdryPt_port] at h'
  exact Prod.mk.inj (Prod.mk.inj (S.union.injective_rim
    (a₁ := ((l, s), (1 : Circle))) (a₂ := ((l', s'), (1 : Circle))) h')).1

/-- The point over `1` is not kept. -/
theorem port_notMem_kept (l : S.Seam) (s : Bool) :
    (S.sheet _).bdryPt (S.port l s) ∉ S.union.kept (S.union.own l s) := fun h =>
  ((S.union.mem_kept_iff _ _).1 h).2 l s 1 (by rw [S.bdryPt_port])

/-- The legs given up in a piece. -/
abbrev SlotRibbon (i : S.Index) : Type :=
  {r : Fin (S.net i).graph.ribbons //
    ∃ l s, (⟨S.union.own l s, S.leg l s⟩ : Σ i, Fin (S.net i).graph.ribbons) = ⟨i, r⟩}

/-- Their number. -/
def slotCount (i : S.Index) : ℕ := Nat.card (S.SlotRibbon i)

/-- The ribbon at a slot. -/
def slotRibbon (i : S.Index) (j : Fin (S.slotCount i)) : Fin (S.net i).graph.ribbons :=
  ((Finite.equivFin (S.SlotRibbon i)).symm j).1

/-- Different slots have different ribbons. -/
theorem slotRibbon_injective (i : S.Index) : Function.Injective (S.slotRibbon i) :=
  Subtype.val_injective.comp (Finite.equivFin (S.SlotRibbon i)).symm.injective

/-- The slots are at the legs over common circles. -/
theorem mem_range_slotRibbon {i : S.Index} {r : Fin (S.net i).graph.ribbons} :
    r ∈ range (S.slotRibbon i) ↔
      ∃ l s, (⟨S.union.own l s, S.leg l s⟩ : Σ i, Fin (S.net i).graph.ribbons) = ⟨i, r⟩ := by
  refine ⟨?_, fun h => ⟨Finite.equivFin (S.SlotRibbon i) ⟨r, h⟩, by simp [slotRibbon]⟩⟩
  rintro ⟨j, rfl⟩
  exact ((Finite.equivFin (S.SlotRibbon i)).symm j).2

/-- A leg which is given up starts at a circle, ends at its field and is no module ribbon. -/
theorem slotRibbon_spec (i : S.Index) (j : Fin (S.slotCount i)) :
    ∃ b, (S.net i).IsBoundaryLeg b (S.slotRibbon i j) ∧ (S.sheet i).bdryPt b ∉ S.union.kept i := by
  obtain ⟨l, s, e⟩ := S.mem_range_slotRibbon.1 (mem_range_self j)
  obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
  exact ⟨S.port l s, eq_of_heq e ▸ S.isBoundaryLeg_leg l s, S.port_notMem_kept l s⟩

/-- Every piece is placed by its map. -/
theorem isPlacedPiece (i : S.Index) : IsPlacedPiece (S.net i) (S.union.map i) where
  slice r s hs := strand_snd_eq_zero (S.isFRS i) r hs
  framing r s hs := framing_eq_vertical (S.isFRS i) (S.wall i).positive r hs
  upward c top b hb := by
    obtain ⟨bot, tp, ⟨h1, h2⟩, -⟩ := (S.isFRS i).1.1 c
    cases top
    · rw [h1] at hb
      obtain ⟨r, -, rfl⟩ := List.mem_map.1 hb
      rfl
    · rw [h2] at hb
      obtain ⟨r, -, rfl⟩ := List.mem_map.1 hb
      rfl
  injOn x _ y _ e := by
    rcases S.union.eq_cases ⟨i, x⟩ ⟨i, y⟩ e with h | ⟨l, s, z, h, h'⟩
    · exact eq_of_heq (Sigma.mk.inj_iff.1 h).2
    · have h1 : i = S.union.own l s := congrArg Sigma.fst h
      have h2 : i = S.union.own l (!s) := congrArg Sigma.fst h'
      exact absurd (h1.symm.trans h2) (by cases s <;> simp [S.own_ne l, (S.own_ne l).symm])
  smooth x _ := S.smooth i x
  immersion x _ := S.immersion i x
  interior c q hq := by
    have hi := (S.net i).plaque_interior c q hq
    by_contra h
    have hb := (𝓡∂ 2).compl_interior.subset h
    exact disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary hi
      (((S.union.isLocalDiffeomorphAt i _ (S.ne_rim_of_interior hi)).isBoundaryPoint_iff
        (by simp)).2 hb)
  positive c q hq := S.preserves i _ ((S.net i).plaque_interior c q hq)

/-- The slot points of a piece. -/
def slotPt (i : S.Index) (j : Fin (S.slotCount i)) : Y.carrier :=
  S.union.map i ((S.net i).strand (S.slotRibbon i j) (level true)).1

/-- **The part of a piece**, without the legs over common circles. -/
def side (i : S.Index) : LocalPart Y (S.slotCount i) (S.slotPt i)
    (fun j => slotVec (S.net i) (S.union.map i) (S.slotRibbon i j)) (fun _ => false)
    (fun j => (S.net i).colouring.ribbon (S.slotRibbon i j)) :=
  sidePart (S.isPlacedPiece i) (S.sideKind i) (S.slotRibbon i) (S.slotRibbon_injective i)
    (fun j => by
      obtain ⟨b, ⟨c, -, hr⟩, -⟩ := S.slotRibbon_spec i j
      exact ⟨c, List.mem_of_getElem? hr⟩)
    fun j c hc => by
      obtain ⟨b, hb, -⟩ := S.slotRibbon_spec i j
      exact (((S.isFRS i).1.2.2.2.2.2 _ false).2 ⟨rfl, Or.inr ⟨b, hb⟩⟩).2 c true hc

/-- The points of a piece which stay. -/
def core (i : S.Index) : Set (S.sheet i).carrier :=
  (⋃ c, (S.net i).plaque c '' unitSquare) ∪
    ⋃ r ∈ (range (S.slotRibbon i))ᶜ, (fun s => ((S.net i).strand r s).1) '' Icc 0 1

/-- The points of the part. -/
theorem image_side (i : S.Index) : (S.side i).image = S.union.map i '' S.core i :=
  image_sidePart _ _ _ _ _ _

/-- They avoid the common circles. -/
theorem core_ne_rim {i : S.Index} {x : (S.sheet i).carrier} (hx : x ∈ S.core i) (l : S.Seam)
    (s : Bool) (z : Circle) :
    (⟨S.union.own l s, S.union.rim l s z⟩ : Σ i, (S.sheet i).carrier) ≠ ⟨i, x⟩ := by
  rcases hx with hx | hx
  · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hx
    exact S.ne_rim_of_interior ((S.net i).plaque_interior c q hq) l s z
  · obtain ⟨r, hr, u, hu, rfl⟩ := mem_iUnion₂.1 hx
    rcases hu.1.eq_or_lt with rfl | h0
    · by_cases hf : (S.net i).graph.IsFree (r, false)
      · obtain ⟨-, hb⟩ := ((S.isFRS i).1.2.2.2.2.2 r false).1 hf
        obtain ⟨b, hb⟩ := hb.resolve_left fun ⟨p, _⟩ => isEmptyElim p
        have hkept : (S.sheet i).bdryPt b ∈ S.union.kept i :=
          (S.port_cases i b).resolve_right fun ⟨m, t, e⟩ => hr (S.mem_range_slotRibbon.2 (by
            obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
            obtain rfl := eq_of_heq e
            exact ⟨m, t, by rw [((S.boundaryLeg_unique (S.isBoundaryLeg_leg m t) hb).1 rfl)]⟩))
        intro e
        refine ((S.union.mem_kept_iff i _).1 hkept).2 l s z (e.trans ?_)
        simp only [((S.isFRS i).2.1.2.2.1 b r hb).1]
      · obtain ⟨c, q, hq, he⟩ := (S.net i).exists_plaque_eq_of_not_isFree hf
        have : ((S.net i).strand r 0).1 = (S.net i).plaque c q := congrArg Prod.fst he
        simp only [this]
        exact S.ne_rim_of_interior ((S.net i).plaque_interior c q hq) l s z
    · exact S.ne_rim_of_interior
        (((S.isFRS i).2.1.1 r (isPlanar_of_isEmpty r)).2 u ⟨h0, hu.2⟩) l s z

/-- A point which stays is the image of no other. -/
theorem eq_of_map_core {i j : S.Index} {x : (S.sheet i).carrier} {y : (S.sheet j).carrier}
    (hx : x ∈ S.core i) (h : S.union.map i x = S.union.map j y) :
    (⟨i, x⟩ : Σ i, (S.sheet i).carrier) = ⟨j, y⟩ :=
  S.union.eq_of_map_eq (p := ⟨i, x⟩) (q := ⟨j, y⟩) h (S.core_ne_rim hx)

variable {D : Y.carrier → ℝ} (hD : ∀ y, D y ≤ 1 ↔ ∃ i, ∃ x ∈ collarOver (S.union.depth i)
  (S.union.proj i) (S.union.kept i), S.union.map i x = y)

include hD in
/-- The collar of the sheet meets a piece in the collar over its kept part. -/
theorem depth_le_iff {i : S.Index} {x : (S.sheet i).carrier} :
    D (S.union.map i x) ≤ 1 ↔
      x ∈ collarOver (S.union.depth i) (S.union.proj i) (S.union.kept i) := by
  refine ⟨fun h => ?_, fun h => (hD _).2 ⟨i, x, h, rfl⟩⟩
  obtain ⟨j, y, hy, e⟩ := (hD _).1 h
  obtain ⟨rfl, e'⟩ := Sigma.mk.inj_iff.1
    (S.union.eq_of_map_eq (p := ⟨j, y⟩) (q := ⟨i, x⟩) e (S.union.ne_rim_of_kept hy))
  exact eq_of_heq e' ▸ hy

/-- The point which names a boundary coupon. -/
def IsOver (i : S.Index) (c : Fin (S.net i).graph.coupons) (p : (S.sheet i).carrier) : Prop :=
  (∃ y, (S.net i).kind c = .boundaryVertex y ∧ p = y.1) ∨
    ∃ b, (S.net i).kind c = .boundaryField b ∧ p = (S.sheet i).bdryPt b

/-- A boundary coupon is over one point. -/
theorem exists_isOver {i : S.Index} {c : Fin (S.net i).graph.coupons}
    (hc : IsBoundaryCoupon (S.net i) c) : ∃ p, S.IsOver i c p := by
  rcases hc with ⟨y, hy⟩ | ⟨b, hb⟩
  exacts [⟨_, Or.inl ⟨y, hy, rfl⟩⟩, ⟨_, Or.inr ⟨b, hb, rfl⟩⟩]

/-- In the collar a boundary coupon lies over the circle of its point. -/
theorem proj_mem_of_isOver {i : S.Index} {c : Fin (S.net i).graph.coupons}
    {p : (S.sheet i).carrier} (hp : S.IsOver i c p) {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (hd : S.union.depth i ((S.net i).plaque c q) ≤ 1) :
    S.union.proj i ((S.net i).plaque c q) ∈ S.union.kept i ↔ p ∈ S.union.kept i := by
  refine S.mem_kept_iff_of_component ?_
  rcases hp with ⟨y, hy, rfl⟩ | ⟨b, hb, rfl⟩
  · exact proj_vertex_mem (S.isFRS i) (S.union.isCollar i) (S.shifted i) hy hq hd
  · exact proj_field_mem (S.isFRS i) (S.union.isCollar i) (S.shifted i) hb hq hd

/-- The coupon keeps the kind of a boundary coupon exactly over a kept circle. -/
theorem kept_coupon_iff {i : S.Index} {c : Fin (S.net i).graph.coupons}
    {p : (S.sheet i).carrier} (hp : S.IsOver i c p) :
    ((∃ y, S.sideKind i c = .boundaryVertex y) ∨ ∃ b, S.sideKind i c = .boundaryField b) ↔
      p ∈ S.union.kept i := by
  rcases hp with ⟨y, hy, rfl⟩ | ⟨b, hb, rfl⟩
  · by_cases h : y.1 ∈ S.union.kept i
    · simp only [sideKind, hy, h, iff_true]
      exact Or.inl ⟨_, rfl⟩
    · simp [sideKind, hy, h]
  · by_cases h : (S.sheet i).bdryPt b ∈ S.union.kept i
    · simp only [sideKind, hb, h, iff_true]
      exact Or.inr ⟨_, rfl⟩
    · simp [sideKind, hb, h]

/-- A coupon which keeps the kind of a boundary coupon is one. -/
theorem isBoundaryCoupon_of_sideKind {i : S.Index} {c : Fin (S.net i).graph.coupons}
    (h : (∃ y, S.sideKind i c = .boundaryVertex y) ∨ ∃ b, S.sideKind i c = .boundaryField b) :
    IsBoundaryCoupon (S.net i) c := by
  match hk : (S.net i).kind c with
  | .boundaryVertex y => exact Or.inl ⟨y, hk⟩
  | .boundaryField b => exact Or.inr ⟨b, hk⟩
  | .vertex => simp [sideKind, hk] at h
  | .edge => simp [sideKind, hk] at h
  | .pair b => exact isEmptyElim b
  | .bulkField b => exact isEmptyElim b

end SeamPieces

end FieldTheoryResults.RTDefect

end
