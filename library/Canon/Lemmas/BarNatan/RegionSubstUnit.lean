/-
Planar arc diagrams: the radial diagrams are units for placing diagrams into holes.
-/
import Canon.BarNatan.PlanarArcDiagram
import Canon.Lemmas.BarNatan.PlanarArcDiagram
import Canon.Lemmas.BarNatan.RegionRadial
import Canon.Lemmas.BarNatan.RegionSubstClass
import Canon.Lemmas.BarNatan.TangleAct

/-!
# The radial diagrams are units for placing diagrams into holes

Placing the radial diagrams into all the holes of a planar arc diagram gives the diagram back,
and so does placing a planar arc diagram into the hole of a radial diagram.

## Main results

* `BarNatan.ArcDiagram.reindex_subst_radial`: the wiring diagram obtained by placing radial
  diagrams into all the holes of a wiring diagram is that wiring diagram.
* `BarNatan.ArcDiagram.reindex_radial_subst`: the wiring diagram obtained by placing a wiring
  diagram into the hole of a radial diagram is that wiring diagram.
* `BarNatan.PlanarArcCode.isGluing_radialInGlue`, `BarNatan.PlanarArcCode.isSubst_radial_right`:
  a record with records of radial diagrams placed into all its holes is a record of the result,
  its regions being glued by `BarNatan.PlanarArcCode.radialInGlue`.
* `BarNatan.PlanarArcCode.isGluing_radialOutGlue`, `BarNatan.PlanarArcCode.isSubst_radial_left`:
  a record placed into the hole of a record of a radial diagram is a record of the result, its
  regions being glued by `BarNatan.PlanarArcCode.radialOutGlue`.
-/

namespace BarNatan

namespace ArcDiagram

section RadialInside

variable {ι : Type} {ks : ι → ℕ} {k : ℕ}

/-- The marked points that remain after placing radial diagrams into the holes of a diagram, as
marked points of the diagram. -/
def radialInProj : ArcEnd (Σ _ : ι, Fin 1) (fun x => ks x.1) k → ArcEnd ι ks k :=
  Sum.map id fun y => ⟨y.1.1, y.2⟩

/-- The marked points of a diagram, as marked points of the diagram obtained by placing radial
diagrams into its holes. -/
def radialInIncl : ArcEnd ι ks k → ArcEnd (Σ _ : ι, Fin 1) (fun x => ks x.1) k :=
  Sum.map id fun y => ⟨⟨y.1, 0⟩, y.2⟩

/-- A marked point of a diagram is recovered from the marked point of the diagram obtained by
placing radial diagrams into its holes. -/
theorem radialInProj_radialInIncl (w : ArcEnd ι ks k) : radialInProj (radialInIncl w) = w := by
  rcases w with q | ⟨j, p⟩ <;> rfl

/-- Placing radial diagrams into the holes of a diagram creates no closed curve. -/
theorem isEmpty_substLoop_radial_right (D : ArcDiagram ι ks k) :
    IsEmpty (SubstLoop D fun i => radial (ks i)) := by
  have ha := substArc_involutive D fun i => radial (ks i)
  have hb := substSeam_involutive (ι := ι) (ks := ks) (k := k) (κ := fun _ => Fin 1)
    (ls := fun i _ => ks i)
  refine ⟨fun c => ?_⟩
  obtain ⟨c, hc⟩ : ClosedCurve ha hb := c
  obtain ⟨x, rfl⟩ := Quotient.exists_rep c
  rcases x with (q | ⟨i, p⟩) | ⟨i, (p | y)⟩
  · exact hc _ rfl rfl
  · refine hc (Sum.inr ⟨i, Sum.inr ⟨0, p⟩⟩) (Quotient.sound ?_) rfl
    exact (curveSetoid ha hb).symm (Or.inl ⟨1, by rw [zpow_one, throughPerm_apply]; rfl⟩)
  · refine hc (Sum.inr ⟨i, Sum.inr ⟨0, p⟩⟩) (Quotient.sound ?_) rfl
    exact (curveSetoid ha hb).symm (Or.inr ⟨1, by rw [zpow_one, throughPerm_apply, hb]; rfl⟩)
  · exact hc _ rfl rfl

variable [DecidableEq ι]

/-- In a diagram with radial diagrams placed into its holes, the curve that continues an arc of
the diagram reaches the end of this arc on the outer circle or, through a radial arc, at a
hole. -/
theorem iterate_throughStep_radial (D : ArcDiagram ι ks k) (w : ArcEnd ι ks k) :
    ∃ m, (throughStep (substArc D fun i => radial (ks i)) substSeam)^[m] (Sum.inl w) =
      substIncl (radialInIncl w) := by
  rcases w with q | ⟨i, p⟩
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

variable [Fintype ι]

/-- The arcs of the diagram obtained by placing radial diagrams into the holes of a diagram are
the arcs of that diagram. -/
theorem radialInProj_subst_pair (D : ArcDiagram ι ks k)
    (z : ArcEnd (Σ _ : ι, Fin 1) (fun x => ks x.1) k) :
    radialInProj ((D.subst fun i => radial (ks i)).pair z) = D.pair (radialInProj z) := by
  have ha := substArc_involutive D fun i => radial (ks i)
  have hb := substSeam_involutive (ι := ι) (ks := ks) (k := k) (κ := fun _ => Fin 1)
    (ls := fun i _ => ks i)
  have key : through (substArc D fun i => radial (ks i)) substSeam (substIncl z) =
      substIncl (radialInIncl (D.pair (radialInProj z))) := by
    rcases z with q | ⟨⟨i, j⟩, p⟩
    · obtain ⟨m, hm⟩ := iterate_throughStep_radial D (D.pair (Sum.inl q))
      exact through_eq_of_iterate ha hb rfl m hm (substSeam_substIncl _)
    · obtain ⟨m, hm⟩ := iterate_throughStep_radial D (D.pair (Sum.inr ⟨i, p⟩))
      exact through_eq_of_iterate ha hb rfl (m + 1) hm (substSeam_substIncl _)
  rw [← substIncl_subst_pair] at key
  have h2 := congrArg (substProj z) key
  rw [substProj_substIncl, substProj_substIncl] at h2
  rw [h2, radialInProj_radialInIncl]

/-- The wiring diagram obtained by placing radial diagrams into all the holes of a wiring
diagram is that wiring diagram. -/
theorem reindex_subst_radial (D : ArcDiagram ι ks k) :
    (D.subst fun i => radial (ks i)).reindex (Equiv.sigmaUnique ι fun _ => Fin 1) = D := by
  refine ArcDiagram.ext (fun x => ?_) ?_
  · have h := radialInProj_subst_pair D
      (reindexEndSymm (ks := fun x : (Σ _ : ι, Fin 1) => ks x.1)
        (Equiv.sigmaUnique ι fun _ => Fin 1) x)
    have h1 : radialInProj (reindexEndSymm (ks := fun x : (Σ _ : ι, Fin 1) => ks x.1)
        (Equiv.sigmaUnique ι fun _ => Fin 1) x) = x := by
      rcases x with q | ⟨i, p⟩ <;> rfl
    rw [h1] at h
    rw [← h]
    change reindexEnd (ks := fun x : (Σ _ : ι, Fin 1) => ks x.1)
      (Equiv.sigmaUnique ι fun _ => Fin 1) ((D.subst fun i => radial (ks i)).pair _) = _
    generalize (D.subst fun i => radial (ks i)).pair _ = y
    rcases y with q | ⟨⟨i, j⟩, p⟩ <;> rfl
  · have := isEmpty_substLoop_radial_right D
    change D.loops + ∑ i, (radial (ks i)).loops +
      Fintype.card (SubstLoop D fun i => radial (ks i)) = D.loops
    rw [Fintype.card_eq_zero, add_zero]
    simp [radial]

end RadialInside

section RadialOutside

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}

/-- The wiring diagram obtained by placing a wiring diagram into the hole of the radial diagram
is that wiring diagram. -/
theorem reindex_radial_subst (E : ArcDiagram ι ks k) :
    ((radial k).subst fun _ : Fin 1 => E).reindex (Equiv.uniqueSigma fun _ : Fin 1 => ι) = E := by
  refine ArcDiagram.ext (fun x => ?_) ?_
  · have h := radialProj_subst_pair E
      (reindexEndSymm (ks := fun x : (Σ _ : Fin 1, ι) => ks x.2)
        (Equiv.uniqueSigma fun _ : Fin 1 => ι) x)
    have h1 : radialProj (reindexEndSymm (ks := fun x : (Σ _ : Fin 1, ι) => ks x.2)
        (Equiv.uniqueSigma fun _ : Fin 1 => ι) x) = x := by
      rcases x with q | ⟨i, p⟩ <;> rfl
    rw [h1] at h
    rw [← h]
    change reindexEnd (ks := fun x : (Σ _ : Fin 1, ι) => ks x.2)
      (Equiv.uniqueSigma fun _ : Fin 1 => ι) (((radial k).subst fun _ : Fin 1 => E).pair _) = _
    generalize ((radial k).subst fun _ : Fin 1 => E).pair _ = y
    rcases y with q | ⟨⟨i, j⟩, p⟩
    · rfl
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      rfl
  · have := radial_isEmpty_substLoop E
    change (radial k).loops + ∑ _i : Fin 1, E.loops +
      Fintype.card (SubstLoop (radial k) fun _ : Fin 1 => E) = E.loops
    rw [Fintype.card_eq_zero, Fin.sum_univ_one, add_zero]
    exact zero_add _

end RadialOutside

end ArcDiagram

namespace PlanarArcCode

section RadialRecord

variable {k : ℕ}

/-- In a record with the radial wiring diagram the piece of the outer circle that starts at the
marked point `p`, counterclockwise, and the piece of the boundary of the hole that ends at its
marked point `p` border the same region: they lie between the same two radial arcs. -/
theorem region_rotPerm_inl_of_radial (R : PlanarArcCode (Fin 1) (fun _ => k) k)
    (h : R.toArcDiagram = ArcDiagram.radial k) (j : Fin 1) (p : Fin k) :
    R.region (ArcDiagram.rotPerm (Fin 1) (fun _ => k) k (Sum.inl p)) =
      R.region (Sum.inr ⟨j, p⟩) := by
  obtain rfl : j = 0 := Subsingleton.elim _ _
  have h1 := R.region_face (Sum.inr ⟨0, p⟩)
  have h2 : R.toArcDiagram.pair (Sum.inr ⟨0, p⟩) = Sum.inl p := by
    rw [h]
    rfl
  rw [h2] at h1
  exact h1

/-- A record with the radial wiring diagram without marked points has one region. -/
theorem region_eq_of_radial_zero (R : PlanarArcCode (Fin 1) (fun _ => k) k)
    (h : R.toArcDiagram = ArcDiagram.radial k) (hk : k = 0) (r r' : Fin R.regions) : r = r' := by
  subst hk
  have hl : R.toArcDiagram.loops = 0 := congrArg ArcDiagram.loops h
  have h1 := R.connected (fun s => decide (s = r))
    (fun x => by rcases x with q | ⟨i, p⟩; exacts [q.elim0, p.elim0])
    (fun l => absurd l.2 (by omega)) r r'
  exact (by simpa using h1 : r' = r).symm

/-- In a record with the radial wiring diagram with marked points every region borders a piece
of the boundary of the hole. -/
theorem exists_region_inr_of_radial (R : PlanarArcCode (Fin 1) (fun _ => k) k)
    (h : R.toArcDiagram = ArcDiagram.radial k) (hk : 0 < k) (r : Fin R.regions) :
    ∃ p, R.region (Sum.inr ⟨0, p⟩) = r := by
  obtain ⟨x, rfl⟩ := R.region_surjective_of_loops_eq_zero (congrArg ArcDiagram.loops h)
    (Sum.inl ⟨0, hk⟩) r
  rcases x with q | ⟨i, p⟩
  · refine ⟨finRotate k q, ?_⟩
    have h1 := region_rotPerm_inl_of_radial R h 0 (finRotate k q)
    rw [← h1]
    change R.region (Sum.inl ((finRotate k).symm (finRotate k q))) = _
    rw [Equiv.symm_apply_apply]
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    exact ⟨p, rfl⟩

/-- In a record with the radial wiring diagram with marked points every region borders a piece
of the outer circle. -/
theorem exists_region_inl_of_radial (R : PlanarArcCode (Fin 1) (fun _ => k) k)
    (h : R.toArcDiagram = ArcDiagram.radial k) (hk : 0 < k) (r : Fin R.regions) :
    ∃ q, R.region (Sum.inl q) = r := by
  obtain ⟨p, rfl⟩ := exists_region_inr_of_radial R h hk r
  exact ⟨(finRotate k).symm p, region_rotPerm_inl_of_radial R h 0 p⟩

/-- In a record with the radial wiring diagram the base points of the two circles lie in the
same region, which is the region at the piece of the boundary of the hole that ends at its first
marked point when there are marked points. -/
theorem base_of_radial (R : PlanarArcCode (Fin 1) (fun _ => k) k)
    (h : R.toArcDiagram = ArcDiagram.radial k) (hk : 0 < k) (c : Option (Fin 1)) :
    R.base c = R.region (Sum.inr ⟨0, ⟨0, hk⟩⟩) := by
  rcases c with _ | i
  · have hq : ((⟨k - 1, by omega⟩ : Fin k) : ℕ) + 1 = k := by
      change k - 1 + 1 = k
      omega
    rw [← R.region_base.1 ⟨k - 1, by omega⟩ hq,
      ← region_rotPerm_inl_of_radial R h 0 ⟨0, hk⟩]
    refine congrArg (fun q => R.region (Sum.inl q)) ?_
    rw [Equiv.eq_symm_apply]
    rcases k with _ | n
    · omega
    · exact finRotate_last
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    exact (R.region_base.2 0 ⟨0, hk⟩ rfl).symm

end RadialRecord

section RadialInside

/-- Radial diagrams placed into the holes of a diagram make no closed curve with its arcs. -/
theorem not_onSubstLoop_radial_right {ι : Type} {ks : ι → ℕ} {k : ℕ} (D : ArcDiagram ι ks k)
    (i : ι) (p : Fin (ks i)) : ¬ OnSubstLoop D (fun i => ArcDiagram.radial (ks i)) i p := fun h =>
  h (Sum.inr ⟨i, Sum.inr ⟨0, p⟩⟩)
    (Or.inl ⟨1, by rw [zpow_one, throughPerm_apply]; rfl⟩) rfl

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}

open Classical in
/-- The gluing of the regions of a record and of records of radial diagrams placed into its
holes: a region of the radial diagram in the hole `i` is glued to the region of the record at
the piece of the boundary of the hole that it borders, and to the region at the base point of
the hole when the hole has no marked points. -/
noncomputable def radialInGlue (D : PlanarArcCode ι ks k)
    (R : ∀ i, PlanarArcCode (Fin 1) (fun _ => ks i) (ks i)) : SubstRegion D R → Fin D.regions :=
  Sum.elim id fun y =>
    if h : ∃ p, (R y.1).region (Sum.inr ⟨0, p⟩) = y.2 then D.region (Sum.inr ⟨y.1, h.choose⟩)
    else D.base (some y.1)

variable (D : PlanarArcCode ι ks k) (R : ∀ i, PlanarArcCode (Fin 1) (fun _ => ks i) (ks i))
  (hR : ∀ i, (R i).toArcDiagram = ArcDiagram.radial (ks i))

include hR

/-- The region of a radial diagram at a piece of the boundary of its hole is glued to the region
of the record at that piece of the boundary of the hole into which it is placed. -/
theorem radialInGlue_region (i : ι) (j : Fin 1) (p : Fin (ks i)) :
    radialInGlue D R (Sum.inr ⟨i, (R i).region (Sum.inr ⟨j, p⟩)⟩) =
      D.region (Sum.inr ⟨i, p⟩) := by
  obtain rfl : j = 0 := Subsingleton.elim _ _
  have h : ∃ p', (R i).region (Sum.inr ⟨0, p'⟩) = (R i).region (Sum.inr ⟨0, p⟩) := ⟨p, rfl⟩
  have h1 : radialInGlue D R (Sum.inr ⟨i, (R i).region (Sum.inr ⟨0, p⟩)⟩) =
      D.region (Sum.inr ⟨i, h.choose⟩) := dif_pos h
  rw [h1, eq_of_region_eq_of_radial (R i) (hR i) _ _ h.choose_spec]

/-- The region of a radial diagram at the base point of a circle is glued to the region of the
record at the base point of the hole into which it is placed. -/
theorem radialInGlue_base (i : ι) (c : Option (Fin 1)) :
    radialInGlue D R (Sum.inr ⟨i, (R i).base c⟩) = D.base (some i) := by
  rcases Nat.eq_zero_or_pos (ks i) with hk | hk
  · refine dif_neg ?_
    rintro ⟨p, -⟩
    have hp : (p : ℕ) < ks i := p.2
    omega
  · rw [base_of_radial (R i) (hR i) hk c, radialInGlue_region D R hR]
    exact (D.region_base.2 i ⟨0, hk⟩ rfl)

/-- A colouring of the regions of the record and of the radial diagrams that agrees across the
seams gives a region of a radial diagram the colour of the region to which it is glued. -/
theorem apply_radialInGlue (f : SubstRegion D R → Bool)
    (h : ∀ i p, f (Sum.inl (D.region (Sum.inr ⟨i, p⟩))) =
      f (Sum.inr ⟨i, (R i).region (ArcDiagram.rotPerm (Fin 1) (fun _ => ks i) (ks i)
        (Sum.inl p))⟩))
    (h' : ∀ i, f (Sum.inl (D.base (some i))) = f (Sum.inr ⟨i, (R i).base none⟩))
    (a : SubstRegion D R) : f (Sum.inl (radialInGlue D R a)) = f a := by
  rcases a with a | ⟨i, y⟩
  · rfl
  · rcases Nat.eq_zero_or_pos (ks i) with hk | hk
    · obtain rfl : y = (R i).base none := region_eq_of_radial_zero (R i) (hR i) hk _ _
      rw [radialInGlue_base D R hR, h']
    · obtain ⟨p, rfl⟩ := exists_region_inr_of_radial (R i) (hR i) hk y
      rw [radialInGlue_region D R hR, h, region_rotPerm_inl_of_radial (R i) (hR i) 0 p]

/-- The regions of a record and of records of radial diagrams placed into its holes are glued to
the regions of the record: placing radial diagrams into the holes changes no region. -/
theorem isGluing_radialInGlue :
    IsGluing D R (Equiv.sigmaUnique ι fun _ => Fin 1) D (radialInGlue D R) := by
  refine ⟨fun r => ⟨Sum.inl r, rfl⟩, fun i p => ?_, fun i => (radialInGlue_base D R hR i none).symm,
    fun f h h' a b hab => ?_, fun q => rfl, fun c p => (radialInGlue_region D R hR c _ p).symm,
    rfl, fun c => (radialInGlue_base D R hR c _).symm, fun e => ?_⟩
  · rw [region_rotPerm_inl_of_radial (R i) (hR i) 0 p, radialInGlue_region D R hR]
    rfl
  · rw [← apply_radialInGlue D R hR f h h' a, ← apply_radialInGlue D R hR f h h' b, hab]
  · constructor
    · rintro ⟨l, rfl⟩
      exact Or.inl ⟨l, congrFun Sym2.map_id' (D.sides l)⟩
    · rintro (⟨l, rfl⟩ | ⟨i, l, -⟩ | ⟨i, p, hp, -⟩)
      · exact ⟨l, (congrFun Sym2.map_id' (D.sides l)).symm⟩
      · have hl : (R i).toArcDiagram.loops = 0 := congrArg ArcDiagram.loops (hR i)
        exact absurd l.2 (by omega)
      · rw [show (fun i => (R i).toArcDiagram) = fun i => ArcDiagram.radial (ks i) from
          funext hR] at hp
        exact absurd hp (not_onSubstLoop_radial_right D.toArcDiagram i p)

/-- Placing records of radial diagrams into all the holes of a record gives the record back. -/
theorem isSubst_radial_right : D.IsSubst R (Equiv.sigmaUnique ι fun _ => Fin 1) D := by
  refine ⟨?_, radialInGlue D R, isGluing_radialInGlue D R hR⟩
  rw [show (fun i => (R i).toArcDiagram) = fun i => ArcDiagram.radial (ks i) from funext hR]
  exact (ArcDiagram.reindex_subst_radial D.toArcDiagram).symm

end RadialInside

section RadialOutside

/-- A diagram placed into the hole of a radial diagram makes no closed curve with its arcs. -/
theorem not_onSubstLoop_radial_left {ι : Type} {ks : ι → ℕ} {k : ℕ} (E : ArcDiagram ι ks k)
    (i : Fin 1) (p : Fin k) :
    ¬ OnSubstLoop (ArcDiagram.radial k) (fun _ : Fin 1 => E) i p := fun h =>
  h (Sum.inl (Sum.inl p)) (Or.inr ⟨1, by rw [zpow_one, throughPerm_apply]; rfl⟩) rfl

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}

open Classical in
/-- The gluing of the regions of a record of a radial diagram and of a record placed into its
hole: a region of the radial diagram is glued to the region of the record at the piece of the
outer circle that it borders, and to the region at the base point of the outer circle when
there are no marked points. -/
noncomputable def radialOutGlue (R : PlanarArcCode (Fin 1) (fun _ => k) k)
    (D : PlanarArcCode ι ks k) : SubstRegion R (fun _ => D) → Fin D.regions :=
  Sum.elim (fun a => if h : ∃ q, R.region (Sum.inl q) = a then D.region (Sum.inl h.choose)
    else D.base none) fun y => y.2

variable (R : PlanarArcCode (Fin 1) (fun _ => k) k) (D : PlanarArcCode ι ks k)
  (hR : R.toArcDiagram = ArcDiagram.radial k)

include hR

/-- In a record with the radial wiring diagram the pieces of the outer circle that start at
different marked points border different regions. -/
theorem eq_of_region_inl_eq_of_radial (q q' : Fin k)
    (h : R.region (Sum.inl q) = R.region (Sum.inl q')) : q = q' := by
  have h1 := region_rotPerm_inl_of_radial R hR 0 (finRotate k q)
  have h2 := region_rotPerm_inl_of_radial R hR 0 (finRotate k q')
  have e : ∀ q : Fin k, ArcDiagram.rotPerm (Fin 1) (fun _ => k) k (Sum.inl (finRotate k q)) =
      Sum.inl q := fun q => congrArg Sum.inl ((finRotate k).symm_apply_apply q)
  rw [e] at h1 h2
  exact (finRotate k).injective (eq_of_region_eq_of_radial R hR _ _ (by rw [← h1, ← h2, h]))

/-- The region of the radial diagram at a piece of the outer circle is glued to the region of
the record placed into the hole at that piece of its outer circle. -/
theorem radialOutGlue_region (q : Fin k) :
    radialOutGlue R D (Sum.inl (R.region (Sum.inl q))) = D.region (Sum.inl q) := by
  have h : ∃ q', R.region (Sum.inl q') = R.region (Sum.inl q) := ⟨q, rfl⟩
  have h1 : radialOutGlue R D (Sum.inl (R.region (Sum.inl q))) =
      D.region (Sum.inl h.choose) := dif_pos h
  rw [h1, eq_of_region_inl_eq_of_radial R hR _ _ h.choose_spec]

/-- The region of the radial diagram at the base point of a circle is glued to the region of
the record placed into the hole at the base point of its outer circle. -/
theorem radialOutGlue_base (c : Option (Fin 1)) :
    radialOutGlue R D (Sum.inl (R.base c)) = D.base none := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · refine dif_neg ?_
    rintro ⟨q, -⟩
    exact absurd q.2 (by omega)
  · have hq : ((⟨k - 1, by omega⟩ : Fin k) : ℕ) + 1 = k := by
      change k - 1 + 1 = k
      omega
    rw [base_of_radial R hR hk c, ← base_of_radial R hR hk none,
      ← R.region_base.1 ⟨k - 1, by omega⟩ hq, radialOutGlue_region R D hR]
    exact D.region_base.1 ⟨k - 1, by omega⟩ hq

/-- A colouring of the regions of the radial diagram and of the record that agrees across the
seam gives a region of the radial diagram the colour of the region to which it is glued. -/
theorem apply_radialOutGlue (f : SubstRegion R (fun _ => D) → Bool)
    (h : ∀ (i : Fin 1) (p : Fin k), f (Sum.inl (R.region (Sum.inr ⟨i, p⟩))) =
      f (Sum.inr ⟨i, D.region (ArcDiagram.rotPerm ι ks k (Sum.inl p))⟩))
    (h' : ∀ i : Fin 1, f (Sum.inl (R.base (some i))) = f (Sum.inr ⟨i, D.base none⟩))
    (a : SubstRegion R (fun _ => D)) : f (Sum.inr ⟨0, radialOutGlue R D a⟩) = f a := by
  rcases a with a | ⟨i, y⟩
  · rcases Nat.eq_zero_or_pos k with hk | hk
    · obtain rfl : a = R.base (some 0) := region_eq_of_radial_zero R hR hk _ _
      rw [radialOutGlue_base R D hR, h']
    · obtain ⟨q, rfl⟩ := exists_region_inl_of_radial R hR hk a
      have h1 := region_rotPerm_inl_of_radial R hR 0 (finRotate k q)
      have e : ArcDiagram.rotPerm (Fin 1) (fun _ => k) k (Sum.inl (finRotate k q)) =
          Sum.inl q := congrArg Sum.inl ((finRotate k).symm_apply_apply q)
      have e' : ArcDiagram.rotPerm ι ks k (Sum.inl (finRotate k q)) = Sum.inl q :=
        congrArg Sum.inl ((finRotate k).symm_apply_apply q)
      rw [e] at h1
      rw [radialOutGlue_region R D hR, h1, h, e']
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl

/-- The regions of a record of a radial diagram and of a record placed into its hole are glued
to the regions of that record: placing a diagram into the hole of a radial diagram changes no
region. -/
theorem isGluing_radialOutGlue :
    IsGluing R (fun _ => D) (Equiv.uniqueSigma fun _ : Fin 1 => ι) D (radialOutGlue R D) := by
  refine ⟨fun r => ⟨Sum.inr ⟨0, r⟩, rfl⟩, fun i p => ?_,
    fun i => radialOutGlue_base R D hR (some i),
    fun f h h' a b hab => ?_, fun q => (radialOutGlue_region R D hR q).symm, fun c p => rfl,
    (radialOutGlue_base R D hR none).symm, fun c => rfl, fun e => ?_⟩
  · rw [← region_rotPerm_inl_of_radial R hR i p]
    exact radialOutGlue_region R D hR _
  · rw [← apply_radialOutGlue R D hR f h h' a, ← apply_radialOutGlue R D hR f h h' b, hab]
  · constructor
    · rintro ⟨l, rfl⟩
      exact Or.inr (Or.inl ⟨0, l, congrFun Sym2.map_id' (D.sides l)⟩)
    · rintro (⟨l, -⟩ | ⟨i, l, rfl⟩ | ⟨i, p, hp, -⟩)
      · have hl : R.toArcDiagram.loops = 0 := congrArg ArcDiagram.loops hR
        exact absurd l.2 (by omega)
      · exact ⟨l, (congrFun Sym2.map_id' (D.sides l)).symm⟩
      · rw [hR] at hp
        exact absurd hp (not_onSubstLoop_radial_left D.toArcDiagram i p)

/-- Placing a record into the hole of a record of a radial diagram gives the record back. -/
theorem isSubst_radial_left :
    R.IsSubst (fun _ => D) (Equiv.uniqueSigma fun _ : Fin 1 => ι) D := by
  refine ⟨?_, radialOutGlue R D, isGluing_radialOutGlue R D hR⟩
  rw [hR]
  exact (ArcDiagram.reindex_radial_subst D.toArcDiagram).symm

end RadialOutside

end PlanarArcCode

end BarNatan
