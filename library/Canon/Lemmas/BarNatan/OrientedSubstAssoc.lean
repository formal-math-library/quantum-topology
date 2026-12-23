/-
Placing oriented planar arc diagrams into holes in two stages.
-/
import Canon.Lemmas.BarNatan.RegionSubstAssocLoops
import Canon.Lemmas.BarNatan.RegionSubstAssocSides

/-!
# Placing oriented diagrams into holes in two stages

Let records `E i` of oriented planar arc diagrams be placed into the holes of a record `D`, with
result `F`, and records `G i j` into the holes of the `E i`, with results `H i`; and let `K` be a
result of placing the `H i` into the holes of `D`.  Then `K` is a result of placing the `G i j`
into the holes of `F`.  Without the directions of the closed arcs this is
`BarNatan.PlanarArcCode.IsSubst.assoc`; this file adds the directions: the closed arcs of `K`,
each with the region on its left, are those of `F`, those of the `G i j`, and the closed curves
through the seams of `F`.

## Main definitions

* `BarNatan.ArcDiagram.assocStart`: whether the arc at a marked point of the three levels starts
  there.
* `BarNatan.OrientedPlanarArcCode.assocCrossing`: the two regions of `K` on the two sides of the
  arc at a marked point of the three levels, and the one on its left.

## Main results

* `BarNatan.ArcDiagram.exists_isStart_onSubstLoop_iff`: a value that is the same at the two ends
  of every arc is taken at a marked point of a hole on a closed curve exactly when it is taken at
  such a point where the arc starts.
* `BarNatan.OrientedPlanarArcCode.isLeftGluing_of_isAssocGlue`: the closed arcs of the second
  stage with the regions on their left.
* `BarNatan.OrientedPlanarArcCode.IsSubst.assoc`: placing records of oriented diagrams into
  holes in two stages.
-/

namespace BarNatan

open ArcDiagram

namespace ArcDiagram

section Start

variable {ι : Type} {κ : ι → Type} {μ : ∀ i, κ i → Type}
  {ss : ι → List Bool} {s : List Bool} {ts : ∀ i, κ i → List Bool}
  {us : ∀ i j, μ i j → List Bool}

/-- Whether the arc at a marked point of a diagram, of the diagrams placed into its holes, or of
the diagrams placed into the holes of these, starts there. -/
def assocStart (ss : ι → List Bool) (s : List Bool) (ts : ∀ i, κ i → List Bool)
    (us : ∀ i j, μ i j → List Bool) :
    AssocEnd ι (fun i => (ss i).length) s.length κ (fun i j => (ts i j).length) μ
      (fun i j m => (us i j m).length) → Bool
  | Sum.inl (Sum.inl x) => isStart ss s x
  | Sum.inl (Sum.inr ⟨i, y⟩) => isStart (ts i) (ss i) y
  | Sum.inr ⟨⟨i, j⟩, z⟩ => isStart (us i j) (ts i j) z

/-- An arc of the three levels starts at exactly one of its two ends. -/
theorem assocStart_assocArc {D : ArcDiagram ι (fun i => (ss i).length) s.length}
    {E : ∀ i, ArcDiagram (κ i) (fun j => (ts i j).length) (ss i).length}
    {G : ∀ i j, ArcDiagram (μ i j) (fun m => (us i j m).length) (ts i j).length}
    (hD : D.IsOrientedBy ss s) (hE : ∀ i, (E i).IsOrientedBy (ts i) (ss i))
    (hG : ∀ i j, (G i j).IsOrientedBy (us i j) (ts i j))
    (z : AssocEnd ι (fun i => (ss i).length) s.length κ (fun i j => (ts i j).length) μ
      (fun i j m => (us i j m).length)) :
    assocStart ss s ts us (assocArc D E G z) = !assocStart ss s ts us z := by
  rcases z with (x | ⟨i, y⟩) | ⟨⟨i, j⟩, z⟩
  · exact hD x
  · exact hE i y
  · exact hG i j z

/-- An arc that stops at a point of the outer seam is continued by an arc that starts there. -/
theorem assocStart_assocOuterSeam
    {z : AssocEnd ι (fun i => (ss i).length) s.length κ (fun i j => (ts i j).length) μ
      (fun i j m => (us i j m).length)} (hz : assocOuterSeam z ≠ z) :
    assocStart ss s ts us (assocOuterSeam z) = !assocStart ss s ts us z := by
  rcases z with ((q | ⟨i, p⟩) | ⟨i, (p | y)⟩) | v
  · exact absurd rfl hz
  · exact (Bool.not_not _).symm
  · rfl
  · exact absurd rfl hz
  · exact absurd rfl hz

/-- An arc that stops at a point of the inner seam is continued by an arc that starts there. -/
theorem assocStart_assocInnerSeam
    {z : AssocEnd ι (fun i => (ss i).length) s.length κ (fun i j => (ts i j).length) μ
      (fun i j m => (us i j m).length)} (hz : assocInnerSeam z ≠ z) :
    assocStart ss s ts us (assocInnerSeam z) = !assocStart ss s ts us z := by
  rcases z with (x | ⟨i, (p | ⟨j, p⟩)⟩) | ⟨⟨i, j⟩, (p | y)⟩
  · exact absurd rfl hz
  · exact absurd rfl hz
  · exact (Bool.not_not _).symm
  · rfl
  · exact absurd rfl hz

end Start

section OnLoop

variable {ι : Type} {κ : ι → Type} {ss : ι → List Bool} {s : List Bool} {ls : ∀ i, κ i → ℕ}

open PlanarArcCode (OnSubstLoop)

/-- A closed curve made of arcs of an oriented diagram `D` and of diagrams placed into its holes
contains an arc of `D` that starts at a marked point of a hole: a value that is the same at the
two ends of every arc of `D` is taken at a marked point of a hole on such a closed curve exactly
when it is taken at such a marked point where the arc of `D` starts. -/
theorem exists_isStart_onSubstLoop_iff {D : ArcDiagram ι (fun i => (ss i).length) s.length}
    (E : ∀ i, ArcDiagram (κ i) (ls i) (ss i).length) (hD : D.IsOrientedBy ss s) {β : Type*}
    (w : ArcEnd ι (fun i => (ss i).length) s.length → β) (hw : ∀ x, w (D.pair x) = w x)
    (e : β) :
    (∃ i p, OnSubstLoop D E i p ∧ isStart ss s (Sum.inr ⟨i, p⟩) = true ∧
        w (Sum.inr ⟨i, p⟩) = e) ↔
      ∃ i p, OnSubstLoop D E i p ∧ w (Sum.inr ⟨i, p⟩) = e := by
  constructor
  · rintro ⟨i, p, hO, -, h⟩
    exact ⟨i, p, hO, h⟩
  · rintro ⟨i, p, hO, rfl⟩
    by_cases hst : isStart ss s (Sum.inr ⟨i, p⟩) = true
    · exact ⟨i, p, hO, hst, rfl⟩
    · have harc : (curveSetoid (substArc_involutive D E) substSeam_involutive).r
          (Sum.inl (D.pair (Sum.inr ⟨i, p⟩))) (Sum.inl (Sum.inr ⟨i, p⟩)) :=
        curveSetoid_arc (substArc_involutive D E) substSeam_involutive
          (Sum.inl (Sum.inr ⟨i, p⟩))
      have hst' : isStart ss s (D.pair (Sum.inr ⟨i, p⟩)) = true := by
        rw [hD]
        simpa using hst
      have hw' := hw (Sum.inr ⟨i, p⟩)
      generalize D.pair (Sum.inr ⟨i, p⟩) = x' at harc hst' hw'
      rcases x' with q | ⟨i', p'⟩
      · exact absurd rfl (hO (Sum.inl (Sum.inl q)) ((curveSetoid _ _).symm harc))
      · exact ⟨i', p', fun x hx => hO x ((curveSetoid _ _).trans
          ((curveSetoid _ _).symm harc) hx), hst', hw'⟩

end OnLoop

end ArcDiagram

namespace OrientedPlanarArcCode

open PlanarArcCode (OnSubstLoop SubstRegion IsGluing IsAssocGlue assocRegion)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ss : ι → List Bool} {s : List Bool}
  {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ts : ∀ i, κ i → List Bool}

/-- The closed arcs of a result of placing records of oriented diagrams into holes, each known
by the images under a map `f` of the two regions that it separates and of the region on its
left: those of the closed arcs of `D`, those of the closed arcs of the `E i`, and those of the
closed curves through the seams. -/
theorem IsLeftGluing.exists_map_iff {ι' : Type} [Fintype ι'] [DecidableEq ι']
    {D : OrientedPlanarArcCode ι ss s} {E : ∀ i, OrientedPlanarArcCode (κ i) (ts i) (ss i)}
    {τ : (Σ i, κ i) ≃ ι'}
    {F : OrientedPlanarArcCode ι' (fun c => ts (τ.symm c).1 (τ.symm c).2) s}
    {J : SubstRegion D.toPlanarArcCode (fun i => (E i).toPlanarArcCode) → Fin F.regions}
    (g : IsLeftGluing D E τ F J) {β : Type*} (f : Fin F.regions → β) (e : Sym2 β) (r : β) :
    (∃ l, (F.sides l).map f = e ∧ f (F.left l) = r) ↔
      (∃ l, (D.sides l).map (fun a => f (J (Sum.inl a))) = e ∧ f (J (Sum.inl (D.left l))) = r) ∨
      (∃ i l, ((E i).sides l).map (fun b => f (J (Sum.inr ⟨i, b⟩))) = e ∧
        f (J (Sum.inr ⟨i, (E i).left l⟩)) = r) ∨
      ∃ i p, OnSubstLoop D.toArcDiagram (fun i => (E i).toArcDiagram) i p ∧
        isStart ss s (Sum.inr ⟨i, p⟩) = true ∧
        s(f (J (Sum.inl (D.region (Sum.inr ⟨i, p⟩)))),
          f (J (Sum.inl (D.region (D.toArcDiagram.pair (Sum.inr ⟨i, p⟩)))))) = e ∧
        f (J (Sum.inl (D.region (D.toArcDiagram.pair (Sum.inr ⟨i, p⟩))))) = r := by
  constructor
  · rintro ⟨l, rfl, rfl⟩
    rcases (g _ _).1 ⟨l, rfl, rfl⟩ with ⟨l', h, h'⟩ | ⟨i, l', h, h'⟩ | ⟨i, p, hO, hst, h, h'⟩
    · exact Or.inl ⟨l', (Sym2.map_map _).symm.trans (congrArg (Sym2.map f) h), congrArg f h'⟩
    · exact Or.inr (Or.inl ⟨i, l', (Sym2.map_map _).symm.trans (congrArg (Sym2.map f) h),
        congrArg f h'⟩)
    · exact Or.inr (Or.inr ⟨i, p, hO, hst, congrArg (Sym2.map f) h, congrArg f h'⟩)
  · rintro (⟨l', rfl, rfl⟩ | ⟨i, l', rfl, rfl⟩ | ⟨i, p, hO, hst, rfl, rfl⟩)
    · obtain ⟨l, hl, hl'⟩ := (g _ _).2 (Or.inl ⟨l', rfl, rfl⟩)
      exact ⟨l, (congrArg (Sym2.map f) hl).trans (Sym2.map_map _), congrArg f hl'⟩
    · obtain ⟨l, hl, hl'⟩ := (g _ _).2 (Or.inr (Or.inl ⟨i, l', rfl, rfl⟩))
      exact ⟨l, (congrArg (Sym2.map f) hl).trans (Sym2.map_map _), congrArg f hl'⟩
    · obtain ⟨l, hl, hl'⟩ := (g _ _).2 (Or.inr (Or.inr ⟨i, p, hO, hst, rfl, rfl⟩))
      exact ⟨l, congrArg (Sym2.map f) hl, congrArg f hl'⟩

section Assoc

variable {μ : ∀ i, κ i → Type} [∀ i j, Fintype (μ i j)] [∀ i j, DecidableEq (μ i j)]
  {us : ∀ i j, μ i j → List Bool}
  {D : OrientedPlanarArcCode ι ss s} {E : ∀ i, OrientedPlanarArcCode (κ i) (ts i) (ss i)}
  {G : ∀ i j, OrientedPlanarArcCode (μ i j) (us i j) (ts i j)}
  {F : OrientedPlanarArcCode (Σ i, κ i) (fun c => ts c.1 c.2) s}
  {H : ∀ i, OrientedPlanarArcCode (Σ j, μ i j) (fun c => us i c.1 c.2) (ss i)}
  {K : OrientedPlanarArcCode (Σ i, Σ j, μ i j) (fun c => us c.1 c.2.1 c.2.2) s}

/-- The two regions of `K` on the two sides of the arc at a marked point of `D`, of a record
`E i` or of a record `G i j`, and the one of them on the left of the arc. -/
def assocCrossing
    (JH : ∀ i, SubstRegion (E i).toPlanarArcCode (fun j => (G i j).toPlanarArcCode) →
      Fin (H i).regions)
    (JK : SubstRegion D.toPlanarArcCode (fun i => (H i).toPlanarArcCode) → Fin K.regions)
    (z : AssocEnd ι (fun i => (ss i).length) s.length κ (fun i j => (ts i j).length) μ
      (fun i j m => (us i j m).length)) : Sym2 (Fin K.regions) × Fin K.regions :=
  (sidesAt (assocArc D.toArcDiagram (fun i => (E i).toArcDiagram)
      fun i j => (G i j).toArcDiagram) (assocRegion JH JK) z,
    leftAt (assocArc D.toArcDiagram (fun i => (E i).toArcDiagram)
      fun i j => (G i j).toArcDiagram) (assocRegion JH JK) (assocStart ss s ts us) z)

variable {JF : SubstRegion D.toPlanarArcCode (fun i => (E i).toPlanarArcCode) → Fin F.regions}
  {JH : ∀ i, SubstRegion (E i).toPlanarArcCode (fun j => (G i j).toPlanarArcCode) →
    Fin (H i).regions}
  {JK : SubstRegion D.toPlanarArcCode (fun i => (H i).toPlanarArcCode) → Fin K.regions}

/-- The two ends of an arc have the same two sides and the same side on the left. -/
theorem assocCrossing_assocArc
    (z : AssocEnd ι (fun i => (ss i).length) s.length κ (fun i j => (ts i j).length) μ
      (fun i j m => (us i j m).length)) :
    assocCrossing JH JK (assocArc D.toArcDiagram (fun i => (E i).toArcDiagram)
      (fun i j => (G i j).toArcDiagram) z) = assocCrossing JH JK z :=
  Prod.ext (sidesAt_arc (assocArc_involutive _ _ _) _ z)
    (leftAt_arc (assocArc_involutive _ _ _) _
      (assocStart_assocArc D.oriented (fun i => (E i).oriented) fun i j => (G i j).oriented) z)

/-- The arcs on the two sides of a point of the outer seam have the same two sides and the same
side on the left. -/
theorem assocCrossing_assocOuterSeam
    (gH : ∀ i, IsGluing (E i).toPlanarArcCode (fun j => (G i j).toPlanarArcCode)
      (Equiv.refl _) (H i).toPlanarArcCode (JH i))
    (gK : IsGluing D.toPlanarArcCode (fun i => (H i).toPlanarArcCode) (Equiv.refl _)
      K.toPlanarArcCode JK)
    (z : AssocEnd ι (fun i => (ss i).length) s.length κ (fun i j => (ts i j).length) μ
      (fun i j m => (us i j m).length)) :
    assocCrossing JH JK (assocOuterSeam z) = assocCrossing JH JK z :=
  Prod.ext
    (sidesAt_seam assocOuterSeam_involutive
      (fun _ hz => PlanarArcCode.assocRegion_assocOuterSeam gH gK hz) z)
    (leftAt_seam assocOuterSeam_involutive
      (fun _ hz => PlanarArcCode.assocRegion_assocOuterSeam gH gK hz)
      (fun _ hz => assocStart_assocOuterSeam hz) z)

/-- The arcs on the two sides of a point of the inner seam have the same two sides and the same
side on the left. -/
theorem assocCrossing_assocInnerSeam
    (gH : ∀ i, IsGluing (E i).toPlanarArcCode (fun j => (G i j).toPlanarArcCode)
      (Equiv.refl _) (H i).toPlanarArcCode (JH i))
    (z : AssocEnd ι (fun i => (ss i).length) s.length κ (fun i j => (ts i j).length) μ
      (fun i j m => (us i j m).length)) :
    assocCrossing JH JK (assocInnerSeam z) = assocCrossing JH JK z :=
  Prod.ext
    (sidesAt_seam assocInnerSeam_involutive
      (fun _ hz => PlanarArcCode.assocRegion_assocInnerSeam gH hz) z)
    (leftAt_seam assocInnerSeam_involutive
      (fun _ hz => PlanarArcCode.assocRegion_assocInnerSeam gH hz)
      (fun _ hz => assocStart_assocInnerSeam hz) z)

/-- At a marked point where the arc starts, the region on the left of the arc is the region
named by its other end. -/
theorem assocCrossing_eq_iff
    {z : AssocEnd ι (fun i => (ss i).length) s.length κ (fun i j => (ts i j).length) μ
      (fun i j m => (us i j m).length)} (hz : assocStart ss s ts us z = true)
    (e : Sym2 (Fin K.regions)) (r : Fin K.regions) :
    assocCrossing JH JK z = (e, r) ↔
      s(assocRegion JH JK z, assocRegion JH JK (assocArc D.toArcDiagram
        (fun i => (E i).toArcDiagram) (fun i j => (G i j).toArcDiagram) z)) = e ∧
      assocRegion JH JK (assocArc D.toArcDiagram (fun i => (E i).toArcDiagram)
        (fun i j => (G i j).toArcDiagram) z) = r := by
  unfold assocCrossing leftAt sidesAt
  rw [if_pos hz, Prod.mk.injEq]

variable {J : SubstRegion F.toPlanarArcCode (fun p : Σ i, κ i => (G p.1 p.2).toPlanarArcCode) →
  Fin K.regions}

set_option synthInstance.maxSize 1024 in
/-- **The directed closed arcs of the second stage.**  Let `F` be a result of placing the `E i`
into the holes of `D`, let the `H i` be results of placing the `G i j` into the holes of the
`E i`, and let `K` be a result of placing the `H i` into the holes of `D`.  Along a map `J` that
is compatible with the three gluings, the closed arcs of `K`, each known by the two regions that
it separates and by the one of them on its left, are the closed arcs of `F`, the closed arcs of
the `G i j`, and the closed curves made of arcs of `F` and of the `G i j` joined along the
seams. -/
theorem isLeftGluing_of_isAssocGlue (hJ : IsAssocGlue JF JH JK J)
    (hF : F.toArcDiagram = D.toArcDiagram.subst fun i => (E i).toArcDiagram)
    (hH : ∀ i, (H i).toArcDiagram = (E i).toArcDiagram.subst fun j => (G i j).toArcDiagram)
    (gF : IsGluing D.toPlanarArcCode (fun i => (E i).toPlanarArcCode) (Equiv.refl _)
      F.toPlanarArcCode JF)
    (gH : ∀ i, IsGluing (E i).toPlanarArcCode (fun j => (G i j).toPlanarArcCode)
      (Equiv.refl _) (H i).toPlanarArcCode (JH i))
    (gK : IsGluing D.toPlanarArcCode (fun i => (H i).toPlanarArcCode) (Equiv.refl _)
      K.toPlanarArcCode JK)
    (lF : IsLeftGluing D E (Equiv.refl _) F JF)
    (lH : ∀ i, IsLeftGluing (E i) (G i) (Equiv.refl _) (H i) (JH i))
    (lK : IsLeftGluing D H (Equiv.refl _) K JK) :
    IsLeftGluing F (fun p : Σ i, κ i => G p.1 p.2) (Equiv.sigmaAssoc fun i j => μ i j) K J := by
  intro e r
  have hva := assocCrossing_assocArc (JH := JH) (JK := JK)
  have hvo := assocCrossing_assocOuterSeam gH gK
  have hvi := assocCrossing_assocInnerSeam (JK := JK) gH
  -- the closed curves of the two stages
  have hW := ArcDiagram.exists_onSubstLoop_assoc D.toArcDiagram (fun i => (E i).toArcDiagram)
    (fun i j => (G i j).toArcDiagram) (assocCrossing JH JK) hva hvo hvi (e, r)
  -- the new closed curves of `F` and the `G i j`
  have hT3 : (∃ c p, OnSubstLoop F.toArcDiagram (fun c => (G c.1 c.2).toArcDiagram) c p ∧
      isStart (fun c : Σ i, κ i => ts c.1 c.2) s (Sum.inr ⟨c, p⟩) = true ∧
      s(J (Sum.inl (F.toPlanarArcCode.region (Sum.inr ⟨c, p⟩))),
        J (Sum.inl (F.toPlanarArcCode.region (F.toArcDiagram.pair (Sum.inr ⟨c, p⟩))))) = e ∧
      J (Sum.inl (F.toPlanarArcCode.region (F.toArcDiagram.pair (Sum.inr ⟨c, p⟩)))) = r) ↔
      ∃ (c : Σ i, κ i) (p : Fin (ts c.1 c.2).length),
        OnSubstLoop (D.toArcDiagram.subst fun i => (E i).toArcDiagram)
          (fun c => (G c.1 c.2).toArcDiagram) c p ∧
          assocCrossing JH JK (Sum.inl (Sum.inr ⟨c.1, Sum.inr ⟨c.2, p⟩⟩)) = (e, r) := by
    rw [hF]
    refine Iff.trans ?_ (exists_isStart_onSubstLoop_iff (fun c => (G c.1 c.2).toArcDiagram)
      (IsOrientedBy.subst D.oriented fun i => (E i).oriented)
      (fun x => assocCrossing JH JK (Sum.inl (substIncl x))) (fun x => ?_) (e, r))
    · refine exists_congr fun ⟨i, j⟩ => exists_congr fun p => and_congr_right fun _ =>
        and_congr_right fun hst => ?_
      rw [hJ.apply_region gF, hJ.apply_region_pair gF gH gK]
      exact (assocCrossing_eq_iff (z := Sum.inl (Sum.inr ⟨i, Sum.inr ⟨j, p⟩⟩)) hst e r).symm
    · -- the two ends of an arc of `F` lie on one curve through the outer seam
      rw [substIncl_subst_pair]
      exact (apply_eq_of_curveSetoid _ _ (assocCrossing JH JK) hva hvo
        (curveSetoid_map (substArc_involutive D.toArcDiagram fun i => (E i).toArcDiagram)
          substSeam_involutive (assocArc_involutive D.toArcDiagram (fun i => (E i).toArcDiagram)
            fun i j => (G i j).toArcDiagram) assocOuterSeam_involutive (j := Sum.inl)
          (fun _ => rfl) (fun _ => rfl)
          (curveSetoid_through (substArc_involutive D.toArcDiagram fun i => (E i).toArcDiagram)
            substSeam_involutive (substSeam_substIncl x)))).symm
  -- the new closed curves of `D` and the `H i`
  have hK5 : (∃ i p, OnSubstLoop D.toArcDiagram (fun i => (H i).toArcDiagram) i p ∧
      isStart ss s (Sum.inr ⟨i, p⟩) = true ∧
      s(JK (Sum.inl (D.toPlanarArcCode.region (Sum.inr ⟨i, p⟩))),
        JK (Sum.inl (D.toPlanarArcCode.region (D.toArcDiagram.pair (Sum.inr ⟨i, p⟩))))) = e ∧
      JK (Sum.inl (D.toPlanarArcCode.region (D.toArcDiagram.pair (Sum.inr ⟨i, p⟩)))) = r) ↔
      ∃ i p, OnSubstLoop D.toArcDiagram
        (fun i => (E i).toArcDiagram.subst fun j => (G i j).toArcDiagram) i p ∧
        assocCrossing JH JK (Sum.inl (Sum.inl (Sum.inr ⟨i, p⟩))) = (e, r) := by
    rw [funext hH]
    refine Iff.trans ?_ (exists_isStart_onSubstLoop_iff _ D.oriented
      (fun x => assocCrossing JH JK (Sum.inl (Sum.inl x))) (fun x => hva (Sum.inl (Sum.inl x)))
      (e, r))
    exact exists_congr fun i => exists_congr fun p => and_congr_right fun _ =>
      and_congr_right fun hst =>
        (assocCrossing_eq_iff (z := Sum.inl (Sum.inl (Sum.inr ⟨i, p⟩))) hst e r).symm
  -- the new closed curves of `D` and the `E i`
  have hT1c : (∃ i p, OnSubstLoop D.toArcDiagram (fun i => (E i).toArcDiagram) i p ∧
      isStart ss s (Sum.inr ⟨i, p⟩) = true ∧
      s(J (Sum.inl (JF (Sum.inl (D.toPlanarArcCode.region (Sum.inr ⟨i, p⟩))))),
        J (Sum.inl (JF (Sum.inl (D.toPlanarArcCode.region
          (D.toArcDiagram.pair (Sum.inr ⟨i, p⟩))))))) = e ∧
      J (Sum.inl (JF (Sum.inl (D.toPlanarArcCode.region
        (D.toArcDiagram.pair (Sum.inr ⟨i, p⟩)))))) = r) ↔
      ∃ i p, OnSubstLoop D.toArcDiagram (fun i => (E i).toArcDiagram) i p ∧
        assocCrossing JH JK (Sum.inl (Sum.inl (Sum.inr ⟨i, p⟩))) = (e, r) := by
    refine Iff.trans ?_ (exists_isStart_onSubstLoop_iff _ D.oriented
      (fun x => assocCrossing JH JK (Sum.inl (Sum.inl x))) (fun x => hva (Sum.inl (Sum.inl x)))
      (e, r))
    refine exists_congr fun i => exists_congr fun p => and_congr_right fun _ =>
      and_congr_right fun hst => ?_
    rw [hJ.outer, hJ.outer]
    exact (assocCrossing_eq_iff (z := Sum.inl (Sum.inl (Sum.inr ⟨i, p⟩))) hst e r).symm
  -- the new closed curves of `E i` and the `G i j`
  have hH4 : ∀ i, (∃ j p, OnSubstLoop (E i).toArcDiagram (fun j => (G i j).toArcDiagram) j p ∧
      isStart (ts i) (ss i) (Sum.inr ⟨j, p⟩) = true ∧
      s(JK (Sum.inr ⟨i, JH i (Sum.inl ((E i).toPlanarArcCode.region (Sum.inr ⟨j, p⟩)))⟩),
        JK (Sum.inr ⟨i, JH i (Sum.inl ((E i).toPlanarArcCode.region
          ((E i).toArcDiagram.pair (Sum.inr ⟨j, p⟩))))⟩)) = e ∧
      JK (Sum.inr ⟨i, JH i (Sum.inl ((E i).toPlanarArcCode.region
        ((E i).toArcDiagram.pair (Sum.inr ⟨j, p⟩))))⟩) = r) ↔
      ∃ j p, OnSubstLoop (E i).toArcDiagram (fun j => (G i j).toArcDiagram) j p ∧
        assocCrossing JH JK (Sum.inl (Sum.inr ⟨i, Sum.inr ⟨j, p⟩⟩)) = (e, r) := by
    intro i
    refine Iff.trans ?_ (exists_isStart_onSubstLoop_iff _ (E i).oriented
      (fun y => assocCrossing JH JK (Sum.inl (Sum.inr ⟨i, y⟩)))
      (fun y => hva (Sum.inl (Sum.inr ⟨i, y⟩))) (e, r))
    exact exists_congr fun j => exists_congr fun p => and_congr_right fun _ =>
      and_congr_right fun hst =>
        (assocCrossing_eq_iff (z := Sum.inl (Sum.inr ⟨i, Sum.inr ⟨j, p⟩⟩)) hst e r).symm
  refine (lK e r).trans ?_
  refine Iff.trans ?_ (or_congr ((lF.exists_map_iff (fun a => J (Sum.inl a)) e r).trans
    (or_congr Iff.rfl (or_congr Iff.rfl hT1c))) (or_congr Iff.rfl hT3)).symm
  refine Iff.trans (or_congr Iff.rfl (or_congr (exists_congr fun i =>
    ((lH i).exists_map_iff (fun r => JK (Sum.inr ⟨i, r⟩)) e r).trans
      (or_congr Iff.rfl (or_congr Iff.rfl (hH4 i)))) hK5)) ?_
  constructor
  · rintro (⟨l, rfl, rfl⟩ | ⟨i, ⟨l, rfl, rfl⟩ | ⟨j, l, rfl, rfl⟩ | h4⟩ | h5)
    · exact Or.inl (Or.inl ⟨l, congrArg (fun f => Sym2.map f (D.sides l))
        (funext fun a => hJ.outer a), hJ.outer _⟩)
    · exact Or.inl (Or.inr (Or.inl ⟨i, l, by simp only [hJ.middle], hJ.middle i _⟩))
    · exact Or.inr (Or.inl ⟨⟨i, j⟩, l, by simp only [hJ.inner]; rfl, hJ.inner i j _⟩)
    · rcases hW.2 (Or.inl ⟨i, h4⟩) with h | h
      · exact Or.inl (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr h)
    · rcases hW.2 (Or.inr h5) with h | h
      · exact Or.inl (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr h)
  · rintro ((⟨l, rfl, rfl⟩ | ⟨i, l, rfl, rfl⟩ | h) | ⟨⟨i, j⟩, l, rfl, rfl⟩ | h)
    · exact Or.inl ⟨l, congrArg (fun f => Sym2.map f (D.sides l))
        (funext fun a => (hJ.outer a).symm), (hJ.outer _).symm⟩
    · exact Or.inr (Or.inl ⟨i, Or.inl ⟨l, by simp only [hJ.middle], (hJ.middle i _).symm⟩⟩)
    · rcases hW.1 (Or.inl h) with ⟨i, h4⟩ | h5
      · exact Or.inr (Or.inl ⟨i, Or.inr (Or.inr h4)⟩)
      · exact Or.inr (Or.inr h5)
    · exact Or.inr (Or.inl ⟨i, Or.inr (Or.inl ⟨j, l, by simp only [hJ.inner]; rfl,
        (hJ.inner i j _).symm⟩)⟩)
    · rcases hW.1 (Or.inr h) with ⟨i, h4⟩ | h5
      · exact Or.inr (Or.inl ⟨i, Or.inr (Or.inr h4)⟩)
      · exact Or.inr (Or.inr h5)

/-- **Placing records of oriented diagrams into holes in two stages.**  If `F` is a result of
placing the records `E i` into the holes of `D`, the `H i` are results of placing the records
`G i j` into the holes of the `E i`, and `K` is a result of placing the `H i` into the holes of
`D`, then `K` is a result of placing the `G i j` into the holes of `F`, its holes being those of
the `G i j`. -/
theorem IsSubst.assoc (hF : D.IsSubst E (Equiv.refl _) F)
    (hH : ∀ i, (E i).IsSubst (G i) (Equiv.refl _) (H i)) (hK : D.IsSubst H (Equiv.refl _) K) :
    F.IsSubst (fun p : Σ i, κ i => G p.1 p.2) (Equiv.sigmaAssoc fun i j => μ i j) K := by
  obtain ⟨hF1, JF, gF, lF⟩ := hF
  choose hH1 JH gH lH using hH
  obtain ⟨hK1, JK, gK, lK⟩ := hK
  obtain ⟨J, hJ⟩ := gF.exists_isAssocGlue gH gK
  have hF2 := hF1.trans (ArcDiagram.reindex_refl _)
  have hH2 := fun i => (hH1 i).trans (ArcDiagram.reindex_refl _)
  exact ⟨PlanarArcCode.IsSubst.toArcDiagram_assoc ⟨hF1, JF, gF⟩ (fun i => ⟨hH1 i, JH i, gH i⟩)
    ⟨hK1, JK, gK⟩, J, hJ.isGluing gF gH gK (hJ.sides hF2 hH2 gF gH gK),
    isLeftGluing_of_isAssocGlue hJ hF2 hH2 gF gH gK lF lH lK⟩

end Assoc

end OrientedPlanarArcCode

end BarNatan
