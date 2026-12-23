/-
The directed arcs of a diagram obtained by placing oriented diagrams into the holes of a diagram.
-/
import Canon.Lemmas.BarNatan.OrientedPlanarArcDiagram
import Canon.Lemmas.BarNatan.PlanarCheckerboard
import Canon.Lemmas.BarNatan.RegionSubstExists

/-!
# Crossing the arcs of an oriented planar arc diagram

Every directed arc and every directed closed arc of an oriented planar arc diagram has a region
on its right and a region on its left.  When oriented diagrams are placed into the holes of an
oriented diagram, the pairs of regions that are separated in this way by the arcs and closed arcs
of the result are the images, under the gluing of the regions, of the pairs separated by the arcs
and closed arcs of the diagrams that were put together.

## Main definitions

* `BarNatan.OrientedPlanarArcCode.Crosses`: an arc or a closed arc has a given region on its
  right and a given region on its left.

## Main results

* `BarNatan.OrientedPlanarArcCode.crosses_iff_of_isGluing`: the pairs of regions separated by
  the arcs of a diagram obtained by placing diagrams into holes.
-/

namespace BarNatan

open ArcDiagram

namespace OrientedPlanarArcCode

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ss : ι → List Bool} {s : List Bool}

/-- Some directed arc or directed closed arc of the diagram has the region `a` on its right and
the region `b` on its left: an arc between marked points that starts at the marked point `x` has
on its right the region at `x` and on its left the region at its other end. -/
def Crosses (D : OrientedPlanarArcCode ι ss s) (a b : Fin D.regions) : Prop :=
  (∃ x, isStart ss s x = true ∧ D.region x = a ∧ D.region (D.toArcDiagram.pair x) = b) ∨
    ∃ l, D.sides l = s(a, b) ∧ D.left l = b

/-- The piece of circle that starts at a marked point borders the region that lies at the other
end of the arc, on the same side. -/
theorem region_rotPerm (D : OrientedPlanarArcCode ι ss s)
    (x : ArcEnd ι (fun i => (ss i).length) s.length) :
    D.region (rotPerm ι (fun i => (ss i).length) s.length x) =
      D.region (D.toArcDiagram.pair x) :=
  D.toPlanarArcCode.region_rotPerm x

variable {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  {ts : ∀ i, κ i → List Bool}

/-- The marked points of an oriented diagram and of the oriented diagrams placed into its
holes. -/
abbrev OSubstEnd (ss : ι → List Bool) (s : List Bool) (ts : ∀ i, κ i → List Bool) : Type :=
  SubstEnd ι (fun i => (ss i).length) s.length κ (fun i j => (ts i j).length)

/-- The region at a marked point of a diagram or of one of the diagrams placed into its holes. -/
def substRegion (D : OrientedPlanarArcCode ι ss s)
    (E : ∀ i, OrientedPlanarArcCode (κ i) (ts i) (ss i)) : OSubstEnd ss s ts →
    PlanarArcCode.SubstRegion D.toPlanarArcCode (fun i => (E i).toPlanarArcCode)
  | Sum.inl x => Sum.inl (D.region x)
  | Sum.inr ⟨i, x⟩ => Sum.inr ⟨i, (E i).region x⟩

/-- Whether the arc at a marked point of a diagram or of one of the diagrams placed into its
holes starts there. -/
def substStart (ss : ι → List Bool) (s : List Bool) (ts : ∀ i, κ i → List Bool) :
    OSubstEnd ss s ts → Bool
  | Sum.inl x => isStart ss s x
  | Sum.inr ⟨i, x⟩ => isStart (ts i) (ss i) x

variable (D : OrientedPlanarArcCode ι ss s)
  (E : ∀ i, OrientedPlanarArcCode (κ i) (ts i) (ss i))

/-- An arc starts at exactly one of its two ends. -/
theorem substStart_substArc (z : OSubstEnd ss s ts) :
    substStart ss s ts (substArc D.toArcDiagram (fun i => (E i).toArcDiagram) z) =
      !substStart ss s ts z := by
  rcases z with x | ⟨i, x⟩
  · exact D.oriented x
  · exact (E i).oriented x

/-- The images under `J` of the region on the right and of the region on the left of the arc
at a marked point of a diagram or of one of the diagrams placed into its holes. -/
def crossing {α : Type*} (J : PlanarArcCode.SubstRegion D.toPlanarArcCode
    (fun i => (E i).toPlanarArcCode) → α) (z : OSubstEnd ss s ts) : α × α :=
  if substStart ss s ts z = true then
    (J (substRegion D E z),
      J (substRegion D E (substArc D.toArcDiagram (fun i => (E i).toArcDiagram) z)))
  else
    (J (substRegion D E (substArc D.toArcDiagram (fun i => (E i).toArcDiagram) z)),
      J (substRegion D E z))

variable {α : Type*} (J : PlanarArcCode.SubstRegion D.toPlanarArcCode
    (fun i => (E i).toPlanarArcCode) → α)

/-- The two ends of an arc give the same regions on its right and on its left. -/
theorem crossing_substArc (z : OSubstEnd ss s ts) :
    crossing D E J (substArc D.toArcDiagram (fun i => (E i).toArcDiagram) z) =
      crossing D E J z := by
  unfold crossing
  rw [substStart_substArc, substArc_involutive]
  cases substStart ss s ts z <;> rfl

/-- The arc that arrives at a seam point and the arc that continues it on the other side of the
seam have the same regions, glued by `J`, on their right and on their left. -/
theorem crossing_substSeam
    (hseam : ∀ i p, J (Sum.inl (D.region (Sum.inr ⟨i, p⟩))) =
      J (Sum.inr ⟨i, (E i).region (rotPerm (κ i) (fun j => (ts i j).length) (ss i).length
        (Sum.inl p))⟩))
    (z : OSubstEnd ss s ts) : crossing D E J (substSeam z) = crossing D E J z := by
  have hA : ∀ i p, J (Sum.inl (D.region (Sum.inr ⟨i, p⟩))) =
      J (Sum.inr ⟨i, (E i).region ((E i).toArcDiagram.pair (Sum.inl p))⟩) := by
    intro i p
    rw [hseam, region_rotPerm]
  have hB : ∀ i p, J (Sum.inl (D.region (D.toArcDiagram.pair (Sum.inr ⟨i, p⟩)))) =
      J (Sum.inr ⟨i, (E i).region (Sum.inl p)⟩) := by
    intro i p
    rw [← region_rotPerm]
    have h := hseam i (finRotate (ss i).length p)
    have e : rotPerm (κ i) (fun j => (ts i j).length) (ss i).length
        (Sum.inl (finRotate (ss i).length p)) = Sum.inl p := by
      show Sum.inl ((finRotate (ss i).length).symm (finRotate (ss i).length p)) = Sum.inl p
      rw [Equiv.symm_apply_apply]
    rw [e] at h
    exact h
  have key : ∀ i p, crossing D E J (Sum.inr ⟨i, Sum.inl p⟩) =
      crossing D E J (Sum.inl (Sum.inr ⟨i, p⟩)) := by
    intro i p
    have h1 : substStart ss s ts (Sum.inr ⟨i, Sum.inl p⟩) = (ss i).get p := rfl
    have h2 : substStart ss s ts (Sum.inl (Sum.inr ⟨i, p⟩)) = !(ss i).get p := rfl
    unfold crossing
    rw [h1, h2]
    cases (ss i).get p
    · exact Prod.ext (hA i p).symm (hB i p).symm
    · exact Prod.ext (hB i p).symm (hA i p).symm
  rcases z with (q | ⟨i, p⟩) | ⟨i, (p | y)⟩
  · rfl
  · exact key i p
  · exact (key i p).symm
  · rfl

/-- All the arcs of one curve through the seams have the same regions, glued by `J`, on their
right and on their left. -/
theorem crossing_eq_of_curveSetoid
    (hseam : ∀ i p, J (Sum.inl (D.region (Sum.inr ⟨i, p⟩))) =
      J (Sum.inr ⟨i, (E i).region (rotPerm (κ i) (fun j => (ts i j).length) (ss i).length
        (Sum.inl p))⟩))
    {z z' : OSubstEnd ss s ts}
    (h : (curveSetoid (substArc_involutive D.toArcDiagram fun i => (E i).toArcDiagram)
      substSeam_involutive).r z z') : crossing D E J z = crossing D E J z' := by
  have key : ∀ a b : OSubstEnd ss s ts,
      (throughPerm (substArc_involutive D.toArcDiagram fun i => (E i).toArcDiagram)
        substSeam_involutive).SameCycle a b → crossing D E J a = crossing D E J b :=
    fun a b hab => Equiv.Perm.sameCycle_one.1 (sameCycle_map
      (f := throughPerm (substArc_involutive D.toArcDiagram fun i => (E i).toArcDiagram)
        substSeam_involutive) (g := 1) (crossing D E J)
      (fun c => ((crossing_substArc D E J _).trans (crossing_substSeam D E J hseam c)).symm) hab)
  rcases h with h | h
  · exact key _ _ h
  · exact (crossing_substSeam D E J hseam z).symm.trans (key _ _ h)

/-- The regions on the right and on the left of an arc that starts at a marked point are
separated by an arc of the diagram that has this marked point. -/
theorem exists_crosses_of_substStart (z : OSubstEnd ss s ts)
    (hz : substStart ss s ts z = true) :
    (∃ a b, D.Crosses a b ∧ crossing D E J z = (J (Sum.inl a), J (Sum.inl b))) ∨
      ∃ i a b, (E i).Crosses a b ∧
        crossing D E J z = (J (Sum.inr ⟨i, a⟩), J (Sum.inr ⟨i, b⟩)) := by
  have h1 : crossing D E J z = (J (substRegion D E z),
      J (substRegion D E (substArc D.toArcDiagram (fun i => (E i).toArcDiagram) z))) := by
    unfold crossing
    rw [if_pos hz]
  rcases z with x | ⟨i, x⟩
  · exact Or.inl ⟨D.region x, D.region (D.toArcDiagram.pair x), Or.inl ⟨x, hz, rfl, rfl⟩, h1⟩
  · exact Or.inr ⟨i, (E i).region x, (E i).region ((E i).toArcDiagram.pair x),
      Or.inl ⟨x, hz, rfl, rfl⟩, h1⟩

/-- If two unordered pairs with the same second member are equal, then so are their first
members. -/
theorem eq_of_mk_eq_mk_right {β : Type*} {a b x : β} (h : s(x, b) = s(a, b)) : x = a := by
  rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact h1
  · exact h1.trans h2

section Result

variable {ι' : Type} [Fintype ι'] [DecidableEq ι'] (τ : (Σ i, κ i) ≃ ι')
  (F : OrientedPlanarArcCode ι' (fun c => ts (τ.symm c).1 (τ.symm c).2) s)
  (K : PlanarArcCode.SubstRegion D.toPlanarArcCode (fun i => (E i).toPlanarArcCode) →
    Fin F.regions)

/-- The region of the result at one of its marked points is the region there of the diagram
that has this marked point. -/
theorem region_eq_of_isGluing
    (g : PlanarArcCode.IsGluing D.toPlanarArcCode (fun i => (E i).toPlanarArcCode) τ
      F.toPlanarArcCode K)
    (y : ArcEnd ι' (fun c => (ts (τ.symm c).1 (τ.symm c).2).length) s.length) :
    F.region y = K (substRegion D E (substIncl (reindexEndSymm τ y))) := by
  rcases y with q | ⟨c, p⟩
  · exact g.region_outer q
  · exact g.region_hole c p

/-- The arc of the result at a marked point is the curve through the seams that starts there. -/
theorem substIncl_pair_of_code
    (hcode : F.toArcDiagram = (D.toArcDiagram.subst fun i => (E i).toArcDiagram).reindex τ)
    (y : ArcEnd ι' (fun c => (ts (τ.symm c).1 (τ.symm c).2).length) s.length) :
    (substIncl (reindexEndSymm τ (F.toArcDiagram.pair y)) : OSubstEnd ss s ts) =
      through (substArc D.toArcDiagram fun i => (E i).toArcDiagram) substSeam
        (substIncl (reindexEndSymm τ y)) := by
  have h1 : F.toArcDiagram.pair y = reindexEnd τ
      ((D.toArcDiagram.subst fun i => (E i).toArcDiagram).pair (reindexEndSymm τ y)) := by
    show F.toArcDiagram.pair y = _
    rw [hcode]
    rfl
  rw [h1, reindexEndSymm_reindexEnd, substIncl_subst_pair]

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] [Fintype ι']
  [DecidableEq ι'] in
/-- An arc of the result starts at a marked point exactly when the arc of the diagram that has
this marked point starts there. -/
theorem substStart_substIncl
    (y : ArcEnd ι' (fun c => (ts (τ.symm c).1 (τ.symm c).2).length) s.length) :
    substStart ss s ts (substIncl (reindexEndSymm τ y)) =
      isStart (fun c => ts (τ.symm c).1 (τ.symm c).2) s y := by
  rcases y with q | ⟨c, p⟩ <;> rfl

/-- The regions on the right and on the left of an arc of the result are the images of the
regions on the right and on the left of its first arc. -/
theorem crossing_substIncl_of_isStart
    (hcode : F.toArcDiagram = (D.toArcDiagram.subst fun i => (E i).toArcDiagram).reindex τ)
    (g : PlanarArcCode.IsGluing D.toPlanarArcCode (fun i => (E i).toPlanarArcCode) τ
      F.toPlanarArcCode K)
    (y : ArcEnd ι' (fun c => (ts (τ.symm c).1 (τ.symm c).2).length) s.length)
    (hy : isStart (fun c => ts (τ.symm c).1 (τ.symm c).2) s y = true) :
    crossing D E K (substIncl (reindexEndSymm τ y)) =
      (F.region y, F.region (F.toArcDiagram.pair y)) := by
  set w : OSubstEnd ss s ts := substIncl (reindexEndSymm τ y) with hwdef
  have hw : substSeam w = w := substSeam_substIncl _
  have hst : substStart ss s ts w = true := (substStart_substIncl τ y).trans hy
  have hw' := substIncl_pair_of_code D E τ F hcode y
  rw [← hwdef] at hw'
  have hst' : substStart ss s ts
      (through (substArc D.toArcDiagram fun i => (E i).toArcDiagram) substSeam w) = false := by
    rw [← hw', substStart_substIncl, F.oriented y, hy]
    rfl
  have hsame : crossing D E K w = crossing D E K
      (through (substArc D.toArcDiagram fun i => (E i).toArcDiagram) substSeam w) := by
    obtain ⟨t, -, ht, -, -⟩ := through_eq_pow
      (substArc_involutive D.toArcDiagram fun i => (E i).toArcDiagram) substSeam_involutive hw
    exact crossing_eq_of_curveSetoid D E K g.seam (Or.inl ⟨(t : ℤ), by rw [ht]; rfl⟩)
  have h1 : crossing D E K w = (K (substRegion D E w),
      K (substRegion D E (substArc D.toArcDiagram (fun i => (E i).toArcDiagram) w))) := by
    unfold crossing
    rw [if_pos hst]
  have h2 : crossing D E K
      (through (substArc D.toArcDiagram fun i => (E i).toArcDiagram) substSeam w) =
      (K (substRegion D E (substArc D.toArcDiagram (fun i => (E i).toArcDiagram)
        (through (substArc D.toArcDiagram fun i => (E i).toArcDiagram) substSeam w))),
      K (substRegion D E
        (through (substArc D.toArcDiagram fun i => (E i).toArcDiagram) substSeam w))) := by
    unfold crossing
    rw [if_neg (by rw [hst']; exact Bool.false_ne_true)]
  have h3 := congrArg Prod.snd (hsame.symm.trans h1)
  rw [h2] at h3
  rw [h1]
  refine Prod.ext (region_eq_of_isGluing D E τ F K g y).symm ?_
  rw [region_eq_of_isGluing D E τ F K g (F.toArcDiagram.pair y), hw']
  exact h3.symm

/-- The regions on the right and on the left of an arc of `D` or of some `E i` are separated, in
the result, by the arc or the closed arc that contains it. -/
theorem crosses_crossing
    (hcode : F.toArcDiagram = (D.toArcDiagram.subst fun i => (E i).toArcDiagram).reindex τ)
    (g : PlanarArcCode.IsGluing D.toPlanarArcCode (fun i => (E i).toPlanarArcCode) τ
      F.toPlanarArcCode K)
    (hl : IsLeftGluing D E τ F K) (z : OSubstEnd ss s ts) (hz : substStart ss s ts z = true) :
    F.Crosses (crossing D E K z).1 (crossing D E K z).2 := by
  by_cases hfree : ∃ w, (curveSetoid (substArc_involutive D.toArcDiagram
      fun i => (E i).toArcDiagram) substSeam_involutive).r z w ∧ substSeam w = w
  · obtain ⟨w, hzw, hw⟩ := hfree
    obtain ⟨y, rfl⟩ : ∃ y : ArcEnd ι' (fun c => (ts (τ.symm c).1 (τ.symm c).2).length) s.length,
        (substIncl (reindexEndSymm τ y) : OSubstEnd ss s ts) = w := by
      rcases w with (q | ⟨i, p⟩) | ⟨i, (p | ⟨j, p⟩)⟩
      · exact ⟨Sum.inl q, rfl⟩
      · exact absurd hw Sum.inr_ne_inl
      · exact absurd hw Sum.inl_ne_inr
      · refine ⟨reindexEnd (ks := fun x : Σ i, κ i => (ts x.1 x.2).length) τ
          (Sum.inr ⟨⟨i, j⟩, p⟩), ?_⟩
        rw [reindexEndSymm_reindexEnd]
        rfl
    rw [crossing_eq_of_curveSetoid D E K g.seam hzw]
    by_cases hy : isStart (fun c => ts (τ.symm c).1 (τ.symm c).2) s y = true
    · rw [crossing_substIncl_of_isStart D E τ F K hcode g y hy]
      exact Or.inl ⟨y, hy, rfl, rfl⟩
    · have hy' : isStart (fun c => ts (τ.symm c).1 (τ.symm c).2) s (F.toArcDiagram.pair y) =
          true := by
        rw [F.oriented y]
        simpa using hy
      have h3 : crossing D E K (substIncl (reindexEndSymm τ y)) =
          crossing D E K (substIncl (reindexEndSymm τ (F.toArcDiagram.pair y))) := by
        rw [substIncl_pair_of_code D E τ F hcode y]
        obtain ⟨t, -, ht, -, -⟩ := through_eq_pow
          (substArc_involutive D.toArcDiagram fun i => (E i).toArcDiagram)
          substSeam_involutive hw
        exact crossing_eq_of_curveSetoid D E K g.seam (Or.inl ⟨(t : ℤ), by rw [ht]; rfl⟩)
      rw [h3, crossing_substIncl_of_isStart D E τ F K hcode g (F.toArcDiagram.pair y) hy']
      exact Or.inl ⟨F.toArcDiagram.pair y, hy', rfl, rfl⟩
  · push Not at hfree
    have closedD : ∀ x : ArcEnd ι (fun i => (ss i).length) s.length,
        substStart ss s ts (Sum.inl x) = true →
        (∀ w, (curveSetoid (substArc_involutive D.toArcDiagram
          fun i => (E i).toArcDiagram) substSeam_involutive).r (Sum.inl x) w →
            substSeam w ≠ w) →
        F.Crosses (crossing D E K (Sum.inl x)).1 (crossing D E K (Sum.inl x)).2 := by
      intro x hx hcl
      rcases x with q | ⟨i, p⟩
      · exact absurd rfl (hcl (Sum.inl (Sum.inl q)) ((curveSetoid _ _).iseqv.refl _))
      · obtain ⟨l, h1, h2⟩ := (hl s(K (Sum.inl (D.region (Sum.inr ⟨i, p⟩))),
          K (Sum.inl (D.region (D.toArcDiagram.pair (Sum.inr ⟨i, p⟩)))))
          (K (Sum.inl (D.region (D.toArcDiagram.pair (Sum.inr ⟨i, p⟩)))))).2
          (Or.inr (Or.inr ⟨i, p, hcl, hx, rfl, rfl⟩))
        have hc : crossing D E K (Sum.inl (Sum.inr ⟨i, p⟩)) =
            (K (Sum.inl (D.region (Sum.inr ⟨i, p⟩))),
              K (Sum.inl (D.region (D.toArcDiagram.pair (Sum.inr ⟨i, p⟩))))) := by
          unfold crossing
          rw [if_pos hx]
          rfl
        rw [hc]
        exact Or.inr ⟨l, h1, h2⟩
    rcases z with x | ⟨i, (p | y)⟩
    · exact closedD x hz hfree
    · have hr1 : (curveSetoid (substArc_involutive D.toArcDiagram
          fun i => (E i).toArcDiagram) substSeam_involutive).r
          (Sum.inr ⟨i, Sum.inl p⟩) (Sum.inl (D.toArcDiagram.pair (Sum.inr ⟨i, p⟩))) :=
        Or.inl ⟨1, rfl⟩
      have hst2 : substStart ss s ts (Sum.inl (D.toArcDiagram.pair (Sum.inr ⟨i, p⟩))) = true := by
        have h1 := substStart_substArc D E (Sum.inl (Sum.inr ⟨i, p⟩))
        have h2 : substStart ss s ts (Sum.inl (Sum.inr ⟨i, p⟩)) = !(ss i).get p := rfl
        have h3 : (ss i).get p = true := hz
        rw [h2, h3] at h1
        exact h1
      have h4 := closedD _ hst2 (fun w hw => hfree w ((curveSetoid _ _).iseqv.trans hr1 hw))
      rw [← crossing_eq_of_curveSetoid D E K g.seam hr1] at h4
      exact h4
    · exact absurd rfl (hfree (Sum.inr ⟨i, Sum.inr y⟩) ((curveSetoid _ _).iseqv.refl _))

/-- The pairs of regions separated by the directed arcs and closed arcs of the result of placing
oriented diagrams into the holes of an oriented diagram are the images, under the gluing of the
regions, of the pairs separated by the arcs and closed arcs of the diagrams put together. -/
theorem crosses_iff_of_isGluing
    (hcode : F.toArcDiagram = (D.toArcDiagram.subst fun i => (E i).toArcDiagram).reindex τ)
    (g : PlanarArcCode.IsGluing D.toPlanarArcCode (fun i => (E i).toPlanarArcCode) τ
      F.toPlanarArcCode K)
    (hl : IsLeftGluing D E τ F K) (a b : Fin F.regions) :
    F.Crosses a b ↔
      (∃ a' b', D.Crosses a' b' ∧ K (Sum.inl a') = a ∧ K (Sum.inl b') = b) ∨
        ∃ i a' b', (E i).Crosses a' b' ∧ K (Sum.inr ⟨i, a'⟩) = a ∧ K (Sum.inr ⟨i, b'⟩) = b := by
  constructor
  · rintro (⟨y, hy, rfl, rfl⟩ | ⟨l, h1, h2⟩)
    · have hX := crossing_substIncl_of_isStart D E τ F K hcode g y hy
      have hst := (substStart_substIncl (ss := ss) τ y).trans hy
      rcases exists_crosses_of_substStart D E K _ hst with ⟨a', b', hc, he⟩ | ⟨i, a', b', hc, he⟩
      · rw [hX] at he
        exact Or.inl ⟨a', b', hc, (congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩
      · rw [hX] at he
        exact Or.inr ⟨i, a', b', hc, (congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩
    · rcases (hl s(a, b) b).1 ⟨l, h1, h2⟩ with
        ⟨l', h3, h4⟩ | ⟨i, l', h3, h4⟩ | ⟨i, p, -, hst, h3, h4⟩
      · obtain ⟨r', hr'⟩ := Sym2.mem_iff_exists.1 (D.left_mem l')
        rw [hr', Sym2.map_mk, h4] at h3
        exact Or.inl ⟨r', D.left l', Or.inr ⟨l', hr'.trans Sym2.eq_swap, rfl⟩,
          eq_of_mk_eq_mk_right (Sym2.eq_swap.trans h3), h4⟩
      · obtain ⟨r', hr'⟩ := Sym2.mem_iff_exists.1 ((E i).left_mem l')
        rw [hr', Sym2.map_mk, h4] at h3
        exact Or.inr ⟨i, r', (E i).left l', Or.inr ⟨l', hr'.trans Sym2.eq_swap, rfl⟩,
          eq_of_mk_eq_mk_right (Sym2.eq_swap.trans h3), h4⟩
      · rw [h4] at h3
        exact Or.inl ⟨D.region (Sum.inr ⟨i, p⟩), D.region (D.toArcDiagram.pair (Sum.inr ⟨i, p⟩)),
          Or.inl ⟨_, hst, rfl, rfl⟩, eq_of_mk_eq_mk_right h3, h4⟩
  · rintro (⟨a', b', hc, rfl, rfl⟩ | ⟨i, a', b', hc, rfl, rfl⟩)
    · rcases hc with ⟨x, hx, rfl, rfl⟩ | ⟨l', h1, h2⟩
      · have h3 := crosses_crossing D E τ F K hcode g hl (Sum.inl x) hx
        have hc : crossing D E K (Sum.inl x) =
            (K (Sum.inl (D.region x)), K (Sum.inl (D.region (D.toArcDiagram.pair x)))) := by
          unfold crossing
          rw [if_pos (show substStart ss s ts (Sum.inl x) = true from hx)]
          rfl
        rw [hc] at h3
        exact h3
      · obtain ⟨l, h3, h4⟩ := (hl s(K (Sum.inl a'), K (Sum.inl b')) (K (Sum.inl b'))).2
          (Or.inl ⟨l', (congrArg (Sym2.map _) h1).trans (Sym2.map_mk _ _ _), by rw [h2]⟩)
        exact Or.inr ⟨l, h3, h4⟩
    · rcases hc with ⟨x, hx, rfl, rfl⟩ | ⟨l', h1, h2⟩
      · have h3 := crosses_crossing D E τ F K hcode g hl (Sum.inr ⟨i, x⟩) hx
        have hc : crossing D E K (Sum.inr ⟨i, x⟩) =
            (K (Sum.inr ⟨i, (E i).region x⟩),
              K (Sum.inr ⟨i, (E i).region ((E i).toArcDiagram.pair x)⟩)) := by
          unfold crossing
          rw [if_pos (show substStart ss s ts (Sum.inr ⟨i, x⟩) = true from hx)]
          rfl
        rw [hc] at h3
        exact h3
      · obtain ⟨l, h3, h4⟩ := (hl s(K (Sum.inr ⟨i, a'⟩), K (Sum.inr ⟨i, b'⟩))
          (K (Sum.inr ⟨i, b'⟩))).2
          (Or.inr (Or.inl ⟨i, l', (congrArg (Sym2.map _) h1).trans (Sym2.map_mk _ _ _),
            by rw [h2]⟩))
        exact Or.inr ⟨l, h3, h4⟩

end Result

end OrientedPlanarArcCode

end BarNatan
