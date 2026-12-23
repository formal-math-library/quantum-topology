/-
The curves of an oriented planar arc diagram and the regions on their two sides.
-/
import Canon.Lemmas.BarNatan.Assembly.NestRenaming
import Canon.Lemmas.BarNatan.OrientedSubstExists

/-!
# The two sides of a curve

Every curve of an oriented planar arc diagram has a region on its right and a region on its left.
When diagrams are placed into the holes of a diagram, the curves of the result have the regions of
the diagrams on their sides.

## Main definitions and results

* `BarNatan.OrientedPlanarArcCode.Strand`: the curves of a record.
* `BarNatan.OrientedPlanarArcCode.rightLeft`: the regions on the right and on the left of a curve.
* `BarNatan.OrientedPlanarArcCode.rightLeft_outer`,
  `BarNatan.OrientedPlanarArcCode.rightLeft_inner`: the sides of the curves of a result.
-/

namespace BarNatan

open ArcDiagram

namespace OrientedPlanarArcCode

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ss : ι → List Bool} {s : List Bool}

/-- The curves of a record: its arcs, named by either end, and its closed arcs. -/
abbrev Strand (D : OrientedPlanarArcCode ι ss s) : Type :=
  Curves D.toArcDiagram.pair (Fin D.toArcDiagram.loops)

/-- The regions on the right and on the left of a curve. -/
noncomputable def rightLeft (D : OrientedPlanarArcCode ι ss s) :
    D.Strand → Fin D.regions × Fin D.regions :=
  Curves.lift (fun x => if isStart ss s x then (D.region x, D.region (D.toArcDiagram.pair x))
      else (D.region (D.toArcDiagram.pair x), D.region x))
    (fun l => (Sym2.Mem.other (D.left_mem l), D.left l)) fun x => by
      have h := D.oriented x
      rw [h, D.toArcDiagram.pair_pair]
      cases isStart ss s x <;> rfl

variable (D : OrientedPlanarArcCode ι ss s)

theorem rightLeft_thru_of_isStart {x : ArcEnd ι (fun i => (ss i).length) s.length}
    (h : isStart ss s x = true) :
    D.rightLeft (Curves.thru x) = (D.region x, D.region (D.toArcDiagram.pair x)) := if_pos h

/-- The region at an end of a curve. -/
theorem region_eq_rightLeft (x : ArcEnd ι (fun i => (ss i).length) s.length) :
    D.region x = if isStart ss s x then (D.rightLeft (Curves.thru x)).1
      else (D.rightLeft (Curves.thru x)).2 := by
  unfold rightLeft Curves.lift Curves.thru
  cases h : isStart ss s x <;> simp [h]

theorem rightLeft_closed_eq_iff (l : Fin D.toArcDiagram.loops) (a b : Fin D.regions) :
    D.rightLeft (Curves.closed l) = (a, b) ↔ D.sides l = s(a, b) ∧ D.left l = b := by
  have h : D.sides l = s(Sym2.Mem.other (D.left_mem l), D.left l) :=
    (Sym2.other_spec (D.left_mem l)).symm.trans Sym2.eq_swap
  show (Sym2.Mem.other (D.left_mem l), D.left l) = (a, b) ↔ _
  constructor
  · intro h'
    rw [Prod.mk.injEq] at h'
    rw [← h'.1, ← h'.2]
    exact ⟨h, rfl⟩
  · rintro ⟨h1, rfl⟩
    exact Prod.ext (eq_of_mk_eq_mk_right (h.symm.trans h1)) rfl

theorem sides_eq_rightLeft (l : Fin D.toArcDiagram.loops) :
    D.sides l = s((D.rightLeft (Curves.closed l)).1, (D.rightLeft (Curves.closed l)).2) :=
  ((D.rightLeft_closed_eq_iff l _ _).1 rfl).1

section Result

variable {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ts : ∀ i, κ i → List Bool}
  (E : ∀ i, OrientedPlanarArcCode (κ i) (ts i) (ss i))
  {ι' : Type} [Fintype ι'] [DecidableEq ι'] {rs : ι' → List Bool}
  (F : OrientedPlanarArcCode ι' rs s)
  (K : PlanarArcCode.SubstRegion D.toPlanarArcCode (fun i => (E i).toPlanarArcCode) →
    Fin F.regions)
  (J : Joint D.toArcDiagram (fun i => (E i).toArcDiagram)
    (fun i => Fin (E i).toArcDiagram.loops) F.toArcDiagram.pair (Fin F.toArcDiagram.loops))
  (hK : ∀ i p, K (Sum.inl (D.region (Sum.inr ⟨i, p⟩))) =
    K (Sum.inr ⟨i, (E i).region (rotPerm (κ i) (fun j => (ts i j).length) (ss i).length
      (Sum.inl p))⟩))
  (hs : ∀ x, substStart ss s ts (J.inc x) = isStart rs s x)
  (hr : ∀ x, F.region x = K (substRegion D E (J.inc x)))
  (hc : ∀ (γ : SubstLoop D.toArcDiagram fun i => (E i).toArcDiagram) z, Quotient.mk _ z = γ.1 →
    F.rightLeft (Curves.closed (J.label (Sum.inr γ))) = crossing D E K z)

include hK hs hr hc in
/-- The sides of the curve through a marked point. -/
theorem rightLeft_curveAt (z : OSubstEnd ss s ts) :
    F.rightLeft (J.curveAt z) = crossing D E K z := by
  have key : ∀ x, isStart rs s x = true → F.rightLeft (Curves.thru x) = crossing D E K (J.inc x) :=
    fun x hx => by
    have h1 : crossing D E K (J.inc x) = crossing D E K (J.inc (F.toArcDiagram.pair x)) := by
      rw [J.inc_pair]
      exact crossing_eq_of_curveSetoid D E K hK (curveSetoid_through _ _ (J.seam_inc x))
    rw [F.rightLeft_thru_of_isStart hx, hr, hr]
    refine Prod.ext ?_ ?_
    · unfold crossing
      rw [if_pos ((hs x).trans hx)]
    · rw [h1]
      unfold crossing
      rw [if_neg]
      rw [hs, F.oriented x, hx]
      exact Bool.false_ne_true
  rcases J.curveAt_cases z with ⟨x, hz, h⟩ | ⟨γ, hz, h⟩
  · rw [h, crossing_eq_of_curveSetoid D E K hK hz]
    by_cases hx : isStart rs s x = true
    · exact key x hx
    · have hx' : isStart rs s (F.toArcDiagram.pair x) = true := by
        rw [F.oriented x]
        simpa using hx
      rw [← Curves.thru_apply, key _ hx', J.inc_pair]
      exact (crossing_eq_of_curveSetoid D E K hK
        (curveSetoid_through _ _ (J.seam_inc x))).symm
  · rw [h, hc γ z hz]

include hK hs hr hc in
/-- The sides of the curves of `D`. -/
theorem rightLeft_outer (h : ∀ l, F.rightLeft (Curves.closed (J.label (Sum.inl (Sum.inl l)))) =
      (D.rightLeft (Curves.closed l)).map (fun a => K (Sum.inl a)) fun a => K (Sum.inl a))
    (c : D.Strand) : F.rightLeft (J.outer c) =
      (D.rightLeft c).map (fun a => K (Sum.inl a)) fun a => K (Sum.inl a) := by
  rcases c.exists_rep with ⟨x, rfl⟩ | ⟨l, rfl⟩
  · refine (D.rightLeft_curveAt E F K J hK hs hr hc (Sum.inl x)).trans ?_
    show (if isStart ss s x = true then _ else _) = Prod.map _ _ (if _ then _ else _)
    split <;> rfl
  · exact h l

include hK hs hr hc in
/-- The sides of the curves of the `E i`. -/
theorem rightLeft_inner
    (h : ∀ i l, F.rightLeft (Curves.closed (J.label (Sum.inl (Sum.inr ⟨i, l⟩)))) =
      ((E i).rightLeft (Curves.closed l)).map (fun a => K (Sum.inr ⟨i, a⟩))
        fun a => K (Sum.inr ⟨i, a⟩))
    (i : ι) (c : (E i).Strand) : F.rightLeft (J.inner ⟨i, c⟩) =
      ((E i).rightLeft c).map (fun a => K (Sum.inr ⟨i, a⟩)) fun a => K (Sum.inr ⟨i, a⟩) := by
  rcases c.exists_rep with ⟨x, rfl⟩ | ⟨l, rfl⟩
  · refine (D.rightLeft_curveAt E F K J hK hs hr hc (Sum.inr ⟨i, x⟩)).trans ?_
    show (if isStart (ts i) (ss i) x = true then _ else _) = Prod.map _ _ (if _ then _ else _)
    split <;> rfl
  · exact h i l

end Result

section Subst

variable {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ts : ∀ i, κ i → List Bool}
  (E : ∀ i, OrientedPlanarArcCode (κ i) (ts i) (ss i))
  {ι' : Type} [Fintype ι'] [DecidableEq ι'] (τ : (Σ i, κ i) ≃ ι')

/-- The curves of the result of placing the `E i` into the holes of `D`. -/
noncomputable def substCodeJoint :
    Joint D.toArcDiagram (fun i => (E i).toArcDiagram) (fun i => Fin (E i).toArcDiagram.loops)
      (substCode D E τ).toArcDiagram.pair (Fin (substCode D E τ).toArcDiagram.loops) :=
  D.toArcDiagram.reindexJoint (fun i => (E i).toArcDiagram) τ
    (PlanarArcCode.substLoopEquiv D.toPlanarArcCode fun i => (E i).toPlanarArcCode).symm

theorem rightLeft_substCode_closed (k : (Fin D.toArcDiagram.loops ⊕
      (Σ i, Fin (E i).toArcDiagram.loops)) ⊕
      SubstLoop D.toArcDiagram (fun i => (E i).toArcDiagram)) (a b : GluedRegion D E) :
    (substCode D E τ).rightLeft (Curves.closed ((substCodeJoint D E τ).label k)) = (a, b) ↔
      Sum.elim (Sum.elim (fun l => (D.sides l).map fun a => glue D E (Sum.inl a))
        fun y => ((E y.1).sides y.2).map fun b => glue D E (Sum.inr ⟨y.1, b⟩))
        (PlanarArcCode.curveSides D.toPlanarArcCode fun i => (E i).toPlanarArcCode) k = s(a, b) ∧
      Sum.elim (Sum.elim (fun l₀ => glue D E (Sum.inl (D.left l₀)))
        fun y => glue D E (Sum.inr ⟨y.1, (E y.1).left y.2⟩)) (curveLeft D E) k = b := by
  rw [← PlanarArcCode.sides_substCode D.toPlanarArcCode (fun i => (E i).toPlanarArcCode) τ,
    ← substLeft_symm]
  exact (substCode D E τ).rightLeft_closed_eq_iff _ a b

theorem rightLeft_substCode_seam (γ : SubstLoop D.toArcDiagram fun i => (E i).toArcDiagram) (z)
    (hz : Quotient.mk _ z = γ.1) :
    (substCode D E τ).rightLeft (Curves.closed ((substCodeJoint D E τ).label (Sum.inr γ))) =
      crossing D E (glue D E) z := by
  obtain ⟨γ, hγ⟩ := γ
  obtain rfl : Quotient.mk _ z = γ := hz
  refine (D.rightLeft_substCode_closed E τ (Sum.inr ⟨_, hγ⟩) _ _).2 ⟨?_, rfl⟩
  have h1 : ∀ w : OSubstEnd ss s ts,
      PlanarArcCode.nearRegion D.toPlanarArcCode (fun i => (E i).toPlanarArcCode) w =
        glue D E (substRegion D E w) := by
    rintro (x | ⟨i, x⟩) <;> rfl
  have h2 : ∀ (b : Bool) (u v : GluedRegion D E),
      s(u, v) = s((if b = true then (u, v) else (v, u)).1,
        (if b = true then (u, v) else (v, u)).2) := by
    rintro (_ | _) u v
    · exact Sym2.eq_swap
    · rfl
  exact (congrArg₂ (fun a b => s(a, b)) (h1 z) (h1 _)).trans (h2 (substStart ss s ts z) _ _)

/-- The sides of the curves of `D` in the result. -/
theorem rightLeft_substCode_outer (c : D.Strand) :
    (substCode D E τ).rightLeft ((substCodeJoint D E τ).outer c) =
      (D.rightLeft c).map (fun a => glue D E (Sum.inl a)) fun a => glue D E (Sum.inl a) :=
  D.rightLeft_outer E _ _ _ (PlanarArcCode.glue_seam _ _) (substStart_substIncl τ)
    (region_eq_of_isGluing D E τ _ _ (PlanarArcCode.isGluing_substCode _ _ τ))
    (D.rightLeft_substCode_seam E τ) (fun l => (D.rightLeft_substCode_closed E τ _ _ _).2
      ⟨(congrArg (Sym2.map _) (D.sides_eq_rightLeft l)).trans (Sym2.map_mk _ _ _), rfl⟩) c

/-- The sides of the curves of the `E i` in the result. -/
theorem rightLeft_substCode_inner (i : ι) (c : (E i).Strand) :
    (substCode D E τ).rightLeft ((substCodeJoint D E τ).inner ⟨i, c⟩) =
      ((E i).rightLeft c).map (fun a => glue D E (Sum.inr ⟨i, a⟩))
        fun a => glue D E (Sum.inr ⟨i, a⟩) :=
  D.rightLeft_inner E _ _ _ (PlanarArcCode.glue_seam _ _) (substStart_substIncl τ)
    (region_eq_of_isGluing D E τ _ _ (PlanarArcCode.isGluing_substCode _ _ τ))
    (D.rightLeft_substCode_seam E τ) (fun i l => (D.rightLeft_substCode_closed E τ _ _ _).2
      ⟨(congrArg (Sym2.map _) ((E i).sides_eq_rightLeft l)).trans (Sym2.map_mk _ _ _), rfl⟩) i c

end Subst

end OrientedPlanarArcCode

end BarNatan
