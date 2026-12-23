/-
Placing oriented diagrams into the holes of an oriented diagram always has a result.
-/
import Canon.Lemmas.BarNatan.OrientedCrossing
import Canon.Lemmas.BarNatan.TangleAct

/-!
# Existence of the result of placing oriented diagrams into holes

Records of an oriented planar arc diagram and of oriented planar arc diagrams for its holes have
a record of a result: the record of the result of placing the diagrams without directions, with
its closed arcs directed as those of the diagrams put together.  A closed curve made of arcs of
the diagrams, joined along the seams, has the same region on its left along all of its arcs, so
that its direction is well defined.

## Main results

* `BarNatan.OrientedPlanarArcCode.exists_isSubst`: records have a record of a result.
* `BarNatan.OrientedPlanarArcDiagram.exists_isSubst`: placing oriented planar arc diagrams into
  the holes of an oriented planar arc diagram always has a result.
* `BarNatan.OrientedPlanarArcDiagram.existsUnique_isSubst`: the result exists and is unique.
-/

namespace BarNatan

open ArcDiagram

namespace OrientedPlanarArcCode

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ss : ι → List Bool} {s : List Bool}
  {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ts : ∀ i, κ i → List Bool}
  {ι' : Type} [Fintype ι'] [DecidableEq ι']

section Glue

variable (D : OrientedPlanarArcCode ι ss s) (E : ∀ i, OrientedPlanarArcCode (κ i) (ts i) (ss i))

/-- The glued regions of an oriented diagram and of the oriented diagrams placed into its
holes. -/
abbrev GluedRegion : Type :=
  Fin (PlanarArcCode.gluedCard D.toPlanarArcCode fun i => (E i).toPlanarArcCode)

/-- The glued region of a region of `D` or of a diagram `E i`. -/
noncomputable abbrev glue (a : PlanarArcCode.SubstRegion D.toPlanarArcCode
    fun i => (E i).toPlanarArcCode) : GluedRegion D E :=
  PlanarArcCode.glue D.toPlanarArcCode (fun i => (E i).toPlanarArcCode) a

/-- The glued region on the left of the arc at a marked point of `D` or of a diagram `E i`. -/
noncomputable def leftRegion (z : OSubstEnd ss s ts) : GluedRegion D E :=
  (crossing D E (glue D E) z).2

/-- All the arcs of one curve through the seams have the same glued region on their left. -/
theorem leftRegion_eq_of_curveSetoid {z z' : OSubstEnd ss s ts}
    (h : (curveSetoid (substArc_involutive D.toArcDiagram fun i => (E i).toArcDiagram)
      substSeam_involutive).r z z') : leftRegion D E z = leftRegion D E z' :=
  congrArg Prod.snd (crossing_eq_of_curveSetoid D E (glue D E)
    (PlanarArcCode.glue_seam D.toPlanarArcCode fun i => (E i).toPlanarArcCode) h)

/-- The glued region on the left of a closed curve through the seams, run through in the
direction of its arcs. -/
noncomputable def curveLeft (c : SubstLoop D.toArcDiagram fun i => (E i).toArcDiagram) :
    GluedRegion D E :=
  Quotient.lift (leftRegion D E) (fun _ _ h => leftRegion_eq_of_curveSetoid D E h)
    (Subtype.val c)

/-- The region on the left of a closed arc of the result: that of the closed arc of `D` or of
the diagram `E i` that it is, or that of the arcs of the closed curve through the seams. -/
noncomputable def substLeft
    (l : Fin (D.toArcDiagram.subst fun i => (E i).toArcDiagram).loops) : GluedRegion D E :=
  Sum.elim (Sum.elim (fun l₀ => glue D E (Sum.inl (D.left l₀)))
    fun y => glue D E (Sum.inr ⟨y.1, (E y.1).left y.2⟩)) (curveLeft D E)
    (PlanarArcCode.substLoopEquiv D.toPlanarArcCode (fun i => (E i).toPlanarArcCode) l)

/-- The region on the left of a closed arc of the result, by the kind of the closed arc. -/
theorem substLeft_symm
    (l' : (Fin D.toArcDiagram.loops ⊕ (Σ i, Fin (E i).toArcDiagram.loops)) ⊕
      SubstLoop D.toArcDiagram (fun i => (E i).toArcDiagram)) :
    substLeft D E ((PlanarArcCode.substLoopEquiv D.toPlanarArcCode
      fun i => (E i).toPlanarArcCode).symm l') =
      Sum.elim (Sum.elim (fun l₀ => glue D E (Sum.inl (D.left l₀)))
        fun y => glue D E (Sum.inr ⟨y.1, (E y.1).left y.2⟩)) (curveLeft D E) l' := by
  rw [substLeft, Equiv.apply_symm_apply]

/-- The glued region on the left of an arc of `D`: the region at its other end when the arc
starts at the marked point, and the region at the marked point otherwise. -/
theorem leftRegion_inl (x : ArcEnd ι (fun i => (ss i).length) s.length) :
    leftRegion D E (Sum.inl x) =
      if isStart ss s x = true then glue D E (Sum.inl (D.region (D.toArcDiagram.pair x)))
      else glue D E (Sum.inl (D.region x)) := by
  unfold leftRegion crossing
  by_cases h : isStart ss s x = true
  · rw [if_pos h, if_pos (show substStart ss s ts (Sum.inl x) = true from h)]
    rfl
  · rw [if_neg h, if_neg (show ¬ substStart ss s ts (Sum.inl x) = true from h)]
    rfl

/-- The region on the left of an arc is one of the two regions on its two sides. -/
theorem leftRegion_mem_arcSides (z : OSubstEnd ss s ts) :
    leftRegion D E z ∈
      PlanarArcCode.arcSides D.toPlanarArcCode (fun i => (E i).toPlanarArcCode) z := by
  have h1 : ∀ w : OSubstEnd ss s ts, glue D E (substRegion D E w) =
      PlanarArcCode.nearRegion D.toPlanarArcCode (fun i => (E i).toPlanarArcCode) w := by
    rintro (x | ⟨i, x⟩) <;> rfl
  unfold leftRegion crossing
  by_cases h : substStart ss s ts z = true
  · rw [if_pos h]
    show glue D E (substRegion D E _) ∈ _
    rw [h1]
    exact Sym2.mem_mk_right _ _
  · rw [if_neg h]
    show glue D E (substRegion D E z) ∈ _
    rw [h1]
    exact Sym2.mem_mk_left _ _

/-- The region on the left of a closed arc of the result is one of the two regions that the
closed arc separates. -/
theorem substLeft_mem (τ : (Σ i, κ i) ≃ ι')
    (l : Fin (D.toArcDiagram.subst fun i => (E i).toArcDiagram).loops) :
    substLeft D E l ∈ ((PlanarArcCode.substCode D.toPlanarArcCode
      fun i => (E i).toPlanarArcCode).reindex τ).sides l := by
  obtain ⟨l', rfl⟩ := (PlanarArcCode.substLoopEquiv D.toPlanarArcCode
    fun i => (E i).toPlanarArcCode).symm.surjective l
  rw [PlanarArcCode.sides_substCode, substLeft_symm]
  rcases l' with (l₀ | ⟨i, l₀⟩) | ⟨c, hc⟩
  · exact Sym2.mem_map.2 ⟨_, D.left_mem l₀, rfl⟩
  · exact Sym2.mem_map.2 ⟨_, (E i).left_mem l₀, rfl⟩
  · obtain ⟨w, rfl⟩ := Quotient.exists_rep c
    exact leftRegion_mem_arcSides D E w

/-- The record of the result of placing the oriented diagrams of the `E i` into the holes of
the oriented diagram of `D`, its holes renamed along `τ`: the record of the result of placing
the diagrams without directions, with the closed arcs directed as those of `D` and of the `E i`
and the closed curves through the seams directed as their arcs. -/
noncomputable def substCode (τ : (Σ i, κ i) ≃ ι') :
    OrientedPlanarArcCode ι' (fun c => ts (τ.symm c).1 (τ.symm c).2) s :=
  mk ((PlanarArcCode.substCode D.toPlanarArcCode fun i => (E i).toPlanarArcCode).reindex τ)
    (substLeft D E) (substLeft_mem D E τ)
    ((IsOrientedBy.subst D.oriented fun i => (E i).oriented).reindex τ)

/-- A closed curve through the seams contains an arc of `D` that starts at a marked point of a
hole. -/
theorem exists_isStart_of_closed {w : OSubstEnd ss s ts}
    (hc : ∀ x, (curveSetoid (substArc_involutive D.toArcDiagram fun i => (E i).toArcDiagram)
      substSeam_involutive).r w x → substSeam x ≠ x) :
    ∃ (i : ι) (p : Fin (ss i).length),
      (curveSetoid (substArc_involutive D.toArcDiagram fun i => (E i).toArcDiagram)
        substSeam_involutive).r (Sum.inl (Sum.inr ⟨i, p⟩)) w ∧
      isStart ss s (Sum.inr ⟨i, p⟩) = true := by
  obtain ⟨i, p, hr⟩ := exists_curveSetoid_hole D.toArcDiagram (fun i => (E i).toArcDiagram)
    (hc w ((curveSetoid _ _).iseqv.refl w))
  by_cases hst : isStart ss s (Sum.inr ⟨i, p⟩) = true
  · exact ⟨i, p, hr, hst⟩
  · have harc : (curveSetoid (substArc_involutive D.toArcDiagram fun i => (E i).toArcDiagram)
        substSeam_involutive).r (Sum.inl (D.toArcDiagram.pair (Sum.inr ⟨i, p⟩)))
        (Sum.inl (Sum.inr ⟨i, p⟩)) :=
      curveSetoid_arc (substArc_involutive D.toArcDiagram fun i => (E i).toArcDiagram)
        substSeam_involutive (Sum.inl (Sum.inr ⟨i, p⟩))
    have hst' : isStart ss s (D.toArcDiagram.pair (Sum.inr ⟨i, p⟩)) = true := by
      rw [D.oriented]
      simpa using hst
    generalize D.toArcDiagram.pair (Sum.inr ⟨i, p⟩) = x' at harc hst'
    rcases x' with q | ⟨i', p'⟩
    · exact absurd rfl (hc (Sum.inl (Sum.inl q)) ((curveSetoid _ _).iseqv.symm
        ((curveSetoid _ _).iseqv.trans harc hr)))
    · exact ⟨i', p', (curveSetoid _ _).iseqv.trans harc hr, hst'⟩

/-- The closed arcs of the record of the result are directed as those of `D` and of the `E i`,
and the closed curves through the seams as their arcs. -/
theorem isLeftGluing_substCode (τ : (Σ i, κ i) ≃ ι') :
    IsLeftGluing D E τ (substCode D E τ) (glue D E) := by
  intro e r
  have hs := PlanarArcCode.sides_substCode D.toPlanarArcCode
    (fun i => (E i).toPlanarArcCode) τ
  have hL := substLeft_symm D E
  constructor
  · rintro ⟨l, rfl, rfl⟩
    obtain ⟨l', rfl⟩ := (PlanarArcCode.substLoopEquiv D.toPlanarArcCode
      fun i => (E i).toPlanarArcCode).symm.surjective l
    rcases l' with (l₀ | ⟨i, l₀⟩) | ⟨c, hc⟩
    · exact Or.inl ⟨l₀, (hs (Sum.inl (Sum.inl l₀))).symm, (hL (Sum.inl (Sum.inl l₀))).symm⟩
    · exact Or.inr (Or.inl ⟨i, l₀, (hs (Sum.inl (Sum.inr ⟨i, l₀⟩))).symm,
        (hL (Sum.inl (Sum.inr ⟨i, l₀⟩))).symm⟩)
    · obtain ⟨w, rfl⟩ := Quotient.exists_rep c
      obtain ⟨i, p, hr, hst⟩ := exists_isStart_of_closed D E (w := w)
        fun x hx => hc x (Quotient.sound ((curveSetoid _ _).iseqv.symm hx))
      exact Or.inr (Or.inr ⟨i, p, fun x hx => hc x (Quotient.sound
        ((curveSetoid _ _).iseqv.trans ((curveSetoid _ _).iseqv.symm hx) hr)), hst,
        (apply_eq_of_curveSetoid _ _ _ (PlanarArcCode.arcSides_substArc _ _)
          (PlanarArcCode.arcSides_substSeam _ _) hr).trans (hs (Sum.inr ⟨⟦w⟧, hc⟩)).symm,
        (if_pos hst).symm.trans ((leftRegion_inl D E _).symm.trans
          ((leftRegion_eq_of_curveSetoid D E hr).trans (hL (Sum.inr ⟨⟦w⟧, hc⟩)).symm))⟩)
  · rintro (⟨l₀, rfl, rfl⟩ | ⟨i, l₀, rfl, rfl⟩ | ⟨i, p, hO, hst, rfl, rfl⟩)
    · exact ⟨_, hs (Sum.inl (Sum.inl l₀)), hL _⟩
    · exact ⟨_, hs (Sum.inl (Sum.inr ⟨i, l₀⟩)), hL _⟩
    · refine ⟨_, hs (Sum.inr ⟨⟦Sum.inl (Sum.inr ⟨i, p⟩)⟧,
        fun x hx => hO x ((curveSetoid _ _).iseqv.symm (Quotient.exact hx))⟩),
        (hL _).trans ?_⟩
      show leftRegion D E (Sum.inl (Sum.inr ⟨i, p⟩)) = _
      rw [leftRegion_inl, if_pos hst]

/-- The record `substCode D E τ` is a record of the result of placing the oriented diagrams of
the `E i` into the holes of the oriented diagram of `D`. -/
theorem isSubst_substCode (τ : (Σ i, κ i) ≃ ι') : D.IsSubst E τ (substCode D E τ) :=
  ⟨rfl, glue D E, PlanarArcCode.isGluing_substCode _ _ τ, isLeftGluing_substCode D E τ⟩

end Glue

/-- Records of an oriented planar arc diagram and of oriented planar arc diagrams for its holes
have a record of a result of placing the diagrams into the holes. -/
theorem exists_isSubst (D : OrientedPlanarArcCode ι ss s)
    (E : ∀ i, OrientedPlanarArcCode (κ i) (ts i) (ss i)) (τ : (Σ i, κ i) ≃ ι') :
    ∃ F : OrientedPlanarArcCode ι' (fun c => ts (τ.symm c).1 (τ.symm c).2) s, D.IsSubst E τ F :=
  ⟨substCode D E τ, isSubst_substCode D E τ⟩

end OrientedPlanarArcCode

namespace OrientedPlanarArcDiagram

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ss : ι → List Bool} {s : List Bool}
  {κ : ι → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] {ts : ∀ i, κ i → List Bool}
  {ι' : Type} [Fintype ι'] [DecidableEq ι']

/-- **Placing oriented planar arc diagrams into the holes of an oriented planar arc diagram
always has a result.** -/
theorem exists_isSubst (D : OrientedPlanarArcDiagram ι ss s)
    (E : ∀ i, OrientedPlanarArcDiagram (κ i) (ts i) (ss i)) (τ : (Σ i, κ i) ≃ ι') :
    ∃ F : OrientedPlanarArcDiagram ι' (fun c => ts (τ.symm c).1 (τ.symm c).2) s,
      D.IsSubst E τ F := by
  obtain ⟨d, rfl⟩ := D.exists_mk
  choose e he using fun i => (E i).exists_mk
  obtain ⟨f, hf⟩ := d.exists_isSubst e τ
  exact ⟨mk f, d, e, f, rfl, he, rfl, hf⟩

/-- The result of placing oriented planar arc diagrams into the holes of an oriented planar arc
diagram exists and is unique. -/
theorem existsUnique_isSubst (D : OrientedPlanarArcDiagram ι ss s)
    (E : ∀ i, OrientedPlanarArcDiagram (κ i) (ts i) (ss i)) (τ : (Σ i, κ i) ≃ ι') :
    ∃! F : OrientedPlanarArcDiagram ι' (fun c => ts (τ.symm c).1 (τ.symm c).2) s,
      D.IsSubst E τ F := by
  obtain ⟨F, hF⟩ := D.exists_isSubst E τ
  exact ⟨F, hF, fun F' hF' => hF'.unique hF⟩

end OrientedPlanarArcDiagram

end BarNatan
