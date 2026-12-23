import Canon.CobordismProgram.Strata.Proofs.Excision.TwoRegions
import Canon.CobordismProgram.Strata.Proofs.Excision.Existence
import Canon.CobordismLow.Structured.Proofs.Assembly.TwoMembers
import Canon.CobordismProgram.Wall.Proofs.OffWall.Shift

/-!
# The bordisms off the wall and their two halves

A bordism off the wall is, near each of its points, on one side of it.  So the bordisms inside one
side include locally in those off the wall.  Mapping spaces into a target turn unions of
subdiagrams into fibre products along fibrations; so a restriction of theories to a smaller class
off the wall is a weak equivalence as soon as restriction to it from the bordisms with no
condition at all is one and the class is kept by the moves to the two sides.

## Main definitions

* `CobordismProgram.OffWall.offSub P`: the bordisms off the wall with a condition at the points.

## Main results

* `CobordismProgram.OffWall.isWeakEquivalence_precomp_union`: unions as base change.
* `CobordismProgram.OffWall.isLocal_halves`: the two sides cover.
* `CobordismProgram.OffWall.isWeakEquivalence_precomp_offSub`: the restriction off the wall.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow (Opens.fieldBord Local.Sub Local.IsLocal Local.IsTarget)
open CobordismLow.Local.Sub (inter union)
open CobordismLow.Tower (PointProperty IsPointProperty pointSub)
open CobordismProgram.Excision (offWall isPointProperty_offWall Side sideSub)
open scoped unitInterval SSet.modelCategoryQuillen

noncomputable section

namespace CobordismProgram.OffWall

open CobordismLow

section Union

variable {N : ℕ} {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} N} {F : Local.Diagram N}

/-- **Cobase change in a target.** If restriction along a monomorphism is a weak equivalence of
mapping spaces into a target, so is restriction along its cobase change. -/
theorem isWeakEquivalence_precomp_of_isPushout (hC : Local.IsTarget C) {P Q R S : Local.Diagram N}
    {a : P ⟶ Q} {b : P ⟶ R} {c : Q ⟶ S} {d : R ⟶ S} (sq : IsPushout a b c d) [Mono a]
    (h : Canon.IsWeakEquivalence (mapSpace.precomp a (Local.model C))) :
    Canon.IsWeakEquivalence (mapSpace.precomp d (Local.model C)) := by
  have := Local.fibration_precomp_model a hC
  have := Local.kanComplex_mapSpace_model hC P
  exact .of_rlp (MorphismProperty.of_isPullback (mapSpace.isPullback_precomp sq (Local.model C))
    h.rlp_of_fibration)

/-- **Unions.** If restriction from a subdiagram to its intersection with another is a weak
equivalence of mapping spaces into a target, so is restriction from their union to the other. -/
theorem isWeakEquivalence_precomp_union (hC : Local.IsTarget C) {r s t w : Local.Sub F}
    (hrs : r ≤ s)
    (htw : t ≤ w) (hr : r = inter s t) (hw : w = union s t)
    (h : Canon.IsWeakEquivalence (mapSpace.precomp (Local.Sub.homOfLE hrs) (Local.model C))) :
    Canon.IsWeakEquivalence (mapSpace.precomp (Local.Sub.homOfLE htw) (Local.model C)) := by
  subst hr hw
  exact isWeakEquivalence_precomp_of_isPushout hC (Local.Sub.isPushout_union s t) h

-- In a square of inclusions three weak equivalences give the fourth. -/
theorem isWeakEquivalence_precomp_square {a b c d : Local.Sub F} (hab : a ≤ b) (hbd : b ≤ d)
    (hac : a ≤ c) (hcd : c ≤ d)
    (h₁ : Canon.IsWeakEquivalence (mapSpace.precomp (Local.Sub.homOfLE hab) (Local.model C)))
    (h₂ : Canon.IsWeakEquivalence (mapSpace.precomp (Local.Sub.homOfLE hbd) (Local.model C)))
    (h₃ : Canon.IsWeakEquivalence (mapSpace.precomp (Local.Sub.homOfLE hcd) (Local.model C))) :
    Canon.IsWeakEquivalence (mapSpace.precomp (Local.Sub.homOfLE hac) (Local.model C)) := by
  have h := h₂.comp h₁
  rw [← mapSpace.precomp_comp, Local.Sub.homOfLE_comp hab hbd,
    ← Local.Sub.homOfLE_comp hac hcd, mapSpace.precomp_comp] at h
  exact (Canon.IsWeakEquivalence.comp_iff_right h₃).1 h

end Union

variable {n : ℕ} {D : FieldType n} {P : PointProperty D} (hP : IsPointProperty P)

/-- The bordisms off the wall with a condition at the points. -/
def offSub : Local.Sub (Opens.fieldBord D) :=
  inter (pointSub (isPointProperty_offWall D)) (pointSub hP)

/-- The bordisms on one side with a condition at the points. -/
abbrev halfSub (ε : ℝ) : Local.Sub (Opens.fieldBord D) :=
  inter (pointSub (isPointProperty_half D ε)) (pointSub hP)

/-- A side has no point on the wall. -/
theorem ne_zero_of_half {m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory} {ε : ℝ}
    {τ : StructuredFamily (fieldStructure D) m k a} {p : τ.family.total} (h : half D ε τ p) :
    p.1.1.1 0 ≠ 0 := fun e ↦ by simp [half, e] at h

/-- The halves lie off the wall. -/
theorem halfSub_le_offSub (ε : ℝ) : halfSub hP ε ≤ offSub hP :=
  fun _ _ _ h ↦ ⟨fun p ↦ ne_zero_of_half (h.1 p), h.2⟩

/-- The side condition of being off the wall with a condition at the points. -/
def offSide : Side D where
  everywhere := fun _ _ _ τ p ↦ offWall D τ p ∧ P τ p
  overCut _ := fun _ _ _ _ _ ↦ True
  isPointProperty_everywhere :=
    { congr := fun h ↦ and_congr ((isPointProperty_offWall D).congr h) (hP.congr h)
      isOpen := fun τ ↦ ((isPointProperty_offWall D).isOpen τ).inter (hP.isOpen τ) }
  isPointProperty_overCut _ := { congr := fun _ ↦ Iff.rfl, isOpen := fun _ ↦ isOpen_univ }

/-- Its families are those off the wall with the condition. -/
theorem sideSub_offSide : sideSub (offSide hP) = offSub hP :=
  Local.Sub.ext fun _ ↦ ⟨fun h ↦ ⟨fun p ↦ (h.1 p).1, fun p ↦ (h.1 p).2⟩,
    fun h ↦ ⟨fun p ↦ ⟨h.1 p, h.2 p⟩, fun _ _ _ _ ↦ trivial⟩⟩

/-- **The two sides cover**: the bordisms inside one of them include locally in those off the
wall. -/
theorem isLocal_halves
    (hle : union (halfSub hP 1) (halfSub hP (-1)) ≤ offSub hP) :
    Local.IsLocal (Local.Sub.homOfLE hle) := by
  have h := Excision.isLocal_union_le_sideSub (S := offSide hP) (isPointProperty_half D 1)
    (isPointProperty_half D (-1))
    (fun _ p hp ↦ (lt_or_gt_of_ne hp.1).symm.imp (fun h ↦ by simpa [half] using h)
      fun h ↦ by simpa [half] using h)
    fun y hy lo hi _ _ hth ↦ Excision.IsThinFor.of_finite hth fun i ↦
      Set.Finite.subset Set.finite_empty fun _ he ↦ (he.2.2 trivial).elim
  suffices ∀ T W, T = inter (union (pointSub (isPointProperty_half D 1))
      (pointSub (isPointProperty_half D (-1)))) (sideSub (offSide hP)) →
      W = sideSub (offSide hP) → ∀ hTW : T ≤ W, Local.IsLocal (Local.Sub.homOfLE hTW) from
    this (union (halfSub hP 1) (halfSub hP (-1))) (offSub hP) (Local.Sub.ext fun z ↦ ⟨fun hu ↦
        ⟨Or.elim hu (fun h : (halfSub hP 1).Mem z ↦ Or.inl h.1)
          fun h : (halfSub hP (-1)).Mem z ↦ Or.inr h.1, (sideSub_offSide hP).ge _ (hle _ hu)⟩,
      fun hu ↦ Or.imp (fun h ↦ ⟨h, ((sideSub_offSide hP).le _ hu.2).2⟩)
        (fun h ↦ ⟨h, ((sideSub_offSide hP).le _ hu.2).2⟩) hu.1⟩) (sideSub_offSide hP).symm hle
  rintro T W rfl rfl hTW
  exact h

variable {Q : PointProperty D} (hQ : IsPointProperty Q) (hPQ : pointSub hP ≤ pointSub hQ)
  (hkP : ∀ {ε : ℝ} {m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}
    {u : C(TopologicalSimplex a.len, I)} {τ : StructuredFamily (fieldStructure D) m k a},
    (∀ p, P τ p) → ∀ p, P (shiftFamily ε u τ) p)
  (hkQ : ∀ {ε : ℝ} {m : ℕ} {k : Fin n → ℕ} {a : SimplexCategory}
    {u : C(TopologicalSimplex a.len, I)} {τ : StructuredFamily (fieldStructure D) m k a},
    (∀ p, Q τ p) → ∀ p, Q (shiftFamily ε u τ) p)
  {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (hC : Local.IsTarget C)
  (h : Canon.IsWeakEquivalence (mapSpace.precomp (Local.Sub.homOfLE hPQ) (Local.model C)))

include hkP hkQ hC h in
/-- On one side the restriction is a weak equivalence when it is one with no wall. -/
theorem isWeakEquivalence_precomp_halfSub {ε : ℝ} (hε : ε ≠ 0)
    (hle : halfSub hP ε ≤ halfSub hQ ε) :
    Canon.IsWeakEquivalence (mapSpace.precomp (Local.Sub.homOfLE hle) (Local.model C)) := by
  have hP' := (Local.isLocal_of_levelwise (isWeakEquivalence_homOfLE_half hε (pointSub hP)
    fun _ _ hz ↦ hkP hz)).isWeakEquivalence hC
  have hQ' := (Local.isLocal_of_levelwise (isWeakEquivalence_homOfLE_half hε (pointSub hQ)
    fun _ _ hz ↦ hkQ hz)).isWeakEquivalence hC
  exact isWeakEquivalence_precomp_square _ hPQ hle _ hP' h hQ'

include hkP hkQ hC h in
/-- **Off the wall the restriction is a weak equivalence** when it is one with no wall. -/
theorem isWeakEquivalence_precomp_offSub (hle : offSub hP ≤ offSub hQ) :
    Canon.IsWeakEquivalence (mapSpace.precomp (Local.Sub.homOfLE hle) (Local.model C)) := by
  have hh : ∀ ε, halfSub hP ε ≤ halfSub hQ ε := fun ε _ _ _ hz ↦ ⟨hz.1, hPQ _ hz.2⟩
  have h₁ := isWeakEquivalence_precomp_halfSub hP hQ hPQ hkP hkQ hC h one_ne_zero (hh 1)
  have h₂ := isWeakEquivalence_precomp_halfSub hP hQ hPQ hkP hkQ hC h
    (neg_ne_zero.2 one_ne_zero) (hh (-1))
  have e₁ : union (halfSub hP 1) (halfSub hP (-1)) ≤
      union (halfSub hQ 1) (halfSub hP (-1)) := fun _ _ _ hz ↦ Or.imp (hh 1 _) id hz
  have e₂ : union (halfSub hQ 1) (halfSub hP (-1)) ≤
      union (halfSub hQ 1) (halfSub hQ (-1)) := fun _ _ _ hz ↦ Or.imp id (hh (-1) _) hz
  have u₁ := isWeakEquivalence_precomp_union hC (hh 1) e₁ (Local.Sub.ext fun _ ↦
      ⟨fun hz ↦ ⟨hh 1 _ hz, Or.inl hz⟩, fun hz ↦ hz.2.elim id fun hn ↦ ⟨hz.1.1, hn.2⟩⟩)
    (Local.Sub.ext fun _ ↦ ⟨fun hz ↦ hz.elim Or.inl fun h ↦ Or.inr (Or.inr h),
      fun hz ↦ hz.elim Or.inl fun h ↦ h.imp (hh 1 _) id⟩) h₁
  have u₂ := isWeakEquivalence_precomp_union hC (hh (-1)) e₂ (Local.Sub.ext fun z ↦
      ⟨fun hz ↦ ⟨hh (-1) _ hz, Or.inr hz⟩, fun hz ↦ hz.2.elim (fun hn ↦ ⟨hz.1.1, fun p ↦ by
        have h1 : _ < _ := hz.1.1 p
        have h2 : _ < _ := hn.1 p
        simp at h1 h2
        linarith⟩) id⟩)
    (Local.Sub.ext fun _ ↦ ⟨fun hz ↦ hz.elim (fun h ↦ Or.inr (Or.inl h)) Or.inl,
      fun hz ↦ hz.elim Or.inr fun h ↦ h.imp id (hh (-1) _)⟩) h₂
  have hu : Canon.IsWeakEquivalence
      (mapSpace.precomp (Local.Sub.homOfLE (e₁.trans e₂)) (Local.model C)) := by
    rw [← Local.Sub.homOfLE_comp e₁ e₂, mapSpace.precomp_comp]
    exact u₂.comp u₁
  have lP : union (halfSub hP 1) (halfSub hP (-1)) ≤ offSub hP := fun _ _ _ hz ↦
    hz.elim (halfSub_le_offSub hP 1 _) (halfSub_le_offSub hP (-1) _)
  have lQ : union (halfSub hQ 1) (halfSub hQ (-1)) ≤ offSub hQ := fun _ _ _ hz ↦
    hz.elim (halfSub_le_offSub hQ 1 _) (halfSub_le_offSub hQ (-1) _)
  have iP := (isLocal_halves hP lP).isWeakEquivalence hC
  have iQ := (isLocal_halves hQ lQ).isWeakEquivalence hC
  have hc := iQ.comp hu
  rw [← mapSpace.precomp_comp, Local.Sub.homOfLE_comp (e₁.trans e₂) lQ,
    ← Local.Sub.homOfLE_comp lP hle, mapSpace.precomp_comp] at hc
  exact (Canon.IsWeakEquivalence.comp_iff_left iP).1 hc

end CobordismProgram.OffWall
