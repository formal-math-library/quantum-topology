/-
Composing smoothings in two stages, on curves.
-/
import Canon.Lemmas.BarNatan.Assembly.CurveMaps

/-!
# The curves of smoothings composed in two stages

Placing smoothings into the holes of the diagrams `E i` and the results into the holes of `D` is,
up to a renaming of the loops, placing them into the holes of the substituted diagram.  This
renaming keeps the curves.

## Main definitions and results

* `BarNatan.ArcDiagram.substJoint`: the curves of a substituted diagram.
* `BarNatan.ArcDiagram.nestIso_outer`, `BarNatan.ArcDiagram.nestIso_middle`,
  `BarNatan.ArcDiagram.nestIso_inner`: the renaming on the curves of `D`, of the `E i` and of the
  smoothings.
-/

namespace BarNatan

namespace ArcDiagram

variable {k : ℕ} {ι : Type} {ks : ι → ℕ} [Fintype ι] [DecidableEq ι]
  {κ : ι → Type} {ls : ∀ i, κ i → ℕ} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  (D : ArcDiagram ι ks k) (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i))

/-- The curves of a substituted diagram, the closed ones being named by `ε`: those of `D` and of the
`E i`. -/
def substJoint (ε : (Fin D.loops ⊕ Σ i, Fin (E i).loops) ⊕ SubstLoop D E ≃
      Fin (D.subst E).loops) :
    Joint D E (fun i => Fin (E i).loops) (D.subst E).pair (Fin (D.subst E).loops) where
  inc := substIncl
  inc_injective := substIncl_injective
  seam_inc := substSeam_substIncl
  exists_inc := fun _ h => exists_substIncl_eq h
  inc_pair := substIncl_subst_pair D E
  label := ε

section Nest

variable (hD : D.IsDrawable) (hE : ∀ i, (E i).IsDrawable)
  (O : ∀ x : Σ i, κ i, Smoothing (ls x.1 x.2))

/-- The curve of the nested smoothing through a marked point. -/
noncomputable def nestCurveAt : NestEnd ι ks k κ ls → (D.nestedSmoothing E O).Curve
  | Sum.inl (Sum.inl x) => (D.smoothingJoint hD _).outer (Curves.thru x)
  | Sum.inl (Sum.inr ⟨i, x⟩) => (D.smoothingJoint hD _).inner
      ⟨i, ((E i).smoothingJoint (hE i) _).outer (Curves.thru x)⟩
  | Sum.inr ⟨⟨i, j⟩, p⟩ => (D.smoothingJoint hD _).inner
      ⟨i, ((E i).smoothingJoint (hE i) _).inner ⟨j, (O ⟨i, j⟩).endCurve p⟩⟩

/-- The closed curves of a substituted diagram, as named in `BarNatan.ArcDiagram.nestIso`. -/
noncomputable def nestLabel : (Fin D.loops ⊕ Σ i, Fin (E i).loops) ⊕ SubstLoop D E ≃
    Fin (D.subst E).loops :=
  (Equiv.sumAssoc _ _ _).trans (substLoopsEquiv D E)

/-- The curve of the smoothing composed by the substituted diagram through a marked point. -/
noncomputable def flatCurveAt : NestEnd ι ks k κ ls → ((D.subst E).smoothing O).Curve
  | Sum.inl z => ((D.subst E).smoothingJoint (hD.subst hE) O).outer
      ((D.substJoint E (D.nestLabel E)).curveAt z)
  | Sum.inr ⟨x, p⟩ => ((D.subst E).smoothingJoint (hD.subst hE) O).inner ⟨x, (O x).endCurve p⟩

theorem nestCurveAt_congr {w w' : NestEnd ι ks k κ ls} (h : (nestCurve D E O).r w w') :
    nestCurveAt D E hD hE O w = nestCurveAt D E hD hE O w' := by
  have hs : ∀ i q, ((E i).smoothingJoint (hE i) fun j => O ⟨i, j⟩).outer (Curves.thru (Sum.inl q)) =
      Curves.thru (Sum.inl q) := fun i q =>
    ((E i).smoothingJoint (hE i) fun j => O ⟨i, j⟩).curveAt_inc (Sum.inl q)
  have hseam : ∀ i p, (D.smoothingJoint hD fun i => (E i).smoothing fun j => O ⟨i, j⟩).outer
      (Curves.thru (Sum.inr ⟨i, p⟩)) = (D.smoothingJoint hD _).inner
      ⟨i, ((E i).smoothingJoint (hE i) _).outer (Curves.thru (Sum.inl p))⟩ := fun i p => by
    rw [hs]
    exact (D.smoothingJoint hD _).isGlued.seam ⟨i, p⟩
  have hin : ∀ i j p, ((E i).smoothingJoint (hE i) fun j => O ⟨i, j⟩).outer
      (Curves.thru (Sum.inr ⟨j, p⟩)) = ((E i).smoothingJoint (hE i) _).inner
      ⟨j, (O ⟨i, j⟩).endCurve p⟩ := fun i j p =>
    ((E i).smoothingJoint (hE i) _).isGlued.seam ⟨j, p⟩
  refine Relation.EqvGen.eq_of_forall_eq (nestCurveAt D E hD hE O) (fun w w' h => ?_) h
  rcases h with rfl | rfl | rfl
  · rcases w with (x | ⟨i, x⟩) | ⟨⟨i, j⟩, p⟩
    · exact congrArg (D.smoothingJoint hD _).outer (Curves.thru_apply x).symm
    · exact congrArg
        (fun c => (D.smoothingJoint hD fun i => (E i).smoothing fun j => O ⟨i, j⟩).inner
          ⟨i, ((E i).smoothingJoint (hE i) fun j => O ⟨i, j⟩).outer c⟩) (Curves.thru_apply x).symm
    · exact congrArg
        (fun c => (D.smoothingJoint hD fun i => (E i).smoothing fun j => O ⟨i, j⟩).inner
          ⟨i, ((E i).smoothingJoint (hE i) fun j => O ⟨i, j⟩).inner ⟨j, c⟩⟩)
        (Curves.thru_apply (a := (O ⟨i, j⟩).toArcDiagram.pair) (Sum.inl p)).symm
  · rcases w with ((q | ⟨i, p⟩) | ⟨i, p | x⟩) | ⟨⟨i, j⟩, p⟩
    · rfl
    · exact hseam i p
    · exact (hseam i p).symm
    · rfl
    · rfl
  · rcases w with (x | ⟨i, p | ⟨j, p⟩⟩) | ⟨⟨i, j⟩, p⟩
    · rfl
    · rfl
    · exact congrArg (fun c => (D.smoothingJoint hD _).inner ⟨i, c⟩) (hin i j p)
    · exact congrArg (fun c => (D.smoothingJoint hD _).inner ⟨i, c⟩) (hin i j p).symm

theorem flatCurveAt_congr {w w' : NestEnd ι ks k κ ls} (h : (nestCurve D E O).r w w') :
    flatCurveAt D E hD hE O w = flatCurveAt D E hD hE O w' := by
  have hin : ∀ i j p, ((D.subst E).smoothingJoint (hD.subst hE) O).outer
      ((D.substJoint E (D.nestLabel E)).curveAt (Sum.inr ⟨i, Sum.inr ⟨j, p⟩⟩)) =
      ((D.subst E).smoothingJoint (hD.subst hE) O).inner ⟨⟨i, j⟩, (O ⟨i, j⟩).endCurve p⟩ :=
    fun i j p => (congrArg ((D.subst E).smoothingJoint (hD.subst hE) O).outer
      ((D.substJoint E (D.nestLabel E)).curveAt_inc (Sum.inr ⟨⟨i, j⟩, p⟩))).trans
      (((D.subst E).smoothingJoint (hD.subst hE) O).isGlued.seam ⟨⟨i, j⟩, p⟩)
  refine Relation.EqvGen.eq_of_forall_eq (flatCurveAt D E hD hE O) (fun w w' h => ?_) h
  rcases h with rfl | rfl | rfl
  · rcases w with z | ⟨x, p⟩
    · exact congrArg ((D.subst E).smoothingJoint (hD.subst hE) O).outer
        ((D.substJoint E (D.nestLabel E)).curveAt_arc z).symm
    · exact congrArg (fun c => ((D.subst E).smoothingJoint (hD.subst hE) O).inner ⟨x, c⟩)
        (Curves.thru_apply (a := (O x).toArcDiagram.pair) (Sum.inl p)).symm
  · rcases w with z | ⟨x, p⟩
    · exact congrArg ((D.subst E).smoothingJoint (hD.subst hE) O).outer
        ((D.substJoint E (D.nestLabel E)).curveAt_seam z).symm
    · rfl
  · rcases w with (x | ⟨i, p | ⟨j, p⟩⟩) | ⟨⟨i, j⟩, p⟩
    · rfl
    · rfl
    · exact hin i j p
    · exact (hin i j p).symm

theorem nestCurveAt_outerIncl (z : SubstEnd ι ks k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    nestCurveAt D E hD hE O (outerIncl z) = (D.smoothingJoint hD _).curveAt z := by
  rcases z with x | ⟨i, p | y⟩
  · rfl
  · exact congrArg
      (fun c => (D.smoothingJoint hD fun i => (E i).smoothing fun j => O ⟨i, j⟩).inner ⟨i, c⟩)
      (((E i).smoothingJoint (hE i) fun j => O ⟨i, j⟩).curveAt_inc (Sum.inl p))
  · exact y.1.elim0

theorem nestCurveAt_innerIncl (i : ι)
    (z : SubstEnd (κ i) (ls i) (ks i) (fun _ => Fin 0) (fun _ j => j.elim0)) :
    nestCurveAt D E hD hE O (innerIncl i z) = (D.smoothingJoint hD _).inner
      ⟨i, ((E i).smoothingJoint (hE i) fun j => O ⟨i, j⟩).curveAt z⟩ := by
  rcases z with x | ⟨j, p | y⟩
  · rfl
  · rfl
  · exact y.1.elim0

theorem flatCurveAt_flatIncl
    (z : SubstEnd (Σ i, κ i) (fun x => ls x.1 x.2) k (fun _ => Fin 0) (fun _ i => i.elim0)) :
    flatCurveAt D E hD hE O (flatIncl z) =
      ((D.subst E).smoothingJoint (hD.subst hE) O).curveAt z := by
  rcases z with x | ⟨x, p | y⟩
  · exact congrArg ((D.subst E).smoothingJoint (hD.subst hE) O).outer
      ((D.substJoint E (D.nestLabel E)).curveAt_inc x)
  · rfl
  · exact y.1.elim0

/-- The renaming of the loops keeps the curve through every marked point. -/
theorem nestIso_nestCurveAt (w : NestEnd ι ks k κ ls) :
    (nestIso D E (fun i => (hE i).smoothing_pair) hD.smoothing_pair
      (hD.subst hE).smoothing_pair O).curve (nestCurveAt D E hD hE O w) =
      flatCurveAt D E hD hE O w := by
  by_cases h : ∃ q : Fin k, (nestCurve D E O).r w (Sum.inl (Sum.inl (Sum.inl q)))
  · obtain ⟨q, hq⟩ := h
    rw [nestCurveAt_congr D E hD hE O hq, flatCurveAt_congr D E hD hE O hq]
    have h1 : nestCurveAt D E hD hE O (Sum.inl (Sum.inl (Sum.inl q))) =
        (D.nestedSmoothing E O).endCurve q :=
      (D.smoothingJoint hD fun i => (E i).smoothing fun j => O ⟨i, j⟩).curveAt_inc (Sum.inl q)
    have h2 : flatCurveAt D E hD hE O (Sum.inl (Sum.inl (Sum.inl q))) =
        ((D.subst E).smoothing O).endCurve q :=
      (flatCurveAt_flatIncl D E hD hE O (Sum.inl (Sum.inl q))).trans
        (((D.subst E).smoothingJoint (hD.subst hE) O).curveAt_inc (Sum.inl q))
    rw [h1, h2]
    rfl
  · have hE' : ∀ i P q, ((E i).smoothing P).pair q = (E i).smoothingPair P q :=
      fun i => (hE i).smoothing_pair
    obtain ⟨c, hc⟩ := (exists_nestLoopClass_eq_iff D E O hE' w).2 fun q hq => h ⟨q, hq⟩
    have hc' := (flatLoopClass_curveLoopEquiv D E O hE' c).trans hc
    have h1 : nestCurveAt D E hD hE O w = Curves.closed (nestCurveLoop D E O c) := by
      rcases c with γ | ⟨i, γ⟩
      · rw [← nestCurveAt_congr D E hD hE O (Quotient.exact hc), nestCurveAt_outerIncl]
        exact (D.smoothingJoint hD _).curveAt_of_mk_eq (Quotient.out_eq _)
      · rw [← nestCurveAt_congr D E hD hE O (Quotient.exact hc), nestCurveAt_innerIncl]
        exact congrArg
          (fun c => (D.smoothingJoint hD fun i => (E i).smoothing fun j => O ⟨i, j⟩).inner ⟨i, c⟩)
          (((E i).smoothingJoint (hE i) fun j => O ⟨i, j⟩).curveAt_of_mk_eq (Quotient.out_eq _))
    have h2 : ∀ c', flatLoopClass D E O c' = Quotient.mk _ w →
        flatCurveAt D E hD hE O w = Curves.closed (flatCurveLoop D E O c') := by
      rintro (γ | γ) hγ
      · rw [← flatCurveAt_congr D E hD hE O (Quotient.exact hγ), flatCurveAt_flatIncl]
        exact ((D.subst E).smoothingJoint (hD.subst hE) O).curveAt_of_mk_eq (Quotient.out_eq _)
      · rw [← flatCurveAt_congr D E hD hE O (Quotient.exact hγ)]
        exact congrArg ((D.subst E).smoothingJoint (hD.subst hE) O).outer
          ((D.substJoint E (D.nestLabel E)).curveAt_of_mk_eq (Quotient.out_eq _))
    rw [h1, h2 _ hc']
    exact congrArg Curves.closed (nestToFlatLoop_nestCurveLoop D E O hE' c)

/-- The renaming of the loops keeps the curves of `D`. -/
theorem nestIso_outer (c : Curves D.pair (Fin D.loops)) :
    (nestIso D E (fun i => (hE i).smoothing_pair) hD.smoothing_pair
      (hD.subst hE).smoothing_pair O).curve ((D.smoothingJoint hD _).outer c) =
      ((D.subst E).smoothingJoint (hD.subst hE) O).outer
        ((D.substJoint E (D.nestLabel E)).outer c) := by
  rcases c.exists_rep with ⟨x, rfl⟩ | ⟨l, rfl⟩
  · exact nestIso_nestCurveAt D E hD hE O (Sum.inl (Sum.inl x))
  · rfl

/-- The renaming of the loops keeps the curves of the `E i`. -/
theorem nestIso_middle (i : ι) (c : Curves (E i).pair (Fin (E i).loops)) :
    (nestIso D E (fun i => (hE i).smoothing_pair) hD.smoothing_pair
      (hD.subst hE).smoothing_pair O).curve ((D.smoothingJoint hD _).inner
        ⟨i, ((E i).smoothingJoint (hE i) _).outer c⟩) =
      ((D.subst E).smoothingJoint (hD.subst hE) O).outer
        ((D.substJoint E (D.nestLabel E)).inner ⟨i, c⟩) := by
  rcases c.exists_rep with ⟨x, rfl⟩ | ⟨l, rfl⟩
  · exact nestIso_nestCurveAt D E hD hE O (Sum.inl (Sum.inr ⟨i, x⟩))
  · rfl

/-- The renaming of the loops keeps the curves of the smoothings. -/
theorem nestIso_inner (i : ι) (j : κ i) (c : (O ⟨i, j⟩).Curve) :
    (nestIso D E (fun i => (hE i).smoothing_pair) hD.smoothing_pair
      (hD.subst hE).smoothing_pair O).curve ((D.smoothingJoint hD _).inner
        ⟨i, ((E i).smoothingJoint (hE i) fun j => O ⟨i, j⟩).inner ⟨j, c⟩⟩) =
      ((D.subst E).smoothingJoint (hD.subst hE) O).inner ⟨⟨i, j⟩, c⟩ := by
  rcases c.exists_rep with ⟨q, rfl⟩ | ⟨l, rfl⟩
  · exact nestIso_nestCurveAt D E hD hE O (Sum.inr ⟨⟨i, j⟩, q⟩)
  · rfl

end Nest

end ArcDiagram

end BarNatan
