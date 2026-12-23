/-
Operations of diagrams whose circles are renumbered by rotations.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.AboveCompose
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.ArcComposites
import Canon.Lemmas.BarNatan.JonesWenzl.SubstCriterion
import Canon.Lemmas.BarNatan.PlanarRelabel

/-!
# Turned circles

The radial diagram whose outer point `q` runs to the point `σ q` of the hole renumbers a circle.
A diagram with renumbered holes has the operation of the old diagram with these diagrams in its
holes, and a diagram with a renumbered outer circle that of this diagram around the old one.

## Main definitions and results

* `BarNatan.ArcDiagram.turnedRadial`: the radial diagram along `σ`.
* `BarNatan.ArcDiagram.nonempty_boundedAboveOperation_turnHoles`: renumbered holes.
* `BarNatan.ArcDiagram.nonempty_boundedAboveOperation_turnOuter`: a renumbered outer circle.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

namespace ArcDiagram

variable {k l : ℕ}

/-- The radial diagram along a bijection of the points of the two circles. -/
def turnedRadial (σ : Fin k ≃ Fin l) : ArcDiagram (Fin 1) (fun _ => l) k where
  pair x := Sum.elim (fun q => Sum.inr ⟨0, σ q⟩) (fun y => Sum.inl (σ.symm y.2)) x
  pair_pair := by
    rintro (q | ⟨i, p⟩)
    · simp
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      simp
  pair_ne := by
    rintro (q | ⟨i, p⟩) h
    · exact Sum.inr_ne_inl h
    · exact Sum.inl_ne_inr h
  loops := 0

/-- Along a bijection that commutes with the rotations it is planar. -/
theorem isDrawable_turnedRadial (σ : Fin k ≃ Fin l)
    (hσ : ∀ q, σ (finRotate k q) = finRotate l (σ q)) : (turnedRadial σ).IsDrawable := by
  refine (isDrawable_congr (D := radial k) (D' := turnedRadial σ)
    (Equiv.sumCongr (Equiv.refl _) (Equiv.sigmaCongrRight fun _ => σ)) ?_ ?_).1
    (isDrawable_radial k)
  · rintro (q | ⟨i, p⟩)
    · rfl
    · exact congrArg Sum.inr (congrArg (Sigma.mk i) (hσ p))
  · rintro (q | ⟨i, p⟩)
    · rfl
    · exact congrArg Sum.inl (σ.symm_apply_apply p).symm

variable {R : Type} [CommRing R] {sh : ComplexShape ℤ}
  {ι ι' : Type} [Fintype ι] [LinearOrder ι] [Fintype ι'] [LinearOrder ι']
  {ks : ι → ℕ} {ks' : ι' → ℕ}

/-- **Renumbering the holes and the points on them**: the operation of the renumbered diagram is
that of the diagram with turned radial diagrams in its holes. -/
theorem nonempty_boundedAboveOperation_turnHoles (e : ι ≃ ι')
    (σ : ∀ i, Fin (ks i) ≃ Fin (ks' (e i)))
    (hσ : ∀ i, (turnedRadial (σ i)).IsDrawable) (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    (T : ArcDiagram ι' ks' k) (hT : T.IsDrawable)
    (hp : ∀ x, T.pair (Sum.map id (Sigma.map e fun i => σ i) x) =
      Sum.map id (Sigma.map e fun i => σ i) (D.pair x))
    (hl : T.loops = D.loops) (hc : StepsByOne sh)
    (Ω : ∀ c, HomologicalComplex (Mat_ (ShiftedDotted R (ks' c))) sh)
    (hΩ : ∀ c, boundedAbove (Ω c)) :
    Nonempty (boundedAboveOperation (T.shiftedDotOp hT) (isSlotAdditive_shiftedDotOp R T hT) hc
        Ω hΩ ≅
      boundedAboveOperation (D.shiftedDotOp hD) (isSlotAdditive_shiftedDotOp R D hD) hc
        (fun i => boundedAboveOperation ((turnedRadial (σ i)).shiftedDotOp (hσ i))
          (isSlotAdditive_shiftedDotOp R (turnedRadial (σ i)) (hσ i)) hc
          (fun _ => Ω (e i)) fun _ => hΩ (e i))
        fun _ => boundedAbove_boundedAboveOperation _ _ _ _ _) := by
  let E : ∀ i, ArcDiagram (Fin 1) (fun _ => ks' (e i)) (ks i) := fun i => turnedRadial (σ i)
  let ls : ι → Fin 1 → ℕ := fun i _ => ks' (e i)
  let f : (Σ _ : ι, Fin 1) ≃ ι' := (Equiv.sigmaUnique ι fun _ => Fin 1).trans e
  let lift : ArcEnd ι ks k → ArcEnd (Σ _ : ι, Fin 1) (fun x => ks' (e x.1)) k :=
    Sum.map id fun y => ⟨⟨y.1, 0⟩, σ y.1 y.2⟩
  have hf : ∀ c, ks' (e (f.symm c).1) = ks' c := fun c => congrArg ks' (e.apply_symm_apply c)
  have hj : ∀ u, joinEnd (ls := ls) f hf (lift u) = Sum.map id (Sigma.map e fun i => σ i) u := by
    rintro (q | ⟨i, p⟩) <;> rfl
  have hrel : ∀ u, SubstRel D E (substIncl (lift u)) (Sum.inl u) := by
    rintro (q | ⟨i, p⟩)
    · exact (curveSetoid _ _).refl' _
    · exact (substRel_arc i (E := E) (z := Sum.inr ⟨0, σ i p⟩) (w := Sum.inl p)
        (congrArg Sum.inl ((σ i).symm_apply_apply p))).trans
        (curveSetoid_apply_seam (substArc_involutive D E) substSeam_involutive _)
  have hpair : ∀ x, T.pair (joinEnd (ls := ls) f hf x) =
      joinEnd (ls := ls) f hf ((D.subst E).pair x) :=
    joinEnd_pair_of_rel (D := D) (E := E) (e := f) (h := hf) fun x => by
      obtain ⟨u, rfl⟩ : ∃ u, lift u = x := by
        rcases x with q | ⟨⟨i, j⟩, p⟩
        · exact ⟨Sum.inl q, rfl⟩
        · obtain rfl : j = 0 := Subsingleton.elim _ _
          exact ⟨Sum.inr ⟨i, (σ i).symm p⟩, congrArg (fun q => (Sum.inr ⟨⟨i, (0 : Fin 1)⟩, q⟩ :
            ArcEnd (Σ _ : ι, Fin 1) (fun x => ks' (e x.1)) k)) ((σ i).apply_symm_apply p)⟩
      refine ⟨lift u, lift (D.pair u), Or.inl rfl, (hrel u).trans
        (SubstRel.trans ?_ (hrel (D.pair u)).symm), ?_⟩
      · exact curveSetoid_apply_arc (substArc_involutive D E) substSeam_involutive (Sum.inl u)
      · rw [hj, hj]
        exact hp u
  have hloops : T.loops = (D.subst E).loops := by
    rw [subst_loops_of_forall_exists_inner fun i p => ⟨⟨0, σ i p⟩, rfl⟩, hl]
    exact (congrArg (D.loops + ·) (Finset.sum_eq_zero fun i _ => rfl)).symm
  exact nonempty_boundedAboveOperation_compose (R := R) D hD E hσ f hf T hT hpair hloops hc
    (fun i _ => Ω (e i)) (fun i _ => hΩ (e i)) Ω hΩ
    fun c => congr_arg_heq Ω (e.apply_symm_apply c)

/-- **Renumbering the outer circle**: the operation of the renumbered diagram is that of a turned
radial diagram around the operation of the diagram. -/
theorem nonempty_boundedAboveOperation_turnOuter (σ : Fin l ≃ Fin k)
    (hσ : (turnedRadial σ).IsDrawable) (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    (T : ArcDiagram ι ks l) (hT : T.IsDrawable)
    (hp : ∀ x, T.pair (Sum.map σ.symm id x) = Sum.map σ.symm id (D.pair x))
    (hl : T.loops = D.loops) (hc : StepsByOne sh)
    (Ω : ∀ i, HomologicalComplex (Mat_ (ShiftedDotted R (ks i))) sh)
    (hΩ : ∀ i, boundedAbove (Ω i)) :
    Nonempty (boundedAboveOperation (T.shiftedDotOp hT) (isSlotAdditive_shiftedDotOp R T hT) hc
        Ω hΩ ≅
      boundedAboveOperation ((turnedRadial σ).shiftedDotOp hσ)
        (isSlotAdditive_shiftedDotOp R (turnedRadial σ) hσ) hc
        (fun _ => boundedAboveOperation (D.shiftedDotOp hD) (isSlotAdditive_shiftedDotOp R D hD) hc
          Ω hΩ)
        fun _ => boundedAbove_boundedAboveOperation _ _ _ _ _) := by
  let E : Fin 1 → ArcDiagram ι ks k := fun _ => D
  let ls : Fin 1 → ι → ℕ := fun _ => ks
  let f : (Σ _ : Fin 1, ι) ≃ ι := Equiv.uniqueSigma fun _ => ι
  let lift : ArcEnd ι ks k → ArcEnd (Σ _ : Fin 1, ι) (fun x => ks x.2) l :=
    Sum.map σ.symm fun y => ⟨⟨0, y.1⟩, y.2⟩
  have hf : ∀ c, ks (f.symm c).2 = ks c := fun _ => rfl
  have hj : ∀ u, joinEnd (ls := ls) f hf (lift u) = Sum.map σ.symm id u := by
    rintro (q | ⟨i, p⟩) <;> rfl
  let M := turnedRadial σ
  have hrel : ∀ u, SubstRel M E (substIncl (lift u)) (Sum.inr ⟨0, u⟩) := by
    rintro (q | ⟨i, p⟩)
    · refine SubstRel.trans (curveSetoid_apply_arc (substArc_involutive M E) substSeam_involutive
        (Sum.inl (Sum.inl (σ.symm q)))) ?_
      rw [show substArc M E (Sum.inl (Sum.inl (σ.symm q))) = Sum.inl (Sum.inr ⟨0, q⟩) from
        congrArg (fun p => (Sum.inl (Sum.inr ⟨0, p⟩) :
          SubstEnd (Fin 1) (fun _ => k) l (fun _ => ι) fun _ => ks)) (σ.apply_symm_apply q)]
      exact curveSetoid_apply_seam (substArc_involutive M E) substSeam_involutive _
    · exact (curveSetoid _ _).refl' _
  have hpair : ∀ x, T.pair (joinEnd (ls := ls) f hf x) =
      joinEnd (ls := ls) f hf ((M.subst E).pair x) :=
    joinEnd_pair_of_rel (D := M) (E := E) (e := f) (h := hf) fun x => by
      obtain ⟨u, rfl⟩ : ∃ u, lift u = x := by
        rcases x with q | ⟨⟨j, i⟩, p⟩
        · exact ⟨Sum.inl (σ q), congrArg Sum.inl (σ.symm_apply_apply q)⟩
        · obtain rfl : j = 0 := Subsingleton.elim _ _
          exact ⟨Sum.inr ⟨i, p⟩, rfl⟩
      refine ⟨lift u, lift (D.pair u), Or.inl rfl, (hrel u).trans
        (SubstRel.trans ?_ (hrel (D.pair u)).symm), ?_⟩
      · exact curveSetoid_apply_arc (substArc_involutive M E) substSeam_involutive
          (Sum.inr ⟨0, u⟩)
      · rw [hj, hj]
        exact hp u
  have hloops : T.loops = (M.subst E).loops := by
    rw [subst_loops_of_iterate, hl, Fin.sum_univ_one]
    · exact (zero_add _).symm
    rintro ((q | ⟨j, p⟩) | ⟨j, p | y⟩)
    · exact ⟨0, rfl⟩
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      rcases hy : D.pair (Sum.inl p) with q | y
      · refine ⟨2, ?_⟩
        rw [Function.iterate_succ_apply, substStep_hole, hy, Function.iterate_one, substStep_rim]
        rfl
      · refine ⟨1, ?_⟩
        rw [Function.iterate_one, substStep_hole, hy]
        rfl
    · refine ⟨1, ?_⟩
      rw [Function.iterate_one, substStep_rim]
      rfl
    · exact ⟨0, rfl⟩
  exact nonempty_boundedAboveOperation_compose (R := R) M hσ E (fun _ => hD) f hf T hT hpair
    hloops hc (fun _ => Ω) (fun _ => hΩ) Ω hΩ fun c => HEq.rfl

end ArcDiagram

end BarNatan
