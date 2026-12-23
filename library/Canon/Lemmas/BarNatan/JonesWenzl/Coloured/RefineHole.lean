/-
A diagram with crossings substituted into one hole of an arc diagram.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.AboveCompose
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.ArcComposites
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.ShiftedStacks
import Canon.Lemmas.BarNatan.JonesWenzl.QuantumShift
import Canon.Lemmas.BarNatan.JonesWenzl.SubstCriterion

/-!
# Refining one hole

A diagram `B` with a hole of any size and `M` crossings, every outer point of which runs into one
of its holes, is put into the hole `i₀` of a diagram `D`.  The marked points of the result are
named here; the old holes keep their names and the crossings are new holes.

## Main definitions

* `BarNatan.ArcDiagram.slotEnd`: the marked points of the holes of `B` in the refined diagram.
* `BarNatan.ArcDiagram.pinEnd`: where a marked point of `D` is led to in the refined diagram.
* `BarNatan.ArcDiagram.refineEnd`: the marked points renamed along a bijection of the holes.

## Main results

* `BarNatan.ArcDiagram.nonempty_boundedAboveOperation_reindexHoles`: renaming holes keeps the
  operation.
* `BarNatan.ArcDiagram.nonempty_boundedAboveOperation_refineHole`: the operation of the refined
  diagram.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

/-- Isomorphic complexes are moved to isomorphic complexes. -/
def shiftedComplexMapIso.{v, u} {C : Type u} {C' : Type u} [Category.{v} C] [Preadditive C]
    [Category.{v} C'] [Preadditive C']
    {sh : ComplexShape ℤ} (Φ : C ⥤ C') [Φ.Additive] (a : ℤ) (hc : StepsByOne sh)
    {K L : HomologicalComplex (Mat_ C) sh} (e : K ≅ L) :
    shiftedComplex Φ a hc K ≅ shiftedComplex Φ a hc L :=
  HomologicalComplex.Hom.isoOfComponents
    (fun p => Φ.mapMat_.mapIso ((HomologicalComplex.eval _ _ (p - a)).mapIso e))
    fun p q _ => (Φ.mapMat_.map_comp _ _).symm.trans
      ((congrArg _ (e.hom.comm (p - a) (q - a))).trans (Φ.mapMat_.map_comp _ _))

/-- A complex moved by `0` in both degrees is the complex. -/
theorem nonempty_shiftedComplex_zero {R : Type} [CommRing R] {sh : ComplexShape ℤ} (m : ℕ)
    (hc : StepsByOne sh) (K : HomologicalComplex (Mat_ (ShiftedDotted R m)) sh) :
    Nonempty (shiftedComplex (ShiftedDotted.shiftBy R m 0) 0 hc K ≅ K) := by
  have := additive_mapMat (ShiftedDotted.shiftBy R m 0)
  let e : shiftedComplex (ShiftedDotted.shiftBy R m 0) 0 hc K ≅
      ((ShiftedDotted.shiftBy R m 0).mapMat_.mapHomologicalComplex sh).obj K :=
    HomologicalComplex.Hom.isoOfComponents
      (fun p => (ShiftedDotted.shiftBy R m 0).mapMat_.mapIso (K.XIsoOfEq (sub_zero p)))
      fun p q _ => ((ShiftedDotted.shiftBy R m 0).mapMat_.map_comp _ _).symm.trans
        ((congrArg _ (show (K.XIsoOfEq (sub_zero p)).hom ≫ K.d p q =
          K.d (p - 0) (q - 0) ≫ (K.XIsoOfEq (sub_zero q)).hom by simp)).trans
            ((ShiftedDotted.shiftBy R m 0).mapMat_.map_comp _ _))
  exact ⟨e ≪≫ mapSummandsIso (shiftByZeroIso R m) K ≪≫ mapSummandsIdIso K⟩

namespace ArcDiagram

/-! ### Renaming the holes -/

section Rename

variable {R : Type} [CommRing R] {sh : ComplexShape ℤ} {ι ι₁ : Type} [Fintype ι] [LinearOrder ι]
  [Fintype ι₁] [LinearOrder ι₁] {ks : ι → ℕ} {k : ℕ}

/-- A marked point of a diagram with the holes renamed, as a marked point of the diagram. -/
abbrev renamedEnd (f : ι₁ ≃ ι) (u : ArcEnd ι₁ (fun o => ks (f o)) k) : ArcEnd ι ks k :=
  reindexEndSymm f.symm u

omit [Fintype ι] [LinearOrder ι] [Fintype ι₁] [LinearOrder ι₁] in
/-- The arcs of a diagram are those of the diagram with the holes renamed. -/
theorem pair_renamedEnd (f : ι₁ ≃ ι) (D : ArcDiagram ι ks k)
    (u : ArcEnd ι₁ (fun o => ks (f o)) k) :
    renamedEnd f ((D.reindex f.symm).pair u) = D.pair (renamedEnd f u) :=
  reindexEndSymm_reindexEnd f.symm _

/-- **Renaming the holes** in any order keeps the operation on complexes bounded above. -/
theorem nonempty_boundedAboveOperation_reindexHoles (f : ι₁ ≃ ι) (D : ArcDiagram ι ks k)
    (hD : D.IsDrawable) (D₁ : ArcDiagram ι₁ (fun o => ks (f o)) k) (hD₁ : D₁.IsDrawable)
    (h₁ : D₁ = D.reindex f.symm) (hc : StepsByOne sh)
    (Ω : ∀ i, HomologicalComplex (Mat_ (ShiftedDotted R (ks i))) sh)
    (hΩ : ∀ i, boundedAbove (Ω i)) :
    Nonempty (boundedAboveOperation (D.shiftedDotOp hD) (isSlotAdditive_shiftedDotOp R D hD) hc
        Ω hΩ ≅
      boundedAboveOperation (D₁.shiftedDotOp hD₁) (isSlotAdditive_shiftedDotOp R D₁ hD₁) hc
        (fun o => Ω (f o)) fun o => hΩ (f o)) := by
  let e : (Σ _ : ι₁, Fin 1) ≃ ι := (Equiv.sigmaUnique ι₁ fun _ => Fin 1).trans f
  let E : ∀ o, ArcDiagram (Fin 1) (fun _ => ks (f o)) (ks (f o)) := fun o => radial (ks (f o))
  let lift : ArcEnd ι₁ (fun o => ks (f o)) k →
      ArcEnd (Σ _ : ι₁, Fin 1) (fun x => ks (f x.1)) k :=
    Sum.map id fun y => ⟨⟨y.1, 0⟩, y.2⟩
  have hrel : ∀ u, SubstRel D₁ E (substIncl (lift u)) (Sum.inl u) := by
    rintro (q | ⟨o, p⟩)
    · exact (curveSetoid _ _).refl' _
    · exact (substRel_arc o (E := E) (z := Sum.inr ⟨0, p⟩) (w := Sum.inl p) rfl).trans
        (curveSetoid_apply_seam (substArc_involutive D₁ E) substSeam_involutive _)
  have he : ∀ c, ks (f (e.symm c).1) = ks c := fun c => congrArg ks (f.apply_symm_apply c)
  let ls : ι₁ → Fin 1 → ℕ := fun o _ => ks (f o)
  have hp : ∀ x, D.pair (joinEnd (ls := ls) e he x) =
      joinEnd (ls := ls) e he ((D₁.subst E).pair x) :=
    joinEnd_pair_of_rel (D := D₁) (E := E) (e := e) (h := he) fun x => by
      obtain ⟨u, rfl⟩ : ∃ u, lift u = x := by
        rcases x with q | ⟨⟨o, j⟩, p⟩
        · exact ⟨Sum.inl q, rfl⟩
        · obtain rfl : j = 0 := Subsingleton.elim _ _
          exact ⟨Sum.inr ⟨o, p⟩, rfl⟩
      refine ⟨lift u, lift (D₁.pair u), Or.inl rfl, (hrel u).trans
        (SubstRel.trans ?_ (hrel (D₁.pair u)).symm), ?_⟩
      · exact curveSetoid_apply_arc (substArc_involutive D₁ E) substSeam_involutive (Sum.inl u)
      · have hj : ∀ v, joinEnd (ls := ls) e he (lift v) = renamedEnd f v := by
          rintro (q | ⟨o, p⟩) <;> rfl
        rw [hj, hj, h₁, pair_renamedEnd]
  have hl : D.loops = (D₁.subst E).loops := by
    rw [subst_loops_of_forall_exists_inner fun o p => ⟨⟨0, p⟩, rfl⟩, h₁]
    exact (congrArg (D.loops + ·) (Finset.sum_eq_zero fun o _ => rfl)).symm
  obtain ⟨i₁⟩ := nonempty_boundedAboveOperation_compose (R := R) D₁ hD₁ E
    (fun o => isDrawable_radial _) e he D hD hp hl hc (fun o _ => Ω (f o))
    (fun o _ => hΩ (f o)) Ω hΩ fun c => congr_arg_heq Ω (f.apply_symm_apply c)
  exact ⟨i₁ ≪≫ boundedAboveMapIso _ _ _ hc fun o =>
    (nonempty_boundedAboveOperation_radial (isDrawable_radial _) hc (Ω (f o)) (hΩ (f o))).some⟩

end Rename

variable {k M : ℕ} {ι ι' : Type} {ks : ι → ℕ} {ks' : ι' → ℕ} {i₀ : ι}

/-- The sizes of a hole with `m` points and of `M` crossings. -/
abbrev slotSizes (m : ℕ) : Fin (M + 1) → ℕ := Fin.cases m fun _ => 4

/-- The sizes of the holes of a refined diagram. -/
abbrev refinedSizes (ks : ι → ℕ) : ι ⊕ Fin M → ℕ := Sum.elim ks fun _ => 4

/-- The holes of the inserted diagram among those of the refined one. -/
def slotIndex (i₀ : ι) : Fin (M + 1) → ι ⊕ Fin M := Fin.cases (Sum.inl i₀) Sum.inr

/-- They keep their sizes. -/
theorem refinedSizes_slotIndex (x : Fin (M + 1)) :
    refinedSizes ks (slotIndex i₀ x) = slotSizes (ks i₀) x :=
  Fin.cases rfl (fun _ => rfl) x

/-- A marked point of a hole of the inserted diagram, in the refined diagram. -/
def slotEnd (y : Σ x : Fin (M + 1), Fin (slotSizes (ks i₀) x)) :
    ArcEnd (ι ⊕ Fin M) (refinedSizes ks) k :=
  Sum.inr ⟨slotIndex i₀ y.1, Fin.cast (refinedSizes_slotIndex y.1).symm y.2⟩

/-- Where a marked point of the outer diagram is led to: a point of the refined hole goes on to
the point `pin` gives for it. -/
def pinEnd [DecidableEq ι] (pin : Fin (ks i₀) → Σ x : Fin (M + 1), Fin (slotSizes (ks i₀) x)) :
    ArcEnd ι ks k → ArcEnd (ι ⊕ Fin M) (refinedSizes ks) k
  | Sum.inl q => Sum.inl q
  | Sum.inr ⟨i, p⟩ =>
    if h : i = i₀ then slotEnd (pin (Fin.cast (congrArg ks h) p)) else Sum.inr ⟨Sum.inl i, p⟩

/-- The marked points with the holes renamed. -/
def refineEnd (σ : ι ⊕ Fin M ≃ ι') (h : ∀ x, ks' (σ x) = refinedSizes ks x) :
    ArcEnd (ι ⊕ Fin M) (refinedSizes ks) k → ArcEnd ι' ks' k :=
  Sum.map id fun y => ⟨σ y.1, Fin.cast (h y.1).symm y.2⟩

/-! ### The slots of a refinement -/

section Slots

variable {R : Type} [CommRing R] {sh : ComplexShape ℤ} {J : Type} (f : Option J ≃ ι)

variable (M) in
/-- The number of crossings in a hole: `M` in the refined hole, none in the others. -/
abbrev slotCount (o : Option J) : ℕ := o.elim M fun _ => 0

variable (M ks) in
/-- The sizes of the holes inside each hole of the outer diagram. -/
abbrev slotHoleSizes : ∀ o : Option J, Fin (slotCount M o + 1) → ℕ
  | none => slotSizes (ks (f none))
  | some j => fun _ => ks (f (some j))

/-- The diagrams in the holes: `B` in the refined hole, radial diagrams in the others. -/
abbrev slotDiagram (B : ArcDiagram (Fin (M + 1)) (slotSizes (ks (f none))) (ks (f none))) :
    ∀ o, ArcDiagram (Fin (slotCount M o + 1)) (slotHoleSizes M ks f o) (ks (f o))
  | none => B
  | some j => radial (ks (f (some j)))

/-- The complexes in the holes of these diagrams. -/
abbrev slotContents
    (Γ : ∀ x : Fin (M + 1), HomologicalComplex
      (Mat_ (ShiftedDotted R (slotSizes (ks (f none)) x))) sh)
    (Ω : ∀ i, HomologicalComplex (Mat_ (ShiftedDotted R (ks i))) sh) :
    ∀ o x, HomologicalComplex (Mat_ (ShiftedDotted R (slotHoleSizes M ks f o x))) sh
  | none => Γ
  | some j => fun _ => Ω (f (some j))

/-- The hole of the refined diagram that a hole inside a hole of the outer diagram becomes. -/
def slotHoleIndex : (Σ o : Option J, Fin (slotCount M o + 1)) → ι ⊕ Fin M
  | ⟨none, x⟩ => slotIndex (f none) x
  | ⟨some j, _⟩ => Sum.inl (f (some j))

variable (M) in
/-- All holes of the refined diagram. -/
def slotHoleEquiv : (Σ o : Option J, Fin (slotCount M o + 1)) ≃ ι ⊕ Fin M where
  toFun := slotHoleIndex f
  invFun := Sum.elim (fun i => ⟨f.symm i, 0⟩) fun m => ⟨none, (m : Fin M).succ⟩
  left_inv := by
    rintro ⟨_ | j, x⟩
    · refine Fin.cases ?_ (fun m => rfl) x
      change (⟨f.symm (f none), 0⟩ : Σ o : Option J, Fin (slotCount M o + 1)) = _
      rw [Equiv.symm_apply_apply]
    · change (⟨f.symm (f (some j)), 0⟩ : Σ o : Option J, Fin (slotCount M o + 1)) = _
      rw [Equiv.symm_apply_apply]
      exact congrArg (Sigma.mk (some j)) (Fin.ext (by have := x.isLt; simp_all))
  right_inv := by
    rintro (i | m)
    · have : ∀ o, slotHoleIndex (M := M) f ⟨o, 0⟩ = Sum.inl (f o) := by
        rintro (_ | j) <;> rfl
      exact (this _).trans (congrArg Sum.inl (f.apply_symm_apply i))
    · rfl

/-- A marked point of the outer diagram, in the substitution. -/
def slotLift (pin : Fin (ks (f none)) → Σ x : Fin (M + 1), Fin (slotSizes (ks (f none)) x)) :
    ArcEnd (Option J) (fun o => ks (f o)) k →
      ArcEnd (Σ o : Option J, Fin (slotCount M o + 1)) (fun z => slotHoleSizes M ks f z.1 z.2) k
  | Sum.inl q => Sum.inl q
  | Sum.inr ⟨none, p⟩ => Sum.inr ⟨⟨none, (pin p).1⟩, (pin p).2⟩
  | Sum.inr ⟨some j, p⟩ => Sum.inr ⟨⟨some j, (0 : Fin 1)⟩, p⟩

/-- A marked point of the outer diagram lies on the curve of the point it is led to. -/
theorem substRel_slotLift [DecidableEq (Option J)] (D : ArcDiagram (Option J) (fun o => ks (f o)) k)
    (B : ArcDiagram (Fin (M + 1)) (slotSizes (ks (f none))) (ks (f none)))
    (pin : Fin (ks (f none)) → Σ x : Fin (M + 1), Fin (slotSizes (ks (f none)) x))
    (hpin : ∀ q, B.pair (Sum.inl q) = Sum.inr (pin q)) :
    ∀ u, SubstRel D (slotDiagram f B) (substIncl (slotLift f pin u)) (Sum.inl u)
  | Sum.inl _ => (curveSetoid _ _).refl' _
  | Sum.inr ⟨none, p⟩ =>
    (substRel_arc (E := slotDiagram f B) none (hpin p)).symm.trans
      (curveSetoid_apply_seam (substArc_involutive D _) substSeam_involutive _)
  | Sum.inr ⟨some j, p⟩ =>
    (substRel_arc (E := slotDiagram f B) (some j) (z := Sum.inr ⟨(0 : Fin 1), p⟩) (w := Sum.inl p)
      rfl).trans
      (curveSetoid_apply_seam (substArc_involutive D _) substSeam_involutive _)

end Slots

variable [Fintype ι] [LinearOrder ι] [Fintype ι'] [LinearOrder ι']
  {R : Type} [CommRing R] {sh : ComplexShape ℤ}

/-- **Refining one hole**: the operation of the refined diagram, moved as the complex in the hole
is. -/
theorem nonempty_boundedAboveOperation_refineHole (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    (B : ArcDiagram (Fin (M + 1)) (slotSizes (ks i₀)) (ks i₀)) (hB : B.IsDrawable)
    (pin : Fin (ks i₀) → Σ x : Fin (M + 1), Fin (slotSizes (ks i₀) x))
    (hpin : ∀ q, B.pair (Sum.inl q) = Sum.inr (pin q))
    (σ : ι ⊕ Fin M ≃ ι') (h : ∀ x, ks' (σ x) = refinedSizes ks x)
    (T : ArcDiagram ι' ks' k) (hT : T.IsDrawable)
    (houter : ∀ x, T.pair (refineEnd σ h (pinEnd pin x)) = refineEnd σ h (pinEnd pin (D.pair x)))
    (hinner : ∀ y y', B.pair (Sum.inr y) = Sum.inr y' →
      T.pair (refineEnd σ h (slotEnd y)) = refineEnd σ h (slotEnd y'))
    (hloops : T.loops = D.loops + B.loops) (hc : StepsByOne sh) (s a : ℤ)
    (Ω : ∀ i, HomologicalComplex (Mat_ (ShiftedDotted R (ks i))) sh)
    (hΩ : ∀ i, boundedAbove (Ω i))
    (Ω' : ∀ c, HomologicalComplex (Mat_ (ShiftedDotted R (ks' c))) sh)
    (hΩ' : ∀ c, boundedAbove (Ω' c))
    (Γ : ∀ x : Fin (M + 1), HomologicalComplex (Mat_ (ShiftedDotted R (slotSizes (ks i₀) x))) sh)
    (hΓ : ∀ x, boundedAbove (Γ x)) (hold : ∀ i, i ≠ i₀ → HEq (Ω' (σ (Sum.inl i))) (Ω i))
    (hnew : ∀ x, HEq (Γ x) (Ω' (σ (slotIndex i₀ x))))
    (α : Ω i₀ ≅ shiftedComplex (ShiftedDotted.shiftBy R (ks i₀) s) a hc
      (boundedAboveOperation (B.shiftedDotOp hB) (isSlotAdditive_shiftedDotOp R B hB) hc Γ hΓ)) :
    Nonempty (boundedAboveOperation (D.shiftedDotOp hD) (isSlotAdditive_shiftedDotOp R D hD) hc
        Ω hΩ ≅
      shiftedComplex (ShiftedDotted.shiftBy R k s) a hc
        (boundedAboveOperation (T.shiftedDotOp hT) (isSlotAdditive_shiftedDotOp R T hT) hc
          Ω' hΩ')) := by
  obtain ⟨J, _, f, rfl⟩ : ∃ (J : Type) (_ : Fintype J) (f : Option J ≃ ι), f none = i₀ :=
    ⟨{i // i ≠ i₀}, inferInstance, Equiv.optionSubtypeNe i₀, rfl⟩
  let _ : LinearOrder (Option J) := LinearOrder.lift' f f.injective
  let D₁ : ArcDiagram (Option J) (fun o => ks (f o)) k := D.reindex f.symm
  have hD₁ : D₁.IsDrawable := hD.reindex f.symm
  let E := slotDiagram f B
  have hE : ∀ o, (E o).IsDrawable := fun o => match o with
    | none => hB
    | some j => isDrawable_radial _
  let Γ' := slotContents f Γ Ω
  have hΓ' : ∀ o x, boundedAbove (Γ' o x) := fun o => match o with
    | none => hΓ
    | some j => fun _ => hΩ _
  let e := (slotHoleEquiv M f).trans σ
  have hsz : ∀ z : Σ o : Option J, Fin (slotCount M o + 1),
      slotHoleSizes M ks f z.1 z.2 = ks' (e z) := fun z => match z with
    | ⟨none, x⟩ => ((h (slotIndex (f none) x)).trans (refinedSizes_slotIndex x)).symm
    | ⟨some j, _⟩ => (h (Sum.inl (f (some j)))).symm
  have hsz' : ∀ c, slotHoleSizes M ks f (e.symm c).1 (e.symm c).2 = ks' c := fun c =>
    (hsz (e.symm c)).trans (congrArg ks' (e.apply_symm_apply c))
  have hj : ∀ u : ArcEnd (Option J) (fun o => ks (f o)) k, joinEnd e hsz' (slotLift f pin u) =
      refineEnd σ h (pinEnd pin (renamedEnd f u)) := fun u => match u with
    | Sum.inl q => rfl
    | Sum.inr ⟨none, p⟩ => by
      simp only [renamedEnd, reindexEndSymm, Sum.map_inr, Equiv.symm_symm, pinEnd, dif_pos]
      rfl
    | Sum.inr ⟨some j, p⟩ => by
      simp only [renamedEnd, reindexEndSymm, Sum.map_inr, Equiv.symm_symm, pinEnd,
        dif_neg (f.injective.ne (Option.some_ne_none j))]
      rfl
  have hp : ∀ x, T.pair (joinEnd e hsz' x) = joinEnd e hsz' ((D₁.subst E).pair x) := by
    refine joinEnd_pair_of_rel fun x => ?_
    have lifted : ∀ u, ∃ y z, (slotLift f pin u = y ∨ slotLift f pin u = z) ∧
        SubstRel D₁ E (substIncl y) (substIncl z) ∧
          T.pair (joinEnd e hsz' y) = joinEnd e hsz' z := fun u =>
      ⟨_, slotLift f pin (D₁.pair u), Or.inl rfl,
        (substRel_slotLift f D₁ B pin hpin u).trans ((show SubstRel D₁ E (Sum.inl u)
            (Sum.inl (D₁.pair u)) from
          curveSetoid_apply_arc (substArc_involutive D₁ E) substSeam_involutive (Sum.inl u)).trans
          (substRel_slotLift f D₁ B pin hpin (D₁.pair u)).symm),
        by rw [hj, hj, pair_renamedEnd]; exact houter _⟩
    rcases x with q | ⟨⟨_ | j, x⟩, p⟩
    · exact lifted (Sum.inl q)
    · rcases hy : B.pair (Sum.inr ⟨x, p⟩) with q | y'
      · have hq : pin q = ⟨x, p⟩ := Sum.inr_injective
          ((hpin q).symm.trans ((congrArg B.pair hy.symm).trans (B.pair_pair _)))
        have := lifted (Sum.inr ⟨none, q⟩)
        rw [show slotLift f pin (Sum.inr ⟨none, q⟩) =
          Sum.inr ⟨⟨none, (pin q).1⟩, (pin q).2⟩ from rfl, hq] at this
        exact this
      · exact ⟨_, Sum.inr ⟨⟨none, y'.1⟩, y'.2⟩, Or.inl rfl,
          substRel_arc (E := E) none hy, hinner ⟨x, p⟩ y' hy⟩
    · obtain rfl : x = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) x 0
      exact lifted (Sum.inr ⟨some j, p⟩)
  have hl : T.loops = (D₁.subst E).loops := by
    have hin : ∀ o p, ∃ y, (E o).pair (Sum.inl p) = Sum.inr y := fun o => match o with
      | none => fun p => ⟨pin p, hpin p⟩
      | some j => fun p => ⟨⟨(0 : Fin 1), p⟩, rfl⟩
    rw [subst_loops_of_forall_exists_inner hin, hloops, Fintype.sum_option]
    exact congrArg (D.loops + ·) ((congrArg (B.loops + ·)
      (Finset.sum_eq_zero fun j _ => rfl)).trans (add_zero _)).symm
  have key : ∀ z : Σ o : Option J, Fin (slotCount M o + 1), HEq (Γ' z.1 z.2) (Ω' (e z)) :=
    fun z => match z with
      | ⟨none, x⟩ => hnew x
      | ⟨some j, _⟩ => (hold _ (f.injective.ne (Option.some_ne_none j))).symm
  have hΓΩ : ∀ c, HEq (Γ' (e.symm c).1 (e.symm c).2) (Ω' c) := fun c =>
    (key (e.symm c)).trans (congr_arg_heq Ω' (e.apply_symm_apply c))
  obtain ⟨i₁⟩ := nonempty_boundedAboveOperation_compose (R := R) D₁ hD₁ E hE e hsz' T hT hp hl hc
    Γ' hΓ' Ω' hΩ' hΓΩ
  obtain ⟨i₂⟩ := nonempty_boundedAboveOperation_reindexHoles f D hD D₁ hD₁ rfl hc Ω hΩ
  let sv : Option J → ℤ := fun o => o.elim s fun _ => 0
  let av : Option J → ℤ := fun o => o.elim a fun _ => 0
  let K := fun o => boundedAboveOperation ((E o).shiftedDotOp (hE o))
    (isSlotAdditive_shiftedDotOp R (E o) (hE o)) hc (Γ' o) (hΓ' o)
  have hK : ∀ o, boundedAbove (K o) := fun o => boundedAbove_boundedAboveOperation _ _ _ _ _
  have slot : ∀ o, Nonempty (Ω (f o) ≅
      shiftedComplex (ShiftedDotted.shiftBy R (ks (f o)) (sv o)) (av o) hc (K o)) := fun o =>
    match o with
    | none => ⟨α⟩
    | some j => by
      obtain ⟨r⟩ := nonempty_boundedAboveOperation_radial (R := R)
        (isDrawable_radial (ks (f (some j)))) hc (Ω (f (some j))) (hΩ _)
      obtain ⟨z⟩ := nonempty_shiftedComplex_zero (ks (f (some j))) hc (K (some j))
      exact ⟨r.symm ≪≫ z.symm⟩
  obtain ⟨i₃⟩ := nonempty_boundedAboveOperation_shift
    (fun o => ShiftedDotted.shiftBy R (ks (f o)) (sv o)) (ShiftedDotted.shiftBy R k (∑ o, sv o))
    (shiftedDotOpShiftIso (R := R) D₁ hD₁ sv) (isSlotAdditive_shiftedDotOp R D₁ hD₁)
    (isSlotAdditive_shiftedDotOp R D₁ hD₁) hc av K hK
  have e₁ : ∑ o, sv o = s := by simp [sv, Fintype.sum_option]
  have e₂ : ∑ o, av o = a := by simp [av, Fintype.sum_option]
  rw [e₁, e₂] at i₃
  exact ⟨i₂ ≪≫ boundedAboveMapIso _ _ _ hc (fun o => (slot o).some) ≪≫ i₃ ≪≫
    shiftedComplexMapIso _ _ hc i₁.symm⟩

end ArcDiagram

end BarNatan
