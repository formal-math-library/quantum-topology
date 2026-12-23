/-
Two boxes in series on a band are one box holding their stacking product.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.AboveCompose
import Canon.Lemmas.BarNatan.JonesWenzl.AboveFunctoriality
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.ArcComposites
import Canon.Lemmas.BarNatan.JonesWenzl.SubstCriterion
import Canon.Lemmas.BarNatan.JonesWenzl.Uniqueness

/-!
# Boxes in series

In a diagram with two boxes of `m + m` points such that the top of the lower box is joined
straight to the bottom of the upper one, the two boxes can be replaced by one holding the
stacking product of their complexes.  Two projectors in series thus act as one.

## Main results

* `BarNatan.ArcDiagram.nonempty_boundedAboveOperation_seriesBoxes`: the product in one box.
* `BarNatan.ArcDiagram.exists_seriesBox`: the diagram with one box exists.
* `BarNatan.ArcDiagram.nonempty_homotopyEquiv_eraseBox`: a projector swallows the one above it.
-/

open CategoryTheory

namespace BarNatan

namespace ArcDiagram

variable {R : Type} [CommRing R] {ι : Type} {ks : ι → ℕ} {k m : ℕ}

/-- The holes of a diagram together with `l` boxes of `m + m` points. -/
abbrev boxedSizes (ks : ι → ℕ) (m l : ℕ) (c : ι ⊕ₗ Fin l) : ℕ :=
  Sum.elim ks (fun _ => m + m) (ofLex c)

/-- A point of a diagram with one box as a point of the diagram with two boxes in series: the
bottom of the box is the bottom of the lower box `1`, its top the top of the upper box `0`. -/
def seriesEnd :
    ArcEnd (ι ⊕ₗ Fin 1) (boxedSizes ks m 1) k → ArcEnd (ι ⊕ₗ Fin 2) (boxedSizes ks m 2) k
  | Sum.inl q => Sum.inl q
  | Sum.inr ⟨Sum.inl i, p⟩ => Sum.inr ⟨toLex (Sum.inl i), p⟩
  | Sum.inr ⟨Sum.inr _, p⟩ =>
    if (p : ℕ) < m then Sum.inr ⟨toLex (Sum.inr 1), p⟩ else Sum.inr ⟨toLex (Sum.inr 0), p⟩

/-- The numbers of holes placed into the holes of the diagram with one box. -/
abbrev seriesCount (c : ι ⊕ₗ Fin 1) : ℕ := Sum.elim (fun _ => 1) (fun _ => 2) (ofLex c)

/-- Their sizes. -/
def seriesSizes (ks : ι → ℕ) (m : ℕ) : ∀ c : ι ⊕ₗ Fin 1, Fin (seriesCount c) → ℕ
  | Sum.inl i => fun _ => ks i
  | Sum.inr _ => stackSizes m m m

/-- Nothing new at the holes, the stacking diagram in the box. -/
def seriesParts (ks : ι → ℕ) (m : ℕ) :
    ∀ c, ArcDiagram (Fin (seriesCount c)) (seriesSizes ks m c) (boxedSizes ks m 1 c)
  | Sum.inl i => radial (ks i)
  | Sum.inr _ => stackArcs m m m

/-- The parts of the series are drawable. -/
theorem isDrawable_seriesParts : ∀ c, (seriesParts ks m c).IsDrawable
  | Sum.inl i => isDrawable_radial (ks i)
  | Sum.inr _ => isDrawable_stackArcs m m m

/-- The holes of the composite. -/
def seriesSlot : (Σ c : ι ⊕ₗ Fin 1, Fin (seriesCount c)) ≃ ι ⊕ₗ Fin 2 where
  toFun
    | ⟨Sum.inl i, _⟩ => toLex (Sum.inl i)
    | ⟨Sum.inr _, t⟩ => toLex (Sum.inr t)
  invFun
    | Sum.inl i => ⟨toLex (Sum.inl i), (0 : Fin 1)⟩
    | Sum.inr t => ⟨toLex (Sum.inr 0), t⟩
  left_inv := by
    rintro ⟨i | u, t⟩
    · exact congrArg (Sigma.mk _) (Subsingleton.elim (α := Fin 1) _ _)
    · obtain rfl : u = 0 := Subsingleton.elim _ _
      rfl
  right_inv := by rintro (i | t) <;> rfl

/-- The slots of the series have the sizes of the boxes. -/
theorem seriesSlot_sizes : ∀ c,
    seriesSizes ks m (seriesSlot.symm c).1 (seriesSlot.symm c).2 = boxedSizes ks m 2 c
  | Sum.inl _ => rfl
  | Sum.inr ⟨0, _⟩ => rfl
  | Sum.inr ⟨1, _⟩ => rfl

/-- Distinct ends stay distinct in the series. -/
theorem seriesEnd_injective :
    Function.Injective (seriesEnd (ι := ι) (ks := ks) (k := k) (m := m)) := by
  let back : ArcEnd (ι ⊕ₗ Fin 2) (boxedSizes ks m 2) k →
      ArcEnd (ι ⊕ₗ Fin 1) (boxedSizes ks m 1) k := fun
    | Sum.inl q => Sum.inl q
    | Sum.inr ⟨Sum.inl i, p⟩ => Sum.inr ⟨toLex (Sum.inl i), p⟩
    | Sum.inr ⟨Sum.inr _, p⟩ => Sum.inr ⟨toLex (Sum.inr 0), p⟩
  refine Function.LeftInverse.injective (g := back) ?_
  rintro (q | ⟨i | u, p⟩)
  · rfl
  · rfl
  · obtain rfl : u = 0 := Subsingleton.elim _ _
    rw [seriesEnd]
    split <;> rfl

/-- No outer end is the top of the lower box. -/
theorem seriesEnd_ne_lowerTop (x : ArcEnd (ι ⊕ₗ Fin 1) (boxedSizes ks m 1) k) (p : Fin m) :
    seriesEnd x ≠ Sum.inr ⟨toLex (Sum.inr 1), (Fin.natAdd m p : Fin (m + m))⟩ := by
  intro h
  rcases x with q | ⟨i | u, q⟩
  · exact Sum.inl_ne_inr h
  · exact Sum.inl_ne_inr (toLex.injective (Sigma.mk.inj (Sum.inr_injective h)).1)
  · rw [seriesEnd] at h
    split at h
    · have e := congrArg Fin.val (eq_of_heq (Sigma.mk.inj (Sum.inr_injective h)).2)
      simp at e
      omega
    · exact absurd (Sum.inr_injective (toLex.injective (Sigma.mk.inj (Sum.inr_injective h)).1))
        (by decide)

/-- No outer end is the bottom of the upper box. -/
theorem seriesEnd_ne_upperBottom (x : ArcEnd (ι ⊕ₗ Fin 1) (boxedSizes ks m 1) k) (p : Fin m) :
    seriesEnd x ≠ Sum.inr ⟨toLex (Sum.inr 0), (Fin.castAdd m p.rev : Fin (m + m))⟩ := by
  intro h
  rcases x with q | ⟨i | u, q⟩
  · exact Sum.inl_ne_inr h
  · exact Sum.inl_ne_inr (toLex.injective (Sigma.mk.inj (Sum.inr_injective h)).1)
  · rw [seriesEnd] at h
    split at h
    · exact absurd (Sum.inr_injective (toLex.injective (Sigma.mk.inj (Sum.inr_injective h)).1))
        (by decide)
    · have e := congrArg Fin.val (eq_of_heq (Sigma.mk.inj (Sum.inr_injective h)).2)
      simp at e
      omega

/-- Every point of the diagram with two boxes is one of the diagram with one box, or a top point
of the lower or a bottom point of the upper box. -/
theorem exists_seriesEnd_or_middle (x : ArcEnd (ι ⊕ₗ Fin 2) (boxedSizes ks m 2) k) :
    (∃ u, seriesEnd u = x) ∨ ∃ p : Fin m,
      x = Sum.inr ⟨toLex (Sum.inr 1), (Fin.natAdd m p : Fin (m + m))⟩ ∨
        x = Sum.inr ⟨toLex (Sum.inr 0), (Fin.castAdd m p.rev : Fin (m + m))⟩ := by
  rcases x with q | ⟨i | t, p⟩
  · exact Or.inl ⟨Sum.inl q, rfl⟩
  · exact Or.inl ⟨Sum.inr ⟨toLex (Sum.inl i), p⟩, rfl⟩
  · change Fin (m + m) at p
    refine Fin.addCases (fun q => ?_) (fun q => ?_) p <;> fin_cases t
    · exact Or.inr ⟨q.rev, Or.inr (by rw [Fin.rev_rev]; rfl)⟩
    · refine Or.inl ⟨Sum.inr ⟨toLex (Sum.inr 0), (Fin.castAdd m q : Fin (m + m))⟩, ?_⟩
      exact if_pos q.isLt
    · refine Or.inl ⟨Sum.inr ⟨toLex (Sum.inr 0), (Fin.natAdd m q : Fin (m + m))⟩, ?_⟩
      exact if_neg (not_lt.2 (Nat.le_add_right m q))
    · exact Or.inr ⟨q, Or.inl rfl⟩

variable [Fintype ι] [LinearOrder ι]
  (B : ArcDiagram (ι ⊕ₗ Fin 2) (boxedSizes ks m 2) k) (hB : B.IsDrawable)
  (B' : ArcDiagram (ι ⊕ₗ Fin 1) (boxedSizes ks m 1) k) (hB' : B'.IsDrawable)
  (hmid : ∀ p : Fin m, B.pair (Sum.inr ⟨toLex (Sum.inr 1), (Fin.natAdd m p : Fin (m + m))⟩) =
    Sum.inr ⟨toLex (Sum.inr 0), (Fin.castAdd m p.rev : Fin (m + m))⟩)
  (hrest : ∀ x, B.pair (seriesEnd x) = seriesEnd (B'.pair x)) (hloops : B.loops = B'.loops)

include hmid hrest hloops

/-- **Two boxes in series are one box with the product**, the first factor in the upper box. -/
theorem nonempty_boundedAboveOperation_seriesBoxes
    (Ω : ∀ c, CochainComplex (Mat_ (ShiftedDotted R (boxedSizes ks m 2 c))) ℤ)
    (hΩ : ∀ c, boundedAbove (Ω c))
    (Ω' : ∀ c, CochainComplex (Mat_ (ShiftedDotted R (boxedSizes ks m 1 c))) ℤ)
    (hΩ' : ∀ c, boundedAbove (Ω' c))
    (hold : ∀ i, Ω' (toLex (Sum.inl i)) = Ω (toLex (Sum.inl i)))
    (hbox : Ω' (toLex (Sum.inr 0)) = stackComplex (Or.inl rfl : StepsByOne (ComplexShape.up ℤ))
      (Ω (toLex (Sum.inr 0))) (Ω (toLex (Sum.inr 1))) (hΩ _) (hΩ _)) :
    Nonempty (boundedAboveOperation (B.shiftedDotOp hB) (isSlotAdditive_shiftedDotOp R B hB)
        (Or.inl rfl) Ω hΩ ≅
      boundedAboveOperation (B'.shiftedDotOp hB') (isSlotAdditive_shiftedDotOp R B' hB')
        (Or.inl rfl) Ω' hΩ') := by
  let lift : ArcEnd (ι ⊕ₗ Fin 1) (boxedSizes ks m 1) k →
      ArcEnd (Σ c : ι ⊕ₗ Fin 1, Fin (seriesCount c)) (fun x => seriesSizes ks m x.1 x.2) k := fun
    | Sum.inl q => Sum.inl q
    | Sum.inr ⟨Sum.inl i, p⟩ => Sum.inr ⟨⟨toLex (Sum.inl i), (0 : Fin 1)⟩, p⟩
    | Sum.inr ⟨Sum.inr u, p⟩ =>
      if (p : ℕ) < m then Sum.inr ⟨⟨toLex (Sum.inr u), (1 : Fin 2)⟩, p⟩
      else Sum.inr ⟨⟨toLex (Sum.inr u), (0 : Fin 2)⟩, p⟩
  have hj : ∀ u, joinEnd seriesSlot seriesSlot_sizes (lift u) = seriesEnd u := by
    rintro (q | ⟨i | u, p⟩)
    · rfl
    · rfl
    · by_cases hp : (p : ℕ) < m <;> simp [lift, seriesEnd, hp] <;> rfl
  have hrel : ∀ u, SubstRel B' (seriesParts ks m) (substIncl (lift u)) (Sum.inl u) := by
    rintro (q | ⟨i | u, p⟩)
    · exact (curveSetoid _ _).refl' _
    · exact (substRel_arc (D := B') (E := seriesParts ks m) (toLex (Sum.inl i))
        (z := Sum.inr ⟨(0 : Fin 1), p⟩) (w := Sum.inl p) rfl).trans
        (curveSetoid_apply_seam (substArc_involutive B' (seriesParts ks m)) substSeam_involutive _)
    · have step : ∀ (t : Fin 2) (q : Fin (stackSizes m m m t)),
          (stackArcs m m m).pair (Sum.inr ⟨t, q⟩) = Sum.inl p →
          SubstRel B' (seriesParts ks m) (Sum.inr ⟨toLex (Sum.inr u), Sum.inr ⟨t, q⟩⟩)
            (Sum.inl (Sum.inr ⟨toLex (Sum.inr u), p⟩)) := fun t q h =>
        (substRel_arc (D := B') (E := seriesParts ks m) (toLex (Sum.inr u)) h).trans
          (curveSetoid_apply_seam (substArc_involutive B' (seriesParts ks m))
            substSeam_involutive _)
      by_cases hp : (p : ℕ) < m
      · simp only [lift, hp, if_true]
        refine step 1 p ?_
        simp [stackArcs, stackPair, hp]
        rfl
      · simp only [lift, hp, if_false]
        refine step 0 p ?_
        simp [stackArcs, stackPair, hp]
        exact congrArg Sum.inl (Fin.ext (by simp; omega))
  have hp : ∀ x, B.pair (joinEnd seriesSlot seriesSlot_sizes x) =
      joinEnd seriesSlot seriesSlot_sizes ((B'.subst (seriesParts ks m)).pair x) := by
    refine joinEnd_pair_of_rel fun x => ?_
    have mid : ∀ u : Fin 1, ∀ p : Fin m, ∃ y z,
        (Sum.inr ⟨⟨toLex (Sum.inr u), (1 : Fin 2)⟩, (Fin.natAdd m p : Fin (m + m))⟩ = y ∧
          Sum.inr ⟨⟨toLex (Sum.inr u), (0 : Fin 2)⟩, (Fin.castAdd m p.rev : Fin (m + m))⟩ = z) ∧
        SubstRel B' (seriesParts ks m) (substIncl y) (substIncl z) ∧
        B.pair (joinEnd seriesSlot seriesSlot_sizes y) = joinEnd seriesSlot seriesSlot_sizes z := by
      intro u p
      refine ⟨_, _, ⟨rfl, rfl⟩, substRel_arc (D := B') (E := seriesParts ks m)
        (toLex (Sum.inr u)) ?_, hmid p⟩
      show (stackArcs m m m).pair (Sum.inr ⟨1, Fin.natAdd m p⟩) =
        Sum.inr ⟨0, Fin.castAdd m p.rev⟩
      simp [stackArcs, stackPair]
      congr 1
      exact Fin.ext (by simp [Fin.val_rev]; omega)
    by_cases hx : ∃ u, lift u = x
    · obtain ⟨u, rfl⟩ := hx
      exact ⟨lift u, lift (B'.pair u), Or.inl rfl,
        (hrel u).trans ((show SubstRel B' (seriesParts ks m) (Sum.inl u) (Sum.inl (B'.pair u)) from
          curveSetoid_apply_arc (substArc_involutive B' (seriesParts ks m))
            substSeam_involutive (Sum.inl u)).trans (hrel (B'.pair u)).symm),
        by rw [hj, hj, hrest]⟩
    rcases x with q | ⟨⟨i | u, t⟩, p⟩
    · exact absurd ⟨Sum.inl q, rfl⟩ hx
    · obtain rfl : t = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact absurd ⟨Sum.inr ⟨toLex (Sum.inl i), p⟩, rfl⟩ hx
    · fin_cases t
      · have hpm : (p : ℕ) < m := by
          by_contra h
          exact hx ⟨Sum.inr ⟨toLex (Sum.inr u), p⟩, if_neg h⟩
        obtain ⟨y, z, ⟨-, rfl⟩, h1, h2⟩ := mid u (⟨p, hpm⟩ : Fin m).rev
        exact ⟨y, _, Or.inr (by simp [Fin.rev_rev]; rfl), h1, h2⟩
      · have hpm : m ≤ (p : ℕ) := by
          by_contra h
          exact hx ⟨Sum.inr ⟨toLex (Sum.inr u), p⟩, if_pos (not_le.1 h)⟩
        have hp2 : (p : ℕ) < m + m := p.isLt
        obtain ⟨y, z, ⟨rfl, -⟩, h1, h2⟩ := mid u ⟨p - m, by omega⟩
        exact ⟨_, z, Or.inl (congrArg Sum.inr
          (congrArg (Sigma.mk _) (Fin.ext (by simp; omega)))), h1, h2⟩
  have hl : B.loops = (B'.subst (seriesParts ks m)).loops := by
    rw [subst_loops_of_forall_exists_inner, hloops]
    · refine (add_eq_left.2 (Finset.sum_eq_zero fun c _ => ?_)).symm
      rcases c with i | u <;> rfl
    · rintro (i | u) p
      · exact ⟨⟨(0 : Fin 1), p⟩, rfl⟩
      · by_cases h : (p : ℕ) < m
        · exact ⟨⟨(1 : Fin 2), p⟩, by simp [seriesParts, stackArcs, stackPair, h]; rfl⟩
        · exact ⟨⟨(0 : Fin 2), p⟩, by
            simp [seriesParts, stackArcs, stackPair, h]
            exact congrArg Sum.inr (congrArg (Sigma.mk _) (Fin.ext (by simp; omega)))⟩
  let Ω₂ : ∀ c (j : Fin (seriesCount c)),
      CochainComplex (Mat_ (ShiftedDotted R (seriesSizes ks m c j))) ℤ := fun
    | Sum.inl i => fun _ => Ω (toLex (Sum.inl i))
    | Sum.inr _ => stackFamily (Ω (toLex (Sum.inr 0))) (Ω (toLex (Sum.inr 1)))
  have hΩ₂ : ∀ c j, boundedAbove (Ω₂ c j) := by
    rintro (i | u) j
    · exact hΩ (toLex (Sum.inl i))
    · exact boundedAbove_stackFamily (hΩ _) (hΩ _) j
  obtain ⟨e⟩ := nonempty_boundedAboveOperation_compose (R := R) B' hB' (seriesParts ks m)
    isDrawable_seriesParts seriesSlot seriesSlot_sizes B hB hp hl
    (Or.inl rfl : StepsByOne (ComplexShape.up ℤ)) Ω₂ hΩ₂ Ω hΩ fun c => by
      rcases c with i | t
      · rfl
      · fin_cases t <;> rfl
  refine ⟨e ≪≫ boundedAboveMapIso _ _ _ _ fun c => Nonempty.some ?_⟩
  rcases c with i | u
  · obtain ⟨r⟩ := nonempty_boundedAboveOperation_radial (R := R) (isDrawable_radial (ks i))
      (Or.inl rfl : StepsByOne (ComplexShape.up ℤ)) (Ω (toLex (Sum.inl i))) (hΩ _)
    exact ⟨r ≪≫ eqToIso (hold i).symm⟩
  · obtain rfl : u = 0 := Subsingleton.elim _ _
    exact ⟨eqToIso hbox.symm⟩

omit hmid hrest hloops B' hB'

include hB hmid

/-- The diagram with one box in the place of two boxes in series. -/
theorem exists_seriesBox :
    ∃ B' : ArcDiagram (ι ⊕ₗ Fin 1) (boxedSizes ks m 1) k,
      B'.IsDrawable ∧ (∀ x, B.pair (seriesEnd x) = seriesEnd (B'.pair x)) ∧
        B.loops = B'.loops := by
  classical
  have inj : Function.Injective (seriesEnd (ι := ι) (ks := ks) (k := k) (m := m)) :=
    seriesEnd_injective
  have hmem : ∀ x, ∃ y, seriesEnd y = B.pair (seriesEnd x) := fun x => by
    rcases exists_seriesEnd_or_middle (B.pair (seriesEnd x)) with h | ⟨p, h | h⟩
    · exact h
    · exact absurd (((congrArg B.pair h).trans (hmid p)).symm.trans (B.pair_pair _)).symm
        (seriesEnd_ne_upperBottom x p)
    · have h' := (congrArg B.pair h).trans ((congrArg B.pair (hmid p)).symm.trans (B.pair_pair _))
      exact absurd (h'.symm.trans (B.pair_pair _)).symm (seriesEnd_ne_lowerTop x p)
  choose f hf using hmem
  let B' : ArcDiagram (ι ⊕ₗ Fin 1) (boxedSizes ks m 1) k :=
    { pair := f
      pair_pair := fun x => inj (by rw [hf, hf, B.pair_pair])
      pair_ne := fun x e => B.pair_ne (seriesEnd x) (by rw [← hf, e])
      loops := B.loops }
  refine ⟨B', isDrawable_of_forall_exists_potential fun z hz hout hin => ?_,
    fun x => (hf x).symm, rfl⟩
  let zB : ArcEnd (ι ⊕ₗ Fin 2) (boxedSizes ks m 2) k → ℤ := fun
    | Sum.inl q => z (Sum.inl q)
    | Sum.inr ⟨Sum.inl i, p⟩ => z (Sum.inr ⟨toLex (Sum.inl i), p⟩)
    | Sum.inr ⟨Sum.inr t, p⟩ =>
      if t = 0 ∧ (p : ℕ) < m then
        -z (Sum.inr ⟨toLex (Sum.inr 0), (Fin.rev p : Fin (m + m))⟩)
      else z (Sum.inr ⟨toLex (Sum.inr 0), p⟩)
  have hzs : ∀ x, zB (seriesEnd x) = z x := by
    rintro (q | ⟨i | u, p⟩)
    · rfl
    · rfl
    · obtain rfl : u = 0 := Subsingleton.elim _ _
      rw [seriesEnd]
      split_ifs with h
      · exact if_neg fun e => absurd e.1 (by decide)
      · exact if_neg fun e => h e.2
  have hlowrev : ∀ p : Fin m, (Fin.castAdd m p.rev : Fin (m + m)).rev = Fin.natAdd m p :=
    fun p => Fin.ext (by simp; omega)
  have hzmid : ∀ p : Fin m,
      zB (Sum.inr ⟨toLex (Sum.inr 0), (Fin.castAdd m p.rev : Fin (m + m))⟩) =
        -zB (Sum.inr ⟨toLex (Sum.inr 1), (Fin.natAdd m p : Fin (m + m))⟩) := fun p => by
    have h1 : zB (Sum.inr ⟨toLex (Sum.inr 0), (Fin.castAdd m p.rev : Fin (m + m))⟩) =
        -z (Sum.inr ⟨toLex (Sum.inr 0), (Fin.castAdd m p.rev : Fin (m + m)).rev⟩) :=
      if_pos ⟨rfl, p.rev.isLt⟩
    rw [h1, hlowrev]
    exact congrArg Neg.neg (if_neg fun e => absurd e.1 (by decide)).symm
  obtain ⟨g, hg, hg'⟩ := hB.exists_potential (fun x => (zB x : ℚ))
    (fun x => by
      rcases exists_seriesEnd_or_middle x with ⟨u, rfl⟩ | ⟨p, rfl | rfl⟩
      · rw [← hf, hzs, hzs]
        exact_mod_cast hz u
      · rw [hmid, hzmid]
        push_cast
        rfl
      · rw [← hmid, B.pair_pair, hmid, hzmid]
        push_cast
        ring)
    (by exact_mod_cast hout)
    fun c => by
      rcases c with i | t
      · exact_mod_cast hin (toLex (Sum.inl i))
      · have h0 := hin (toLex (Sum.inr 0))
        change ∑ p : Fin (m + m), _ = (0 : ℚ)
        change ∑ p : Fin (m + m), _ = 0 at h0
        fin_cases t
        · rw [Fin.sum_univ_add, ← Equiv.sum_comp Fin.revPerm, ← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun p _ => ?_
          rw [Fin.revPerm_apply]
          refine (congrArg₂ (fun a b : ℤ => (a : ℚ) + (b : ℚ)) (hzmid p) rfl).trans ?_
          have h2 : ∀ t : Fin 2, zB (Sum.inr ⟨toLex (Sum.inr t),
              (Fin.natAdd m p : Fin (m + m))⟩) =
              z (Sum.inr ⟨toLex (Sum.inr 0), (Fin.natAdd m p : Fin (m + m))⟩) :=
            fun t => if_neg fun e => absurd e.2 (not_lt.2 (Nat.le_add_right m p))
          rw [Int.cast_neg, neg_add_eq_zero]
          exact congrArg (Int.cast : ℤ → ℚ) ((h2 1).trans (h2 0).symm)
        · calc _ = ∑ p : Fin (m + m),
              ((z (Sum.inr ⟨toLex (Sum.inr 0), p⟩) : ℤ) : ℚ) :=
                Finset.sum_congr rfl fun p _ =>
                  congrArg (Int.cast : ℤ → ℚ) (if_neg fun e => absurd e.1 (by decide))
            _ = 0 := by exact_mod_cast h0
  -- the regions beside the middle band join the regions beside the box
  have hrot : ∀ y, g (seriesEnd (rotPerm _ (boxedSizes ks m 1) k y)) =
      g (rotPerm _ (boxedSizes ks m 2) k (seriesEnd y)) := by
    rintro (q | ⟨i | u, p⟩)
    · rfl
    · rfl
    · change Fin (m + m) at p
      obtain rfl : u = 0 := Subsingleton.elim _ _
      change g (if (finRotate (m + m) p : ℕ) < m then _ else _) =
        g (rotPerm _ _ _ (if (p : ℕ) < m then _ else _))
      have hval : (finRotate (m + m) p : ℕ) = if (p : ℕ) + 1 = m + m then 0 else (p : ℕ) + 1 := by
        obtain ⟨l, hl⟩ : ∃ l, m + m = l + 1 := ⟨m + m - 1, by have := p.isLt; omega⟩
        revert p
        rw [hl]
        intro p
        rw [coe_finRotate]
        simp [Fin.ext_iff]
      have hlt := p.isLt
      by_cases hp : (p : ℕ) < m
      · rw [if_pos hp]
        by_cases hp' : (p : ℕ) + 1 < m
        · rw [if_pos (by rw [hval, if_neg (by omega)]; omega)]
          rfl
        · rw [if_neg (by rw [hval, if_neg (by omega)]; omega)]
          refine Eq.trans (congrArg g ?_) ((hg (Sum.inr ⟨toLex (Sum.inr 1),
            (Fin.natAdd m ⟨0, by omega⟩ : Fin (m + m))⟩)).trans (congrArg g ?_))
          · rw [hmid]
            exact congrArg Sum.inr (congrArg (Sigma.mk _) (congrArg (finRotate (m + m))
              (Fin.ext (by simp [Fin.val_rev]; omega))))
          · refine congrArg Sum.inr (congrArg (Sigma.mk _) (Fin.ext ?_))
            show m + 0 = (finRotate (m + m) p : ℕ)
            rw [hval, if_neg (by omega)]
            omega
      · rw [if_neg hp]
        by_cases hp' : (p : ℕ) + 1 = m + m
        · rw [if_pos (by rw [hval, if_pos hp']; omega)]
          refine Eq.trans (congrArg g ?_) ((hg (Sum.inr ⟨toLex (Sum.inr 0),
            (Fin.castAdd m (Fin.rev ⟨m - 1, by omega⟩) : Fin (m + m))⟩)).trans (congrArg g ?_))
          · rw [← hmid ⟨m - 1, by omega⟩, B.pair_pair]
            refine congrArg Sum.inr (congrArg (Sigma.mk _) (congrArg (finRotate (m + m))
              (Fin.ext ?_)))
            show (p : ℕ) = m + (m - 1)
            omega
          · refine congrArg Sum.inr (congrArg (Sigma.mk _) (Fin.ext ?_))
            show ((Fin.rev (⟨m - 1, by omega⟩ : Fin m) : Fin m) : ℕ) =
              (finRotate (m + m) p : ℕ)
            rw [hval, if_pos hp', Fin.val_rev]
            dsimp only
            omega
        · rw [if_neg (by rw [hval, if_neg hp']; omega)]
          rfl
  refine ⟨fun x => g (seriesEnd x), fun x => ?_, fun x => ?_⟩
  · show g (seriesEnd (rotPerm _ _ _ (f x))) = g (seriesEnd x)
    rw [hrot, hf, hg]
  · show (z x : ℚ) = g (seriesEnd x) - g (seriesEnd (f x))
    rw [hf, ← hg', hzs]

/-- **A projector swallows the projector above it**: of two projectors in series the upper one
can be replaced by the identity tangle, up to homotopy equivalence. -/
theorem nonempty_homotopyEquiv_eraseBox
    (Ω : ∀ c, CochainComplex (Mat_ (ShiftedDotted R (boxedSizes ks m 2 c))) ℤ)
    (hΩ : ∀ c, boundedAbove (Ω c))
    (Ω' : ∀ c, CochainComplex (Mat_ (ShiftedDotted R (boxedSizes ks m 2 c))) ℤ)
    (hΩ' : ∀ c, boundedAbove (Ω' c)) {Q : CochainComplex (Mat_ (ShiftedDotted R (m + m))) ℤ}
    (hQ : IsCategorifiedProjector (Or.inl rfl) Q)
    (hboxes : ∀ t, Nonempty (HomotopyEquiv (Ω (toLex (Sum.inr t))) Q))
    (hold : ∀ i, Ω' (toLex (Sum.inl i)) = Ω (toLex (Sum.inl i)))
    (hlow : Ω' (toLex (Sum.inr 1)) = Ω (toLex (Sum.inr 1)))
    (hup : Ω' (toLex (Sum.inr 0)) =
      diagramComplex R _ (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id m))) :
    Nonempty (HomotopyEquiv
      (boundedAboveOperation (B.shiftedDotOp hB) (isSlotAdditive_shiftedDotOp R B hB)
        (Or.inl rfl) Ω hΩ)
      (boundedAboveOperation (B.shiftedDotOp hB) (isSlotAdditive_shiftedDotOp R B hB)
        (Or.inl rfl) Ω' hΩ')) := by
  obtain ⟨B', hB', hrest, hloops⟩ := exists_seriesBox B hB hmid
  let S := stackComplex (Or.inl rfl : StepsByOne (ComplexShape.up ℤ))
    (Ω (toLex (Sum.inr 0))) (Ω (toLex (Sum.inr 1))) (hΩ _) (hΩ _)
  let Ω₁ : ∀ c, CochainComplex (Mat_ (ShiftedDotted R (boxedSizes ks m 1 c))) ℤ := fun
    | Sum.inl i => Ω (toLex (Sum.inl i))
    | Sum.inr _ => S
  let Ω₂ : ∀ c, CochainComplex (Mat_ (ShiftedDotted R (boxedSizes ks m 1 c))) ℤ := fun
    | Sum.inl i => Ω' (toLex (Sum.inl i))
    | Sum.inr _ => stackComplex (Or.inl rfl : StepsByOne (ComplexShape.up ℤ))
        (Ω' (toLex (Sum.inr 0))) (Ω' (toLex (Sum.inr 1))) (hΩ' _) (hΩ' _)
  have hΩ₁ : ∀ c, boundedAbove (Ω₁ c) := by
    rintro (i | u)
    · exact hΩ (toLex (Sum.inl i))
    · exact boundedAbove_stackComplex _ _ _
  have hΩ₂ : ∀ c, boundedAbove (Ω₂ c) := by
    rintro (i | u)
    · exact hΩ' (toLex (Sum.inl i))
    · exact boundedAbove_stackComplex _ _ _
  obtain ⟨e₁⟩ := nonempty_boundedAboveOperation_seriesBoxes B hB B' hB' hmid hrest hloops Ω hΩ
    Ω₁ hΩ₁ (fun _ => rfl) rfl
  obtain ⟨e₂⟩ := nonempty_boundedAboveOperation_seriesBoxes B hB B' hB' hmid hrest hloops Ω' hΩ'
    Ω₂ hΩ₂ (fun _ => rfl) rfl
  obtain ⟨i₁⟩ := hboxes 1
  obtain ⟨s⟩ : Nonempty (HomotopyEquiv S
      (stackComplex (Or.inl rfl) Q Q hQ.boundedAbove hQ.boundedAbove)) :=
    nonempty_homotopyEquiv_stackComplex (Or.inl rfl) (hΩ _) (hΩ _) hQ.boundedAbove
      hQ.boundedAbove (hboxes 0) (hboxes 1)
  obtain ⟨q⟩ := hQ.idempotent
  have hId := hΩ' (toLex (Sum.inr 0))
  obtain ⟨u⟩ : Nonempty (stackComplex (Or.inl rfl : StepsByOne (ComplexShape.up ℤ))
      (Ω' (toLex (Sum.inr 0))) (Ω' (toLex (Sum.inr 1))) (hΩ' _) (hΩ' _) ≅
      Ω (toLex (Sum.inr 1))) := by
    rw [hup] at hId
    simp only [hup, hlow]
    exact nonempty_stackComplex_id_left _ _ hId (hΩ _)
  obtain ⟨f⟩ := nonempty_homotopyEquiv_boundedAboveOperation (F := B'.shiftedDotOp hB')
    hΩ₁ hΩ₂ (isSlotAdditive_shiftedDotOp R B' hB')
    (Or.inl rfl : StepsByOne (ComplexShape.up ℤ)) fun
      | Sum.inl i => ⟨HomotopyEquiv.ofIso (eqToIso (hold i).symm)⟩
      | Sum.inr _ => ⟨((s.trans q).trans i₁.symm).trans (HomotopyEquiv.ofIso u.symm)⟩
  exact ⟨((HomotopyEquiv.ofIso e₁).trans f).trans (HomotopyEquiv.ofIso e₂.symm)⟩

end ArcDiagram

end BarNatan
