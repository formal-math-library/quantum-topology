/-
The action of a marked point on Khovanov chains, by merging an unknotted circle.
-/
import Canon.Khovanov.Saddle
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.CurlCode
import Canon.Lemmas.Checks.Transverse.CurlFormula
import Canon.Lemmas.Diagram.ResolveCurl
import Canon.Lemmas.Khovanov.TangencySquare

/-!
# The action of a marked point by a merger with an unknotted circle

Hedden and Ni let a marked point `p` of a diagram `D` act on the Khovanov chains as follows: an
unknotted circle is placed next to `p`, the saddle that merges it with `D` gives a map `f_p` from
the algebra tensor the chains of `D` to the chains of `D`, and `x` acts by `f_p (x ⊗ -)`.  The
library multiplies by `x` at `p` instead (`KhovanovB.basepointMap`).  This file carries out the
construction with the circle: the two are the same, for every diagram and every marked point.

The circle next to `p` and the saddle are given by a crossing `c` of a diagram `E`: the
`0`-smoothing of `c` is `D` with a disjoint circle, its `1`-smoothing is `D`, and `p` lies on the
circle through `c` in every resolution.

## Main results

* `Checks.MergedCircle.saddleMap_circleTensor`: the map of the saddle.
* `Checks.MergedCircle.exists_circle_next_to`: every marked point has a circle next to it.
* `Checks.MergedCircle.exists_saddleMap_eq`: the two statements together.
-/

namespace Checks.MergedCircle

open Diagram KhovanovB TensorProduct

universe u

variable {R : Type u} [CommRing R] {E : PD}

/-- The entries of the edge maps at one crossing commute with multiplication by `x` at an arc. -/
theorem edgeIncidence_update_mark (c : E.Crossing) (w : E.Edge) (S T : EnhancedState E) :
    (if T.label (E.circleOf T.state w) = true then
        edgeIncidence mulCoeff comulCoeff E c S
          ⟨T.state, Function.update T.label (E.circleOf T.state w) false⟩ else 0) =
      if S.label (E.circleOf S.state w) = false then
        edgeIncidence mulCoeff comulCoeff E c
          ⟨S.state, Function.update S.label (E.circleOf S.state w) true⟩ T else 0 := by
  set S' : EnhancedState E := ⟨S.state, Function.update S.label (E.circleOf S.state w) true⟩
  set T' : EnhancedState E := ⟨T.state, Function.update T.label (E.circleOf T.state w) false⟩
  by_cases h : S.state c = false ∧ T.state c = true
  · have key : (if T.label (E.circleOf T.state w) = true then incidence E S T' else 0) =
        if S.label (E.circleOf S.state w) = false then incidence E S' T else 0 :=
      incidence_update_mark E w S T
    rw [incidence_eq_edgeSign_mul c S T' h.1 h.2, incidence_eq_edgeSign_mul c S' T h.1 h.2,
      ← mul_ite_zero, ← mul_ite_zero] at key
    refine mul_left_cancel₀ ?_ key
    rcases edgeSign_eq_one_or S.state c with h1 | h1 <;> rw [h1] <;> decide
  · have h0 : ∀ X Y : EnhancedState E, X.state = S.state → Y.state = T.state →
        edgeIncidence mulCoeff comulCoeff E c X Y = 0 := by
      intro X Y hX hY
      by_contra hne
      obtain ⟨h1, h2⟩ := edgeIncidence_ne_zero hne
      refine h ⟨hX ▸ h1, ?_⟩
      rw [← hY, h2, Function.update_self]
    rw [h0 S T' rfl rfl, h0 S' T rfl rfl, ite_self, ite_self]

/-- The edge maps at one crossing commute with multiplication by `x` at an arc. -/
theorem edgeMap_basepointMap (c : E.Crossing) (w : E.Edge) (f : EnhancedState E → R) :
    edgeMap R E c (basepointMap R E w f) = basepointMap R E w (edgeMap R E c f) := by
  funext T
  let τ : EnhancedState E → EnhancedState E := fun S =>
    ⟨S.state, Function.update S.label (E.circleOf S.state w) (!S.label (E.circleOf S.state w))⟩
  have hτ : Function.Involutive τ := by
    intro S
    simp [τ]
  rw [edgeMap_apply, basepointMap_apply, edgeMap_apply,
    ← Equiv.sum_comp (Function.Involutive.toPerm τ hτ), Finset.ite_sum_zero]
  refine Finset.sum_congr rfl fun S _ => ?_
  have key := congrArg (Int.cast : ℤ → R) (edgeIncidence_update_mark c w S T)
  simp only [Int.cast_ite, Int.cast_zero] at key
  rw [← mul_ite_zero, key, mul_ite_zero]
  rw [Function.Involutive.coe_toPerm, basepointMap_apply]
  cases hS : S.label (E.circleOf S.state w)
  · simp only [τ, hS, Bool.not_false, Function.update_self, Function.update_idem, if_true]
    rw [← hS, Function.update_eq_self]
  · simp [τ, hS]

section Kink

variable {c : E.Crossing} (h : E.resolve c false = (E.resolve c true).addLoop)

/-- The edges of the cube at the crossing merge the small circle with label `1`. -/
theorem edgeMap_kinkChain_one (y : EnhancedState (E.resolve c true) → R) :
    edgeMap R E c (kinkChain R h (y ⊗ₜ[R] 1)) = resolveIncl R E c true y := by
  funext T
  by_cases hT : T.state c = true
  · have h1 : ∀ S : EnhancedState E,
        kinkChain R h (y ⊗ₜ[R] 1) S * (edgeIncidence mulCoeff comulCoeff E c S T : R) =
          if S.state c = false then
            kinkChain R h (y ⊗ₜ[R] 1) S * (edgeIncidence mulCoeff comulCoeff E c S T : R)
          else 0 := by
      intro S
      by_cases hS : S.state c = false
      · rw [if_pos hS]
      · rw [if_neg hS, kinkChain_apply, if_neg hS, zero_mul]
    rw [edgeMap_apply, Finset.sum_congr rfl fun S _ => h1 S, sum_ite_state_eq_kinkLift h,
      resolveIncl_apply, if_pos hT, Finset.sum_eq_single (T.restrict c true)]
    · rw [kinkChain_tmul_kinkLift, kinkChain_tmul_kinkLift, if_pos rfl, TrivSqZeroExt.snd_one,
        mul_zero, zero_mul, zero_add, if_neg Bool.false_ne_true, TrivSqZeroExt.fst_one, mul_one,
        edgeIncidence_kink h E.isPlanar (kinkLift_state_self h _ _) hT, if_pos, Int.cast_one,
        mul_one]
      · rw [kinkState_kinkLift, EnhancedState.removeLoop_addLoop]
      · rw [kinkState_kinkLift, EnhancedState.loopLabel_addLoop]
    · intro x _ hx
      rw [kinkChain_tmul_kinkLift, kinkChain_tmul_kinkLift, if_pos rfl, TrivSqZeroExt.snd_one,
        mul_zero, zero_mul, zero_add,
        if_neg Bool.false_ne_true,
        edgeIncidence_kink h E.isPlanar (kinkLift_state_self h _ _) hT, if_neg, Int.cast_zero,
        mul_zero]
      · rw [kinkState_kinkLift, EnhancedState.removeLoop_addLoop]
        exact hx.symm
      · rw [kinkState_kinkLift, EnhancedState.loopLabel_addLoop]
    · exact fun h' => absurd (Finset.mem_univ _) h'
  · rw [resolveIncl_apply, if_neg hT, edgeMap_apply_of_state_false R _ hT]

/-- **The map of the saddle that merges an unknotted circle at a marked point.**  Let the
`0`-smoothing of the crossing `c` be its `1`-smoothing together with a disjoint circle, and let `p`
be the arc of the `1`-smoothing that passes by `c`.  The saddle sends the chain `y` with the element
`a + b x` on the disjoint circle to `a y` plus `b` times the chain `y` multiplied by `x` at `p`. -/
theorem saddleMap_circleTensor {p : (E.resolve c true).Edge}
    (hp : E.LiesOn c true (E.edgeOf (c, 0)) p) (y : EnhancedState (E.resolve c true) → R)
    (q : DualNumber R) :
    saddleMap R E c (h ▸ circleTensor R (E.resolve c true) (y ⊗ₜ[R] q)) =
      q.fst • y + q.snd • basepointMap R (E.resolve c true) p y := by
  have h0 : ∀ t, saddleMap R E c (h ▸ circleTensor R (E.resolve c true) t) =
      resolvePart R E c true (edgeMap R E c (kinkChain R h t)) := fun t =>
    congrArg (resolvePart R E c true ∘ₗ edgeMap R E c) (resolveIncl_eqRec_circleTensor R h t)
  obtain ⟨w, hw, l, hl, hwl⟩ := CurlFormula.exists_arc h hp
  have h1 : kinkChain R h (y ⊗ₜ[R] DualNumber.eps) =
      basepointMap R E w (kinkChain R h (y ⊗ₜ[R] 1)) := by
    rw [← resolveIncl_eqRec_circleTensor, ← resolveIncl_eqRec_circleTensor,
      CurlFormula.basepointMap_resolveIncl R hwl,
      CurlFormula.basepointMap_eqRec R h _ l (Fin.last _) hl,
      CurlFormula.basepointMap_circleTensor]
  have h2 : y ⊗ₜ[R] q = q.fst • (y ⊗ₜ[R] (1 : DualNumber R)) +
      q.snd • (y ⊗ₜ[R] (DualNumber.eps : DualNumber R)) := by
    rw [← TensorProduct.tmul_smul, ← TensorProduct.tmul_smul, ← TensorProduct.tmul_add]
    congr 1
    ext <;> simp
  rw [h0, h2, map_add, map_smul, map_smul, h1, map_add, map_smul, map_smul, edgeMap_basepointMap,
    edgeMap_kinkChain_one, CurlFormula.basepointMap_resolveIncl R hw, map_add, map_smul, map_smul,
    resolvePart_resolveIncl, resolvePart_resolveIncl]

end Kink

section Existence

open PD

variable (D : PD)

/-- The `0`-smoothing of the crossing of a negative curl gives the diagram back. -/
theorem resolve_curlAt (t : D.Dart ⊕ Fin D.loops) :
    (D.curlAt t).resolve (Fin.last D.numCrossings) false = D := by
  have hskip : ∀ x : Fin (D.numCrossings + 1 - 1),
      skip (Fin.last D.numCrossings) x = Fin.castSucc (n := D.numCrossings) x := by
    intro x
    exact Fin.ext ((skip_val _ _).trans (if_pos x.2))
  obtain ⟨hs0, hs2⟩ := (D.curlAt t).smooth_const_of_isOver_eq (b := false)
    (Fin.last D.numCrossings) ((curlAt_isOver_last t 0).trans (by decide))
  have hs1 : (D.curlAt t).smooth (fun _ => false) (Fin.last D.numCrossings, 1) =
      (Fin.last D.numCrossings, 0) := by
    rw [← hs0, smooth_involutive]
  have hs3 : (D.curlAt t).smooth (fun _ => false) (Fin.last D.numCrossings, 3) =
      (Fin.last D.numCrossings, 2) := by
    rw [← hs2, smooth_involutive]
  have he1 : (D.curlAt t).edge (Fin.last D.numCrossings, 1) = (Fin.last D.numCrossings, 2) :=
    curlEdge_last_one _
  have he2 : (D.curlAt t).edge (Fin.last D.numCrossings, 2) = (Fin.last D.numCrossings, 1) :=
    curlEdge_last_two _
  have h1 : ∀ d : D.Dart, (D.curlAt t).resolveEdge (Fin.last D.numCrossings) false (liftDart d) =
      liftDart (D.edge d) := by
    intro d
    unfold resolveEdge
    rw [if_neg (liftDart_fst_ne_last d)]
    cases t with
    | inr l =>
      have h := curlEdge_none_liftDart (e := D.edge) d
      have h' : (D.curlAt (Sum.inr l)).edge (liftDart d) = liftDart (D.edge d) := h
      rw [h', if_pos (liftDart_fst_ne_last _)]
    | inl a =>
      have e0 : (D.curlAt (Sum.inl a)).edge (Fin.last D.numCrossings, 0) = liftDart a :=
        curlEdge_some_last_zero a
      have e3 : (D.curlAt (Sum.inl a)).edge (Fin.last D.numCrossings, 3) = liftDart (D.edge a) :=
        curlEdge_some_last_three D.edge_ne a
      by_cases hda : d = a
      · have ea : (D.curlAt (Sum.inl a)).edge (liftDart d) = (Fin.last D.numCrossings, 0) := by
          rw [hda]
          exact curlEdge_some_self D.edge_ne a
        rw [ea, if_neg (not_not_intro rfl), hs0, he1, if_neg (not_not_intro rfl), hs2, e3, hda]
      by_cases hdb : d = D.edge a
      · have eb : (D.curlAt (Sum.inl a)).edge (liftDart d) = (Fin.last D.numCrossings, 3) := by
          rw [hdb]
          exact curlEdge_some_edge D.edge_edge D.edge_ne a
        rw [eb, if_neg (not_not_intro rfl), hs3, he2, if_neg (not_not_intro rfl), hs1, e0, hdb,
          D.edge_edge]
      have h : (D.curlAt (Sum.inl a)).edge (liftDart d) = liftDart (D.edge d) :=
        curlEdge_some_of_ne D.edge_edge a hda hdb
      rw [h, if_pos (liftDart_fst_ne_last _)]
  have h2 : (D.curlAt t).loops + (D.curlAt t).resolveLoops (Fin.last D.numCrossings) false =
      D.loops := by
    have hne : ∀ i j : ZMod 4, i ≠ j →
        ((Fin.last D.numCrossings, i) : (D.curlAt t).Dart) ≠ (Fin.last D.numCrossings, j) :=
      fun i j hij h => hij (congrArg Prod.snd h)
    unfold resolveLoops
    rw [hs0, hs2, he2, he1, if_neg (hne 1 3 (by decide))]
    cases t with
    | inr l =>
      have e0 : (D.curlAt (Sum.inr l)).edge (Fin.last D.numCrossings, 0) =
          (Fin.last D.numCrossings, 3) := curlEdge_none_last 0
      rw [e0, if_neg (hne 3 1 (by decide)), if_pos ⟨rfl, rfl, hne 3 1 (by decide)⟩]
      have := l.isLt
      show D.loops - 1 + (0 + 0 + 1) = D.loops
      omega
    | inl a =>
      have e0 : (D.curlAt (Sum.inl a)).edge (Fin.last D.numCrossings, 0) = liftDart a :=
        curlEdge_some_last_zero a
      rw [e0, if_neg (liftDart_ne_last _ _), if_neg (fun h => liftDart_fst_ne_last _ h.1)]
      rfl
  refine mk_eq_mk ?_ ?_ h2 _ _ _ _ _ _
  · funext (x : Fin D.numCrossings × ZMod 4)
    have hx : (D.curlAt t).resolveEdge (Fin.last D.numCrossings) false
        (skip (Fin.last D.numCrossings) x.1, x.2) = liftDart (D.edge x) :=
      (congrArg (fun z => (D.curlAt t).resolveEdge (Fin.last D.numCrossings) false (z, x.2))
        (hskip x.1)).trans (h1 x)
    have hx1 := congrArg Prod.fst hx
    have hx2 := congrArg Prod.snd hx
    refine Prod.ext (skip_injective (Fin.last D.numCrossings) ?_) hx2
    exact (skip_unskip (Fin.last D.numCrossings) _ ((D.curlAt t).resolveEdge_fst_ne _ false _
      (skip_ne (Fin.last D.numCrossings) x.1))).trans (hx1.trans (hskip _).symm)
  · funext (x : Fin D.numCrossings × ZMod 4)
    show (D.curlAt t).isOver (skip (Fin.last D.numCrossings) x.1, x.2) = D.isOver x
    rw [hskip x.1]
    exact curlAt_isOver_liftDart t x

/-- A diagram with a curl at an arc or on a component without crossings: the `1`-smoothing of its
crossing gives the diagram back, and the `0`-smoothing splits a circle off. -/
theorem exists_curl (t : D.Dart ⊕ Fin D.loops) :
    ∃ (E : PD) (c : E.Crossing), E.resolve c true = D ∧
      E.resolve c false = (E.resolve c true).addLoop ∧
      (∀ u, t = Sum.inl u → ∃ u' : (E.resolve c true).Dart, HEq u' u ∧
        E.edge (E.resolveDart c true u') = (c, 0)) ∧
      ∀ l, t = Sum.inr l → E.loops + 1 = D.loops := by
  refine ⟨(D.curlAt t).crossingChange (Fin.last D.numCrossings), Fin.last D.numCrossings,
    ((D.curlAt t).resolve_crossingChange _ true).trans (resolve_curlAt D t), ?_, ?_, ?_⟩
  · have h := (D.curlAt t).resolve_curl_eq_addLoop (d := (Fin.last D.numCrossings, 1))
      (curlEdge_last_one _)
    rw [curlAt_isOver_last t 1, show decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) = true by decide]
      at h
    rw [resolve_crossingChange, resolve_crossingChange]
    exact h
  · rintro u rfl
    refine ⟨u, HEq.rfl, ?_⟩
    have h4 : skip (Fin.last D.numCrossings) u.1 = u.1.castSucc :=
      Fin.ext ((skip_val _ _).trans (if_pos u.1.2))
    exact (congrArg (fun z => (D.curlAt (Sum.inl u)).edge (z, u.2)) h4).trans
      (curlEdge_some_self D.edge_ne u)
  · rintro l rfl
    have := l.isLt
    show D.loops - 1 + 1 = D.loops
    omega

/-- **An unknotted circle next to a marked point.**  For every arc `p` of a diagram `D` there is a
diagram with a crossing whose `1`-smoothing is `D`, with `p` passing by the crossing, and whose
`0`-smoothing is `D` together with a disjoint circle.  If `p` is a component without crossings, then
it is taken to be the last one. -/
theorem exists_circle_next_to (p : D.Edge)
    (hp : ∀ l : Fin D.loops, p = Sum.inr l → l.1 + 1 = D.loops) :
    ∃ (E : PD) (c : E.Crossing) (h₁ : E.resolve c true = D),
      E.resolve c false = (E.resolve c true).addLoop ∧
        E.LiesOn c true (E.edgeOf (c, 0)) (h₁ ▸ p) := by
  rcases p with q | l
  · induction q using Quotient.inductionOn with
    | _ u =>
      obtain ⟨E, c, rfl, h₀, h, -⟩ := exists_curl D (Sum.inl u)
      obtain ⟨u', hu, h'⟩ := h u rfl
      obtain rfl := eq_of_heq hu
      refine ⟨E, c, rfl, h₀, fun t ht => ?_⟩
      rw [← h', circleOf_edgeOf, dartCircle_edge]
      exact (E.circleOf_resolveArc_edgeOf c ht u').symm
  · obtain ⟨E, c, rfl, h₀, -, h⟩ := exists_curl D (Sum.inr l)
    have h2 := h l rfl
    have h3 := hp l rfl
    refine ⟨E, c, rfl, h₀, fun t ht => ?_⟩
    rcases E.circleOf_resolveArc_inr c (s := t) l (by omega) with ⟨-, -, h4⟩ | ⟨-, -, h4⟩
    · exact h4.symm
    · refine Eq.trans ?_ h4.symm
      refine (kink_merge h₀ E.isPlanar (Function.update_self c false t) ?_).2.1
      rw [Function.update_idem, ← ht, Function.update_eq_self]

/-- **Multiplication by `x` at a marked point is the merger with an unknotted circle labelled
`x`.**  For every diagram `D` and every marked arc `p` there is an unknotted circle next to `p`, and
the saddle that merges it with `D` is the multiplication of the algebra on the circle that contains
`p`; its value at `x` on the small circle is `KhovanovB.basepointMap`. -/
theorem exists_saddleMap_eq (R : Type u) [CommRing R] (p : D.Edge)
    (hp : ∀ l : Fin D.loops, p = Sum.inr l → l.1 + 1 = D.loops) :
    ∃ (E : PD) (c : E.Crossing) (h₁ : E.resolve c true = D) (h₀ : E.resolve c false = D.addLoop),
      E.LiesOn c true (E.edgeOf (c, 0)) (h₁ ▸ p) ∧
        ∀ (y : EnhancedState D → R) (q : DualNumber R),
          (h₁ ▸ saddleMap R E c (h₀ ▸ circleTensor R D (y ⊗ₜ[R] q)) : EnhancedState D → R) =
            q.fst • y + q.snd • basepointMap R D p y := by
  obtain ⟨E, c, rfl, h₀, h⟩ := exists_circle_next_to D p hp
  exact ⟨E, c, rfl, h₀, h, saddleMap_circleTensor h₀ h⟩

end Existence

end Checks.MergedCircle
