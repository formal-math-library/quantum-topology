/-
The unit inserted into the functionals of discs.
-/
import Canon.Lemmas.ChainFactorization.CalabiYau.DiscFunctional

/-!
# Discs with one slot

The functional of a disc with one slot, joined to another slot by a copairing, inserts the unit
there; the unit in the first slot of a disc with three slots leaves the pairing, and in that of a
larger disc gives zero.

## Main results

* `copairing_discFunctional_one`: a disc with one slot is the unit.
* `insertUnit_discFunctional_three`, `insertUnit_discFunctional_higher`: units in discs.
-/

universe w u v

namespace ChainFactorization.UnitalExtendedCalabiYau

open IntervalFunctor

variable {Λ : Type u} {K : Type w} [CommRing K] {dim : ℤ}
  (Φ : UnitalExtendedCalabiYau.{w, u, v} K Λ dim)

variable (α A E U : List (Λ × Λ))

/-- The exchange of the last two of three sequences, bracketed to the right. -/
private theorem swapLast_trans_assoc (h : (α ++ A) ++ E = α ++ (A ++ E))
    (h' : (α ++ E) ++ A = α ++ (E ++ A)) :
    (IntervalPerm.swapLast α A E).trans (IntervalPerm.ofEq h') =
      (IntervalPerm.ofEq h).trans ((IntervalPerm.refl α).append (IntervalPerm.swap A E)) := by
  refine IntervalPerm.ext (Equiv.ext ?_)
  simp [IntervalPerm.forall_append]

/-- Two ways of putting a new sequence before the first of two exchanged ones. -/
private theorem swap_around (h₁ : α ++ (E ++ A) = (α ++ E) ++ A)
    (h₂ : ((α ++ E) ++ U) ++ A = (α ++ E) ++ (U ++ A))
    (h₃ : (α ++ U) ++ (A ++ E) = α ++ (U ++ (A ++ E)))
    (h₄ : α ++ (U ++ (A ++ E)) = (α ++ (U ++ A)) ++ E) :
    ((((IntervalPerm.refl α).append (IntervalPerm.swap A E)).trans
        (IntervalPerm.ofEq h₁)).append (IntervalPerm.refl U)).trans
          ((IntervalPerm.swapLast (α ++ E) A U).trans (IntervalPerm.ofEq h₂)) =
      ((IntervalPerm.swapLast α (A ++ E) U).trans (IntervalPerm.ofEq h₃)).trans
        ((IntervalPerm.ofEq h₄).trans (IntervalPerm.swapLast α (U ++ A) E)) := by
  refine IntervalPerm.ext_val fun i => ?_
  have := i.isLt
  simp only [List.length_append] at this
  simp only [IntervalPerm.val_trans, IntervalPerm.val_swapLast, IntervalPerm.val_ofEq,
    IntervalPerm.val_append, IntervalPerm.val_swap, IntervalPerm.refl, Equiv.refl_apply,
    List.length_append]
  (repeat' split_ifs) <;> omega

/-- The same for the empty sequence. -/
private theorem swap_around_nil (h₁ : α ++ (E ++ A) = (α ++ E) ++ A) (h₂ : A ++ E = [] ++ (A ++ E))
    (h₃ : α ++ ([] ++ (A ++ E)) = (α ++ []) ++ (A ++ E))
    (h₄ : α ++ (E ++ A) = (α ++ E) ++ A)
    (h₅ : (α ++ E) ++ A = ((α ++ E) ++ A) ++ []) :
    ((((IntervalPerm.refl α).append (IntervalPerm.ofEq h₂)).trans (IntervalPerm.ofEq h₃)).trans
        (IntervalPerm.swapLast α [] (A ++ E))).trans
        ((((IntervalPerm.refl α).append (IntervalPerm.swap A E)).trans
          (IntervalPerm.ofEq h₁)).append (IntervalPerm.refl [])) =
      (((IntervalPerm.refl α).append (IntervalPerm.swap A E)).trans
        (IntervalPerm.ofEq h₄)).trans (IntervalPerm.ofEq h₅) := by
  refine IntervalPerm.ext_val fun i => ?_
  have := i.isLt
  simp only [List.length_append] at this
  simp only [IntervalPerm.val_trans, IntervalPerm.val_swapLast, IntervalPerm.val_ofEq,
    IntervalPerm.val_append, IntervalPerm.val_swap, IntervalPerm.refl, Equiv.refl_apply,
    List.length_append, List.length_nil]
  (repeat' split_ifs) <;> omega

/-- The same with an empty sequence between. -/
private theorem swap_around_empty (h₁ : α ++ (E ++ A) = (α ++ E) ++ A)
    (h₂ : (α ++ E) ++ A = ((α ++ E) ++ []) ++ A)
    (h₃ : (((α ++ E) ++ []) ++ U) ++ A = (α ++ E) ++ (U ++ A))
    (h₄ : (α ++ U) ++ (A ++ E) = α ++ (U ++ (A ++ E)))
    (h₅ : U ++ (A ++ E) = (U ++ A) ++ E) (h₆ : α ++ ((U ++ A) ++ E) = (α ++ (U ++ A)) ++ E) :
    (((((IntervalPerm.refl α).append (IntervalPerm.swap A E)).trans (IntervalPerm.ofEq h₁)).trans
          (IntervalPerm.ofEq h₂)).append (IntervalPerm.refl U)).trans
        ((IntervalPerm.swapLast ((α ++ E) ++ []) A U).trans (IntervalPerm.ofEq h₃)) =
      ((IntervalPerm.swapLast α (A ++ E) U).trans (IntervalPerm.ofEq h₄)).trans
        (((IntervalPerm.refl α).append (IntervalPerm.ofEq h₅)).trans
          ((IntervalPerm.ofEq h₆).trans (IntervalPerm.swapLast α (U ++ A) E))) := by
  refine IntervalPerm.ext_val fun i => ?_
  have := i.isLt
  simp only [List.length_append] at this
  simp only [IntervalPerm.val_trans, IntervalPerm.val_swapLast, IntervalPerm.val_ofEq,
    IntervalPerm.val_append, IntervalPerm.val_swap, IntervalPerm.refl, Equiv.refl_apply,
    List.length_append, List.length_nil]
  (repeat' split_ifs) <;> omega

/-- The same for the empty sequence with an empty sequence between. -/
private theorem swap_around_nil_empty (h₁ : α ++ (E ++ A) = (α ++ E) ++ A)
    (h₂ : A ++ E = [] ++ (A ++ E)) (h₃ : α ++ ([] ++ (A ++ E)) = (α ++ []) ++ (A ++ E))
    (h₄ : (α ++ E) ++ A = ((α ++ E) ++ []) ++ A)
    (h₅ : α ++ (E ++ A) = (α ++ E) ++ A) (h₆ : (α ++ E) ++ A = ((α ++ E) ++ []) ++ A)
    (h₇ : ((α ++ E) ++ []) ++ A = (((α ++ E) ++ []) ++ A) ++ []) :
    ((((IntervalPerm.refl α).append (IntervalPerm.ofEq h₂)).trans (IntervalPerm.ofEq h₃)).trans
        (IntervalPerm.swapLast α [] (A ++ E))).trans
        (((((IntervalPerm.refl α).append (IntervalPerm.swap A E)).trans
          (IntervalPerm.ofEq h₁)).trans (IntervalPerm.ofEq h₄)).append (IntervalPerm.refl [])) =
      ((((IntervalPerm.refl α).append (IntervalPerm.swap A E)).trans
        (IntervalPerm.ofEq h₅)).trans (IntervalPerm.ofEq h₆)).trans (IntervalPerm.ofEq h₇) := by
  refine IntervalPerm.ext_val fun i => ?_
  have := i.isLt
  simp only [List.length_append] at this
  simp only [IntervalPerm.val_trans, IntervalPerm.val_swapLast, IntervalPerm.val_ofEq,
    IntervalPerm.val_append, IntervalPerm.val_swap, IntervalPerm.refl, Equiv.refl_apply,
    List.length_append, List.length_nil]
  (repeat' split_ifs) <;> omega

/-- Nothing between changes nothing. -/
private theorem swapLast_nil (h : (α ++ []) ++ A = α ++ A) (h' : (α ++ A) ++ [] = α ++ A) :
    (IntervalPerm.swapLast α A []).trans (IntervalPerm.ofEq h) = IntervalPerm.ofEq h' := by
  refine IntervalPerm.ext_val fun i => ?_
  have := i.isLt
  simp only [List.length_append, List.length_nil] at this
  simp only [IntervalPerm.val_trans, IntervalPerm.val_swapLast, IntervalPerm.val_ofEq,
    List.length_nil]
  (repeat' split_ifs) <;> omega

/-- An operator without inputs between sequences of which the second is empty. -/
private theorem unit_between (h : α ++ [] = α) (h₂ : α ++ U = (α ++ U) ++ []) :
    ((IntervalPerm.ofEq h).append (IntervalPerm.refl U)).trans (IntervalPerm.ofEq h₂) =
      IntervalPerm.swapLast α [] U := by
  refine IntervalPerm.ext_val fun i => ?_
  have := i.isLt
  simp only [List.length_append, List.length_nil] at this
  simp only [IntervalPerm.val_trans, IntervalPerm.val_swapLast, IntervalPerm.val_ofEq,
    IntervalPerm.val_append, IntervalPerm.refl, Equiv.refl_apply,
    List.length_append, List.length_nil]
  (repeat' split_ifs) <;> omega

/-- The same for the empty sequence. -/
private theorem unit_between_nil (h : α = α ++ []) (h' : α ++ [] = α) :
    (((IntervalPerm.ofEq h).append (IntervalPerm.refl [])).trans
        (IntervalPerm.swapLast α [] [])).trans
          ((IntervalPerm.ofEq h').append (IntervalPerm.refl [])) =
      IntervalPerm.refl (α ++ []) := by
  refine IntervalPerm.ext_val fun i => ?_
  have := i.isLt
  simp only [List.length_append, List.length_nil] at this
  simp only [IntervalPerm.val_trans, IntervalPerm.val_swapLast, IntervalPerm.val_ofEq,
    IntervalPerm.val_append, IntervalPerm.refl, Equiv.refl_apply,
    List.length_append, List.length_nil]
  (repeat' split_ifs) <;> omega

/-- Two intervals of which the second goes first, and a new one put before the last. -/
private theorem copairing_around (a : Λ × Λ) (P : IntervalPerm (α ++ [a, a]) ((α ++ [a]) ++ [a]))
    (hP : ∀ i, (P.equiv i : ℕ) =
      if (i : ℕ) < α.length then (i : ℕ) else 2 * α.length + 1 - i)
    (h₁ : ((α ++ [a]) ++ [a]) ++ [a] = (α ++ [a]) ++ ([a] ++ [a]))
    (h₃ : (α ++ [a]) ++ ([a] ++ [a]) = ((α ++ [a]) ++ [a]) ++ [a])
    (h₄ : (α ++ [a]) ++ [a] = α ++ ([a] ++ [a])) :
    (P.append (IntervalPerm.refl [a])).trans
        ((IntervalPerm.swapLast (α ++ [a]) [a] [a]).trans (IntervalPerm.ofEq h₁)) =
      ((IntervalPerm.swapLast α ([a] ++ [a]) [a]).trans
        ((IntervalPerm.ofEq h₃).trans
          ((IntervalPerm.ofEq h₄).append (IntervalPerm.refl [a])))).trans
        (IntervalPerm.swapLast α ([a] ++ [a]) [a]) := by
  refine IntervalPerm.ext_val fun i => ?_
  have := i.isLt
  simp only [List.length_append, List.length_cons, List.length_nil] at this
  simp only [IntervalPerm.val_trans, IntervalPerm.val_swapLast, IntervalPerm.val_ofEq,
    IntervalPerm.val_append, IntervalPerm.refl, Equiv.refl_apply, hP,
    List.length_append, List.length_cons, List.length_nil]
  (repeat' split_ifs) <;> omega

/-- The same for the empty sequence. -/
private theorem copairing_around_nil (a : Λ × Λ)
    (P : IntervalPerm (α ++ [a, a]) ((α ++ [a]) ++ [a]))
    (hP : ∀ i, (P.equiv i : ℕ) =
      if (i : ℕ) < α.length then (i : ℕ) else 2 * α.length + 1 - i)
    (h : (α ++ [a]) ++ [a] = ((α ++ [a]) ++ []) ++ [a]) (h' : α = α ++ []) :
    (((IntervalPerm.ofEq h').append (IntervalPerm.refl ([a] ++ [a]))).trans
        (IntervalPerm.swapLast α [] ([a] ++ [a]))).trans (P.append (IntervalPerm.refl [])) =
      P.trans ((IntervalPerm.ofEq h).trans (IntervalPerm.swapLast (α ++ [a]) [] [a])) := by
  refine IntervalPerm.ext_val fun i => ?_
  have := i.isLt
  simp only [List.length_append, List.length_cons, List.length_nil] at this
  simp only [IntervalPerm.val_trans, IntervalPerm.val_swapLast, IntervalPerm.val_ofEq,
    IntervalPerm.val_append, IntervalPerm.refl, Equiv.refl_apply, hP,
    List.length_append, List.length_cons, List.length_nil]
  (repeat' split_ifs) <;> omega

/-- An exchange undone. -/
private theorem swap_inverse (h : α ++ (E ++ A) = (α ++ E) ++ A)
    (h' : (α ++ E) ++ A = α ++ (E ++ A)) :
    (((IntervalPerm.refl α).append (IntervalPerm.swap A E)).trans (IntervalPerm.ofEq h)).trans
        ((IntervalPerm.ofEq h').trans ((IntervalPerm.refl α).append (IntervalPerm.swap E A))) =
      IntervalPerm.refl (α ++ (A ++ E)) := by
  refine IntervalPerm.ext (Equiv.ext ?_)
  simp [IntervalPerm.forall_append]

/-- A disc without inputs, done so that its outputs stand before the intervals `E`. -/
def insertBefore (g : Disc Λ) (hg : g.source = []) (E : List (Λ × Λ)) :
    Φ.Operator E (g.target ++ E) (g.deg dim) :=
  ((Φ.discOperator g).whisker E).precomp (IntervalPerm.ofEq (by rw [hg, List.nil_append]))

/-- A disc with one slot at the first output of a copairing is the unit at the second. -/
theorem copairing_discFunctional_one (p : Λ) (α : List (Λ × Λ))
    (P : IntervalPerm (α ++ [(p, p), (p, p)]) ((α ++ [(p, p)]) ++ [(p, p)]))
    (hP : ∀ i, (P.equiv i : ℕ) =
      if (i : ℕ) < α.length then (i : ℕ) else 2 * α.length + 1 - i) (x : Φ.obj (α ++ [])) :
    Φ.perm (IntervalPerm.ofEq (List.append_nil _))
      ((Φ.discFunctional [p] (List.cons_ne_nil _ _)).app (α ++ [(p, p)])
        (Φ.perm P ((Φ.copairingOperator p p).app α x))) =
      (Φ.discOperator (.unit p)).app α x := by
  have hz := Φ.zigzag_operator p p α ((Φ.discOperator (.unit p)).app α x)
  have hc := Φ.commute_discOperator (.unit p) (.copairing p p) α
    (Φ.perm ((IntervalPerm.ofEq (List.append_nil α).symm).append (IntervalPerm.refl [])) x :
      Φ.obj ((α ++ []) ++ []))
  have hu : (Φ.discOperator (.unit p)).between α []
      (Φ.perm ((IntervalPerm.ofEq (List.append_nil α).symm).append (IntervalPerm.refl [])) x :
        Φ.obj ((α ++ []) ++ [])) =
      Φ.perm (IntervalPerm.ofEq (List.append_nil (α ++ [(p, p)])).symm)
        ((Φ.discOperator (.unit p)).app α x) := by
    show Φ.perm _ ((Φ.discOperator (.unit p)).app (α ++ []) (Φ.perm _ (Φ.perm _ x))) = _
    erw [← Φ.perm_trans]
    refine ((Φ.discOperator (.unit p)).app_congr (IntervalPerm.ofEq (List.append_nil α))
      (P' := IntervalPerm.ofEq (List.append_nil (α ++ [(p, p)])).symm)
      (Q' := IntervalPerm.refl _) ?_ ?_ x).trans (congrArg _ (congrArg _ (Φ.perm_refl _ x)))
    · exact unit_between α [(p, p)] _ _
    · exact unit_between_nil α _ _
  have hy : (Φ.copairingOperator p p).app (α ++ []) (Φ.perm
      ((IntervalPerm.ofEq (List.append_nil α).symm).append (IntervalPerm.refl [])) x) =
      Φ.perm ((IntervalPerm.ofEq (List.append_nil α).symm).append
        (IntervalPerm.refl ([(p, p)] ++ [(p, p)]))) ((Φ.copairingOperator p p).app α x) :=
    ((Φ.copairingOperator p p).app_perm _ _).symm
  change (Φ.copairingOperator p p).app (α ++ [(p, p)]) ((Φ.discOperator (.unit p)).between α [] _) =
    ((Disc.deg dim (.unit p) : ℤ) * -dim).negOnePow •
      (Φ.discOperator (.unit p)).between α ([(p, p)] ++ [(p, p)])
        ((Φ.copairingOperator p p).app (α ++ []) _) at hc
  erw [hu, hy] at hc
  rw [hc] at hz
  simp only [Disc.deg, zero_mul, Int.negOnePow_zero, one_smul, Operator.between,
    ← Φ.perm_trans] at hz
  refine Eq.trans ?_ hz
  have hs : discSign dim 1 = 1 := Int.negOnePow_even _ ⟨dim + 1, by simp; ring⟩
  simp only [discFunctional, Operator.castDeg, Operator.scale, hs, one_smul, Operator.comp,
    Operator.whisker, Operator.between]
  show Φ.perm _ ((Φ.pairingOperator p p).app (α ++ [(p, p)]) (Φ.perm _ (Φ.perm _
      ((Φ.discOperator (.unit p)).app ((α ++ [(p, p)]) ++ [(p, p)]) (Φ.perm _ (Φ.perm _
        (Φ.perm P _))))))) =
    Φ.perm _ ((Φ.pairingOperator p p).app (α ++ [(p, p)]) (Φ.perm _ (Φ.perm _ (Φ.perm _
      ((Φ.discOperator (.unit p)).app (α ++ ([(p, p)] ++ [(p, p)])) (Φ.perm _ (Φ.perm _ _)))))))
  refine congrArg₂ (fun τ z => Φ.perm τ ((Φ.pairingOperator p p).app (α ++ [(p, p)]) z))
    (swapLast_nil α [(p, p)] _ _).symm ?_
  erw [← Φ.perm_trans, ← Φ.perm_trans, ← Φ.perm_trans, ← Φ.perm_trans, ← Φ.perm_trans,
    ← Φ.perm_trans]
  refine ((Φ.discOperator (.unit p)).app_congr P ?_ ?_ _).symm
  · exact copairing_around α (p, p) P hP _ _ _
  · exact copairing_around_nil α (p, p) P hP _ _

/-- The unit in the first slot of a disc with three slots leaves the pairing. -/
theorem insertUnit_discFunctional_three (p k : Λ) (α : List (Λ × Λ))
    (x : Φ.obj (α ++ [(p, k), (k, p)])) :
    (Φ.discFunctional [p, p, k] (List.cons_ne_nil _ _)).app α
        ((Φ.insertBefore (.unit p) rfl [(p, k), (k, p)]).app α x) =
      (Φ.pairingOperator p k).app α x := by
  set σ : IntervalPerm (α ++ [(p, k), (k, p)]) ((α ++ [(k, p)]) ++ [(p, k)]) :=
    ((IntervalPerm.refl α).append (IntervalPerm.swap [(p, k)] [(k, p)])).trans
      (IntervalPerm.ofEq (List.append_assoc α [(k, p)] [(p, k)]).symm) with hσ
  have key := Φ.mult_unit_left p k (α ++ [(k, p)]) (Φ.perm σ x)
  simp only [IntervalFunctor.unitAfter, ← Φ.perm_trans] at key
  have hs : discSign dim (([] : List Λ).length + 3) = 1 :=
    Int.negOnePow_even _ ⟨(dim + 1) * 2, by simp; ring⟩
  simp only [discFunctional, Operator.castDeg, Operator.scale, hs, one_smul, Operator.comp
    ]
  refine congrArg ((Φ.pairingOperator p k).app α) ?_
  simp only [insertBefore, Operator.whisker, Operator.precomp, Operator.between, discOperator,
    LinearMap.comp_apply, ← Φ.perm_trans]
  have key' := congrArg (Φ.perm ((IntervalPerm.ofEq (List.append_assoc α [(k, p)] [(p, k)])).trans
    ((IntervalPerm.refl α).append (IntervalPerm.swap [(k, p)] [(p, k)])))) key
  simp only [← Φ.perm_trans] at key'
  refine Eq.trans ?_ (key'.trans ?_)
  · show Φ.perm _ (Φ.perm _ (Φ.act (.mult [p, p, k] _) (α ++ [(k, p)]) (Φ.perm _ (Φ.perm _
        (Φ.perm _ (Φ.act (.unit p) (α ++ [(p, k), (k, p)]) (Φ.perm _ x))))))) =
      Φ.perm _ (Φ.act (.mult [p, p, k] _) (α ++ [(k, p)])
        (Φ.perm _ (Φ.act (.unit p) ((α ++ [(k, p)]) ++ [(p, k)]) (Φ.perm _ (Φ.perm σ x)))))
    erw [← Φ.perm_trans, ← Φ.perm_trans, ← Φ.perm_trans, ← Φ.perm_trans]
    refine congrArg₂ (fun τ z => Φ.perm τ (Φ.act (.mult [p, p, k] (Nat.le_refl 3)) _ z)) ?_ ?_
    · exact swapLast_trans_assoc α [(k, p)] [(p, k)] _ _
    · exact (Φ.discOperator (.unit p)).app_congr σ
        (swap_around α [(p, k)] [(k, p)] [(p, p)] _ _ _ _)
        (swap_around_nil α [(p, k)] [(k, p)] _ _ _ _ _) x
  · exact (congrArg (fun τ => Φ.perm τ x) (swap_inverse α [(p, k)] [(k, p)] _ _)).trans
      (Φ.perm_refl _ x)

/-- The unit in the first slot of a larger disc gives zero. -/
theorem insertUnit_discFunctional_higher (p c : Λ) (M : List Λ) (hM : M ≠ [])
    (α : List (Λ × Λ)) (x : Φ.obj (α ++ closedArcs (p :: c :: M))) :
    (Φ.discFunctional (p :: p :: c :: M) (List.cons_ne_nil _ _)).app α
        (Φ.perm ((IntervalPerm.refl α).append (IntervalPerm.ofEq
          (closedArcs_cons p p (c :: M)).symm))
          ((Φ.insertBefore (.unit p) rfl (closedArcs (p :: c :: M))).app α x)) = 0 := by
  obtain ⟨m, N, rfl⟩ := List.exists_cons_of_ne_nil hM
  set E : List (Λ × Λ) := [((p :: c :: m :: N).getLast (List.cons_ne_nil _ _), p)] with hE
  set A : List (Λ × Λ) := arcs (p :: c :: m :: N) with hA
  have key := Φ.mult_unit_higher (p :: p :: c :: m :: N) (by simp) 0 (by simp) rfl
    (α ++ E) (Φ.perm ((((IntervalPerm.refl α).append (IntervalPerm.swap A E)).trans
      (IntervalPerm.ofEq (List.append_assoc α E A).symm)).trans
        (IntervalPerm.ofEq (show (α ++ E) ++ A = ((α ++ E) ++ []) ++ A by rw [List.append_nil]))) x)
  simp only [IntervalFunctor.unitAfter, ← Φ.perm_trans] at key
  simp only [discFunctional, Operator.castDeg, Operator.scale, Operator.comp
    ]
  simp only [insertBefore, Operator.whisker, Operator.precomp, Operator.between, discOperator,
    LinearMap.comp_apply, ← Φ.perm_trans]
  set L : List Λ := p :: p :: c :: m :: N with hL
  show discSign dim _ • Φ.act _ α (Φ.perm _ (Φ.perm _ (Φ.act (.mult L _) (α ++ E)
    (Φ.perm _ (Φ.perm _ (Φ.perm _ (Φ.perm _
      (Φ.act (.unit p) (α ++ (A ++ E)) (Φ.perm _ x))))))))) = 0
  refine Eq.trans (congrArg _ (congrArg _ (congrArg _ (congrArg _
    (Eq.trans (congrArg _ ?_) key))))) (by simp only [map_zero, smul_zero])
  erw [← Φ.perm_trans, ← Φ.perm_trans, ← Φ.perm_trans]
  show _ = Φ.perm _ (Φ.act (.unit p) (((α ++ E) ++ []) ++ A) (Φ.perm _ (Φ.perm _ x)))
  erw [← Φ.perm_trans]
  refine (Φ.discOperator (.unit p)).app_congr
    ((((IntervalPerm.refl α).append (IntervalPerm.swap A E)).trans
      (IntervalPerm.ofEq (List.append_assoc α E A).symm)).trans
        (IntervalPerm.ofEq (show (α ++ E) ++ A = ((α ++ E) ++ []) ++ A by rw [List.append_nil])))
    ?_ ?_ x
  · exact swap_around_empty α A E [(p, p)] _ _ _ _ _ _
  · exact swap_around_nil_empty α A E _ _ _ _ _ _ _

end ChainFactorization.UnitalExtendedCalabiYau
