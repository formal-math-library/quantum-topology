import Canon.FiniteTypeFoundations.JacobiCategory.Gluing
import Canon.Lemmas.RingTheory.GradedCompletionLogExp

/-!
# Pairings of small diagrams made of struts

The pairing of the empty diagram and of a product of two struts with powers of a strut, and the
product of two exponentials of struts with opposite matrices.

## Main results

* `FiniteTypeFoundations.SmallPairings.pairing_two`: two struts from a colour `c` to an
  integrated colour pair with a strut on that colour to twice the strut on `c`.
-/

noncomputable section

namespace FiniteTypeFoundations

namespace SmallPairings

open Jacobi DiagramSpace

variable {C S : Type} [Fintype S] [DecidableEq S]

omit [DecidableEq S] in
/-- The exponentials of opposite matrices of struts are inverse. -/
theorem expStruts_mul_expStruts_neg (A B : Matrix S S ℚ) (h : A + B = 0) :
    JacobiSeries.expStruts ℚ A * JacobiSeries.expStruts ℚ B = 1 := by
  rw [JacobiSeries.expStruts, JacobiSeries.expStruts, ← GradedCompletion.exp_add
    (by rw [GradedCompletion.component_ofHomogeneous, if_neg (Nat.zero_ne_one)])
    (by rw [GradedCompletion.component_ofHomogeneous, if_neg (Nat.zero_ne_one)]) (Commute.all _ _), ← map_add]
  have h0 : strutsOfMatrix ℚ A + strutsOfMatrix ℚ B = (0 : DiagramSpace ℚ S) := by
    have hz : ∀ i j, A i j + B i j = 0 := fun i j => congrFun (congrFun h i) j
    simp [strutsOfMatrix, ← Finset.sum_add_distrib, ← add_smul, hz]
  rw [show (⟨_, strutsOfMatrix_mem_degreePart A⟩ : degreePart ℚ S 1) +
      ⟨_, strutsOfMatrix_mem_degreePart B⟩ = 0 from Subtype.ext h0, map_zero,
    GradedCompletion.exp_zero]

/-- A graph without vertices and legs is the empty diagram. -/
theorem of_eq_one {D V L : Type} [Fintype V] [Fintype L] [IsEmpty V] [IsEmpty L]
    (G : Diagram V L) (col : L → D) : of ℚ G col = 1 := by
  rw [one_def, ← of_map G (Equiv.equivOfIsEmpty V (Fin 0)) (Equiv.equivOfIsEmpty L (Fin 0)) col
    Fin.elim0 fun l => isEmptyElim l]
  refine congrArg (fun H => of ℚ H Fin.elim0) (Diagram.ext fun a => ?_)
  rcases a with ⟨v, i⟩ | l
  · exact v.elim0
  · exact l.elim0

omit [Fintype S] in
theorem pairing_one_of_mul {W M : Type} [Fintype W] [Fintype M] (H : Diagram W M) (col' : M → S)
    (m : M) (x : DiagramSpace ℚ S) :
    pairing ℚ C Empty S 1 (recolour ℚ Sum.inr (of ℚ H col' * x)) = 0 := by
  suffices h : (pairing ℚ C Empty S 1).comp
      ((recolour ℚ (Sum.inr (α := Empty))).toLinearMap.comp (mulHom ℚ S (of ℚ H col'))) = 0 from
    LinearMap.congr_fun h x
  refine DiagramSpace.hom_ext fun n L _ _ G col => ?_
  classical
  rw [LinearMap.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.zero_apply,
    one_def, mulHom_of_of, recolour_of, pairing_of_of]
  refine Finset.sum_eq_zero fun φ _ => ?_
  exact (φ.1.symm ⟨Sum.inl m, rfl⟩).1.elim0

omit [Fintype S] in
theorem pairing_one_strut_mul (a b : S) (x : DiagramSpace ℚ S) :
    pairing ℚ C Empty S 1 (recolour ℚ Sum.inr (strut ℚ a b * x)) = 0 :=
  pairing_one_of_mul _ _ (0 : Fin 2) x

omit [Fintype S] [DecidableEq S] in
theorem pairing_one_one {C' : Type} : pairing ℚ C C' S 1 1 = 1 := by
  classical
  rw [one_def, one_def, pairing_of_of]
  haveI : Unique (ColourBijection (L := Fin 0) (M := Fin 0) (Fin.elim0 : Fin 0 → C ⊕ S)
      (Fin.elim0 : Fin 0 → C' ⊕ S)) :=
    ⟨⟨⟨Equiv.equivOfIsEmpty _ _, fun a => a.1.elim0⟩⟩, fun φ =>
      Subtype.ext (Equiv.ext fun a => a.1.elim0)⟩
  rw [Fintype.sum_unique, of_eq_one]
  have h0 : ∀ (D : Diagram (Fin 0 ⊕ Fin 0) (Fin 0 ⊕ Fin 0)) (m : Fin 0 ⊕ Fin 0 → Fin 0 ⊕ Fin 0),
      D.glueLoops m = 0 := fun D m => by
    rw [Diagram.glueLoops, Finset.card_eq_zero, Finset.image_eq_empty]
    exact Finset.eq_empty_of_isEmpty _
  rw [h0, pow_zero, one_smul]

/-- A graph without vertices on two legs is a strut. -/
theorem of_eq_strut {D V L : Type} [Fintype V] [Fintype L] [IsEmpty V] (G : Diagram V L)
    (col : L → D) (e : L ≃ Fin 2) : of ℚ G col = strut ℚ (col (e.symm 0)) (col (e.symm 1)) := by
  refine Eq.trans ?_ (of_map SmallDiagram.strut.graph (Equiv.equivOfIsEmpty Empty V) e.symm _ col
    fun l => by fin_cases l <;> rfl)
  refine congrArg (fun H => of ℚ H col) (Diagram.ext fun a => ?_)
  rcases a with ⟨v, i⟩ | l
  · exact isEmptyElim v
  · rcases hp : G.pair (Sum.inr l) with ⟨v, i⟩ | l'
    · exact isEmptyElim v
    · rw [Diagram.map_pair]
      have hne : l ≠ l' := fun h => G.pair_ne _ (hp.trans (by rw [h]))
      obtain ⟨k, rfl⟩ := e.symm.surjective l
      obtain ⟨k', rfl⟩ := e.symm.surjective l'
      show Sum.inr (e.symm k') = Sum.map (fun x : Empty × Fin 3 => x.1.elim) e.symm
        (SmallDiagram.strut.graph.pair (Sum.inr (e (e.symm k))))
      rw [Equiv.apply_symm_apply]
      fin_cases k <;> fin_cases k' <;> first
        | exact absurd rfl hne
        | rfl

/-- The colours of the legs of two struts from the free colour to the integrated one. -/
def twoCol : Fin 2 ⊕ Fin 2 → Unit ⊕ Unit :=
  Sum.elim ![Sum.inl (), Sum.inr ()] ![Sum.inl (), Sum.inr ()]

/-- The colours of the legs of a strut on the integrated colour. -/
def strutCol : Fin 2 → Empty ⊕ Unit := ![Sum.inr (), Sum.inr ()]

/-- One way of gluing the two struts to a third one. -/
def matchA : (Fin 2 ⊕ Fin 2) ⊕ Fin 2 → (Fin 2 ⊕ Fin 2) ⊕ Fin 2
  | Sum.inl (Sum.inl 1) => Sum.inr 0
  | Sum.inr 0 => Sum.inl (Sum.inl 1)
  | Sum.inl (Sum.inr 1) => Sum.inr 1
  | Sum.inr 1 => Sum.inl (Sum.inr 1)
  | x => x

/-- The other way of gluing them. -/
def matchB : (Fin 2 ⊕ Fin 2) ⊕ Fin 2 → (Fin 2 ⊕ Fin 2) ⊕ Fin 2
  | Sum.inl (Sum.inl 1) => Sum.inr 1
  | Sum.inr 1 => Sum.inl (Sum.inl 1)
  | Sum.inl (Sum.inr 1) => Sum.inr 0
  | Sum.inr 0 => Sum.inl (Sum.inr 1)
  | x => x

/-- The two ways of gluing. -/
theorem matching_cases (φ : ColourBijection twoCol strutCol) :
    φ.matching = matchA ∨ φ.matching = matchB := by
  have hgl : ∀ x : Fin 2 ⊕ Fin 2, (twoCol x).isRight → x = Sum.inl 1 ∨ x = Sum.inr 1 := by
    intro x hx
    rcases x with i | i <;> fin_cases i <;> first | simp; done | exact absurd hx (by decide)
  have hl : ∀ i : Fin 2, (strutCol i).isRight := by
    intro i; fin_cases i <;> rfl
  have h0 : φ.1.symm ⟨0, hl 0⟩ ≠ φ.1.symm ⟨1, hl 1⟩ := fun h => by
    simpa using congrArg Subtype.val (φ.1.symm.injective h)
  rcases hgl _ (φ.1.symm ⟨0, hl 0⟩).2 with ha | ha <;>
    rcases hgl _ (φ.1.symm ⟨1, hl 1⟩).2 with hb | hb
  · exact absurd (Subtype.ext (ha.trans hb.symm)) h0
  · refine Or.inl (funext fun x => ?_)
    have e0 : φ.1 ⟨Sum.inl 1, rfl⟩ = ⟨0, hl 0⟩ :=
      φ.1.symm.injective (by rw [Equiv.symm_apply_apply]; exact Subtype.ext ha.symm)
    have e1 : φ.1 ⟨Sum.inr 1, rfl⟩ = ⟨1, hl 1⟩ :=
      φ.1.symm.injective (by rw [Equiv.symm_apply_apply]; exact Subtype.ext hb.symm)
    rcases x with (i | i) | i <;> fin_cases i <;>
      simp [ColourBijection.matching, matchA, twoCol, hl] <;>
      first | exact congrArg Subtype.val e0 | exact congrArg Subtype.val e1 | exact ha | exact hb
  · refine Or.inr (funext fun x => ?_)
    have e0 : φ.1 ⟨Sum.inr 1, rfl⟩ = ⟨0, hl 0⟩ :=
      φ.1.symm.injective (by rw [Equiv.symm_apply_apply]; exact Subtype.ext ha.symm)
    have e1 : φ.1 ⟨Sum.inl 1, rfl⟩ = ⟨1, hl 1⟩ :=
      φ.1.symm.injective (by rw [Equiv.symm_apply_apply]; exact Subtype.ext hb.symm)
    rcases x with (i | i) | i <;> fin_cases i <;>
      simp [ColourBijection.matching, matchB, twoCol, hl] <;>
      first | exact congrArg Subtype.val e0 | exact congrArg Subtype.val e1 | exact ha | exact hb
  · exact absurd (Subtype.ext (ha.trans hb.symm)) h0

/-- The graph of a strut. -/
def oneStrut : Diagram Empty (Fin 2) := SmallDiagram.strut.graph

theorem pairing_two : pairing ℚ Unit Empty Unit
    (strut ℚ (Sum.inl ()) (Sum.inr ()) * strut ℚ (Sum.inl ()) (Sum.inr ()))
    (strut ℚ (Sum.inr ()) (Sum.inr ())) = (2 : ℚ) • strut ℚ (Sum.inl ()) (Sum.inl ()) := by
  classical
  have h : strut ℚ (Sum.inl () : Unit ⊕ Unit) (Sum.inr ()) * strut ℚ (Sum.inl ()) (Sum.inr ()) =
      of ℚ (oneStrut.sum oneStrut) twoCol := of_mul_of _ _ _ _
  rw [h, show strut ℚ (Sum.inr () : Empty ⊕ Unit) (Sum.inr ()) = of ℚ oneStrut strutCol from rfl]
  refine (pairing_of_of (c := twoCol) (d := strutCol) _ _).trans ?_
  refine (Finset.sum_eq_card_nsmul (b := strut ℚ (Sum.inl ()) (Sum.inl ())) fun φ _ => ?_).trans ?_
  · rcases matching_cases φ with hm | hm
    all_goals
      have h0 : ((oneStrut.sum oneStrut).sum oneStrut).glueLoops φ.matching = 0 := by
        rw [hm]; decide +kernel
      have hc : Fintype.card {x : (Fin 2 ⊕ Fin 2) ⊕ Fin 2 // φ.matching x = x} = 2 := by
        rw [Fintype.card_congr (Equiv.subtypeEquivRight (q := fun x => φ.matching x = x)
          fun x => Iff.rfl), Fintype.card_subtype, hm]; decide
      rw [h0, pow_zero, one_smul, of_eq_strut _ _ (Fintype.equivFinOfCardEq hc)]
      have : Subsingleton (Unit ⊕ Empty) := (Equiv.sumEmpty Unit Empty).subsingleton
      congr 1 <;> exact Subsingleton.elim _ _
  · rw [Finset.card_univ]
    have hcard : Fintype.card (ColourBijection twoCol strutCol) = 2 := by
      have hg : Fintype.card (GlueLeg twoCol) = 2 := by decide
      have hd : Fintype.card (GlueLeg strutCol) = 2 := by decide
      rw [Fintype.card_congr (Equiv.subtypeUnivEquiv fun φ a => ?_),
        Fintype.card_equiv (Fintype.equivOfCardEq (hg.trans hd.symm)), hg]
      · rfl
      · obtain ⟨u, hu⟩ := Sum.isRight_iff.mp (φ a).2
        obtain ⟨v, hv⟩ := Sum.isRight_iff.mp a.2
        rw [hu, hv]
        rfl
    rw [hcard]
    exact (Nat.cast_smul_eq_nsmul ℚ 2 _).symm

/-- A power of the strut on the one colour has twice as many legs. -/
theorem exists_strut_pow (j : ℕ) : ∃ (V L : Type) (_ : Fintype V) (_ : Fintype L) (G : Diagram V L)
    (col : L → Unit), Fintype.card L = 2 * j ∧ strut ℚ () () ^ j = of ℚ G col := by
  induction j with
  | zero => exact ⟨_, _, inferInstance, inferInstance, _, _, by simp, (pow_zero _).trans one_def⟩
  | succ j ih =>
    obtain ⟨V, L, _, _, G, col, hc, h⟩ := ih
    refine ⟨_, _, inferInstance, inferInstance, G.sum oneStrut, Sum.elim col ![(), ()], ?_, ?_⟩
    · rw [Fintype.card_sum, Fintype.card_fin, hc]; ring
    · rw [pow_succ, h]; exact of_mul_of _ _ _ _

theorem pairing_pow_eq_zero {j : ℕ} (hj : j ≠ 1) : pairing ℚ Unit Empty Unit
    (strut ℚ (Sum.inl ()) (Sum.inr ()) * strut ℚ (Sum.inl ()) (Sum.inr ()))
    (recolour ℚ Sum.inr (strut ℚ () () ^ j)) = 0 := by
  classical
  obtain ⟨V, L, _, _, G, col, hc, h⟩ := exists_strut_pow j
  rw [h, recolour_of, show strut ℚ (Sum.inl () : Unit ⊕ Unit) (Sum.inr ()) *
      strut ℚ (Sum.inl ()) (Sum.inr ()) = of ℚ (oneStrut.sum oneStrut) twoCol from of_mul_of _ _ _ _,
    pairing_of_of (c := twoCol) (d := Sum.inr ∘ col) (oneStrut.sum oneStrut) G]
  refine Finset.sum_eq_zero fun φ _ => absurd ?_ hj
  have hd : Fintype.card (GlueLeg (Sum.inr (α := Empty) ∘ col)) = Fintype.card L :=
    Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ => rfl)
  have := (Fintype.card_congr φ.1).trans hd
  rw [show Fintype.card (GlueLeg twoCol) = 2 by decide, hc] at this
  omega


end SmallPairings

end FiniteTypeFoundations

end
