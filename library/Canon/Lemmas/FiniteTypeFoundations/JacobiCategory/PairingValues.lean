import Canon.FiniteTypeFoundations.JacobiCategory.Gluing
import Canon.Lemmas.FiniteTypeFoundations.JacobiCategory.Eval

/-!
# Values of the pairing on small diagrams

Two struts glued at one end each give a strut; a strut with both ends of one glued colour meets
two separate struts in both orders; two tripods with three different glued colours give the
theta graph.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

universe u

namespace DiagramSpace

variable {k : Type u} [CommRing k] {C C' S : Type}

/-- With a single way of gluing, the pairing is the glued graph. -/
theorem pairing_of_of_unique {V W L M : Type} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M]
    {c : L → C ⊕ S} {d : M → C' ⊕ S} (G : Diagram V L) (H : Diagram W M)
    (φ : ColourBijection c d) (h : ∀ ψ, ψ = φ) :
    pairing k C C' S (of k G c) (of k H d) =
      (0 : k) ^ (G.sum H).glueLoops φ.matching • of k ((G.sum H).glue φ.matching
        ((G.sum H).glueValid_of_involutive φ.matching_matching)) φ.colour := by
  let : Fintype (ColourBijection c d) := ⟨{φ}, fun ψ => Finset.mem_singleton.mpr (h ψ)⟩
  exact (pairing_of_of G H).trans (Finset.sum_singleton _ _)

/-- Without a way of gluing the pairing is zero. -/
theorem pairing_of_of_eq_zero {V W L M : Type} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M]
    {c : L → C ⊕ S} {d : M → C' ⊕ S} (G : Diagram V L) (H : Diagram W M)
    (h : IsEmpty (ColourBijection c d)) :
    pairing k C C' S (of k G c) (of k H d) = 0 := by
  let : Fintype (ColourBijection c d) := Fintype.ofIsEmpty
  exact (pairing_of_of G H).trans (Finset.sum_of_isEmpty _)

/-- The graph of the strut on two numbered legs. -/
def strutGraph : Diagram Empty (Fin 2) := SmallDiagram.strut.graph

/-- The strut is the class of its graph. -/
theorem strut_eq_of_strutGraph (x y : C) : strut k x y = of k strutGraph ![x, y] := rfl

/-- **Two struts glued at one end each give a strut.** -/
theorem pairing_strut_strut (a : C) (b : C') (s : S) :
    pairing k C C' S (strut k (Sum.inl a) (Sum.inr s)) (strut k (Sum.inl b) (Sum.inr s)) =
      strut k (Sum.inl a) (Sum.inr b) := by
  classical
  set c : Fin 2 → C ⊕ S := ![Sum.inl a, Sum.inr s] with hc
  set d : Fin 2 → C' ⊕ S := ![Sum.inl b, Sum.inr s] with hd
  have hcl : ∀ x : GlueLeg c, x.1 = 1 := fun ⟨l, hl⟩ => by
    fin_cases l <;> first | rfl | exact absurd hl Bool.false_ne_true
  have hdl : ∀ x : GlueLeg d, x.1 = 1 := fun ⟨l, hl⟩ => by
    fin_cases l <;> first | rfl | exact absurd hl Bool.false_ne_true
  let φ : ColourBijection c d :=
    ⟨{ toFun := fun _ => ⟨1, rfl⟩
       invFun := fun _ => ⟨1, rfl⟩
       left_inv := fun x => Subtype.ext (hcl x).symm
       right_inv := fun x => Subtype.ext (hdl x).symm },
      fun x => by
        show Sum.getRight? (d 1) = Sum.getRight? (c x.1)
        rw [hcl x]
        rfl⟩
  refine (pairing_of_of_unique strutGraph strutGraph φ fun ψ => Subtype.ext (Equiv.ext fun x =>
    Subtype.ext ((hdl _).trans (hdl _).symm))).trans ?_
  have hm : φ.matching = Sum.elim ![Sum.inl 0, Sum.inr 1] ![Sum.inr 0, Sum.inl 1] := by
    funext z
    rcases z with l | l <;> fin_cases l <;> rfl
  have hloop : (strutGraph.sum strutGraph).glueLoops φ.matching = 0 := by
    rw [hm]
    decide
  rw [hloop, pow_zero, one_smul]
  have hL : ∀ z : {z : Fin 2 ⊕ Fin 2 // φ.matching z = z},
      z = ⟨Sum.inl 0, rfl⟩ ∨ z = ⟨Sum.inr 0, rfl⟩ := fun ⟨z, hz⟩ => by
    rcases z with l | l <;> fin_cases l
    · exact Or.inl rfl
    · exact absurd hz (by simp [hm])
    · exact Or.inr rfl
    · exact absurd hz (by simp [hm])
  exact of_eq_strut _ φ.colour ⟨Sum.inl 0, rfl⟩ ⟨Sum.inr 0, rfl⟩
    (fun h => Sum.inl_ne_inr (congrArg Subtype.val h)) hL

/-- **A strut with both ends of one glued colour meets two separate struts in both orders.** -/
theorem pairing_loopStrut_twoStruts (a b : C') (s : S) :
    pairing k C C' S (strut k (Sum.inr s) (Sum.inr s))
        (strut k (Sum.inl a) (Sum.inr s) * strut k (Sum.inl b) (Sum.inr s)) =
      (2 : k) • strut k (Sum.inr a) (Sum.inr b) := by
  classical
  set c : Fin 2 → C ⊕ S := ![Sum.inr s, Sum.inr s] with hc
  set d : Fin 2 ⊕ Fin 2 → C' ⊕ S :=
    Sum.elim ![Sum.inl a, Sum.inr s] ![Sum.inl b, Sum.inr s] with hd
  rw [strut_eq_of_strutGraph, strut_eq_of_strutGraph (Sum.inl a) (Sum.inr s), strut_eq_of_strutGraph (Sum.inl b) (Sum.inr s), of_mul_of]
  let e : GlueLeg d ≃ Fin 2 :=
    { toFun := fun x => Sum.elim (fun _ => 0) (fun _ => 1) x.1
      invFun := ![⟨Sum.inl 1, rfl⟩, ⟨Sum.inr 1, rfl⟩]
      left_inv := fun ⟨z, hz⟩ => by
        rcases z with l | l <;> fin_cases l <;>
          first | rfl | exact absurd hz Bool.false_ne_true
      right_inv := fun i => by fin_cases i <;> rfl }
  let e' : GlueLeg c ≃ Fin 2 :=
    { toFun := Subtype.val
      invFun := fun i => ⟨i, by fin_cases i <;> rfl⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcol : ∀ (φ : GlueLeg c ≃ GlueLeg d) (x : GlueLeg c),
      (d (φ x).1).getRight? = (c x.1).getRight? := fun φ x => by
    have h2 : ∀ y : GlueLeg d, (d y.1).getRight? = some s := fun ⟨z, hz⟩ => by
      rcases z with l | l <;> fin_cases l <;>
        first | rfl | exact absurd hz Bool.false_ne_true
    rw [h2]
    rcases x with ⟨l, hl⟩
    fin_cases l <;> rfl
  let F : Equiv.Perm (Fin 2) ≃ ColourBijection c d :=
    ((e'.equivCongr e).symm.trans (Equiv.subtypeUnivEquiv hcol).symm)
  let : Fintype (ColourBijection c d) := Fintype.ofEquiv _ F
  refine (pairing_of_of strutGraph (strutGraph.sum strutGraph)).trans ?_
  rw [← F.sum_comp]
  have hval : ∀ σ : Equiv.Perm (Fin 2), (0 : k) ^
      (strutGraph.sum (strutGraph.sum strutGraph)).glueLoops (F σ).matching •
        of k ((strutGraph.sum (strutGraph.sum strutGraph)).glue (F σ).matching
          ((strutGraph.sum (strutGraph.sum strutGraph)).glueValid_of_involutive
            (F σ).matching_matching)) (F σ).colour =
      strut k (Sum.inr a : C ⊕ C') (Sum.inr b) := by
    intro σ
    have hm : (F σ).matching = Sum.elim
        (fun i => Sum.inr (![Sum.inl 1, Sum.inr 1] (σ i)))
        (Sum.elim ![Sum.inr (Sum.inl 0), Sum.inl (σ.symm 0)]
          ![Sum.inr (Sum.inr 0), Sum.inl (σ.symm 1)]) := by
      funext z
      rcases z with l | l | l
      · have hl : (c l).isRight = true := by fin_cases l <;> rfl
        show (F σ).matching (Sum.inl l) = _
        simp only [ColourBijection.matching, hl, dite_true, Sum.elim_inl]
        refine congrArg Sum.inr ?_
        show (e.symm (σ l)).1 = _
        generalize σ l = i
        fin_cases i <;> rfl
      · fin_cases l <;> rfl
      · fin_cases l <;> rfl
    have hloop : (strutGraph.sum (strutGraph.sum strutGraph)).glueLoops (F σ).matching = 0 := by
      rw [hm]
      clear hm
      revert σ
      decide
    rw [hloop, pow_zero, one_smul]
    refine of_eq_strut _ (F σ).colour ⟨Sum.inr (Sum.inl 0), rfl⟩ ⟨Sum.inr (Sum.inr 0), rfl⟩
      (fun h => Sum.inl_ne_inr (Sum.inr_injective (congrArg Subtype.val h))) fun ⟨z, hz⟩ => ?_
    rcases z with l | l | l
    · exact absurd hz (by simp [hm])
    · fin_cases l
      · exact Or.inl rfl
      · exact absurd hz (by simp [hm])
    · fin_cases l
      · exact Or.inr rfl
      · exact absurd hz (by simp [hm])
  rw [Finset.sum_congr rfl fun σ _ => hval σ, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, two_smul]
  exact two_nsmul _

/-- **Glued legs keep their colours:** struts whose glued ends differ in colour do not meet. -/
theorem pairing_strut_strut_of_ne (a : C) (b : C') {s t : S} (h : s ≠ t) :
    pairing k C C' S (strut k (Sum.inl a) (Sum.inr s)) (strut k (Sum.inl b) (Sum.inr t)) = 0 := by
  classical
  refine pairing_of_of_eq_zero strutGraph strutGraph ⟨fun φ => h ?_⟩
  have h1 := φ.2 ⟨(1 : Fin 2), rfl⟩
  rcases hx : (φ.1 ⟨(1 : Fin 2), rfl⟩) with ⟨l, hl⟩
  rw [hx] at h1
  fin_cases l
  · exact absurd hl Bool.false_ne_true
  · exact (Option.some.inj h1).symm

/-- A graph that is glued to nothing keeps all its legs. -/
theorem pairing_strut_one (a : C) (s : S) :
    pairing k C C' S (strut k (Sum.inl a) (Sum.inr s)) 1 = 0 := by
  classical
  rw [one_def]
  refine pairing_of_of_eq_zero strutGraph _ ⟨fun φ => ?_⟩
  exact (φ.1 ⟨(1 : Fin 2), rfl⟩).1.elim0

/-- Without glued colours the pairing is the disjoint union. -/
theorem pairing_strut_unglued (a a' : C) (b b' : C') :
    pairing k C C' S (strut k (Sum.inl a) (Sum.inl a')) (strut k (Sum.inl b) (Sum.inl b')) =
      strut k (Sum.inl a) (Sum.inl a') * strut k (Sum.inr b) (Sum.inr b') := by
  classical
  set c : Fin 2 → C ⊕ S := ![Sum.inl a, Sum.inl a'] with hc
  set d : Fin 2 → C' ⊕ S := ![Sum.inl b, Sum.inl b'] with hd
  have : IsEmpty (GlueLeg c) :=
    ⟨fun ⟨l, hl⟩ => by fin_cases l <;> exact absurd hl Bool.false_ne_true⟩
  have : IsEmpty (GlueLeg d) :=
    ⟨fun ⟨l, hl⟩ => by fin_cases l <;> exact absurd hl Bool.false_ne_true⟩
  let φ : ColourBijection c d := ⟨Equiv.equivOfIsEmpty _ _, fun x => isEmptyElim x⟩
  refine (pairing_of_of_unique strutGraph strutGraph φ fun ψ => Subtype.ext
    (Equiv.ext fun x => isEmptyElim x)).trans ?_
  have hm : φ.matching = id := by
    funext z
    rcases z with l | l <;> fin_cases l <;> rfl
  have hloop : (strutGraph.sum strutGraph).glueLoops φ.matching = 0 := by
    rw [hm]
    decide
  rw [hloop, pow_zero, one_smul, strut_eq_of_strutGraph, strut_eq_of_strutGraph (Sum.inr b : C ⊕ C'), of_mul_of]
  let g : {z : Fin 2 ⊕ Fin 2 // φ.matching z = z} ≃ Fin 2 ⊕ Fin 2 :=
    Equiv.subtypeUnivEquiv fun z => by rw [hm]; rfl
  rw [← of_map ((strutGraph.sum strutGraph).glue φ.matching _) (Equiv.refl _) g φ.colour
    (Sum.elim ![Sum.inl a, Sum.inl a'] ![Sum.inr b, Sum.inr b']) (by
      rintro ⟨l | l, hl⟩ <;> fin_cases l <;> rfl)]
  refine congrArg (fun D => of k D _) (Diagram.ext fun z => ?_)
  rcases z with ⟨v | v, i⟩ | l
  · exact v.elim
  · exact v.elim
  apply Equiv.injective (Equiv.sumCongr (Equiv.refl ((Empty ⊕ Empty) × Fin 3)) g.symm)
  apply Diagram.glueIncl_injective φ.matching
  revert l
  simp only [Diagram.map_pair]
  intro l
  simp [Diagram.glueIncl_glue_pair, Diagram.glueEnd, hm, Diagram.chase_of_fixed, Diagram.legMap]
  rcases h : (strutGraph.sum strutGraph).pair (Sum.inr l) with z | z <;> exact h

/-- The gluing of two tripods that sends the leg `i` of one to the leg `-i` of the other. -/
def tripodMatching : Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3 :=
  Sum.elim (fun i => Sum.inr (-i)) fun i => Sum.inl (-i)

/-- **Two tripods with three different glued colours in opposite orders give the theta graph.** -/
theorem pairing_tripod_tripod :
    pairing k C C' (Fin 3) (of k Diagram.tripod fun l : Fin 3 => Sum.inr l)
        (of k Diagram.tripod fun l : Fin 3 => Sum.inr (-l)) =
      of k Diagram.theta (Empty.elim : Empty → C ⊕ C') := by
  classical
  set c : Fin 3 → C ⊕ Fin 3 := fun l => Sum.inr l with hc
  set d : Fin 3 → C' ⊕ Fin 3 := fun l => Sum.inr (-l) with hd
  let φ : ColourBijection c d :=
    ⟨{ toFun := fun x => ⟨-x.1, rfl⟩
       invFun := fun x => ⟨-x.1, rfl⟩
       left_inv := fun x => Subtype.ext (neg_neg x.1)
       right_inv := fun x => Subtype.ext (neg_neg x.1) },
      fun x => by simp [hc, hd]⟩
  refine (pairing_of_of_unique Diagram.tripod Diagram.tripod φ fun ψ => Subtype.ext
    (Equiv.ext fun x => Subtype.ext ?_)).trans ?_
  · have h := ψ.2 x
    simp only [hc, hd, Sum.getRight?_inr, Option.some.injEq] at h
    show (ψ.1 x).1 = -x.1
    rw [← h, neg_neg]
  have hm : φ.matching = tripodMatching := by
    funext z
    rcases z with l | l <;> rfl
  have hloop : (Diagram.tripod.sum Diagram.tripod).glueLoops φ.matching = 0 := by
    rw [hm]
    decide
  rw [hloop, pow_zero, one_smul]
  have : IsEmpty {z : Fin 3 ⊕ Fin 3 // φ.matching z = z} :=
    ⟨fun ⟨z, hz⟩ => by rcases z with l | l <;> simp [hm, tripodMatching] at hz⟩
  rw [← of_map ((Diagram.tripod.sum Diagram.tripod).glue φ.matching _) finSumFinEquiv
    (Equiv.equivEmpty _) φ.colour Empty.elim fun l => isEmptyElim l]
  refine congrArg (fun D => of k D _) (Diagram.ext fun z => ?_)
  rcases z with ⟨v, i⟩ | e
  swap
  · exact e.elim
  obtain ⟨w, rfl⟩ := finSumFinEquiv.surjective v
  rcases hw : ((Diagram.tripod.sum Diagram.tripod).glue φ.matching
    ((Diagram.tripod.sum Diagram.tripod).glueValid_of_involutive φ.matching_matching)).pair
      (Sum.inl (w, i)) with ⟨w', i'⟩ | l
  swap
  · exact isEmptyElim l
  have hend : (Diagram.tripod.sum Diagram.tripod).glueEnd tripodMatching (Sum.inl (w, i)) =
      Sum.inl (w', i') := by
    rw [← hm]
    have h := congrArg (Diagram.glueIncl φ.matching) hw
    rwa [Diagram.glueIncl_glue_pair] at h
  simp [hw]
  clear hw
  revert w i w' i'
  decide

end DiagramSpace

end FiniteTypeFoundations

end
