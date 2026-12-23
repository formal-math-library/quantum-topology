import Canon.FiniteTypeFoundations.JacobiCategory.Gluing
import Canon.Lemmas.FiniteTypeFoundations.JacobiCategory.PairingValues
import Canon.Lemmas.FiniteTypeFoundations.JacobiCategory.Degree
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.TsAComp
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.TsAId
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.ExponentialShift
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.GroupLike

/-!
# Tests for the pairing that glues legs in all ways

Values of the pairing on struts and tripods, its symmetry, the source's form with one set of
colours, and the terms that can contribute to a given degree.
-/

noncomputable section

namespace FiniteTypeFoundations

open Jacobi

namespace JacobiCategoryGluingSanity

open DiagramSpace

universe u

variable {k : Type u} [CommRing k] {C C' S : Type}

/-! ### Diagrams -/

/-- Two struts glued at one end each give one strut on the remaining colours. -/
theorem pairing_struts :
    pairing ℚ (Fin 1) (Fin 1) (Fin 2) (strut ℚ (Sum.inl 0) (Sum.inr 1))
        (strut ℚ (Sum.inl 0) (Sum.inr 1)) = strut ℚ (Sum.inl 0) (Sum.inr 0) :=
  pairing_strut_strut 0 0 1

/-- Glued legs have one colour. -/
theorem pairing_struts_of_colours_ne :
    pairing ℚ (Fin 1) (Fin 1) (Fin 2) (strut ℚ (Sum.inl 0) (Sum.inr 0))
        (strut ℚ (Sum.inl 0) (Sum.inr 1)) = 0 :=
  pairing_strut_strut_of_ne 0 0 (by decide)

/-- All the legs of the glued colours must be glued. -/
theorem pairing_strut_empty :
    pairing ℚ (Fin 1) (Fin 1) (Fin 1) (strut ℚ (Sum.inl 0) (Sum.inr 0)) 1 = 0 :=
  pairing_strut_one 0 0

/-- Two empty diagrams give the empty diagram. -/
theorem pairing_empty : pairing ℚ (Fin 1) (Fin 1) (Fin 1) 1 1 = 1 := by
  classical
  rw [one_def]
  refine (pairing_of_of_unique (Diagram.nil (Fin 0) (Fin 0)) (Diagram.nil (Fin 0) (Fin 0))
    ⟨Equiv.equivOfIsEmpty _ _, fun a => isEmptyElim a.1⟩ fun ψ =>
      Subtype.ext (Equiv.ext fun a => isEmptyElim a.1)).trans ?_
  have hl : ∀ m : Fin 0 ⊕ Fin 0 → Fin 0 ⊕ Fin 0,
      ((Diagram.nil (Fin 0) (Fin 0)).sum (Diagram.nil (Fin 0) (Fin 0))).glueLoops m = 0 := fun m => by
    simp [Diagram.glueLoops, Finset.univ_eq_empty]
  rw [hl, pow_zero, one_smul,
    ← of_map _ (Equiv.equivOfIsEmpty _ (Fin 0)) (Equiv.equivOfIsEmpty _ (Fin 0)) _ Fin.elim0
      fun l => isEmptyElim l.1]
  exact congrArg (fun D => of ℚ D _) (Diagram.ext fun a => isEmptyElim a)

/-- Each way of gluing counts once: a strut with two ends of one glued colour meets two struts in
two ways. -/
theorem pairing_two_ways :
    pairing ℚ (Fin 1) (Fin 2) (Fin 1) (strut ℚ (Sum.inr 0) (Sum.inr 0))
        (strut ℚ (Sum.inl 0) (Sum.inr 0) * strut ℚ (Sum.inl 1) (Sum.inr 0)) =
      (2 : ℚ) • strut ℚ (Sum.inr 0) (Sum.inr 1) :=
  pairing_loopStrut_twoStruts 0 1 0

/-- With no leg to glue the result is the disjoint union. -/
theorem pairing_nothing_glued (a a' : C) (b b' : C') :
    pairing k C C' S (strut k (Sum.inl a) (Sum.inl a')) (strut k (Sum.inl b) (Sum.inl b')) =
      strut k (Sum.inl a) (Sum.inl a') * strut k (Sum.inr b) (Sum.inr b') :=
  pairing_strut_unglued a a' b b'

/-- Two tripods in opposite orders close up to the theta graph. -/
theorem pairing_tripods :
    pairing k C C' (Fin 3) (of k Diagram.tripod fun l : Fin 3 => Sum.inr l)
        (of k Diagram.tripod fun l : Fin 3 => Sum.inr (-l)) =
      of k Diagram.theta (Empty.elim : Empty → C ⊕ C') :=
  pairing_tripod_tripod

/-- The theta graph so obtained is not zero. -/
theorem pairing_tripods_ne_zero :
    pairing ℚ Empty Empty (Fin 3) (of ℚ Diagram.tripod fun l : Fin 3 => Sum.inr l)
        (of ℚ Diagram.tripod fun l : Fin 3 => Sum.inr (-l)) ≠ 0 := by
  intro h
  rw [pairing_tripod_tripod] at h
  have h' := congrArg (crossEval ℚ fun _ _ => 0) h
  rw [map_zero, crossEval_theta] at h'
  norm_num at h'

/-- Outside the domain of the source a circle without vertices gives zero. -/
theorem pairing_circle :
    pairing ℚ (Fin 1) (Fin 1) (Fin 1) (strut ℚ (Sum.inr 0) (Sum.inr 0))
        (strut ℚ (Sum.inr 0) (Sum.inr 0)) = 0 := by
  classical
  rw [strut_eq_of_strutGraph]
  refine (pairing_of_of strutGraph strutGraph).trans (Finset.sum_eq_zero fun φ _ => ?_)
  have hl : (strutGraph.sum strutGraph).glueLoops φ.matching ≠ 0 := by
    revert φ
    decide
  rw [zero_pow hl, zero_smul]

/-- When the first diagram is substantial in the glued colours no circle without vertices
arises, whatever the gluing: the value zero for such circles is outside the source's domain. -/
theorem glueLoops_eq_zero_of_substantial {V W L M : Type} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M]
    {c : L → C ⊕ S} {d : M → C' ⊕ S} (G : Diagram V L) (H : Diagram W M)
    (hG : IsSubstantial (Set.range Sum.inr) G c) (φ : ColourBijection c d) :
    (G.sum H).glueLoops φ.matching = 0 := by
  have hR : ∀ {a : L}, (c a).isRight → c a ∈ Set.range (Sum.inr : S → C ⊕ S) := fun {a} h => by
    rcases hc : c a with x | x
    · rw [hc] at h
      exact absurd h (by simp)
    · exact ⟨x, rfl⟩
  have hend : ∀ (a : L), (c a).isRight → ∀ n,
      Diagram.legMap φ.matching
          ((G.sum H).chase φ.matching n ((G.sum H).pair (Sum.inr (Sum.inl a)))) =
        (G.sum H).chase φ.matching n ((G.sum H).pair (Sum.inr (Sum.inl a))) := fun a ha n => by
    have hp : (G.sum H).pair (Sum.inr (Sum.inl a)) =
        Diagram.sumEquiv V W L M (Sum.inl (G.pair (Sum.inr a))) := rfl
    have hfix : Diagram.legMap φ.matching ((G.sum H).pair (Sum.inr (Sum.inl a))) =
        (G.sum H).pair (Sum.inr (Sum.inl a)) := by
      rw [hp]
      rcases hx : G.pair (Sum.inr a) with v | a'
      · rfl
      · have ha' : ¬ (c a').isRight := fun h => hG a a' hx ⟨hR ha, hR h⟩
        exact congrArg Sum.inr (by simp [ColourBijection.matching, ha'])
    rw [(G.sum H).chase_of_fixed _ _ hfix, hfix]
  unfold Diagram.glueLoops
  rw [Finset.card_eq_zero, Finset.image_eq_empty, Finset.filter_eq_empty_iff]
  intro l _ hne
  refine hne ?_
  rcases l with a | b
  · by_cases ha : (c a).isRight
    · obtain ⟨n, hn⟩ : ∃ n, Fintype.card (L ⊕ M) = n + 2 := by
        refine ⟨Fintype.card (L ⊕ M) - 2, ?_⟩
        have h1 : 0 < Fintype.card L := Fintype.card_pos_iff.mpr ⟨a⟩
        have h2 : 0 < Fintype.card M := Fintype.card_pos_iff.mpr ⟨(φ.1 ⟨a, ha⟩).1⟩
        rw [Fintype.card_sum]
        omega
      rw [hn]
      have hm : Diagram.legMap (V := V ⊕ W) φ.matching (Sum.inr (Sum.inl a)) ≠
          Sum.inr (Sum.inl a) := by
        simp [Diagram.legMap, ColourBijection.matching, ha]
      rw [Diagram.chase, if_neg hm]
      have hb : (G.sum H).pair (Diagram.legMap φ.matching (Sum.inr (Sum.inl a))) =
          Diagram.sumEquiv V W L M (Sum.inr (H.pair (Sum.inr (φ.1 ⟨a, ha⟩).1))) := by
        simp [Diagram.legMap, ColourBijection.matching, ha]
        rfl
      rw [hb]
      rcases hx : H.pair (Sum.inr (φ.1 ⟨a, ha⟩).1) with v | b'
      · rw [(G.sum H).chase_of_fixed _ _ rfl]
        rfl
      · by_cases hb' : (d b').isRight
        · have hy : Diagram.sumEquiv V W L M (Sum.inr (Sum.inr b')) = Sum.inr (Sum.inr b') := rfl
          have hm' : Diagram.legMap (V := V ⊕ W) φ.matching (Sum.inr (Sum.inr b')) =
              Sum.inr (Sum.inl (φ.1.symm ⟨b', hb'⟩).1) := by
            simp [Diagram.legMap, ColourBijection.matching, hb']
          rw [hy, Diagram.chase, if_neg (by rw [hm']; simp), hm']
          exact hend _ (φ.1.symm ⟨b', hb'⟩).2 n
        · have hfix : Diagram.legMap φ.matching
              (Diagram.sumEquiv V W L M (Sum.inr (Sum.inr b'))) =
                Diagram.sumEquiv V W L M (Sum.inr (Sum.inr b')) :=
            congrArg Sum.inr (by simp [ColourBijection.matching, hb'])
          rw [(G.sum H).chase_of_fixed _ _ hfix, hfix]
    · have hfix : Diagram.legMap (V := V ⊕ W) φ.matching (Sum.inr (Sum.inl a)) =
          Sum.inr (Sum.inl a) := congrArg Sum.inr (by simp [ColourBijection.matching, ha])
      rw [(G.sum H).chase_of_fixed _ _ hfix, hfix]
  · by_cases hb : (d b).isRight
    · obtain ⟨n, hn⟩ : ∃ n, Fintype.card (L ⊕ M) = n + 1 :=
        haveI : Nonempty (L ⊕ M) := ⟨Sum.inr b⟩
        Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
      have hm : Diagram.legMap (V := V ⊕ W) φ.matching (Sum.inr (Sum.inr b)) =
          Sum.inr (Sum.inl (φ.1.symm ⟨b, hb⟩).1) := by
        simp [Diagram.legMap, ColourBijection.matching, hb]
      rw [hn, Diagram.chase, if_neg (by rw [hm]; simp), hm]
      exact hend _ (φ.1.symm ⟨b, hb⟩).2 n
    · have hfix : Diagram.legMap (V := V ⊕ W) φ.matching (Sum.inr (Sum.inr b)) =
          Sum.inr (Sum.inr b) := congrArg Sum.inr (by simp [ColourBijection.matching, hb])
      rw [(G.sum H).chase_of_fixed _ _ hfix, hfix]

/-- The two sides may be exchanged. -/
theorem pairing_exchange (x : DiagramSpace k (C ⊕ S)) (y : DiagramSpace k (C' ⊕ S)) :
    pairing k C C' S x y = recolour k Sum.swap (pairing k C' C S y x) :=
  pairing_comm x y

/-- With one set `C` of colours on both sides the sum of the gluings stays on `C` after the two
copies are merged: the source's pairing, here on two struts. -/
theorem pairing_one_colour_set (a a' : C) (s : S) :
    recolour k (Sum.elim id id)
        (pairing k C C S (strut k (Sum.inl a) (Sum.inr s)) (strut k (Sum.inl a') (Sum.inr s))) =
      strut k a a' := by
  rw [pairing_strut_strut, recolour_strut]
  rfl

/-- The source's pairing on one set `C` of colours: for a diagram substantial in `S` and any
diagram, after the two copies of `C` are merged, the sum over the gluings of the glued diagrams,
each counted once and with no factor. -/
theorem pairing_source_form {V W L M : Type} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M] {c : L → C ⊕ S}
    {d : M → C ⊕ S} [Fintype (ColourBijection c d)] (G : Diagram V L) (H : Diagram W M)
    (hG : IsSubstantial (Set.range Sum.inr) G c) :
    recolour k (Sum.elim id id) (pairing k C C S (of k G c) (of k H d)) =
      ∑ φ : ColourBijection c d, of k ((G.sum H).glue φ.matching
        ((G.sum H).glueValid_of_involutive φ.matching_matching))
        (Sum.elim id id ∘ φ.colour) := by
  rw [pairing_of_of, map_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [glueLoops_eq_zero_of_substantial G H hG φ, pow_zero, one_smul, recolour_of]

/-- **The coproduct of a pairing is the pairing of the coproducts:** to split a glued diagram is to
split the two diagrams and glue the legs on each side. -/
theorem pairing_coproduct (x : DiagramSpace k (C ⊕ S)) (y : DiagramSpace k (C' ⊕ S)) :
    coproduct k (C ⊕ C') (pairing k C C' S x y) =
      recolour k (Equiv.sumSumSumComm C C C' C')
        (pairing k (C ⊕ C) (C' ⊕ C') (S ⊕ S)
          (recolour k (Equiv.sumSumSumComm C S C S) (coproduct k _ x))
          (recolour k (Equiv.sumSumSumComm C' S C' S) (coproduct k _ y))) :=
  coproduct_pairing x y

/-- Before the graphs are collected, the sum of the gluings of two families of legs is the pairing
of their classes. -/
theorem glueAll_eq_pairing {V W L M : Type} [Fintype V] [Fintype W] [Fintype L] [DecidableEq L]
    [Fintype M] [DecidableEq M] (G : Diagram V L) (H : Diagram W M) (c : L → C ⊕ S)
    (d : M → C' ⊕ S) :
    glueAll k c d (G.cls k) (H.cls k) = pairing k C C' S (of k G c) (of k H d) := by
  rw [pairing, lift_of, LinearMap.flip_apply, lift_of, LinearMap.flip_apply]

/-- For all combinations of graphs on two families of legs the sum of the gluings depends on their
classes in `A(C ⊕ S)` and `A(C' ⊕ S)` alone: it is the pairing of these classes.  So with one set
of colours, the two copies merged, it is the source's pairing on `A(C ∪ S)` with values in
`A(C)`. -/
theorem glueAll_source_domain {L M : Type} [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M]
    (c : L → C ⊕ S) (d : M → C ⊕ S) (x : Space k L) (y : Space k M) :
    recolour k (Sum.elim id id) (glueAll k c d x y) =
      recolour k (Sum.elim id id) (pairing k C C S (ofSpace k c x) (ofSpace k d y)) := by
  have h : glueAll k c d = (pairing k C C S).compl₁₂ (ofSpace k c) (ofSpace k d) :=
    Space.hom_ext fun n G => Space.hom_ext fun m H => by
      rw [LinearMap.compl₁₂_apply, ← Diagram.cls_fin n G, ← Diagram.cls_fin m H,
        ofSpace_cls,
        ofSpace_cls]
      exact glueAll_eq_pairing G H c d
  rw [h, LinearMap.compl₁₂_apply]

/-- The gluings of two tripods with three glued colours in opposite orders. -/
theorem glueAll_tripods :
    glueAll ℚ (fun l : Fin 3 => (Sum.inr l : Empty ⊕ Fin 3))
        (fun l : Fin 3 => (Sum.inr (-l) : Empty ⊕ Fin 3))
        (Diagram.tripod.cls ℚ) (Diagram.tripod.cls ℚ) =
      of ℚ Diagram.theta (Empty.elim : Empty → Empty ⊕ Empty) := by
  rw [glueAll_eq_pairing, pairing_tripod_tripod]

/-- Legs of different glued colours are never joined. -/
theorem glueAll_colours_ne :
    glueAll ℚ (![Sum.inl 0, Sum.inr 0] : Fin 2 → Fin 1 ⊕ Fin 2)
        (![Sum.inl 0, Sum.inr 1] : Fin 2 → Fin 1 ⊕ Fin 2)
        (strutGraph.cls ℚ) (strutGraph.cls ℚ) = 0 := by
  rw [glueAll_eq_pairing, ← strut_eq_of_strutGraph, ← strut_eq_of_strutGraph]
  exact pairing_strut_strut_of_ne 0 0 (by decide)

/-! ### Series -/

/-- The series of one strut. -/
def strutSeries (x y : C) : JacobiSeries k C :=
  GradedCompletion.ofHomogeneous _ 1 ⟨strut k x y, strut_mem_degreePart x y⟩

/-- Two series of struts pair to the series of one strut. -/
theorem series_pairing_struts :
    JacobiSeries.pairing ℚ (Fin 1) (Fin 1) (Fin 2) (strutSeries (Sum.inl 0) (Sum.inr 1))
        (strutSeries (Sum.inl 0) (Sum.inr 1)) = strutSeries (Sum.inl 0) (Sum.inr 0) := by
  refine GradedCompletion.ext fun n => ?_
  simp only [JacobiSeries.component_pairing, strutSeries,
    GradedCompletion.component_ofHomogeneous]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp only [Nat.mul_zero, zero_add, Finset.sum_range_one, if_neg (show (0 : ℕ) ≠ 1 by decide),
      map_zero]
  · rw [Finset.sum_eq_single 1, Finset.sum_eq_single 1]
    · simp only [if_true]
      show degreeProj n (pairing ℚ (Fin 1) (Fin 1) (Fin 2) (strut ℚ (Sum.inl 0) (Sum.inr 1))
        (strut ℚ (Sum.inl 0) (Sum.inr 1))) = if n = 1 then strut ℚ (Sum.inl 0) (Sum.inr 0) else 0
      rw [pairing_strut_strut, strut_eq_of_strutGraph, degreeProj_of, Fintype.card_eq_zero,
        Fintype.card_fin]
      exact if_congr (by omega) rfl rfl
    · intro j _ hj
      simp [hj]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
    · intro i _ hi
      simp [hi]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h

/-- Two terms of degree two can give a term of degree one: all six legs are glued. -/
theorem series_pairing_tripods :
    GradedCompletion.component _ 1 (JacobiSeries.pairing ℚ Empty Empty (Fin 3)
        (GradedCompletion.ofHomogeneous _ 2
          ⟨of ℚ Diagram.tripod (fun l : Fin 3 => (Sum.inr l : Empty ⊕ Fin 3)),
            of_mem_degreePart _ _ (by simp)⟩)
        (GradedCompletion.ofHomogeneous _ 2
          ⟨of ℚ Diagram.tripod (fun l : Fin 3 => (Sum.inr (-l) : Empty ⊕ Fin 3)),
            of_mem_degreePart _ _ (by simp)⟩)) =
      of ℚ Diagram.theta (Empty.elim : Empty → Empty ⊕ Empty) := by
  simp only [JacobiSeries.component_pairing,
    GradedCompletion.component_ofHomogeneous]
  rw [Finset.sum_eq_single 2, Finset.sum_eq_single 2]
  · simp only [if_true]
    rw [pairing_tripod_tripod, degreeProj_of, if_pos (by simp)]
  · intro j _ hj
    simp [hj]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

/-- A substantial term of degree above `7 n` adds nothing to the degree `n`. -/
theorem term_eq_zero_of_substantial {i n : ℕ} (hi : 7 * n < i) {x : DiagramSpace k (C ⊕ S)}
    (hx : x ∈ substantialPart k (Set.range Sum.inr)) (hd : x ∈ degreePart k (C ⊕ S) i)
    (y : DiagramSpace k (C' ⊕ S)) : degreeProj n (pairing k C C' S x y) = 0 := by
  have h0 : degreeTrunc k (C ⊕ S) (7 * n + 1) x = 0 := by
    refine degreePart_induction (P := fun z => degreeTrunc k _ (7 * n + 1) z = 0) hd (map_zero _)
      (fun a L _ _ G col ha => ?_) (fun u v hu hv => by rw [map_add, hu, hv, add_zero])
      (fun r u hu => by rw [map_smul, hu, smul_zero])
    rw [degreeTrunc_of, if_neg]
    rw [Fintype.card_fin]
    omega
  rw [← degreeProj_pairing_left (N := 7 * n + 1) (by omega) hx y, h0, map_zero,
    LinearMap.zero_apply, map_zero]

/-- On substantial series the bound is exact: any longer truncations have the same pairing in
degree `n`, so the map is the continuous extension of the pairing of diagrams. -/
theorem series_pairing_exact {x : JacobiSeries k (C ⊕ S)}
    (hx : x ∈ JacobiSeries.substantial k (Set.range Sum.inr)) (y : JacobiSeries k (C' ⊕ S))
    {n M : ℕ} (hM : 7 * n < M) :
    GradedCompletion.component _ n (JacobiSeries.pairing k C C' S x y) = degreeProj n
      (pairing k C C' S (∑ i ∈ Finset.range M, GradedCompletion.component _ i x)
        (∑ j ∈ Finset.range M, GradedCompletion.component _ j y)) :=
  JacobiSeries.component_pairing_of_lt y hx (by omega)

/-- The same holds when the second series is the substantial one. -/
theorem series_pairing_exact_right (x : JacobiSeries k (C ⊕ S)) {y : JacobiSeries k (C' ⊕ S)}
    (hy : y ∈ JacobiSeries.substantial k (Set.range Sum.inr)) {n M : ℕ} (hM : 7 * n < M) :
    GradedCompletion.component _ n (JacobiSeries.pairing k C C' S x y) = degreeProj n
      (pairing k C C' S (∑ i ∈ Finset.range M, GradedCompletion.component _ i x)
        (∑ j ∈ Finset.range M, GradedCompletion.component _ j y)) := by
  have h : GradedCompletion.component _ n (JacobiSeries.pairing k C C' S x y) =
      recolour k Sum.swap (GradedCompletion.component _ n (JacobiSeries.pairing k C' C S y x)) := by
    simp only [JacobiSeries.component_pairing, ← degreeProj_recolour, map_sum, ← pairing_comm]
    exact Finset.sum_comm
  rw [h, series_pairing_exact hy x hM, ← degreeProj_recolour, ← pairing_comm]

/-- The two series may be exchanged. -/
theorem series_pairing_exchange (x : JacobiSeries k (C ⊕ S)) (y : JacobiSeries k (C' ⊕ S)) :
    JacobiSeries.pairing k C C' S x y =
      JacobiSeries.recolour k Sum.swap (JacobiSeries.pairing k C' C S y x) := by
  refine GradedCompletion.ext fun n => ?_
  rw [JacobiSeries.recolour, GradedCompletion.component_map]
  simp only [JacobiSeries.component_pairing, ← degreeProj_recolour, map_sum, ← pairing_comm]
  exact Finset.sum_comm

/-- **The theorem of Jackson, Moffatt and Morales:** when one of two group-like series is
substantial in the glued colours, their pairing is group-like, and it is the exponential of a series
of connected diagrams. -/
theorem series_pairing_isGroupLike {x : JacobiSeries ℚ (C ⊕ S)} {y : JacobiSeries ℚ (C' ⊕ S)}
    (hx : JacobiSeries.IsGroupLike x) (hy : JacobiSeries.IsGroupLike y)
    (hs : x ∈ JacobiSeries.substantial ℚ (Set.range Sum.inr) ∨
      y ∈ JacobiSeries.substantial ℚ (Set.range Sum.inr)) :
    JacobiSeries.IsGroupLike (JacobiSeries.pairing ℚ C C' S x y) ∧
      ∃ z, JacobiSeries.connectedPart ℚ _ z = z ∧
        JacobiSeries.pairing ℚ C C' S x y = GradedCompletion.exp z := by
  have h : JacobiSeries.IsGroupLike (JacobiSeries.pairing ℚ C C' S x y) := by
    rcases hs with hs | hs
    · exact hx.pairing hy hs
    · rw [series_pairing_exchange]
      exact (hy.pairing hx hs).recolour _
  exact ⟨h, _, h.connectedPart_log, (GradedCompletion.exp_log h.1).symm⟩

/-- **The exponential of struts is a unit for the pairing:** glued to the exponential of the struts
that join each glued colour to its copy, a substantial series keeps all its terms, the glued
colours now standing for the kept copies. -/
theorem series_pairing_id [Algebra ℚ k] {g f : ℕ} (x : TsA k g f) :
    JacobiSeries.pairing k (Fin f) (Fin g) (Fin g) (JacobiSeries.recolour k Sum.swap x.1)
        (TsA.id k g).1 = JacobiSeries.recolour k Sum.swap x.1 := by
  have h := congrArg (fun z : TsA k g f => JacobiSeries.recolour k Sum.swap z.1) (TsA.comp_id x)
  simpa only [TsA.comp, JacobiSeries.recolour_recolour_apply, Sum.swap_swap_eq,
    JacobiSeries.recolour_id_apply] using h

/-- **The exponential shift:** to compose with a series that has a factor of struts from its glued
colours to its top ones is to add a combination of these top colours to each glued colour of the
first series before the gluing. -/
theorem series_pairing_shift {h g f : ℕ} (x : TsA ℚ g f) (y : TsA ℚ h g)
    (hy : y.1 ∈ JacobiSeries.substantial ℚ (Set.range Sum.inr)) (D : Matrix (Fin g) (Fin h) ℚ) :
    (TsA.comp x ⟨y.1 * TsA.expLink D, TsA.mul_mem y.2 (TsA.expLink_mem D)⟩).1 =
      JacobiSeries.recolour ℚ (Sum.elim id Sum.inl)
        (JacobiSeries.pairing ℚ (Fin h ⊕ Fin f) (Fin h) (Fin g)
          (JacobiSeries.mix (TsA.shiftedColours D) x.1) y.1) :=
  TsA.comp_mul_shiftExp x y hy D

/-- The series of two struts from kept colours to one glued colour. -/
def twoStrutSeries : JacobiSeries k (Fin 2 ⊕ Fin 1) :=
  GradedCompletion.ofHomogeneous _ (1 + 1)
    ⟨strut k (Sum.inl 0) (Sum.inr 0) * strut k (Sum.inl 1) (Sum.inr 0),
      SetLike.mul_mem_graded (strut_mem_degreePart _ _) (strut_mem_degreePart _ _)⟩

/-- Powers of the loop strut other than the first do not meet the two struts: the numbers of glued
legs differ. -/
theorem pairing_pow_loopStrut_twoStruts {i : ℕ} (hi : i ≠ 1) :
    pairing ℚ (Fin 1) (Fin 2) (Fin 1) (strut ℚ (Sum.inr 0) (Sum.inr 0) ^ i)
      (strut ℚ (Sum.inl 0) (Sum.inr 0) * strut ℚ (Sum.inl 1) (Sum.inr 0)) = 0 := by
  classical
  have hpow : ∀ i : ℕ, ∃ (V L : Type) (_ : Fintype V) (_ : Fintype L) (G : Diagram V L)
      (col : L → Fin 1 ⊕ Fin 1), strut ℚ (Sum.inr 0) (Sum.inr 0) ^ i = of ℚ G col ∧
        (∀ l, (col l).isRight = true) ∧ Fintype.card L = 2 * i := fun i => by
    induction i with
    | zero => exact ⟨Fin 0, Fin 0, inferInstance, inferInstance, Diagram.nil _ _, Fin.elim0,
        (pow_zero _).trans one_def, fun l => l.elim0, rfl⟩
    | succ i ih =>
      obtain ⟨V, L, _, _, G, col, hG, hcol, hcard⟩ := ih
      refine ⟨V ⊕ Empty, L ⊕ Fin 2, inferInstance, inferInstance, G.sum strutGraph,
        Sum.elim col ![Sum.inr 0, Sum.inr 0],
        by rw [pow_succ, hG, strut_eq_of_strutGraph, of_mul_of],
        fun l => ?_, by rw [Fintype.card_sum, hcard, Fintype.card_fin]; omega⟩
      rcases l with l | l
      · exact hcol l
      · fin_cases l <;> rfl
  obtain ⟨V, L, _, _, G, col, hG, hcol, hcard⟩ := hpow i
  rw [hG, strut_eq_of_strutGraph, strut_eq_of_strutGraph, of_mul_of]
  refine pairing_of_of_eq_zero G _ ⟨fun φ => hi ?_⟩
  have h := Fintype.card_congr φ.1
  have h2 : Fintype.card (GlueLeg (Sum.elim ![Sum.inl 0, Sum.inr 0] ![Sum.inl 1, Sum.inr 0] :
      Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 1)) = 2 := by decide
  have h1 : Fintype.card (GlueLeg col) = 2 * i :=
    (Fintype.card_congr (Equiv.subtypeUnivEquiv hcol)).trans hcard
  omega

/-- **A formal Gaussian integral:** the exponential of `a` times the loop strut of the glued colour,
paired with two struts that end in it, is `2 a` times the strut between their other ends, so for
`a = -1/(2 l)` it is the Gaussian integral `-l⁻¹` times that strut. -/
theorem series_pairing_gaussian (a : ℚ) :
    GradedCompletion.component _ 1 (JacobiSeries.pairing ℚ (Fin 1) (Fin 2) (Fin 1)
        (JacobiSeries.expStruts ℚ (Matrix.single (Sum.inr 0) (Sum.inr 0) a)) twoStrutSeries) =
      (2 * a) • strut ℚ (Sum.inr 0 : Fin 1 ⊕ Fin 2) (Sum.inr 1) := by
  classical
  have hA : strutsOfMatrix ℚ (Matrix.single (Sum.inr 0 : Fin 1 ⊕ Fin 1) (Sum.inr 0) a) =
      a • strut ℚ (Sum.inr 0) (Sum.inr 0) := by
    rw [strutsOfMatrix, Finset.sum_eq_single (Sum.inr 0), Finset.sum_eq_single (Sum.inr 0)]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  have hterm : ∀ i : ℕ, pairing ℚ (Fin 1) (Fin 2) (Fin 1)
      (GradedCompletion.component _ i
        (JacobiSeries.expStruts ℚ (Matrix.single (Sum.inr 0 : Fin 1 ⊕ Fin 1) (Sum.inr 0) a)))
      (strut ℚ (Sum.inl 0) (Sum.inr 0) * strut ℚ (Sum.inl 1) (Sum.inr 0)) =
      if i = 1 then (2 * a) • strut ℚ (Sum.inr 0) (Sum.inr 1) else 0 := by
    intro i
    rw [show GradedCompletion.component _ i
        (JacobiSeries.expStruts ℚ (Matrix.single (Sum.inr 0 : Fin 1 ⊕ Fin 1) (Sum.inr 0) a)) =
      algebraMap ℚ ℚ ((i.factorial : ℚ)⁻¹) •
        strutsOfMatrix ℚ (Matrix.single (Sum.inr 0 : Fin 1 ⊕ Fin 1) (Sum.inr 0) a) ^ i from
      JacobiSeries.component_exp_ofHomogeneous _ i, hA, smul_pow, map_smul, map_smul,
      LinearMap.smul_apply, LinearMap.smul_apply]
    rcases Nat.lt_trichotomy i 1 with hi | rfl | hi
    · rw [if_neg hi.ne, pairing_pow_loopStrut_twoStruts hi.ne, smul_zero, smul_zero]
    · rw [if_pos rfl, pow_one, pow_one, pairing_loopStrut_twoStruts 0 1 0]
      simp [smul_smul, mul_comm]
    · rw [if_neg hi.ne', pairing_pow_loopStrut_twoStruts hi.ne', smul_zero, smul_zero]
  rw [JacobiSeries.component_pairing]
  simp only [twoStrutSeries, GradedCompletion.component_ofHomogeneous]
  rw [Finset.sum_eq_single 1, Finset.sum_eq_single 2]
  · rw [if_pos rfl, hterm 1, if_pos rfl, map_smul, degreeProj_eq_self (strut_mem_degreePart _ _)]
  · intro j _ hj
    rw [if_neg hj, map_zero]
  · simp
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs
    · rw [hterm i, if_neg hi]
    · rw [map_zero]
  · simp

end JacobiCategoryGluingSanity

end FiniteTypeFoundations

end
