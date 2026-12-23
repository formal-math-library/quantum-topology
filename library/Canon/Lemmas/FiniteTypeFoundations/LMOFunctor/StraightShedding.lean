import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.BesideValue
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.CircleShedding
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.CurlBlock
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Whisker

/-!
# A circle shed beside straight strands

Let a diagram on equal boundary words consist of arcs running straight through and of a circle
that integrates to `U±` times the empty series. With further straight strands beside, it sheds the
circle for straight strands, the arcs keeping their ends.

## Main results

* `FiniteTypeFoundations.exists_shedsCircle_straight`.
-/

noncomputable section

namespace FiniteTypeFoundations

open StrandChord Jacobi
open StrandChord.CompletedChordAlgebra (pull)
open Autonomous.WordCat (Slab IsPath)
open TangleB (RibbonCat)

namespace QTangleDecomposition

variable {X : Type}

/-- A straight strand is one point of its line. -/
theorem exists_walk_eq_singleton (P : QTangleDecomposition X) (h : P.levels = []) (x : X) :
    ∃ i, P.walk x = [(0, i)] ∧ P.closed x = false ∧ P.entryPlace x = (!P.isUp (0, i), i) ∧
      P.exitPlace x = (P.isUp (0, i), i) := by
  have h0 : ∀ s ∈ P.walk x, s.1 = 0 := fun s hs => by
    simpa [h] using (mem_points_iff.mp ((P.walk_nodup x).2 s hs)).1
  obtain ⟨a, l, hw⟩ := List.exists_cons_of_ne_nil (P.walk_ne_nil x)
  have ha : a = (0, a.2) := Prod.ext (h0 a (hw ▸ List.mem_cons_self)) rfl
  have hm : (0, a.2) ∈ P.walk x := ha ▸ hw ▸ List.mem_cons_self
  have hc := (P.top_mem_walk hm).1
  have hmap := (P.walk_arc x hc).2
  have hl : l = [] := by
    rw [hw] at hmap
    have hnone : QTangle.next? P.top P.levels a = none := by
      rw [ha]
      simp [QTangle.next?, h]
    rcases l with _ | ⟨b, l⟩
    · rfl
    · simp [hnone] at hmap
  subst hl
  refine ⟨a.2, by rw [hw, ← ha], hc, ?_, ?_⟩
  · simp [entryPlace, hw, ← ha]
  · simp [exitPlace, hw, ← ha]

/-- **Straight-through arcs and straight strands on one word correspond.** -/
theorem exists_equiv_straight {m n : ℕ} (T : QTangleDecomposition (Fin m ⊕ Fin 1))
    (hc : T.closed = Sum.isRight)
    (hthrough : ∀ i, T.exitPlace (.inl i) =
      (!(T.entryPlace (.inl i)).1, (T.entryPlace (.inl i)).2))
    (P : QTangleDecomposition (Fin n)) (hP : P.levels = []) (ht : P.top = T.top) :
    ∃ π : Fin m ≃ Fin n, ∀ i, P.closed (π i) = false ∧
      P.entryPlace (π i) = T.entryPlace (.inl i) ∧ P.exitPlace (π i) = T.exitPlace (.inl i) := by
  have hcP : ∀ x, P.closed x = false := fun x =>
    (P.exists_walk_eq_singleton hP x).choose_spec.2.1
  have hplaceP : ∀ x, ∃ i, (P.walk x).headD (0, 0) = (0, i) ∧
      P.entryPlace x = (!P.isUp (0, i), i) ∧ P.exitPlace x = (P.isUp (0, i), i) := fun x => by
    obtain ⟨i, hw, -, he, he'⟩ := P.exists_walk_eq_singleton hP x
    exact ⟨i, by simp [hw], he, he'⟩
  have hup : ∀ i, P.isUp (0, i) = T.isUp (0, i) := fun i => by
    simp [QTangleDecomposition.isUp, QTangle.isUp, QTangle.dirs, ht]
  -- every arc of `T` meets the top line at the number at which it begins and ends
  have htop : ∀ i : Fin m, (0, (T.entryPlace (.inl i)).2) ∈ T.walk (.inl i) ∧
      (T.entryPlace (.inl i)).1 = !T.isUp (0, (T.entryPlace (.inl i)).2) := fun i => by
    have hci : T.closed (.inl i) = false := by rw [hc]; rfl
    cases hs : (T.entryPlace (.inl i)).1 with
    | true =>
      have he := T.head_eq_of_entryPlace hci
      rw [hs, if_pos rfl] at he
      refine ⟨he ▸ T.walk_head_mem _, ?_⟩
      rw [← he, ← hs]
      rfl
    | false =>
      have he := T.last_eq_of_exitPlace hci
      rw [hthrough, hs] at he
      simp only [Bool.not_false, if_true] at he
      refine ⟨he ▸ T.walk_last_mem _, ?_⟩
      rw [← he, Bool.false_eq, Bool.not_eq_false',
        show T.isUp ((T.walk (.inl i)).getLastD (0, 0)) = (T.exitPlace (.inl i)).1 from rfl,
        hthrough, hs, Bool.not_false]
  have hpt : ∀ i : Fin m, (0, (T.entryPlace (.inl i)).2) ∈ QTangle.points P.top P.levels := fun i => by
    have := mem_points_iff.mp ((T.walk_nodup _).2 _ (htop i).1)
    rw [mem_points_iff]
    simpa [QTangle.dirs, ht] using this
  choose f hf hfu using fun i => P.covers _ (hpt i)
  have key : ∀ i, (P.walk (f i)).headD (0, 0) = (0, (T.entryPlace (.inl i)).2) := fun i => by
    obtain ⟨j, hw, -⟩ := P.exists_walk_eq_singleton hP (f i)
    have this : _ ∈ P.walk (f i) := hf i
    rw [hw, List.mem_singleton] at this
    rw [hw, ← this]
    rfl
  have hinj : Function.Injective f := fun i j e => by
    have hij : (T.entryPlace (.inl i)).2 = (T.entryPlace (.inl j)).2 :=
      (Prod.mk.inj ((key i).symm.trans (e ▸ key j))).2
    have hi := (htop i).1
    rw [hij] at hi
    exact Sum.inl_injective
      ((T.covers _ ((T.walk_nodup _).2 _ hi)).unique hi (htop j).1)
  have hsurj : Function.Surjective f := fun x => by
    obtain ⟨j, hj, -, -⟩ := hplaceP x
    have hm := hj ▸ P.walk_head_mem x
    have hp : (0, j) ∈ QTangle.points T.top T.levels := by
      have := mem_points_iff.mp ((P.walk_nodup x).2 _ hm)
      rw [mem_points_iff]
      simpa [QTangle.dirs, ← ht] using this
    obtain ⟨y, hy, -⟩ := T.covers _ hp
    have hy' := (T.top_mem_walk hy).1
    rw [hc] at hy'
    rcases y with i | i
    · refine ⟨i, ?_⟩
      have hij : (0, (T.entryPlace (.inl i)).2) = ((0 : ℕ), j) := by
        have h2 := (T.top_mem_walk hy).2
        cases hu : T.isUp (0, j) <;> rw [hu] at h2 <;>
          simp only [Bool.false_eq_true, if_false, if_true] at h2
        · rw [entryPlace, h2]
        · refine congrArg (Prod.mk 0) ((congrArg Prod.snd (hthrough i)).symm.trans ?_)
          rw [exitPlace, h2]
      exact (hfu i x (hij ▸ hm)).symm
    · simp at hy'
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun i => ⟨hcP _, ?_⟩⟩
  obtain ⟨j, hj, hen, hex⟩ := hplaceP (f i)
  obtain rfl : j = (T.entryPlace (.inl i)).2 := (Prod.mk.inj (hj.symm.trans (key i))).2
  change P.entryPlace (f i) = _ ∧ P.exitPlace (f i) = _
  rw [hen, hex, hup, hthrough]
  exact ⟨Prod.ext (htop i).2.symm rfl, Prod.ext (by rw [(htop i).2, Bool.not_not]) rfl⟩

end QTangleDecomposition

open QTangleDecomposition

variable {Φ : CompletedChordAlgebra ℚ (Fin 3)} {ε : ℤ}

/-- **A circle shed beside straight strands.** -/
theorem exists_shedsCircle_straight (hG : IsGroupLike Φ) {m : ℕ}
    (T : QTangleDecomposition (Fin m ⊕ Fin 1)) (htb : T.top = T.bottom) (hc : T.closed = Sum.isRight)
    (hthrough : ∀ i, T.exitPlace (.inl i) =
      (!(T.entryPlace (.inl i)).1, (T.entryPlace (.inl i)).2))
    (hT : IntegratesTo (Matrix.of fun _ _ : Fin 1 => (ε : ℚ))
      (T.withNu Φ fun x => T.numMinima x + if Sum.isRight x then 1 else 0) (unknotFactor Φ ε) 1)
    (pb : NonAssocWord Bool) :
    ∃ (n : ℕ) (A : QTangleDecomposition (Fin n ⊕ Fin 1)) (A' : QTangleDecomposition (Fin n)),
      ShedsCircle Φ ε 0 A A' ∧
      A.slabWord = T.slabWord.map (Slab.addRight (boundarySigns pb)) ∧ A'.slabWord = [] ∧
      A.top = T.top * pb ∧ A.bottom = T.top * pb ∧ A'.top = T.top * pb ∧
      A'.bottom = T.top * pb ∧
      (∀ x, A'.closed x = false ∧ A.entryPlace (.inl x) = A'.entryPlace x ∧
        A.exitPlace (.inl x) = A'.exitPlace x) := by
  obtain ⟨q, Q, hQl, hQt, hQb⟩ := exists_of_levels pb pb [] (by simp)
  obtain ⟨r, P, hPl, hPt, hPb⟩ := exists_of_levels T.top T.top [] (by simp)
  obtain ⟨π, hπ⟩ := exists_equiv_straight T hc hthrough P hPl hPt
  obtain ⟨M, hM⟩ := exists_isBeside T Q
  obtain ⟨M', hM'⟩ := exists_isBeside P Q
  let eA : (Fin m ⊕ Fin 1) ⊕ Fin q ≃ Fin (r + q) ⊕ Fin 1 :=
    ((Equiv.sumAssoc _ _ _).trans ((Equiv.sumCongr π (Equiv.sumComm _ _)).trans
      (Equiv.sumAssoc _ _ _).symm)).trans (Equiv.sumCongr finSumFinEquiv (Equiv.refl _))
  have hQc : ∀ x, Q.closed x = false := fun x =>
    (Q.exists_walk_eq_singleton hQl x).choose_spec.2.1
  have hsw : ∀ {Y : Type} (D : QTangleDecomposition Y), D.levels = [] → D.slabWord = [] := fun D h => by
    simp [slabWord, h]
  have hA'c : ∀ x, (M'.renamed finSumFinEquiv).closed x = false := fun x => by
    obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective x
    change M'.closed (finSumFinEquiv.symm (finSumFinEquiv y)) = false
    rw [finSumFinEquiv.symm_apply_apply, hM'.closed]
    rcases y with y | y
    · obtain ⟨i, rfl⟩ := π.surjective y
      exact (hπ i).1
    · exact hQc y
  have hAc : (M.renamed eA).closed =
      Sum.elim (M'.renamed finSumFinEquiv).closed fun _ => true := by
    funext z
    obtain ⟨y, rfl⟩ := eA.surjective z
    change M.closed (eA.symm (eA y)) = _
    rw [eA.symm_apply_apply, hM.closed]
    rcases y with (i | i) | y
    · simp [eA, hA'c, hc]
    · simp [eA, hc]
    · simp [eA, hA'c, hQc]
  refine ⟨r + q, M.renamed eA, M'.renamed finSumFinEquiv, ⟨hAc, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · set b := Q.withNu Φ Q.numMinima with hb
    have hb1 : b = 1 := withNu_of_levels_eq_nil Q hQl
    have hP1 : P.withNu Φ P.numMinima = 1 := withNu_of_levels_eq_nil P hPl
    have hj := hT.beside b (e := (Equiv.sumCongr π (Equiv.refl _)).trans finSumFinEquiv) (e' := eA)
      (fun c => by simp [eA]) (fun s => by simp [eA]) fun x => by simp [eA]
    rw [hb1] at hj
    simp only [map_one, mul_one] at hj
    refine ⟨_, _, hj, ?_, ?_, CompletedChordAlgebra.isComulSquare_one ℚ _,
      GradedCompletion.component_zero_one, ?_, ?_⟩
    · exact (T.isComulSquare_withNu hG.component_zero hG.isComulSquare _).pull _
    · rw [CompletedChordAlgebra.component_pull,
        LMOExamples.component_zero_withNu T Φ hG.component_zero, map_one]
    · rw [show (fun z => (M.renamed eA).numMinima z + Sum.elim (0 : Fin (r + q) → ℕ) (fun _ => 1) z) =
          fun z => Sum.elim (fun x => T.numMinima x + if Sum.isRight x then 1 else 0) Q.numMinima
            (eA.symm z) from funext fun z => by
          obtain ⟨y, rfl⟩ := eA.surjective z
          rw [numMinima_renamed, eA.symm_apply_apply, hM.numMinima_eq]
          rcases y with (i | i) | y <;> simp [eA],
        withNu_renamed, hM.withNu_eq, map_mul, CompletedChordAlgebra.pull_pull,
        CompletedChordAlgebra.pull_pull, ← hb, hb1]
      simp only [map_one, mul_one]
      rfl
    · rw [show (fun z => (M'.renamed finSumFinEquiv).numMinima z + (0 : Fin (r + q) → ℕ) z) =
          fun z => Sum.elim P.numMinima Q.numMinima (finSumFinEquiv.symm z) from funext fun z => by
          rw [numMinima_renamed, hM'.numMinima_eq]
          rfl,
        withNu_renamed, hM'.withNu_eq, hP1, ← hb, hb1]
      simp only [map_one, mul_one]
  · show M.slabWord = _
    rw [hM.slabWord_eq, hsw Q hQl, List.map_nil, List.nil_append, hQt]
  · show M'.slabWord = _
    rw [hM'.slabWord_eq, hsw Q hQl, hsw P hPl]
    simp
  · show M.top = _
    rw [hM.top, hQt]
  · show M.bottom = _
    rw [hM.bottom, hQb, htb]
  · show M'.top = _
    rw [hM'.top, hPt, hQt]
  · show M'.bottom = _
    rw [hM'.bottom, hPb, hQb]
  · intro z
    refine ⟨hA'c z, ?_⟩
    obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective z
    have hen : ∀ {Y Z : Type} (D : QTangleDecomposition Y) (e : Y ≃ Z) (y : Y),
        (D.renamed e).entryPlace (e y) = D.entryPlace y ∧
          (D.renamed e).exitPlace (e y) = D.exitPlace y := fun D e y => by
      simp [entryPlace, exitPlace, QTangleDecomposition.renamed, QTangleDecomposition.isUp]
    rw [(hen M' finSumFinEquiv y).1, (hen M' finSumFinEquiv y).2]
    rcases y with y | y
    · obtain ⟨i, rfl⟩ := π.surjective y
      rw [show (Sum.inl (finSumFinEquiv (Sum.inl (π i))) : Fin (r + q) ⊕ Fin 1) =
          eA (Sum.inl (Sum.inl i)) by simp [eA], (hen M eA _).1, (hen M eA _).2,
        hM.entryPlace_left (by rw [hc]; rfl), hM.exitPlace_left (by rw [hc]; rfl),
        hM'.entryPlace_left (hπ i).1, hM'.exitPlace_left (hπ i).1, (hπ i).2.1, (hπ i).2.2]
      exact ⟨rfl, rfl⟩
    · rw [show (Sum.inl (finSumFinEquiv (Sum.inr y)) : Fin (r + q) ⊕ Fin 1) =
          eA (Sum.inr y) by simp [eA], (hen M eA _).1, (hen M eA _).2,
        hM.entryPlace_right (hQc y), hM.exitPlace_right (hQc y),
        hM'.entryPlace_right (hQc y), hM'.exitPlace_right (hQc y)]
      simp [shiftPlace, hPt, hPb, ← htb]

end FiniteTypeFoundations

end
