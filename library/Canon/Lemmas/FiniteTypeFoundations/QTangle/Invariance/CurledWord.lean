/-
Words of q-tangle diagrams with curls, drawn.
-/
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.CurlBlock

/-!
# Diagrams of words with curls

Curls put on the strands at points of the cuts of a diagram are drawn by stacking blocks of
straight strands with curls between its levels. The value is that of the diagram with the series
of the curls summed on the components through the points, and no bracket is changed.

## Main definitions

* `FiniteTypeFoundations.QTangleDecomposition.curledWord`: the word with curls.

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.exists_curled`.
-/

noncomputable section

namespace FiniteTypeFoundations

open StrandChord Kontsevich
open StrandChord.CompletedChordAlgebra (pull glue)
open Relations (frame)
open Autonomous.WordCat (Slab)

/-- Series on one strand commute. -/
theorem commute_one_strand {R : Type*} [CommRing R] (u v : CompletedChordAlgebra R (Fin 1)) : Commute u v := by
  rw [← QTangleDecomposition.pull_singleStrand_fin_one u 0]
  exact QTangleDecomposition.commute_completed_pull_single _ _ _

/-- A product of products of series on one strand may be taken in either order. -/
theorem prod_map_prod_map_comm {R : Type*} [CommRing R] {T S : Type}
    (f : T → S → CompletedChordAlgebra R (Fin 1)) (l : List T) (m : List S) :
    (l.map fun t => (m.map (f t)).prod).prod = (m.map fun s => (l.map fun t => f t s).prod).prod := by
  induction l with
  | nil => simp
  | cons t l ih =>
    rw [List.map_cons, List.prod_cons, ih]
    clear ih
    induction m with
    | nil => simp
    | cons s m ih =>
      simp only [List.map_cons, List.prod_cons] at ih ⊢
      rw [← ih, ← mul_assoc, ← mul_assoc]
      congr 1
      rw [mul_assoc, (commute_one_strand ((m.map (f t)).prod) _).eq, ← mul_assoc]

/-- A product over different places where one element has a property. -/
theorem prod_map_ite_unique {T M : Type*} [Monoid M] {l : List T} (hl : l.Nodup) (v : M)
    {p : T → Prop} [DecidablePred p] (hp : ∀ t ∈ l, ∀ t' ∈ l, p t → p t' → t = t')
    [d : Decidable (∃ t ∈ l, p t)] :
    (l.map fun t => if p t then v else 1).prod = if ∃ t ∈ l, p t then v else 1 := by
  induction l generalizing d with
  | nil => simp
  | cons t l ih =>
    rw [List.nodup_cons] at hl
    classical
    rw [List.map_cons, List.prod_cons,
      ih hl.2 fun a ha b hb => hp a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)]
    by_cases h : p t
    · have : ¬∃ u ∈ l, p u := fun ⟨u, hu, hpu⟩ =>
        hl.1 (hp t (List.mem_cons_self ..) u (List.mem_cons_of_mem _ hu) h hpu ▸ hu)
      simp [h, this]
    · simp [h]

namespace QTangleDecomposition

variable {X Y Z : Type} {R : Type*} [Field R] [Algebra ℚ R]

/-- The slabs of curls, their numbers given with their points, on one cut. -/
def cutCurls (S : List Bool) (L : List ((ℕ × ℕ) × ℕ)) : List (Slab TangleB.RibbonCat.sig) :=
  L.flatMap fun q => TangleB.twistSlabs q.2 (S.getD q.1.2 false) (S.take q.1.2) (S.drop (q.1.2 + 1))

/-- The word of a diagram with the given numbers of curls at the given points. -/
def curledWord (D : QTangleDecomposition X) (L : List ((ℕ × ℕ) × ℕ)) :
    List (Slab TangleB.RibbonCat.sig) :=
  ((List.range (D.levels.length + 1)).map fun j =>
    ((D.levels[j]?).map fun l => (levelSlab l).toList).getD [] ++
      cutCurls (((QTangle.dirs D.top D.levels).getD j []).map not)
        (L.filter fun q => decide (q.1.1 = j))).reverse.flatten

/-- The series of the curls on a component. -/
def curlsOn (D : QTangleDecomposition X)
    (L : List ((ℕ × ℕ) × ℕ)) (x : X) : CompletedChordAlgebra R (Fin 1) :=
  (L.map fun q => if q.1 ∈ D.walk x then frame true ^ q.2 else 1).prod

/-- A straight strand above a diagram is joined to the component through the point below it. -/
theorem IsLinkedStack.mem_walk_of_straight {D : QTangleDecomposition X} {P : QTangleDecomposition Y}
    {B : QTangleDecomposition Z} {c : X → List (Y ⊕ Z)} (h : D.IsLinkedStack P B c)
    (hP : P.levels = []) {x : X} {y : Y} (hy : Sum.inl y ∈ c x) :
    (0, (P.entryPlace y).2) ∈ D.walk x := by
  obtain ⟨hc, hw⟩ := P.eq_singleton_of_levels_eq_nil hP y
  have hi : (P.exitPlace y).2 = (P.entryPlace y).2 := by simp [exitPlace, hw]
  have he : (P.exitPlace y).1 = !(P.entryPlace y).1 := by
    have h1 : (P.exitPlace y).1 = P.isUp (0, (P.entryPlace y).2) := by simp [exitPlace, hw]
    have h2 : P.isUp ((P.walk y).headD (0, 0)) = !(P.entryPlace y).1 := P.isUp_head y
    rw [hw, List.headD_cons] at h2
    rw [h1, h2]
  cases hside : (P.entryPlace y).1 with
  | true =>
    obtain ⟨hx, hh⟩ := h.linkage.eq_head_of_startsOutside hy ⟨hc, hside⟩
    have hd := D.head_eq_of_entryPlace hx
    rw [h.entry x hx, hh] at hd
    simp only [Sum.elim_inl, hside, if_true] at hd
    exact hd ▸ D.walk_head_mem x
  | false =>
    obtain ⟨hx, hh⟩ := h.linkage.eq_last_of_endsOutside hy ⟨hc, by rw [he, hside]; rfl⟩
    have hd := D.last_eq_of_exitPlace hx
    rw [h.exit x hx, hh] at hd
    simp only [Sum.elim_inl, he, hside, Bool.not_false, if_true, hi] at hd
    exact hd ▸ D.walk_last_mem x

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {Φ : CompletedChordAlgebra R (Fin 3)}

/-- **Curls on the top line.** -/
theorem exists_topCurls (hΦ : IsAssociator R Φ) (hG : IsGroupLike Φ) (D : QTangleDecomposition X) (L : List ((ℕ × ℕ) × ℕ))
    (hL : ∀ q ∈ L, q.1 ∈ QTangle.points D.top D.levels ∧ q.1.1 = 0)
    (a : X → CompletedChordAlgebra R (Fin 1)) (D' : QTangleDecomposition Y)
    (h : TwistValue Φ a D D') :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (E : QTangleDecomposition W),
      E.slabWord = D'.slabWord ++ cutCurls (boundarySigns D.top) L ∧
      TwistValue Φ (fun x => a x * curlsOn D L x) D E := by
  induction L generalizing Y a with
  | nil =>
    exact ⟨Y, inferInstance, inferInstance, D', by simp [cutCurls], by simpa [curlsOn] using h⟩
  | cons q L ih =>
    obtain ⟨⟨j, i⟩, n⟩ := q
    obtain ⟨hp, rfl⟩ : (j, i) ∈ QTangle.points D.top D.levels ∧ j = 0 :=
      hL ((j, i), n) (List.mem_cons_self ..)
    have hi : i < (Level.signList D.top).length := by
      simpa [QTangle.dirs] using (mem_points_iff.mp hp).2
    obtain ⟨k, P, hPl, hPt, hPb⟩ := exists_of_levels D.top D.top [] rfl
    obtain ⟨c, hc⟩ := exists_isLinkedStack (D := D) (A := P) (B := D) (by simp [hPl]) hPt.symm hPb rfl
    obtain ⟨V, _, _, M, hM, hMv⟩ := exists_curlBlock hΦ hG D.top hi n P hPl hPt
    obtain ⟨m, E, c', hc', hE, -, -⟩ :=
      exists_stack M D' (by rw [← hMv.bottom, hPb]; exact h.top)
    have hv := hMv.stack hc hc' h
    have hprod : ∀ x, ((c x).map (Sum.elim (blockTwist P i n) a)).prod =
        a x * if (0, i) ∈ D.walk x then frame true ^ n else 1 := by
      intro x
      classical
      have hr : ∀ z, Sum.inr z ∈ c x ↔ z = x := by
        intro z
        have hz : ∀ {z'}, Sum.inr z' ∈ c x → z' = x := fun {z'} hz' => by
          have hm : (D.walk z').headD (0, 0) ∈ D.walk x := by
            refine (hc.walk x).perm.mem_iff.mpr (List.mem_flatMap.mpr ⟨_, hz', ?_⟩)
            simpa [stackPoints, hPl] using D.walk_head_mem z'
          exact (D.covers _ ((D.walk_nodup x).2 _ hm)).unique (D.walk_head_mem z') hm
        refine ⟨hz, fun e => ?_⟩
        subst e
        obtain ⟨t, ht, hm⟩ := List.mem_flatMap.mp
          ((hc.walk z).perm.mem_iff.mp (D.walk_head_mem z))
        rcases t with y | z'
        · simp [stackPoints, hPl] at hm
        · rwa [hz ht] at ht
      have hsplit : Sum.elim (blockTwist P i n) a = fun t : Fin k ⊕ X =>
          (if Sum.elim (fun y => decide ((P.entryPlace y).2 = i)) (fun _ => false) t then
            frame true ^ n else 1) * if t = .inr x then a x else
              Sum.elim (fun _ => 1) a t := by
        funext t
        rcases t with y | z
        · simp [blockTwist]
        · by_cases e : z = x
          · subst e; simp
          · simp [e]
      rw [hsplit]
      have hmul : ∀ (l : List (Fin k ⊕ X)) (f g : Fin k ⊕ X → CompletedChordAlgebra R (Fin 1)),
          (l.map fun t => f t * g t).prod = (l.map f).prod * (l.map g).prod := by
        intro l f g
        induction l with
        | nil => simp
        | cons t l ih =>
          simp only [List.map_cons, List.prod_cons, ih]
          exact (commute_one_strand (g t) _).mul_mul_mul_comm _ _
      rw [hmul]
      have hnd := hc.joining.toIsCutting.nodup x
      have h2 : ((c x).map fun t => if t = .inr x then a x else Sum.elim (fun _ => 1) a t).prod =
          a x := by
        rw [List.map_congr_left (g := fun t => if t = .inr x then a x else 1) fun t ht => by
          rcases t with y | z
          · simp
          · simp [(hr z).mp ht]]
        rw [prod_map_ite_unique hnd (a x) (fun t _ t' _ e e' => e.trans e'.symm),
          if_pos ⟨_, (hr x).mpr rfl, rfl⟩]
      rw [h2, (commute_one_strand _ (a x)).eq]
      refine congrArg (a x * ·) ?_
      rw [prod_map_ite_unique hnd]
      · refine if_congr ⟨?_, fun hm => ?_⟩ rfl rfl
        · rintro ⟨t, ht, hpt⟩
          rcases t with y | z
          · simp only [Sum.elim_inl, decide_eq_true_eq] at hpt
            exact hpt ▸ hc.mem_walk_of_straight hPl ht
          · simp at hpt
        · obtain ⟨y, hy, -⟩ := P.covers (0, i) (mem_points_iff.mpr
            ⟨Nat.zero_le _, by simpa [QTangle.dirs, hPl, hPt] using hi⟩)
          have hey : (P.entryPlace y).2 = i := by
            rw [(P.eq_singleton_of_levels_eq_nil hPl y).2, List.mem_singleton] at hy
            exact ((Prod.mk.inj hy).2).symm
          obtain ⟨x', hx'⟩ := hc.joining.toIsCutting.cover (Sum.inl y)
          have hm' := hc.mem_walk_of_straight hPl hx'
          rw [hey] at hm'
          obtain rfl : x' = x := (D.covers _ hp).unique hm' hm
          exact ⟨_, hx', by simp [hey]⟩
      · intro t _ t' _ e e'
        rcases t with y | z <;> rcases t' with y' | z' <;> simp at e e'
        have h1 := (P.eq_singleton_of_levels_eq_nil hPl y).2
        have h2 := (P.eq_singleton_of_levels_eq_nil hPl y').2
        rw [e] at h1
        rw [e'] at h2
        exact congrArg Sum.inl ((P.covers (0, i) ((P.walk_nodup y).2 _ (by simp [h1]))).unique
          (by simp [h1]) (by simp [h2]))
    rw [show (fun x => ((c x).map (Sum.elim (blockTwist P i n) a)).prod) = _ from funext hprod]
      at hv
    obtain ⟨W, _, _, E', hE', hv'⟩ := ih (fun q hq => hL q (List.mem_cons_of_mem _ hq)) _ E hv
    refine ⟨W, inferInstance, inferInstance, E', ?_, ?_⟩
    · rw [hE', hE, hM, List.append_assoc]
      rfl
    · simpa [curlsOn, mul_assoc] using hv'

/-- **Diagrams of words with curls.** -/
theorem exists_curled (hΦ : IsAssociator R Φ) (hG : IsGroupLike Φ) (D : QTangleDecomposition X) (L : List ((ℕ × ℕ) × ℕ))
    (hL : ∀ q ∈ L, q.1 ∈ QTangle.points D.top D.levels) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (E : QTangleDecomposition W),
      E.slabWord = curledWord D L ∧ TwistValue Φ (curlsOn D L) D E := by
  induction hk : D.levels.length generalizing X L with
  | zero =>
    have h0 : ∀ q ∈ L, q.1.1 = 0 := fun q hq => by
      have := (mem_points_iff.mp (hL q hq)).1
      omega
    obtain ⟨W, _, _, E, hE, hv⟩ := exists_topCurls hΦ hG D L (fun q hq => ⟨hL q hq, h0 q hq⟩)
      1 D (SameValue.refl D).twistValue
    refine ⟨W, inferInstance, inferInstance, E, ?_, by simpa using hv⟩
    have hf : L.filter (fun q => decide (q.1.1 = 0)) = L :=
      List.filter_eq_self.mpr fun q hq => by simp [h0 q hq]
    have hD : D.levels = [] := List.eq_nil_of_length_eq_zero hk
    rw [hE]
    simp [curledWord, slabWord, hD, hf, QTangle.dirs, boundarySigns]
  | succ k ih =>
    obtain ⟨l, ls, hD⟩ : ∃ l ls, D.levels = l :: ls := by
      rcases hD : D.levels with _ | ⟨l, ls⟩
      · simp [hD] at hk
      · exact ⟨l, ls, rfl⟩
    have hj := D.joins
    rw [hD, List.map_cons, List.map_cons, List.cons_append, List.cons.injEq] at hj
    obtain ⟨a, A, hAl, hAt, hAb⟩ := exists_of_levels D.top l.bottom [l] (by simp [hj.1])
    obtain ⟨b, B, hBl, hBt, hBb⟩ := exists_of_levels l.bottom D.bottom ls hj.2
    obtain ⟨c, hc⟩ := exists_isLinkedStack (D := D) (A := A) (B := B)
      (by rw [hD, hAl, hBl]; rfl) hAt.symm (hAb.trans hBt.symm) hBb.symm
    have hA1 : A.levels.length = 1 := by simp [hAl]
    let sh : ((ℕ × ℕ) × ℕ) → ((ℕ × ℕ) × ℕ) := fun q => ((q.1.1 - 1, q.1.2), q.2)
    set L' := (L.filter fun q => decide (0 < q.1.1)).map sh with hL'
    have hL'p : ∀ q ∈ L', q.1 ∈ QTangle.points B.top B.levels := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      simp only [List.mem_filter, decide_eq_true_eq] at hp
      have hm := hc.toIsStack.mem_points_of_ge ⟨p.1, hL p hp.1⟩ (by rw [hA1]; exact hp.2)
      simpa [sh, hA1] using hm
    obtain ⟨V, _, _, B', hB', hBv⟩ := ih B L' hL'p (by simpa [hD, hBl] using hk)
    obtain ⟨m, E₁, c', hc', hE₁, -, -⟩ :=
      exists_stack A B' (by rw [hAb, ← hBv.top, hBt])
    have hv := (SameValue.refl (Φ := Φ) A).twistValue.stack hc hc' hBv
    have hprod : ∀ x, ((c x).map (Sum.elim (1 : Fin a → CompletedChordAlgebra R (Fin 1)) (curlsOn B L'))).prod =
        curlsOn D (L.filter fun q => decide (0 < q.1.1)) x := by
      intro x
      classical
      have hf : Sum.elim (1 : Fin a → CompletedChordAlgebra R (Fin 1)) (curlsOn B L') = fun t : Fin a ⊕ Fin b => (L'.map fun q =>
          if Sum.elim (fun _ => false) (fun z => decide (q.1 ∈ B.walk z)) t then
            frame true ^ q.2 else 1).prod := by
        funext t
        rcases t with y | z <;> simp [curlsOn]
      rw [hf, prod_map_prod_map_comm, hL', List.map_map]
      unfold curlsOn
      refine congrArg List.prod (List.map_congr_left fun q hq => ?_)
      simp only [List.mem_filter, decide_eq_true_eq] at hq
      have hq1 : (A.levels.length + (q.1.1 - 1), q.1.2) = q.1 :=
        Prod.ext (by simp only; omega) rfl
      simp only [Function.comp_apply, sh]
      rw [prod_map_ite_unique (hc.joining.toIsCutting.nodup x)]
      · refine if_congr ⟨?_, fun hm => ?_⟩ rfl rfl
        · rintro ⟨t, ht, hpt⟩
          rcases t with y | z
          · simp at hpt
          · simp only [Sum.elim_inr, decide_eq_true_eq] at hpt
            rw [← hq1]
            exact (hc.walk x).perm.mem_iff.mpr (List.mem_flatMap.mpr
              ⟨_, ht, List.mem_map.mpr ⟨_, hpt, rfl⟩⟩)
        · obtain ⟨t, ht, hmt⟩ := List.mem_flatMap.mp ((hc.walk x).perm.mem_iff.mp hm)
          rcases t with y | z
          · simp [stackPoints, hA1] at hmt
            omega
          · obtain ⟨u, hu, hu'⟩ := List.mem_map.mp hmt
            rw [← hq1] at hu'
            simp only [Prod.mk.injEq, Nat.add_left_cancel_iff] at hu'
            refine ⟨_, ht, ?_⟩
            simp only [Sum.elim_inr, decide_eq_true_eq]
            rwa [show ((q.1.1 - 1, q.1.2) : ℕ × ℕ) = u from Prod.ext hu'.1.symm hu'.2.symm]
      · intro t _ t' _ e e'
        rcases t with y | z <;> rcases t' with y' | z' <;> simp at e e'
        exact congrArg Sum.inr ((B.covers _ ((B.walk_nodup z).2 _ e)).unique e e')
    rw [show (fun x => ((c x).map (Sum.elim (1 : Fin a → CompletedChordAlgebra R (Fin 1)) (curlsOn B L'))).prod) = _ from funext hprod] at hv
    obtain ⟨W, _, _, E, hE, hEv⟩ := exists_topCurls hΦ hG D
      (L.filter fun q => decide (q.1.1 = 0)) (fun q hq => by
        simp only [List.mem_filter, decide_eq_true_eq] at hq
        exact ⟨hL q hq.1, hq.2⟩) _ E₁ hv
    refine ⟨W, inferInstance, inferInstance, E, ?_, ?_⟩
    · rw [hE, hE₁, hB']
      unfold curledWord
      rw [hD, List.length_cons, hBl]
      conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.reverse_cons,
        List.flatten_append, List.map_map]
      rw [List.flatten_cons, List.flatten_nil, List.append_nil]
      rw [← List.append_assoc]
      refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) ?_
      · refine congrArg (fun f => List.flatten (List.reverse f)) (List.map_congr_left fun j _ => ?_)
        simp only [Function.comp_apply, List.getElem?_cons_succ, hBt]
        rw [show (QTangle.dirs D.top (l :: ls)).getD (j + 1) [] =
          (QTangle.dirs l.bottom ls).getD j [] from rfl]
        · congr 1
          simp only [hL', List.filter_map, List.filter_filter, sh, Function.comp_def]
          have hfl : (L.filter fun q => decide (q.1.1 - 1 = j) && decide (0 < q.1.1)) =
              L.filter fun q => decide (q.1.1 = j + 1) :=
            List.filter_congr fun q _ => by
              rw [← Bool.decide_and]
              exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
          rw [hfl]
          simp only [cutCurls, List.flatMap_map]
      · simp [slabWord, hAl]
      · simp [QTangle.dirs, boundarySigns]
    · convert hEv using 1
      funext x
      unfold curlsOn
      rw [← List.prod_append, ← List.map_append]
      refine ((List.Perm.map _ ?_).prod_eq' (List.pairwise_of_forall_mem_list fun u _ v _ =>
        commute_one_strand u v)).symm
      have hfl : (L.filter fun q => !decide (0 < q.1.1)) = L.filter fun q => decide (q.1.1 = 0) :=
        List.filter_congr fun q _ => by
          rw [← decide_not]
          exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
      rw [← hfl]
      exact List.filter_append_perm _ L

end QTangleDecomposition

end FiniteTypeFoundations

end
