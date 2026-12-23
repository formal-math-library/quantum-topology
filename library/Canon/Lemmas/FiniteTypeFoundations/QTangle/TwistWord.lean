/-
The value of a diagram of a power of the twist of a word.
-/
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Assembly
import Canon.Lemmas.FiniteTypeFoundations.QTangle.ReversedValue
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.StackMarks
import Canon.Lemmas.FiniteTypeFoundations.QTangle.TwistBraid

/-!
# The value of the full twists of a word

A diagram whose word is a power of the twist of a word has no closed components, and its value is
the cable of the exponential of half the isolated chord, times the exponent, turned on the
components that run downwards. With curls added the word becomes that of a braid with curls,
whose value is known; the curls are then taken off again.

## Main results

* `FiniteTypeFoundations.withNu_twistWord`: the value.
-/

noncomputable section

namespace StrandChord.CompletedChordAlgebra

open StrandChord.Diagram

variable {R : Type*} [CommRing R] [Algebra ℚ R] {ι : Type*} [DecidableEq ι]

/-- Turning fixes the exponential of a fixed series. -/
theorem glue_turnAll_exp {x : CompletedChordAlgebra R ι}
    (hx : glue R (fun a => (a, 0)) (fun _ => true) x = x) :
    glue R (fun a => (a, 0)) (fun _ => true) (GradedCompletion.exp x) = GradedCompletion.exp x := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_glue, GradedCompletion.component_exp, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_smul, ← component_glue, glue_turnAll_pow, hx]

/-- Turning fixes half the isolated chord on one strand. -/
theorem glue_turnAll_halfChord_self :
    glue R (fun a : Fin 1 => (a, 0)) (fun _ => true) (halfChord R 0 0) = halfChord R 0 0 := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_glue, component_halfChord]
  split_ifs
  · rw [map_smul, ChordAlgebra.glue_of R (fun _ _ h => (Prod.mk.inj h).1),
      show glueSign (fun _ => true) (chord (0 : Fin 1) 0) = 1 by decide +kernel, one_smul,
      show (chord (0 : Fin 1) 0).glue (fun a => (a, 0)) (fun _ => true) = chord 0 0 by
        decide +kernel]
  · exact map_zero _

end StrandChord.CompletedChordAlgebra

namespace FiniteTypeFoundations

open StrandChord Jacobi Kontsevich
open StrandChord.CompletedChordAlgebra (pull glue halfChord component_zero_halfChord pull_halfChord
  commute_halfChord_self)
open GradedCompletion (exp component)
open Relations (frame)
open Autonomous.WordCat (Slab IsPath)
open TangleB (RibbonCat)
open QTangleDecomposition (TwistValue SameValue cutCurls curlsOn)

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

theorem component_zero_smul_halfChord {ι : Type*} [DecidableEq ι] (c : ℚ) (i : ι) :
    component (ChordAlgebra.degreePart ℚ ι) 0 (c • halfChord ℚ i i) = 0 := by
  rw [map_smul, component_zero_halfChord, smul_zero]

omit [DecidableEq Y] in
/-- A product of series on single strands is a product over all of them in any numbering. -/
theorem prod_single_equiv (π : Y ≃ X)
    (a : Y → CompletedChordAlgebra ℚ (Fin 1)) :
    (Finset.univ.toList.map fun y => pull ℚ (singleStrand (π y)) (a y)).prod =
      singles (a ∘ π.symm) := by
  have hp : (Finset.univ.toList.map π).Perm (Finset.univ.toList : List X) :=
    List.perm_of_nodup_nodup_toFinset_eq ((Finset.nodup_toList _).map π.injective)
      (Finset.nodup_toList _) (by ext x; simpa using π.surjective x)
  have h := (hp.map fun x => pull ℚ (singleStrand x) (a (π.symm x))).prod_eq' ?_
  · unfold singles
    rw [List.map_map] at h
    simpa [Function.comp_def] using h
  · exact List.pairwise_map.mpr (List.pairwise_of_forall fun x _ =>
      QTangleDecomposition.commute_completed_pull_single x _ _)

/-- Series on single strands, moved with a renaming of the strands. -/
theorem glue_singles_mul (π : Y ≃ X) (a : Y → CompletedChordAlgebra ℚ (Fin 1))
    (w : CompletedChordAlgebra ℚ Y) :
    glue ℚ (fun y => (π y, 0)) (fun _ => false) (singles a * w) =
      singles (a ∘ π.symm) * glue ℚ (fun y => (π y, 0)) (fun _ => false) w := by
  rw [← prod_single_equiv π a]
  exact QTangleDecomposition.glue_prod_single_mul (fun a b h => π.injective (Prod.mk.inj h).1) _
    (fun y => y) a w

/-- Exponentials of half the isolated chord on pieces slide to their components, also from
pieces that are turned. -/
theorem glue_prod_single_exp_mul {ι : Type} [Fintype ι] [DecidableEq ι] {p : ι → X × ℕ}
    (hp : Function.Injective p) (r : ι → Bool) (L : List ι) (c : ℚ)
    (w : CompletedChordAlgebra ℚ ι) :
    glue ℚ p r ((L.map fun i =>
        pull ℚ (singleStrand i) (exp (c • halfChord ℚ (0 : Fin 1) 0))).prod * w) =
      (L.map fun i =>
        pull ℚ (singleStrand (p i).1) (exp (c • halfChord ℚ (0 : Fin 1) 0))).prod *
        glue ℚ p r w := by
  have hid : Function.Injective fun i : ι => (i, 0) := fun a b h => (Prod.mk.inj h).1
  have key : ∀ u, glue ℚ p r u =
      glue ℚ p (fun _ => false) (glue ℚ (fun i => (i, 0)) r u) := fun u =>
    (CompletedChordAlgebra.glue_glue ℚ hid hp r (fun _ => false) hp (fun _ => rfl)
      (fun _ _ _ h => Or.inl h) (fun a => (Bool.xor_false _).symm) u).symm
  have hturn : glue ℚ (fun i => (i, 0)) r
      ((L.map fun i => pull ℚ (singleStrand i) (exp (c • halfChord ℚ (0 : Fin 1) 0))).prod * w) =
      (L.map fun i => pull ℚ (singleStrand i) (exp (c • halfChord ℚ (0 : Fin 1) 0))).prod *
        glue ℚ (fun i => (i, 0)) r w := by
    induction L with
    | nil => simp
    | cons i L ih =>
      rw [List.map_cons, List.prod_cons, mul_assoc, mul_assoc,
        QTangleDecomposition.glue_turn_pull_single_mul, ih]
      cases r i
      · rw [CompletedChordAlgebra.glue_self]
      · rw [CompletedChordAlgebra.glue_turnAll_exp (by
          rw [map_smul, CompletedChordAlgebra.glue_turnAll_halfChord_self])]
  rw [key, hturn, key]
  exact QTangleDecomposition.glue_prod_single_mul hp L id _ _

/-- The exponential of a multiple of half the isolated chord on every strand. -/
theorem singles_exp (N : ℕ) (c : ℚ) :
    singles (fun _ : Fin N => exp (c • halfChord ℚ (0 : Fin 1) 0)) =
      exp (c • ∑ i : Fin N, halfChord ℚ i i) := by
  rw [Finset.smul_sum, ← Finset.sum_map_toList]
  unfold singles
  induction Finset.univ.toList (α := Fin N) with
  | nil => simp [GradedCompletion.exp_zero]
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.sum_cons,
      GradedCompletion.exp_add (component_zero_smul_halfChord c i)
        (by
          rw [map_list_sum, List.map_map]
          exact List.sum_eq_zero fun z hz => by
            obtain ⟨j, -, rfl⟩ := List.mem_map.mp hz
            exact component_zero_smul_halfChord c j)
        ((commute_halfChord_self ℚ i _).smul_left c),
      StrandChord.CompletedChordAlgebra.pull_exp, map_smul, pull_halfChord]
    congr 3
    have hf : Finset.univ.filter (fun a => singleStrand i a = some (0 : Fin 1)) = {i} := by
      ext a
      by_cases h : a = i <;> simp [singleStrand, h]
    rw [hf, Finset.sum_singleton, Finset.sum_singleton]

/-- The cable of the exponential of half the isolated chord. -/
theorem pull_const_exp (N : ℕ) (c : ℚ) :
    pull ℚ (fun _ : Fin N => some (0 : Fin 1)) (exp (c • halfChord ℚ (0 : Fin 1) 0)) =
      singles (fun _ => exp (c • halfChord ℚ (0 : Fin 1) 0)) *
        exp (c • BraidRep.allChords ℚ N) := by
  rw [singles_exp, StrandChord.CompletedChordAlgebra.pull_exp, map_smul,
    BraidRep.pull_const_halfChord, smul_add,
    GradedCompletion.exp_add
      (by rw [map_smul, map_sum, Finset.sum_eq_zero fun i _ => component_zero_halfChord ℚ i i,
        smul_zero])
      (by rw [map_smul, BraidRep.component_zero_allChords, smul_zero])
      (((BraidRep.commute_allChords ℚ _).symm.smul_left c).smul_right c)]

/-- **The cable of the twist of one strand, turned on some strands.** -/
theorem glue_turn_pull_const_exp {N : ℕ} (e : Fin N ≃ X) (r : X → Bool) (c : ℚ) :
    glue ℚ (fun x => (x, 0)) r
        (pull ℚ (fun _ : X => some (0 : Fin 1)) (exp (c • halfChord ℚ (0 : Fin 1) 0))) =
      singles (fun _ => exp (c • halfChord ℚ (0 : Fin 1) 0)) *
        glue ℚ (fun a => (e a, 0)) (fun a => r (e a)) (exp (c • BraidRep.allChords ℚ N)) := by
  have he : Function.Injective fun a => (e a, 0) := fun a b h => e.injective (Prod.mk.inj h).1
  have hid : ∀ {Z : Type}, Function.Injective fun z : Z => (z, 0) := fun {Z} _ _ h =>
    (Prod.mk.inj h).1
  rw [show pull ℚ (fun _ : X => some (0 : Fin 1)) (exp (c • halfChord ℚ (0 : Fin 1) 0)) =
      glue ℚ (fun a => (e a, 0)) (fun _ => false) (pull ℚ (fun _ : Fin N => some (0 : Fin 1))
        (exp (c • halfChord ℚ (0 : Fin 1) 0))) by
    conv_rhs => rw [← CompletedChordAlgebra.pull_some ℚ (pull ℚ (fun _ : Fin N => some (0 : Fin 1))
        (exp (c • halfChord ℚ (0 : Fin 1) 0))),
      ← CompletedChordAlgebra.pull_glue ℚ hid he (g := fun x => some (e.symm x))
        (fun a s h => ⟨by simpa using h, rfl, rfl⟩)
        (fun s k h => ⟨s, rfl, e.symm_apply_eq.mp (Option.some.inj h) |>.symm⟩),
      CompletedChordAlgebra.glue_self, CompletedChordAlgebra.pull_pull]
    rfl,
    CompletedChordAlgebra.glue_glue ℚ he hid (fun _ => false) r he (t := fun a => r (e a))
      (fun _ => rfl) (fun a b h hlt => absurd hlt (lt_irrefl _))
      (fun _ => (Bool.false_xor _).symm),
    pull_const_exp]
  unfold singles
  rw [glue_prod_single_exp_mul he]
  exact congrArg (· * _) (prod_single_equiv e _)

/-- The first points of the top line. -/
def topMarks (k : ℕ) : List (ℕ × ℕ) := (List.range k).map fun i => (0, i)

/-- One curl at each of the first points of the top line. -/
def topCurlsOnce (k : ℕ) : List ((ℕ × ℕ) × ℕ) := (topMarks k).map fun q => (q, 1)

/-- One curl at each of the first points is the word of the curls of the twist, with the other
strands beside. -/
theorem cutCurls_topCurlsOnce (R : List Bool) : ∀ v : List Bool,
    cutCurls (v ++ R) (topCurlsOnce v.length) = (twistCurlWord v).map (Slab.addRight R)
  | [] => rfl
  | s :: w => by
    rw [twistCurlWord, List.map_append, List.map_map,
      TangleB.RibbonCat.twistSlabs_map_addRight,
      show (Slab.addRight R ∘ Slab.addLeft [s] : Slab RibbonCat.sig → Slab RibbonCat.sig) =
        Slab.addLeft [s] ∘ Slab.addRight R from rfl,
      ← List.map_map, ← cutCurls_topCurlsOnce R w]
    simp only [cutCurls, topCurlsOnce, topMarks, List.cons_append, List.length_cons,
      List.range_succ_eq_map, List.map_cons,
      List.flatMap_cons, List.map_map, List.flatMap_map, List.map_flatMap, Function.comp_def,
      List.getD_cons_zero, List.take_zero, List.drop_succ_cons, List.drop_zero,
      List.getD_cons_succ, List.take_succ_cons, TangleB.RibbonCat.twistSlabs_map_addLeft,
      List.nil_append, Nat.cast_one, Nat.succ_eq_add_one]

/-- The curls taken several times. -/
theorem cutCurls_replicate (S : List Bool) (L : List ((ℕ × ℕ) × ℕ)) (k : ℕ) :
    cutCurls S (List.replicate k L).flatten = (List.replicate k (cutCurls S L)).flatten := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, List.replicate_succ, List.flatten_cons, ← ih]
    exact List.flatMap_append

/-- The exponentials of multiples of a series are powers. -/
theorem val_zpow_exp {ι : Type} [DecidableEq ι] {z : CompletedChordAlgebra ℚ ι}
    (h0 : component (ChordAlgebra.degreePart ℚ ι) 0 z = 0) {u : (CompletedChordAlgebra ℚ ι)ˣ}
    (hu : u.val = exp z) (n : ℤ) : (u ^ n).val = exp ((n : ℚ) • z) := by
  have hk : ∀ k : ℕ, (u ^ k).val = exp ((k : ℚ) • z) := fun k => by
    rw [Units.val_pow_eq_pow_val, hu, Nat.cast_smul_eq_nsmul, GradedCompletion.exp_nsmul h0]
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, Int.cast_natCast, hk]
  · rw [zpow_neg, zpow_natCast, Int.cast_neg, Int.cast_natCast, neg_smul]
    refine (u ^ k).inv_eq_of_mul_eq_one_right ?_
    rw [hk, GradedCompletion.exp_mul_exp_neg (by rw [map_smul, h0, smul_zero])]

theorem wordBraid_map_addRight {H : Type*} [Group H] (f : ℕ → H) (R : List Bool)
    (W : List (Slab RibbonCat.sig)) : wordBraid f (W.map (Slab.addRight R)) = wordBraid f W := by
  rw [wordBraid, wordBraid, List.map_map]
  refine congrArg (fun l => List.prod (List.reverse l)) (List.map_congr_left fun s _ => ?_)
  obtain ⟨l, g, r⟩ := s
  cases g <;> rfl

theorem IsBraidWord.map_addRight {W : List (Slab RibbonCat.sig)} (h : IsBraidWord W)
    (R : List Bool) : IsBraidWord (W.map (Slab.addRight R)) := fun u hu => by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hu
  exact h s hs

namespace QTangleDecomposition

variable {Φ : CompletedChordAlgebra ℚ (Fin 3)}

omit [Fintype X] [DecidableEq X] in
/-- An arc whose two ends have the number `i` passes the top line at the point `i` alone. -/
theorem mem_walk_top_iff {G : QTangleDecomposition X} {x : X} (hx : G.closed x = false) {b : Bool}
    {i : ℕ} (hen : G.entryPlace x = (!b, i)) (hex : G.exitPlace x = (b, i)) {j : ℕ}
    (hp : (0, j) ∈ QTangle.points G.top G.levels) : (0, j) ∈ G.walk x ↔ j = i := by
  have hh := G.head_eq_of_entryPlace hx
  have hl := G.last_eq_of_exitPlace hx
  rw [hen] at hh
  rw [hex] at hl
  refine ⟨fun hm => ?_, ?_⟩
  · cases hu : G.isUp (0, j)
    · obtain ⟨y, hy, hy'⟩ := G.exists_arc_of_enters hp (by
        simp [QTangle.enters, show QTangle.isUp G.top G.levels (0, j) = false from hu])
      obtain rfl : y = x := (G.covers _ hp).unique (hy' ▸ List.head_mem _) hm
      rw [List.headD_eq_head?_getD, List.head?_eq_some_head (G.walk_ne_nil _), hy'] at hh
      exact congrArg Prod.snd hh
    · obtain ⟨y, hy, hy'⟩ := G.exists_arc_of_next?_eq_none hp (by
        simp [QTangle.next?, show QTangle.isUp G.top G.levels (0, j) = true from hu])
      obtain rfl : y = x := (G.covers _ hp).unique (hy' ▸ List.getLast_mem _) hm
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_getLast_of_ne_nil (G.walk_ne_nil _),
        hy'] at hl
      exact congrArg Prod.snd hl
  · rintro rfl
    cases b <;> simp only [Bool.not_true, Bool.not_false, if_true] at hh hl
    · exact hh ▸ G.walk_head_mem _
    · exact hl ▸ G.walk_last_mem _

omit [Fintype X] [DecidableEq X] in
/-- One series at the first points of the top line of such arcs. -/
theorem markSeries_topMarks {G : QTangleDecomposition X} {x : X} (hx : G.closed x = false) {b : Bool}
    {i : ℕ} (hen : G.entryPlace x = (!b, i)) (hex : G.exitPlace x = (b, i)) {k : ℕ}
    (hk : ∀ j < k, (0, j) ∈ QTangle.points G.top G.levels)
    (v : CompletedChordAlgebra ℚ (Fin 1)) :
    markSeries G v (topMarks k) x = if i < k then v else 1 := by
  classical
  unfold markSeries topMarks
  rw [List.map_map, List.map_congr_left (g := fun j => if j = i then v else 1)
      fun j hj => by simp [mem_walk_top_iff hx hen hex (hk j (List.mem_range.mp hj))],
    prod_map_ite_unique List.nodup_range v fun _ _ _ _ e e' => e.trans e'.symm]
  exact if_congr (by simp) rfl rfl

omit [Fintype X] [DecidableEq X] in
/-- Repeated curls at points. -/
theorem curlsOn_replicate (G : QTangleDecomposition X) (k : ℕ) (L : List (ℕ × ℕ)) (x : X) :
    curlsOn G (List.replicate k (L.map fun q => (q, 1))).flatten x =
      markSeries G (frame true) L x ^ k := by
  induction k with
  | zero => simp [curlsOn]
  | succ k ih =>
    rw [List.replicate_succ, List.flatten_cons, curlsOn, List.map_append, List.prod_append,
      pow_succ']
    refine congrArg₂ (· * ·) ?_ ih
    simp [markSeries, List.map_map, Function.comp_def]

omit [Fintype X] [DecidableEq X] in
/-- **The levels of a power of the twist beside strands** in the braid representation. -/
theorem exists_prod_stepEl_twist (hΦ : IsAssociator ℚ Φ) (G : QTangleDecomposition X) {v R : List Bool}
    {N : ℕ} (hN : (v ++ R).length = N) {n : ℤ} {Y : List (Slab RibbonCat.sig)}
    (hYb : IsBraidWord Y)
    (hYf : ∀ {H : Type} [Group H] (f : ℕ → H),
      wordBraid f Y = wordBraid f (twistBraidWord v) ^ n)
    (hG : G.slabWord = Y.map (Slab.addRight R)) (htb : G.top = G.bottom)
    (hv : boundarySigns G.bottom = v ++ R) :
    ∃ U : (CompletedChordAlgebra ℚ (Fin N))ˣ,
      (G.levels.map fun l : Level => l.shape.stepEl hΦ N [] [] 0).prod = SemidirectProduct.inl U ∧
      U.val = (wordComb hΦ N G.bottom).val *
        exp ((n : ℚ) • pull ℚ (firstStrands N v.length) (BraidRep.allChords ℚ v.length)) *
          (wordComb hΦ N G.bottom)⁻¹.val := by
  have hD : IsBraidWord G.slabWord := hG ▸ hYb.map_addRight R
  have hle : (Level.signList G.top).length ≤ N := by
    rw [htb, ← hN, ← hv, boundarySigns, List.length_map]
  obtain ⟨u, hu, hval⟩ := exists_braidRep_twistBraidWord hΦ v (N := N)
    (by rw [← hN, List.length_append]; omega)
  have h0 : component (ChordAlgebra.degreePart ℚ (Fin N)) 0
      (pull ℚ (firstStrands N v.length) (BraidRep.allChords ℚ v.length)) = 0 := by
    rw [CompletedChordAlgebra.component_pull, BraidRep.component_zero_allChords, map_zero]
  refine ⟨wordComb hΦ N G.bottom * u ^ n * (wordComb hΦ N G.bottom)⁻¹, ?_, ?_⟩
  · rw [prod_stepEl_levels hΦ N (G.joins : IsChainOf G.levels G.top G.bottom)
      (fun l hl => isBraidWord_levelSlab hD hl) hle,
      show (G.levels.map fun l => (levelSlab l).toList).reverse.flatten = _ from hG,
      wordBraid_map_addRight, hYf, map_zpow, hu, ← map_zpow, htb, ← map_inv, ← map_mul, ← map_mul]
  · rw [Units.val_mul, Units.val_mul, val_zpow_exp h0 hval]

/-- **A diagram of the braid of a power of the twist beside strands**, and its components. -/
theorem exists_twistBraidDiagram (hΦ : IsAssociator ℚ Φ) {v R : List Bool} {N : ℕ}
    (hN : (v ++ R).length = N) {u : NonAssocWord Bool} (hu : boundarySigns u = v ++ R) {n : ℤ}
    {Y : List (Slab RibbonCat.sig)} (hYb : IsBraidWord Y)
    (hYf : ∀ {H : Type} [Group H] (f : ℕ → H),
      wordBraid f Y = wordBraid f (twistBraidWord v) ^ n)
    (hY : IsPath v Y v) :
    ∃ (m : ℕ) (G : QTangleDecomposition (Fin m)) (e : Fin N ≃ Fin m),
      G.slabWord = Y.map (Slab.addRight R) ∧ G.top = u ∧ G.bottom = u ∧ G.numMinima = 0 ∧
      (∀ a, G.closed (e a) = false ∧
        G.entryPlace (e a) = (!G.isUp (0, (a : ℕ)), (a : ℕ)) ∧
        G.exitPlace (e a) = (G.isUp (0, (a : ℕ)), (a : ℕ))) ∧
      G.compositeValue Φ = glue ℚ (fun a => (e a, 0)) (fun a => !G.isUp (0, (a : ℕ)))
        ((wordComb hΦ N u).val *
          exp ((n : ℚ) • pull ℚ (firstStrands N v.length) (BraidRep.allChords ℚ v.length)) *
            (wordComb hΦ N u)⁻¹.val) := by
  subst hN
  rcases eq_or_ne (v ++ R) [] with hnil | hne
  · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hnil
    obtain rfl : Y = [] := by
      rcases Y with _ | ⟨s, Y⟩
      · rfl
      · obtain ⟨g, hg⟩ := hYb s (List.mem_cons_self ..)
        obtain ⟨l, gen, r⟩ := s
        obtain rfl : gen = Autonomous.WordCat.Gen.box (S := RibbonCat.sig) g := hg
        have := congrArg List.length hY.1
        simp [Slab.src, Autonomous.WordCat.Gen.dom, RibbonCat.sig] at this
    obtain ⟨m, G, hl, ht, hb⟩ := exists_of_levels u u [] rfl
    have hlen : (Level.signList G.top).length = 0 := by
      simpa [ht, boundarySigns] using congrArg List.length hu
    have hD : IsBraidWord G.slabWord := by simp [slabWord, hl, IsBraidWord]
    have : IsEmpty (Fin m) := ⟨fun x => absurd
      ((mem_points_braid hD hlen).mp ((G.walk_nodup x).2 _ (G.walk_head_mem x))).2
      (Nat.not_lt_zero _)⟩
    have : IsEmpty (Fin ([] ++ [] : List Bool).length) := Fin.isEmpty
    have : IsEmpty G.Strand := ⟨fun s => isEmptyElim (G.piece s).1⟩
    refine ⟨m, G, Equiv.equivOfIsEmpty _ _, by simp [slabWord, hl], ht, hb,
      funext fun x => isEmptyElim x, fun a => isEmptyElim a, ?_⟩
    have h0 : pull ℚ (firstStrands ([] ++ [] : List Bool).length ([] : List Bool).length)
        (BraidRep.allChords ℚ ([] : List Bool).length) = 0 := by simp [BraidRep.allChords]
    rw [compositeValue, h0, smul_zero, GradedCompletion.exp_zero, mul_one, ← Units.val_mul,
      mul_inv_cancel, Units.val_one]
    simp [hl, CompletedChordAlgebra.glue_one, Function.injective_of_subsingleton]
  have : NeZero (v ++ R).length := ⟨fun h => hne (List.length_eq_zero_iff.mp h)⟩
  obtain ⟨m, G, hG, ht, hb⟩ := exists_slabWord_eq (t := u) (b := u)
    (W := Y.map (Slab.addRight R)) (hu.symm ▸ IsPath.addRight R hY)
  have hD : IsBraidWord G.slabWord := hG ▸ hYb.map_addRight R
  have hlen : (Level.signList G.top).length = (v ++ R).length := by
    simp [ht, ← hu, boundarySigns]
  obtain ⟨U, hU, hval⟩ := exists_prod_stepEl_twist hΦ G rfl hYb hYf hG (ht.trans hb.symm)
    (hb.symm ▸ hu)
  have hpure :
      (G.levels.map fun l : Level => l.shape.stepPerm (v ++ R).length [] [] 0).prod = 1 := by
    have h := congrArg SemidirectProduct.rightHom hU
    rw [map_list_prod, List.map_map, SemidirectProduct.rightHom_inl] at h
    exact h
  obtain ⟨e, he, hval'⟩ := exists_strands hD hlen hΦ hpure
  refine ⟨m, G, e, hG, ht, hb, funext fun x => ?_, he, ?_⟩
  · rw [numMinima_eq_countP]
    refine List.countP_eq_zero.mpr fun s hs => absurd hs ?_
    simp [cupPoints_eq_nil fun l hl => isBraidWord_levelSlab hD hl]
  · rw [hval', hU, SemidirectProduct.left_inl, hval, hb]

/-- **A diagram of a power of the twist has the value of the braid, twisted by the exponential
of half the isolated chord, times the exponent, on each strand that is twisted.** -/
theorem twistValue_twistBraid (hΦ : IsAssociator ℚ Φ) (hG : IsGroupLike Φ) {v R : List Bool}
    {n : ℤ} {a b : ℕ} (hn : n + a = b) {W Y : List (Slab RibbonCat.sig)} (hW : IsPath v W v)
    (hY : IsPath v Y v) (ha : IsPath v (List.replicate a (twistCurlWord v)).flatten v)
    (hb : IsPath v (List.replicate b (twistCurlWord v)).flatten v)
    (heq : RibbonCat.ofWord _ (hW.append ha) = RibbonCat.ofWord _ (hY.append hb))
    {m : ℕ} {G : QTangleDecomposition (Fin m)} (hGw : G.slabWord = Y.map (Slab.addRight R))
    (htb : G.top = G.bottom) (hv : boundarySigns G.bottom = v ++ R)
    (e : Fin (v ++ R).length ≃ Fin m)
    (he : ∀ i, G.closed (e i) = false ∧
      G.entryPlace (e i) = (!G.isUp (0, (i : ℕ)), (i : ℕ)) ∧
      G.exitPlace (e i) = (G.isUp (0, (i : ℕ)), (i : ℕ)))
    (M : QTangleDecomposition X) (hM : M.slabWord = W.map (Slab.addRight R)) (hMt : M.top = G.top)
    (hMb : M.bottom = G.bottom) :
    TwistValue Φ
      (markSeries G (exp ((n : ℚ) • halfChord ℚ (0 : Fin 1) 0)) (topMarks v.length)) G M := by
  set h' := halfChord ℚ (0 : Fin 1) 0
  set L := fun k : ℕ => (List.replicate k (topCurlsOnce v.length)).flatten with hLdef
  have hpts : ∀ {Z : Type} (E : QTangleDecomposition Z), boundarySigns E.top = v ++ R →
      ∀ j < v.length, (0, j) ∈ QTangle.points E.top E.levels := by
    intro Z E hE j hj
    refine mem_points_iff.mpr ⟨Nat.zero_le _, ?_⟩
    have : (Level.signList E.top).length = v.length + R.length := by
      simpa [boundarySigns] using congrArg List.length hE
    simpa [QTangle.dirs] using Nat.lt_of_lt_of_le hj (this ▸ Nat.le_add_right _ _)
  have hLen : ∀ {Z : Type} (E : QTangleDecomposition Z), boundarySigns E.top = v ++ R → ∀ k, ∀ q ∈ L k,
      q.1 ∈ QTangle.points E.top E.levels ∧ q.1.1 = 0 := by
    intro Z E hE k q hq
    obtain ⟨l, hl, hq⟩ := List.mem_flatten.mp hq
    rw [List.eq_of_mem_replicate hl] at hq
    obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hq
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq'
    exact ⟨hpts E hE j (List.mem_range.mp hj), rfl⟩
  have hGv : boundarySigns G.top = v ++ R := by rw [htb, hv]
  have hMv : boundarySigns M.top = v ++ R := by rw [hMt, hGv]
  obtain ⟨Z, _, _, E, hE, hEv⟩ := exists_topCurls hΦ hG G (L b) (hLen G hGv b) 1 G
    (SameValue.refl G).twistValue
  obtain ⟨Z', _, _, E', hE', hEv'⟩ := exists_topCurls hΦ hG M (L a) (hLen M hMv a) 1 M
    (SameValue.refl M).twistValue
  simp only [Pi.one_apply, one_mul] at hEv hEv'
  rw [hGw, cutCurls_replicate, hGv, cutCurls_topCurlsOnce, ← List.map_replicate,
    ← List.map_flatten, ← List.map_append] at hE
  rw [hM, cutCurls_replicate, hMv, cutCurls_topCurlsOnce, ← List.map_replicate,
    ← List.map_flatten, ← List.map_append] at hE'
  have hp := IsPath.addRight R (hY.append hb)
  have hp' := IsPath.addRight R (hW.append ha)
  have hsame : SameValue Φ E E' := wordsAgree_of_ofWord_eq hΦ hG hp hp'
    (by rw [RibbonCat.ofWord_map_addRight R (hY.append hb) hp,
      RibbonCat.ofWord_map_addRight R (hW.append ha) hp', heq])
    Z Z' E E' hE hE' (by rw [← hEv.top, ← hEv'.top, hMt])
    (by rw [← hEv.bottom, ← hEv'.bottom, hMb])
  obtain ⟨π, hπ, hj⟩ := (hEv.trans_sameValue hsame).exists_join_twisted hEv'
  refine ⟨hMt.symm, hMb.symm, π, hπ, fun d => ?_⟩
  set σ := fun (i : Fin (v ++ R).length) (c : ℚ) => if (i : ℕ) < v.length then exp (c • h') else 1
  have hframe : ∀ k : ℕ, frame true ^ k = exp ((k : ℚ) • h') := fun k => by
    show exp h' ^ k = _
    rw [Nat.cast_smul_eq_nsmul, GradedCompletion.exp_nsmul (component_zero_halfChord _ _ _)]
  have hcG : ∀ i, curlsOn G (L b) (e i) = σ i b := fun i => by
    obtain ⟨hi, hen, hex⟩ := he i
    rw [show L b = (List.replicate b ((topMarks v.length).map fun q => (q, 1))).flatten from rfl,
      curlsOn_replicate, markSeries_topMarks hi hen hex (hpts G hGv), ite_pow, one_pow, hframe]
  have hcM : ∀ i, curlsOn M (L a) (π.symm (e i)) = σ i a := fun i => by
    obtain ⟨hi, hen, hex⟩ := he i
    have hi' : M.closed (π.symm (e i)) = false := by
      rw [← hi, ← hπ.closed, π.apply_symm_apply]
    have hen' := hπ.entry _ hi'
    have hex' := hπ.exit _ hi'
    rw [π.apply_symm_apply] at hen' hex'
    rw [show L a = (List.replicate a ((topMarks v.length).map fun q => (q, 1))).flatten from rfl,
      curlsOn_replicate,
      markSeries_topMarks hi' (hen'.symm.trans hen) (hex'.symm.trans hex) (hpts M hMv),
      ite_pow, one_pow, hframe]
  have hmarks : ∀ i, markSeries G (exp ((n : ℚ) • h')) (topMarks v.length) (e i) =
      σ i n := fun i =>
    markSeries_topMarks (he i).1 (he i).2.1 (he i).2.2 (hpts G hGv) _
  have hσ : ∀ i (p q : ℚ), σ i p * σ i q = σ i (p + q) := fun i p q => by
    simp only [σ]
    split_ifs
    · rw [add_smul, GradedCompletion.exp_add (component_zero_smul_halfChord _ _)
        (component_zero_smul_halfChord _ _) (((Commute.refl h').smul_left _).smul_right _)]
    · exact one_mul _
  set ρ := (π.trans e.symm : X ≃ Fin (v ++ R).length) with hρ
  have hX : ∀ x, e (ρ x) = π x := fun x => by simp [hρ]
  have key : completedChordsToJacobi ℚ M.closed
      (singles (fun x => σ (ρ x) a) * M.withNu Φ M.numMinima) =
      completedChordsToJacobi ℚ M.closed (singles (fun x => σ (ρ x) b) *
        glue ℚ (fun z => (π.symm z, 0)) (fun _ => false) (G.withNu Φ G.numMinima)) := by
    rw [show (fun x => σ (ρ x) b) = curlsOn G (L b) ∘ π.symm.symm from
        funext fun x => by rw [← hcG]; simp [hX],
      ← glue_singles_mul π.symm,
      show (fun x => σ (ρ x) a) = curlsOn M (L a) from funext fun x => by rw [← hcM, hX]; simp]
    refine Subtype.ext (funext fun d => ?_)
    rw [hπ.completedChordsToJacobi_glue]
    exact hj d
  have h2 := completedChordsToJacobi_singles_congr (Finset.univ.toList (α := X)) id
    (fun x => σ (ρ x) (-(a : ℚ))) key
  change completedChordsToJacobi ℚ M.closed (singles (fun x => σ (ρ x) (-(a : ℚ))) * _) =
    completedChordsToJacobi ℚ M.closed (singles (fun x => σ (ρ x) (-(a : ℚ))) * _) at h2
  rw [← mul_assoc, ← singles_mul, ← mul_assoc, ← singles_mul] at h2
  simp only [hσ, neg_add_cancel] at h2
  rw [show (fun x => σ (ρ x) (0 : ℚ)) = (1 : X → _) from funext fun x => by
      simp [σ, GradedCompletion.exp_zero],
    singles_one, one_mul, show -(a : ℚ) + b = n by rw [← Int.cast_natCast b, ← hn]; push_cast; ring,
    show (fun x => σ (ρ x) (n : ℚ)) =
        markSeries G (exp ((n : ℚ) • h')) (topMarks v.length) ∘ π.symm.symm from
      funext fun x => by rw [← hmarks]; simp [hX],
    ← glue_singles_mul π.symm] at h2
  rw [integral, h2, hπ.completedChordsToJacobi_glue]
  rfl

end QTangleDecomposition

variable {Φ : CompletedChordAlgebra ℚ (Fin 3)}

open QTangleDecomposition in
/-- **The value of the full twists of a word.** -/
theorem withNu_twistWord (hΦ : IsAssociator ℚ Φ) (hG : IsGroupLike Φ) (v : List Bool) (n : ℤ)
    (W : List (Slab RibbonCat.sig)) (h : IsPath v W v)
    (hW : RibbonCat.ofWord W h = (RibbonCat.twistWordAut v ^ n).hom) (D : QTangleDecomposition X)
    (hD : D.slabWord = W) (htb : D.top = D.bottom) (hv : boundarySigns D.bottom = v) :
    D.closed = (fun _ => false) ∧
    completedChordsToJacobi ℚ (fun _ : X => false) (D.withNu Φ D.numMinima) =
      completedChordsToJacobi ℚ (fun _ : X => false)
        (glue ℚ (fun x : X => (x, 0)) (fun x => !D.isUp ((D.walk x).headD (0, 0)))
          (pull ℚ (fun _ : X => some (0 : Fin 1))
            (exp ((n : ℚ) • halfChord ℚ (0 : Fin 1) 0)))) := by
  obtain ⟨Y, hYb, hYf, hY, ha, hb, heq⟩ := exists_twist_zpow_words v
    (a := n.natAbs) (b := (n + n.natAbs).toNat) (by omega) h hW
  have hid : ∀ Z : List (Slab RibbonCat.sig), Z.map (Slab.addRight []) = Z := fun Z => by
    refine List.map_id'' (fun s => ?_) Z
    obtain ⟨l, g, r⟩ := s
    simp [Slab.addRight]
  obtain ⟨m, G, e, hGw, hGt, hGb, hGn, he, hval⟩ := exists_twistBraidDiagram hΦ (R := [])
    (congrArg List.length (List.append_nil v)) (by rw [hv, List.append_nil]) hYb hYf hY
  obtain ⟨π, hπ, hint⟩ := (twistValue_twistBraid hΦ hG (R := []) (n := n) (a := n.natAbs)
    (b := (n + n.natAbs).toNat) (by omega) h hY ha hb heq hGw
    (hGt.trans hGb.symm) (by rw [hGb, hv, List.append_nil])
    ((finCongr (congrArg List.length (List.append_nil v))).trans e)
    (fun i => by simpa using he (finCongr (congrArg List.length (List.append_nil v)) i))
    D (hD.trans (hid W).symm) (by rw [htb, hGt]) hGb.symm).exists_matching
  have hcl : D.closed = fun _ => false := funext fun x => by
    rw [← hπ.closed, ← e.apply_symm_apply (π x)]
    exact (he _).1
  refine ⟨hcl, ?_⟩
  have hmark : markSeries G (exp ((n : ℚ) • halfChord ℚ (0 : Fin 1) 0)) (topMarks v.length) =
      fun _ => exp ((n : ℚ) • halfChord ℚ (0 : Fin 1) 0) := funext fun z => by
    obtain ⟨i, rfl⟩ := e.surjective z
    rw [markSeries_topMarks (he i).1 (he i).2.1 (he i).2.2 ?_, if_pos i.isLt]
    intro j hj
    refine mem_points_iff.mpr ⟨Nat.zero_le _, ?_⟩
    simpa [QTangle.dirs, hGt, ← hv, boundarySigns] using hj
  have hr : ∀ i, (!D.isUp ((D.walk ((e.trans π.symm) i)).headD (0, 0))) = !G.isUp (0, (i : ℕ)) :=
    fun i => by
      have hc : D.closed (π.symm (e i)) = false := by rw [hcl]
      have := hπ.entry _ hc
      rw [π.apply_symm_apply, (he i).2.1] at this
      exact (congrArg Prod.fst this).symm
  rw [glue_turn_pull_const_exp (e.trans π.symm) _ (n : ℚ)]
  simp only [hr]
  rw [← hcl]
  refine Subtype.ext (funext fun d => ?_)
  show (D.integral Φ).1 d = _
  rw [hint d, twisted, ← hπ.completedChordsToJacobi_glue, hmark, glue_singles_mul π.symm]
  have hwN : G.withNu Φ G.numMinima = G.compositeValue Φ := by simp [withNu, hGn, onComponent]
  have hfs : firstStrands v.length v.length = some := funext fun c => by
    simp [firstStrands]
  have hcomm : Commute (wordComb hΦ v.length D.bottom).val
      (exp ((n : ℚ) • BraidRep.allChords ℚ v.length)) :=
    (GradedCompletion.commute_exp_left
      (by rw [map_smul, BraidRep.component_zero_allChords, smul_zero])
      ((BraidRep.commute_allChords ℚ _).smul_left _)).symm
  rw [hwN, hval, hfs, CompletedChordAlgebra.pull_some, hcomm.eq, Units.mul_inv_cancel_right,
    CompletedChordAlgebra.glue_glue ℚ (fun a b h => e.injective (Prod.mk.inj h).1)
      (fun a b h => π.symm.injective (Prod.mk.inj h).1) _ (fun _ => false)
      (fun a b h => (e.trans π.symm).injective (Prod.mk.inj h).1) (fun _ => rfl)
      (fun a b h hlt => absurd hlt (lt_irrefl _)) (fun _ => (Bool.xor_false _).symm)]
  rfl

end FiniteTypeFoundations

end
