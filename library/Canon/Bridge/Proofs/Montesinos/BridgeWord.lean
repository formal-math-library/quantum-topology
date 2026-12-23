/-
Closed rows of rational tangle words in bridge position.
-/
import Canon.Bridge.Proofs.Knot.MorseWord.Reach
import Canon.Bridge.Proofs.Montesinos.RowWords

/-!
# Closed rows in bridge position

A closed row of `k ≥ 2` rational tangles is the same as a word with `k` maxima: the first tangle
is a braid on two minima, each of the following ones brings in one minimum and one maximum, and
the last one is a braid below the two maxima that close the word up.

## Main definitions

* `Canon.UnorientedWord.stackBlock`: a tangle put between the middle ends of the ones below.

## Main results

* `Canon.UnorientedWord.same_addWord_stackBlock`
* `Canon.UnorientedWord.same_closeWord_append_letters`
* `Canon.UnorientedWord.exists_bridgeWord`: the word with `k` maxima of a closed row.
-/

namespace Canon.UnorientedWord

open BraidGroup UnorientedSlicedTangle

variable {K : Type} [Fintype K] [DecidableEq K]

/-- A minimum between the middle ends, a braid of three strands on it and on the third end, and a
maximum joining the second end to the first of the three. -/
def stackBlock (u : BraidWord 4) : List UnorientedSlice :=
  ⟨2, .cup, 2⟩ :: ((letters u).map (·.whisker 2 0) ++ [⟨1, .cap, 3⟩])

theorem isPath_stackBlock (u : BraidWord 4) : IsPath 4 (stackBlock u) 4 :=
  ⟨rfl, (isPath_whisker 2 0 (isPath_letters u)).append ⟨rfl, rfl⟩⟩

@[simp]
theorem flags_stackBlock (u : BraidWord 4) : flags (stackBlock u) = flags (letters u) := by
  simp [stackBlock, flags]

/-- A braid word that leaves the last strand alone is a word of three strands beside it. -/
theorem exists_threeStrands : ∀ {u : BraidWord 4}, (∀ x ∈ u, x.1 ≠ 2) →
    ∃ w, IsPath 3 w 3 ∧ letters u = w.map (·.whisker 0 1)
  | [], _ => ⟨[], rfl, rfl⟩
  | (i, o) :: u, hu => by
    obtain ⟨w, hw, e⟩ := exists_threeStrands fun x hx => hu x (List.mem_cons_of_mem _ hx)
    have hi : (i : ℕ) ≤ 1 := by
      have h := hu (i, o) List.mem_cons_self
      fin_cases i <;> simp_all
    refine ⟨w ++ [⟨i, .crossing o, 1 - i⟩], hw.append ⟨?_, ?_⟩, ?_⟩
    · show (i : ℕ) + (2 + (1 - i)) = 3
      omega
    · show (i : ℕ) + (2 + (1 - i)) = 3
      omega
    · rw [letters, e, List.map_append]
      simp [UnorientedSlice.whisker]
      omega

/-- The sum with a rational tangle on the right is that tangle put between the middle ends. -/
theorem same_addWord_stackBlock {A : List UnorientedSlice} (hA : IsPath 0 A 4) {u : BraidWord 4}
    (hu : ∀ x ∈ u, x.1 ≠ 2) : Same 4 (addWord A (platOf u)) (A ++ stackBlock u) := by
  refine same_of_samePicture (isPath_addWord hA (isPath_platOf u))
    (hA.append (isPath_stackBlock u))
    (SamePicture.of_threads (by simp [platOf, sideCups, flags]) ?_)
  intro K _ _ D hD
  obtain ⟨D₁, D₂, rfl, h₁⟩ : ∃ D₁ D₂, D = D₁ ++ D₂ ∧ D₁.length = (flags A).length :=
    ⟨D.take (flags A).length, D.drop (flags A).length, (List.take_append_drop _ _).symm,
      by simp at hD ⊢; omega⟩
  have h₂ : D₂.length = (flags (platOf u)).length := by simp at hD; omega
  rw [threads_addWord hA h₁ h₂, threads_append _ _ _ _ _ h₁]
  refine Multiset.bind_congr fun M hM => ?_
  obtain ⟨a, b, c, d, rfl⟩ := exists_four hA hM
  obtain ⟨w, hw, e⟩ := exists_threeStrands hu
  have e' : (letters u).map (·.whisker 2 0) = w.map (·.whisker 2 1) := by
    rw [e, List.map_map]
    refine List.map_congr_left fun x _ => ?_
    simp [UnorientedSlice.whisker]
  have k₁ : ∀ p q r s : K, threads (letters u) D₂ [p, q, r, s] =
      (threads w D₂ [p, q, r]).map fun T => T ++ [s] := fun p q r s => by
    rw [e]
    simpa using threads_whisker w D₂ [] [p, q, r] [s]
  have k₂ : ∀ p q r s t z : K, threads (w.map (·.whisker 2 1)) D₂ [p, q, r, s, t, z] =
      (threads w D₂ [r, s, t]).map fun T => [p, q] ++ (T ++ [z]) := fun p q r s t z => by
    simpa using threads_whisker w D₂ [p, q] [r, s, t] [z]
  have hlen : D₂.length = (flags (w.map (·.whisker 2 1))).length := by
    rw [← e', flags_whisker]
    simpa [platOf, sideCups, flags] using h₂
  have lhs : threads (platOf u) D₂ ([] : List K) = (Finset.univ : Finset K).val.bind fun x =>
      (Finset.univ : Finset K).val.bind fun y => threads (letters u) D₂ [x, x, y, y] := by
    simp [platOf, sideCups, threads]
  rw [lhs, stackBlock, e']
  simp only [threads, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
    List.cons_append, List.nil_append, List.length_cons, List.length_nil, zero_add, Nat.reduceAdd,
    if_true, Multiset.bind_assoc]
  refine Multiset.bind_congr fun x _ => ?_
  conv_rhs => rw [← List.append_nil D₂, threads_append _ _ _ _ _ hlen, k₂]
  simp only [k₁, Multiset.bind_map]
  have key : ∀ (y : K) (T : List K), T ∈ threads w D₂ [x, x, y] → ∃ p q r, T = [p, q, r] :=
    fun y T hT => by
      match T, length_of_mem_threads hw hT rfl with
      | [p, q, r], _ => exact ⟨p, q, r, rfl⟩
  have zero : ∀ y, y ≠ c → ((threads w D₂ [x, x, y]).bind fun T =>
      threads addCaps [] (a :: b :: (T ++ [y] ++ [c, d]))) = 0 := fun y hy => by
    rw [← Multiset.bind_zero (s := threads w D₂ [x, x, y])]
    refine Multiset.bind_congr fun T hT => ?_
    obtain ⟨p, q, r, rfl⟩ := key y T hT
    simp [threads_addCaps, hy]
  rw [Multiset.bind, Multiset.join, ← Finset.sum_eq_multiset_sum,
    Finset.sum_eq_single c (fun y _ hy => zero y hy) (fun h => absurd (Finset.mem_univ c) h)]
  refine Multiset.bind_congr fun T hT => ?_
  obtain ⟨p, q, r, rfl⟩ := key c T hT
  simp [threads_addCaps, threads, eq_comm]

/-- Words in which one crossing passes the block after it, turned by a half turn, with the same
threadings draw the same picture. -/
theorem SamePicture.of_move {A B : List UnorientedSlice} (fa fb : List Bool) (o : Bool)
    (hA : flags A = fa ++ ([o] ++ fb)) (hB : flags B = fa ++ (fb ++ [o]))
    (h : ∀ (K : Type) [Fintype K] [DecidableEq K] (C C' : List (Fin 4 → K)) (c : Fin 4 → K),
      C.length = fa.length → C'.length = fb.length →
        threads A (C ++ ([c] ++ C')) [] = threads B (C ++ (C' ++ [fun q => c (q + 2)])) []) :
    SamePicture A B := by
  refine ⟨(List.range fa.length).map (·, 0) ++
    ((List.range fb.length).map (fun i => (fa.length + (1 + i), 0)) ++ [(fa.length, 2)]), ?_, ?_,
    fun K _ _ F => ?_⟩
  · simp only [hA, List.length_append, List.length_singleton, List.range_add, List.map_append,
      List.map_map, Function.comp_def, List.map_id', List.map_cons, List.map_nil,
      List.range_one, add_zero]
    exact List.Perm.append_left _ List.perm_append_comm
  · rw [hB, hA]
    simp only [List.map_append, List.map_map, List.map_cons, List.map_nil]
    congr 1
    · refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left, h₁]
    congr 1
    · refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
      simp [List.getD_eq_getElem?_getD, Nat.add_comm 1, h₁]
    · simp [List.getD_eq_getElem?_getD]
  · simp only [hA, List.length_append, List.length_singleton, List.range_add, List.map_append,
      List.map_map, Function.comp_def, List.map_cons, List.map_nil, List.range_one, add_zero]
    exact h K _ _ _ (by simp) (by simp)

/-- In a closed sum a crossing on top of the upper ends of one tangle passes to the upper ends of
the other. -/
theorem same_closeWord_append_first {A X : List UnorientedSlice} (hA : IsPath 0 A 4)
    (hX : IsPath 0 X 4) (o : Bool) :
    Same 0 (closeWord (addWord (A ++ letters [(0, o)]) X))
      (closeWord (addWord A (X ++ letters [(0, o)]))) := by
  have pA := hA.append (isPath_letters [(0, o)])
  have pX := hX.append (isPath_letters [(0, o)])
  refine same_of_samePicture (isPath_closeWord (isPath_addWord pA hX))
    (isPath_closeWord (isPath_addWord hA pX))
    (SamePicture.of_move (flags A) (flags X) o (by simp [letters, flags]) (by simp [letters, flags])
      ?_)
  intro K _ _ C C' c hC hC'
  rw [← List.append_assoc, threads_closeWord (by simp [letters, flags, hC, hC']),
    threads_closeWord (by simp [letters, flags, hC, hC']),
    threads_addWord pA (by simp [letters, flags, hC]) hC',
    threads_addWord hA hC (by simp [letters, flags, hC']), threads_append _ _ _ _ _ hC,
    threads_append _ _ _ _ _ hC']
  simp only [Multiset.bind_assoc]
  refine Multiset.bind_congr fun M hM => ?_
  obtain ⟨a, b, e, d, rfl⟩ := exists_four hA hM
  rw [Multiset.bind_bind]
  refine Multiset.bind_congr fun N hN => ?_
  obtain ⟨p, q, r, s, rfl⟩ := exists_four hX hN
  simp only [letters, threads, List.nil_append]
  simp only [Fin.val_zero, List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, Nat.sub_zero,
    List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero, List.cons_append,
    List.nil_append, true_and, Fin.reduceAdd]
  split_ifs <;>
    simp only [Multiset.zero_bind, Multiset.singleton_bind, List.take_succ_cons, List.take_zero,
      List.drop_succ_cons, List.drop_zero, List.cons_append, List.nil_append, threads_addCaps] <;>
    (try split_ifs) <;>
    simp only [Multiset.zero_bind, Multiset.singleton_bind, threads_closeCaps] <;>
    (try split_ifs) <;> first | rfl | grind

/-- A word in the first two letters gives a rational tangle. -/
theorem exists_isRational_platOf {u : BraidWord 4} (hu : ∀ x ∈ u, x.1 ≠ 2) :
    ∃ q p, IsRational (q, p) (platOf u) := by
  suffices ∃ w, ofWord u = braidHom w from
    let ⟨w, hw⟩ := this
    ⟨_, _, w, u, hw, .refl _ _, Or.inl (Prod.mk.eta (p := column (matrixHom w))).symm⟩
  induction u with
  | nil => exact ⟨1, (map_one _).symm⟩
  | cons x u ih =>
    obtain ⟨w, hw⟩ := ih fun y hy => hu y (List.mem_cons_of_mem _ hy)
    obtain ⟨i, o⟩ := x
    have h := hu (i, o) List.mem_cons_self
    refine ⟨cond o (FreeGroup.of (if i = 0 then 0 else 1))
      (FreeGroup.of (if i = 0 then 0 else 1))⁻¹ * w, ?_⟩
    rw [ofWord_cons, hw, map_mul]
    fin_cases i <;> first | exact absurd rfl h | (cases o <;> simp [braidHom])

/-- A braid of three strands on top of a closed sum passes to the last tangle. -/
theorem same_closeWord_addWord_letters : ∀ (v : BraidWord 4) {A : List UnorientedSlice}
    {u : BraidWord 4}, (∀ x ∈ v, x.1 ≠ 2) → (∀ x ∈ u, x.1 ≠ 2) → IsPath 0 A 4 →
      Same 0 (closeWord (addWord (A ++ letters v) (platOf u)))
        (closeWord (addWord A (platOf (v.reverse ++ u))))
  | [], A, u, _, _, _ => by simpa [letters] using Same.refl _ _
  | (i, o) :: v, A, u, hv, hu, hA => by
    have hv' : ∀ x ∈ v, x.1 ≠ 2 := fun x hx => hv x (List.mem_cons_of_mem _ hx)
    have hu' : ∀ x ∈ (i, o) :: u, x.1 ≠ 2 :=
      List.forall_mem_cons.2 ⟨hv _ List.mem_cons_self, hu⟩
    have pA := hA.append (isPath_letters v)
    have pu := isPath_platOf u
    have step : Same 0 (closeWord (addWord ((A ++ letters v) ++ letters [(i, o)]) (platOf u)))
        (closeWord (addWord (A ++ letters v) (platOf ((i, o) :: u)))) := by
      have hi := hv _ List.mem_cons_self
      have e : platOf u ++ letters [(i, o)] = platOf ((i, o) :: u) := by
        simp [platOf, letters]
      rw [← e]
      rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp_all) with rfl | rfl
      · exact same_closeWord_append_first pA pu o
      obtain ⟨q, p, hr⟩ := exists_isRational_platOf hu
      exact (((same_addWord_crossing pA o).symm.addWord (.refl _ _)
          (isPath_addWord pA (isPath_platOf _)) pu).trans
        ((same_addWord_assoc pA (isPath_platOf _) pu).trans
          (Same.addWord (.refl _ _) ((hr.addWord_crossing pu o).2.same (hr.append_middle o)) pA
            (isPath_addWord (isPath_platOf _) pu)))).closeWord
    refine Eq.mp ?_ (step.trans (same_closeWord_addWord_letters v hv' hu' hA))
    simp [letters, List.append_assoc]

/-- A braid of three strands below two maxima is the last tangle of a closed sum. -/
theorem same_closeWord_append_letters {A : List UnorientedSlice} (hA : IsPath 0 A 4)
    {v : BraidWord 4} (hv : ∀ x ∈ v, x.1 ≠ 2) :
    Same 0 (closeWord (A ++ letters v)) (closeWord (addWord A (platOf v.reverse))) := by
  have h := same_closeWord_addWord_letters v (u := []) hv (by simp) hA
  rw [List.append_nil] at h
  exact ((same_addWord_right_zero (hA.append (isPath_letters v))).symm.closeWord).trans h

/-- A row put to the right of a tangle is its blocks stacked on that tangle. -/
theorem same_addWord_rowWord : ∀ {us : List (BraidWord 4)}, (∀ u ∈ us, ∀ x ∈ u, x.1 ≠ 2) →
    ∀ {A : List UnorientedSlice}, IsPath 0 A 4 →
      Same 4 (addWord A (rowWord (us.map platOf))) (A ++ us.flatMap stackBlock) ∧
        IsPath 0 (rowWord (us.map platOf)) 4
  | [], _, A, hA => ⟨by simpa [rowWord] using same_addWord_right_zero hA, isPath_platOf []⟩
  | u :: us, h, A, hA => by
    have h' := List.forall_mem_cons.1 h
    obtain ⟨hs, hp⟩ := same_addWord_rowWord h'.2 (hA.append (isPath_stackBlock u))
    refine ⟨?_, isPath_addWord (isPath_platOf u) hp⟩
    refine (same_addWord_assoc hA (isPath_platOf u) hp).symm.trans
      ((Same.addWord (same_addWord_stackBlock hA h'.1) (.refl _ _)
        (hA.append (isPath_stackBlock u)) hp).trans ?_)
    simpa [List.flatMap_cons, List.append_assoc] using hs

/-- A tangle of a fraction is a braid in the first two letters on two minima, and uses the second
of them unless the fraction is zero. -/
theorem IsTangleOf.exists_platOf {x : ℚ} {A : List UnorientedSlice} (h : IsTangleOf x A) :
    ∃ u : BraidWord 4, (∀ l ∈ u, l.1 ≠ 2) ∧ IsTangleOf x (platOf u) ∧ Same 4 A (platOf u) ∧
      (x ≠ 0 → ∃ o, (1, o) ∈ u) := by
  obtain ⟨-, w, u₀, hu₀, hA, hw⟩ := h
  obtain ⟨l, rfl⟩ : ∃ l : List (Fin 2 × Bool), FreeGroup.mk l = w := Quot.exists_rep w
  set u : BraidWord 4 := l.map fun x => (![0, 1] x.1, x.2) with hu'
  have hu : ofWord u = braidHom (FreeGroup.mk l) := by
    rw [braidHom, FreeGroup.lift_mk, ofWord, hu', List.map_map]
    congr 1
    refine List.map_congr_left fun x _ => ?_
    obtain ⟨i, o⟩ := x
    fin_cases i <;> rfl
  have hs : Same 4 A (platOf u) := hA.trans (same_platOf (hu₀.trans hu.symm))
  refine ⟨u, fun z hz => ?_, ⟨isPath_platOf u, _, u, hu, .refl _ _, hw⟩, hs, fun hx => ?_⟩
  · obtain ⟨⟨i, o⟩, -, rfl⟩ := List.mem_map.1 hz
    fin_cases i <;> simp
  by_contra hne
  have h0 : ∀ y ∈ l, y.1 = 0 := fun ⟨i, o⟩ hy => by
    fin_cases i
    · rfl
    · exact absurd ⟨o, List.mem_map.2 ⟨_, hy, rfl⟩⟩ hne
  have hcol : column (matrixHom (FreeGroup.mk l)) = (1, 0) := by
    clear hw hu hs hne hu' hu₀ u
    induction l with
    | nil => exact (congrArg column (map_one matrixHom)).trans (by simp [column])
    | cons y l ih =>
      obtain ⟨i, o⟩ := y
      obtain rfl : i = 0 := h0 (i, o) List.mem_cons_self
      rw [show FreeGroup.mk ((0, o) :: l) = FreeGroup.mk [(0, o)] * FreeGroup.mk l from rfl,
        map_mul, column_mul, ih fun y hy => h0 y (List.mem_cons_of_mem _ hy)]
      cases o <;> simp [matrixHom, FreeGroup.lift_mk, ModularGroup.coe_T,
        Matrix.adjugate_fin_two_of]
  rw [hcol] at hw
  rcases hw with hw | hw <;> simp only [Prod.neg_mk, Prod.mk.injEq] at hw <;>
    exact hx (Rat.num_eq_zero.1 (by omega))

theorem reaches_append : ∀ {w : List UnorientedSlice} (w' : List UnorientedSlice) {p : ℕ},
    Reaches w p = true → Reaches (w ++ w') p = true
  | [], _, _, h => by simp [Reaches] at h
  | ⟨l, .crossing _, _⟩ :: w, w', p, h => by
    simp only [Reaches, List.cons_append, Bool.or_eq_true] at h ⊢
    exact h.imp id (reaches_append w')
  | ⟨l, .cup, _⟩ :: w, w', p, h => by
    simp only [Reaches, List.cons_append] at h ⊢
    exact reaches_append w' h
  | ⟨l, .cap, _⟩ :: w, w', p, h => by
    simp only [Reaches, List.cons_append] at h ⊢
    split_ifs at h ⊢ <;> exact reaches_append w' h

theorem CupsReachCrossings.append {w w' : List UnorientedSlice} (h : CupsReachCrossings w)
    (h' : CupsReachCrossings w') : CupsReachCrossings (w ++ w') := by
  intro v l r u e
  rcases List.append_eq_append_iff.1 e with ⟨z, rfl, e₂⟩ | ⟨z, e₁, e₂⟩
  · exact h' z l r u e₂
  cases z with
  | nil =>
    refine h' [] l r u ?_
    simpa using e₂.symm
  | cons y z =>
    obtain ⟨rfl, rfl⟩ : ⟨l, .cup, r⟩ = y ∧ u = z ++ w' := by simpa using e₂
    exact (h v l r z e₁).imp (reaches_append w') (reaches_append w')

theorem CupsReachCrossings.cons_cup {l r : ℕ} {w : List UnorientedSlice}
    (h : CupsReachCrossings w) (hl : Reaches w l = true ∨ Reaches w (l + 1) = true) :
    CupsReachCrossings (⟨l, .cup, r⟩ :: w) := by
  intro v l' r' u e
  cases v with
  | nil =>
    simp only [List.nil_append, List.cons.injEq, UnorientedSlice.mk.injEq, true_and] at e
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e
    exact hl
  | cons y v =>
    simp only [List.cons_append, List.cons.injEq] at e
    exact h v l' r' u e.2

theorem cupsReachCrossings_of_forall {w : List UnorientedSlice} (h : ∀ x ∈ w, x.gen ≠ .cup) :
    CupsReachCrossings w := fun v l r u e =>
  absurd rfl (h ⟨l, .cup, r⟩ (by rw [e]; exact List.mem_append_right _ List.mem_cons_self))

theorem reaches_letters (a b : ℕ) : ∀ {u : BraidWord 4} {i : Fin 3} {o : Bool}, (i, o) ∈ u →
    ∀ {p : ℕ}, p = a + i ∨ p = a + i + 1 →
      Reaches ((letters u).map (·.whisker a b)) p = true
  | [], i, o, h, p, _ => by simp at h
  | (j, o') :: u, i, o, h, p, hp => by
    rw [letters, List.map_append]
    rcases List.mem_cons.1 h with e | h
    · obtain ⟨rfl, rfl⟩ : i = j ∧ o = o' := Prod.mk.injEq .. ▸ e
      have skip : ∀ w : List UnorientedSlice, (∀ x ∈ w, ∃ l o r, x = ⟨l, .crossing o, r⟩) →
          ∀ w', Reaches w' p = true → Reaches (w ++ w') p = true := by
        intro w
        induction w with
        | nil => exact fun _ w' h => h
        | cons x w ih =>
          intro hw w' h'
          obtain ⟨l, c, r, rfl⟩ := hw x List.mem_cons_self
          simp [Reaches, ih (fun y hy => hw y (List.mem_cons_of_mem _ hy)) w' h']
      refine skip _ (fun x hx => ?_) _ ?_
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        clear hx skip hp h
        induction u with
        | nil => simp [letters] at hy
        | cons z u ih =>
          rcases List.mem_append.1 hy with hy | hy
          · exact ih hy
          · rw [List.mem_singleton.1 hy]
            exact ⟨_, _, _, rfl⟩
      · simpa [Reaches, UnorientedSlice.whisker] using hp
    · exact reaches_append _ (reaches_letters a b h hp)

private theorem gen_letters : ∀ {u : BraidWord 4}, ∀ x ∈ letters u, ∃ o, x.gen = .crossing o
  | [], x, h => by simp [letters] at h
  | _ :: u, x, h => by
    rcases List.mem_append.1 h with h | h
    · exact gen_letters x h
    · rw [List.mem_singleton.1 h]
      exact ⟨_, rfl⟩

/-- Whether a slice of an unoriented word is a maximum. -/
def isMaximum (x : UnorientedSlice) : Bool :=
  match x.gen with
  | .cap => true
  | _ => false

private theorem countP_letters (u : BraidWord 4) (a b : ℕ) :
    ((letters u).map (·.whisker a b)).countP isMaximum = 0 := by
  rw [List.countP_map, List.countP_eq_zero]
  intro x hx
  obtain ⟨o, ho⟩ := gen_letters x hx
  simp [isMaximum, UnorientedSlice.whisker, ho]

private theorem cupsReach_letters (u : BraidWord 4) (a b : ℕ) :
    CupsReachCrossings ((letters u).map (·.whisker a b)) := by
  refine cupsReachCrossings_of_forall fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  obtain ⟨o, ho⟩ := gen_letters y hy
  simp [UnorientedSlice.whisker, ho]

private theorem cupsReach_stackBlock {u : BraidWord 4} (hu : ∃ o, (1, o) ∈ u) :
    CupsReachCrossings (stackBlock u) := by
  obtain ⟨o, ho⟩ := hu
  exact ((cupsReach_letters u 2 0).append (cupsReachCrossings_of_forall (by simp))).cons_cup
    (Or.inr (reaches_append _ (reaches_letters 2 0 ho (Or.inl rfl))))

private theorem cupsReach_platOf {u : BraidWord 4} (hu : ∃ o, (1, o) ∈ u) :
    CupsReachCrossings (platOf u) := by
  obtain ⟨o, ho⟩ := hu
  have h := cupsReach_letters u 0 0
  have r := fun p hp => reaches_letters 0 0 ho (p := p) hp
  rw [map_whisker_zero] at h r
  refine (h.cons_cup (Or.inl (r 2 (Or.inr rfl)))).cons_cup (Or.inr ?_)
  simpa [Reaches] using r 1 (Or.inl rfl)

/-- A closed row of `k ≥ 2` tangles of fractions that are not integers, with a band, is the same
as a word with `k` maxima at whose minima a strand climbs to a crossing. -/
theorem exists_bridgeWord {r : List ℚ} (hlen : 2 ≤ r.length) (hden : ∀ x ∈ r, x.den ≠ 1)
    {A : List UnorientedSlice} (hA : IsRowOf r A) (n : ℤ) :
    ∃ W, Same 0 (closeWord (addWord A (bandWord n))) W ∧ CupsReachCrossings W ∧
      W.countP isMaximum = r.length := by
  have hne : ∀ {x : ℚ}, x.den ≠ 1 → x ≠ 0 := fun hx e => hx (e ▸ rfl)
  obtain ⟨s, y, rfl⟩ : ∃ s y, r = s ++ [y] :=
    ⟨r.dropLast, r.getLast (fun e => by simp [e] at hlen), (List.dropLast_append_getLast _).symm⟩
  obtain ⟨As, hAs, rfl⟩ := hA
  obtain ⟨As₁, As₂, h₁, h₂, rfl⟩ : ∃ As₁ As₂, List.Forall₂ IsTangleOf s As₁ ∧
      List.Forall₂ IsTangleOf [y] As₂ ∧ As = As₁ ++ As₂ :=
    ⟨As.take s.length, As.drop s.length, by simpa using List.forall₂_take s.length hAs,
      by simpa using List.forall₂_drop s.length hAs, (List.take_append_drop _ _).symm⟩
  obtain ⟨T, hT, rfl⟩ : ∃ T, IsTangleOf y T ∧ As₂ = [T] := by
    cases h₂ with
    | cons h hs => cases hs; exact ⟨_, h, rfl⟩
  match s, As₁, h₁ with
  | [], _, _ => simp at hlen
  | x :: s, _, .cons (b := B) hB hs =>
    obtain ⟨u, hu, huT, -, hu1⟩ := hB.exists_platOf
    obtain ⟨v, hv, hvT, -, -⟩ := ((hT.add_band n).1).exists_platOf
    have pT := (hT.add_band n).1
    obtain ⟨us, hus, hrow⟩ : ∃ us : List (BraidWord 4),
        (∀ w ∈ us, (∀ z ∈ w, z.1 ≠ 2) ∧ ∃ o, (1, o) ∈ w) ∧
          List.Forall₂ IsTangleOf s (us.map platOf) := by
      clear hlen hAs
      induction hs with
      | nil => exact ⟨[], by simp, .nil⟩
      | @cons a b l l' h h' ih =>
        obtain ⟨us, hus, hrow⟩ := ih (fun z hz => hden z (by simp at hz ⊢; tauto))
        obtain ⟨w, hw, hwT, -, hw1⟩ := h.exists_platOf
        exact ⟨w :: us, List.forall_mem_cons.2
          ⟨⟨hw, hw1 (hne (hden a (by simp)))⟩, hus⟩, .cons hwT hrow⟩
    have hlow : ∀ w ∈ us, ∀ z ∈ w, z.1 ≠ 2 := fun w hw => (hus w hw).1
    have hlen' : us.length = s.length := by simpa using hrow.length_eq.symm
    obtain ⟨hstack, prow⟩ := same_addWord_rowWord hlow (isPath_platOf u)
    set S := platOf u ++ us.flatMap stackBlock with hS
    have pS : IsPath 0 S 4 := by
      refine (isPath_platOf u).append ?_
      clear hS hus hlow hrow hlen' hstack prow S
      induction us with
      | nil => rfl
      | cons w us ih => exact (isPath_stackBlock w).append ih
    refine ⟨closeWord (S ++ letters v.reverse), ?_, ?_, ?_⟩
    · -- the band goes into the last tangle, the tangles before it are stacked
      have pI := isPath_bandWord n
      obtain ⟨C, hC, hCs⟩ := IsRowOf.append (r := x :: s) (s := [y])
        (A := addWord (platOf u) (rowWord (us.map platOf))) (B := addWord T (platOf []))
        ⟨_, .cons huT hrow, rfl⟩ ⟨[T], .cons hT .nil, rfl⟩
      have p₁ := isPath_addWord (isPath_platOf u) prow
      have p₂ := isPath_addWord hT.1 (isPath_platOf [])
      have e₁ : Same 4 (addWord (rowWord ((B :: _) ++ [T])) (bandWord n))
          (addWord (addWord (platOf u) (rowWord (us.map platOf))) (addWord T (bandWord n))) :=
        (Same.addWord ((IsRowOf.same ⟨_, hAs, rfl⟩ hC).trans (hCs.symm.trans
          (Same.addWord (.refl _ _) (same_addWord_right_zero hT.1) p₁ p₂))) (.refl _ _)
          (isPath_addWord p₁ hT.1) pI).trans (same_addWord_assoc p₁ hT.1 pI)
      refine (e₁.trans (Same.addWord hstack (pT.same hvT) pS pT.1)).closeWord.trans ?_
      have h := same_closeWord_append_letters pS (v := v.reverse) (by simpa using hv)
      rw [List.reverse_reverse] at h
      exact h.symm
    · have := cupsReach_letters v.reverse 0 0
      rw [map_whisker_zero] at this
      refine (((cupsReach_platOf (hu1 (hne (hden x (by simp))))).append ?_).append this).append
        (cupsReachCrossings_of_forall (by simp [closeCaps]))
      clear hS hlow hrow hlen' hstack prow pS S
      induction us with
      | nil => exact cupsReachCrossings_of_forall (by simp)
      | cons w us ih =>
        exact (cupsReach_stackBlock (hus w List.mem_cons_self).2).append
          (ih fun z hz => hus z (List.mem_cons_of_mem _ hz))
    · have e : ∀ w : List (BraidWord 4), (w.flatMap stackBlock).countP isMaximum = w.length := by
        intro w
        induction w with
        | nil => rfl
        | cons z w ih =>
          rw [List.flatMap_cons, List.countP_append, ih, stackBlock, List.countP_cons,
            List.countP_append, countP_letters, List.length_cons]
          simp [isMaximum, Nat.add_comm]
      have e₀ := fun z => countP_letters z 0 0
      simp only [map_whisker_zero] at e₀
      simp [hS, closeWord, closeCaps, platOf, sideCups, List.countP_append, List.countP_cons,
        isMaximum, e, e₀, hlen']

end Canon.UnorientedWord
