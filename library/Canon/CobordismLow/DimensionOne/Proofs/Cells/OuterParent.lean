import Canon.CobordismLow.DimensionOne.Proofs.Cells.OuterMap
import Canon.CobordismLow.DimensionOne.Proofs.Cells.Parents
import Canon.CobordismLow.DimensionOne.Proofs.Cells.PairingData

/-!
# The families of an outer parent

An outer parent turns first at the top inner slab, so its face opposite to the top level is a
straight strand followed by the child.  The parent and its child are given names by which both
have one of two fixed families at their last levels: the cap, and the cap beside a rising strand.

## Main definitions

* `CobordismLow.DimensionOne.Cells.Parent.outerTop`: the named parent.
* `CobordismLow.DimensionOne.Cells.Parent.outerBottom`: the strand and the named child.
* `CobordismLow.DimensionOne.Cells.lastEdge`: the two highest levels.

## Main results

* `Parent.outerTop_face`: the face of the parent is the fold of the strand and the child.
* `Parent.outerBottom_strand`: the strand is the same over all levels.
* `Parent.exists_datum`: the families at the last levels are one of the two pairing data.
-/

namespace CobordismLow.DimensionOne.Cells

open Lists

variable {k k' m c n : ℕ}

/-! ### Names by visits -/

/-- The crossings named by the visits of their levels, counted from the given numbers. -/
noncomputable def visited : (Fin (k + 1) → ℕ) → List (Crossing k Unit) → List (Pt k)
  | _, [] => []
  | v, p :: l =>
    (p.1, fun _ => (v p.1.1 : ℝ)) :: visited (Function.update v p.1.1 (v p.1.1 + 1)) l

/-- Naming does not change the shape. -/
theorem shape_visited (v : Fin (k + 1) → ℕ) (l : List (Crossing k Unit)) :
    shape (visited v l) = l := by
  induction l generalizing v with
  | nil => rfl
  | cons p l ih => simpa [visited, shape] using ih _

/-- A named crossing counts at least the given visits. -/
theorem exists_le_of_mem_visited {v : Fin (k + 1) → ℕ} {l : List (Crossing k Unit)} {p : Pt k}
    (h : p ∈ visited v l) : ∃ i, v p.1.1 ≤ i ∧ p.2 = fun _ => (i : ℝ) := by
  induction l generalizing v with
  | nil => simp [visited] at h
  | cons q l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, le_rfl, rfl⟩
    · obtain ⟨i, hi, e⟩ := ih h
      refine ⟨i, le_trans ?_ hi, e⟩
      by_cases hq : p.1.1 = q.1.1
      · rw [hq, Function.update_self]
        omega
      · rw [Function.update_of_ne hq]

/-- Crossings named by visits have different sites. -/
theorem nodup_site_visited (v : Fin (k + 1) → ℕ) (l : List (Crossing k Unit)) :
    ((visited v l).map site).Nodup := by
  induction l generalizing v with
  | nil => simp [visited]
  | cons p l ih =>
    simp only [visited, List.map_cons, List.nodup_cons]
    refine ⟨fun h => ?_, ih _⟩
    obtain ⟨q, hq, e⟩ := List.mem_map.1 h
    obtain ⟨i, hi, hname⟩ := exists_le_of_mem_visited hq
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj e
    rw [h₁, Function.update_self] at hi
    have : (i : ℝ) = (v p.1.1 : ℝ) := congrFun (hname.symm.trans h₂) 0
    have := Nat.cast_injective this
    omega

/-- An injective map of levels sees a crossing at most once. -/
theorem eq_nil_or_singleton_of_injective {θ : Fin (k' + 1) →o Fin (k + 1)}
    (hθ : Function.Injective θ) (p : Mark k) :
    ((∀ j, θ j ≠ p.1) ∧ run θ p = []) ∨ ∃ j, θ j = p.1 ∧ run θ p = [(j, p.2)] := by
  by_cases h : ∃ j, θ j = p.1
  · obtain ⟨j, hj⟩ := h
    refine Or.inr ⟨j, hj, ?_⟩
    have hmem : ∀ q ∈ run θ p, q = (j, p.2) := fun q hq =>
      Prod.ext (hθ ((mem_run hq).1.trans hj.symm)) (mem_run hq).2
    have hnd : ((run θ p).map Prod.fst).Nodup :=
      nodup_straight (slabMap_le θ _) (slabMap_le θ _)
    have hne : run θ p ≠ [] := by
      refine straight_ne_nil (slabMap_le θ _) (slabMap_le θ _) fun e => ?_
      have hin := lt_slabMap_iff θ p.inn j
      have hout := lt_slabMap_iff θ p.out j
      rw [e, hj] at hin
      rw [hj] at hout
      obtain ⟨i, _ | _⟩ := p <;>
        simp only [Mark.inn, Mark.out, if_true, if_false, Bool.false_eq_true] at hin hout <;> omega
    cases e : run θ p with
    | nil => exact absurd e hne
    | cons q r =>
      obtain rfl := hmem q (e ▸ List.mem_cons_self ..)
      cases r with
      | nil => rfl
      | cons q' r =>
        rw [e, List.map_cons, List.map_cons, List.nodup_cons] at hnd
        exact absurd (by rw [hmem q' (by simp [e])]; exact List.mem_cons_self ..) hnd.1
  · refine Or.inl ⟨fun j hj => h ⟨j, hj⟩, List.eq_nil_iff_forall_not_mem.2 fun q hq => ?_⟩
    exact h ⟨_, (mem_run hq).1⟩

/-- Injective maps of levels keep the numbers of visits. -/
theorem pullSeq_visited {θ : Fin (k' + 1) →o Fin (k + 1)} (hθ : Function.Injective θ)
    (v : Fin (k + 1) → ℕ) (l : List (Crossing k Unit)) :
    pullSeq θ (visited v l) = visited (v ∘ θ) (pullSeq θ l) := by
  induction l generalizing v with
  | nil => rfl
  | cons p l ih =>
    have e : pullSeq θ (p :: l) = runCrossing θ p ++ pullSeq θ l := rfl
    change runCrossing θ (p.1, _) ++ pullSeq θ (visited _ l) = _
    rw [e, ih, runCrossing, runCrossing]
    rcases eq_nil_or_singleton_of_injective hθ p.1 with ⟨hne, hr⟩ | ⟨j, hj, hr⟩
    · rw [hr, List.map_nil, List.map_nil, List.nil_append, List.nil_append,
        Function.update_comp_eq_of_forall_ne v _ hne]
    · rw [hr]
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, visited,
        Function.comp_apply, hj]
      rw [← hj, Function.update_comp_eq_of_injective v hθ]

/-- The named crossings of a rising strand. -/
noncomputable def risingStrand (k : ℕ) : List (Pt k) :=
  (straight k 0 (k + 1)).map (·, posName)

/-- A rising strand is straight. -/
theorem shape_risingStrand (k : ℕ) : shape (risingStrand k) = word k true [] := by
  simp [risingStrand, shape, word, path, expand, startSlab, finish]

/-- A rising strand seen by other levels is a rising strand. -/
theorem pullSeq_risingStrand (θ : Fin (k' + 1) →o Fin (k + 1)) :
    pullSeq θ (risingStrand k) = risingStrand k' := by
  have := congrArg (List.map (·, posName))
    (flatMap_run_straight θ (Nat.zero_le (k + 1)) (le_refl (k + 1)))
  rw [slabMap_zero, slabMap_top, List.map_flatMap] at this
  simpa [pullSeq, risingStrand, runCrossing, List.flatMap_map] using this

/-- A rising strand is a component. -/
theorem isList_risingStrand (k : ℕ) : IsList (risingStrand k) :=
  isList_shape_iff.1 (shape_risingStrand k ▸ (word_spec (t := []) trivial).1)

/-- A rising strand is a component before any other crossings. -/
theorem split_risingStrand_append (k : ℕ) (l : List (Pt k)) :
    split (risingStrand k ++ l) = [risingStrand k] ++ split l := by
  rw [split_append (l := risingStrand k) (walk_straight posName (Nat.zero_le _) le_rfl)
    (Or.inr rfl),
    (isList_risingStrand k).2]

/-- A rising strand has one piece over any levels. -/
theorem pieces_risingStrand (θ : Fin (k' + 1) →o Fin (k + 1)) :
    pieces θ (risingStrand k) = [risingStrand k'] := by
  rw [pieces, pullSeq_risingStrand, (isList_risingStrand k').2]

/-- Crossings of different levels with the first name and crossings counted from positive numbers
have different sites. -/
theorem nodup_site_append_visited {l : List (Mark k)} (hl : (l.map Prod.fst).Nodup)
    {v : Fin (k + 1) → ℕ} (hv : ∀ j, 1 ≤ v j) (l' : List (Crossing k Unit)) :
    ((l.map (·, posName)).map site ++ (visited v l').map site).Nodup := by
  refine List.nodup_append.2 ⟨?_, nodup_site_visited v l', ?_⟩
  · have := hl.map (f := fun j : Fin (k + 1) => (j, posName)) fun a b e => congrArg Prod.fst e
    simpa [site, Function.comp_def] using this
  · intro x hx y hy e
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hy
    obtain ⟨i, hi, hi'⟩ := exists_le_of_mem_visited hq'
    have h0 : (0 : ℝ) = (i : ℝ) := congrFun ((Prod.mk.inj e).2.trans hi') 0
    have : i = 0 := by exact_mod_cast h0.symm
    have := hv q'.1.1
    omega

/-- The numbers from which the visits of a parent after its strand are counted. -/
def visitStart (c : ℕ) : Fin (c + 1 + 1) → ℕ :=
  fun j => if j = Fin.last (c + 1) then 2 else 1

/-! ### Slabs at the last levels -/

/-- The two highest levels. -/
def lastEdge (c : ℕ) : Fin 2 →o Fin (c + 1 + 1) where
  toFun j := ⟨c + j, by omega⟩
  monotone' i j h := Fin.mk_le_mk.2 (Nat.add_le_add_left h c)

/-- The slabs over the two highest levels. -/
theorem slabMap_lastEdge (s : ℕ) :
    slabMap (lastEdge c) s = (if c < s then 1 else 0) + if c + 1 < s then 1 else 0 := by
  rw [slabMap, Finset.card_filter, Fin.sum_univ_two]
  rfl

/-- The slabs over the highest level. -/
theorem slabMap_const_last (s : ℕ) :
    slabMap (OrderHom.const (Fin 1) (Fin.last c)) s = if c < s then 1 else 0 := by
  rw [slabMap, Finset.card_filter, Fin.sum_univ_one]
  rfl

/-- Whether a walk ends upwards does not depend on the levels. -/
theorem exists_finish_eq (up : Bool) (t : List ℕ) :
    ∃ f : Bool, ∀ k (g : ℕ → ℕ), finish k up (t.map g) = if f then k + 1 else 0 := by
  induction t generalizing up with
  | nil => exact ⟨up, fun _ _ => rfl⟩
  | cons x t ih =>
    obtain ⟨f, hf⟩ := ih !up
    exact ⟨f, fun k g => hf k g⟩

/-- Slabs not left contribute no crossings. -/
theorem expand_cons_constant {u x : ℕ} {r : List ℕ} (hne : r ≠ []) (h : ∀ s ∈ r, s = x) (b : ℕ) :
    expand k (u :: r ++ [b]) =
      (straight k u x).map (·, ()) ++ (straight k x b).map (·, ()) := by
  induction r generalizing u with
  | nil => exact absurd rfl hne
  | cons s r ih =>
    obtain rfl := h s (by simp)
    cases r with
    | nil => simp [expand]
    | cons s' r =>
      have := ih (u := s) (by simp) fun y hy => h y (List.mem_cons_of_mem _ hy)
      simp only [List.cons_append, expand] at this ⊢
      rw [this, straight_self, List.map_nil, List.nil_append]

/-! ### The families -/

namespace Parent

variable (p : Parent n c (c + 1))

/-- The turns of the child. -/
theorem exists_turns : ∃ r, p.1 = (c + 1) :: r ∧ p.child = (false, r) ∧ r ≠ [] ∧
    Zigzag c false (c + 1) r ∧ ∀ s ∈ r, 1 ≤ s ∧ s ≤ c := by
  obtain ⟨r, hr, hc⟩ := p.child_of_lt (Nat.lt_succ_self c)
  obtain ⟨r', hr', -, hne, -⟩ := p.exists_cons
  have hz : Zigzag c false (c + 1) r := by
    have := (childWord_spec p.2.1 p.2.2.1).1.1
    rw [show childWord (true, p.1) = (false, r) from hc] at this
    exact this
  refine ⟨r, hr, hc, ?_, hz, fun s hs => hz.mem_bounds hs⟩
  rw [hr] at hr'
  rwa [(List.cons.inj hr').2]

/-- The part of the parent after its strand. -/
def afterStrand : List (Crossing (c + 1) Unit) :=
  expand (c + 1) (p.1 ++ [finish (c + 1) true p.1])

/-- The named crossings of the parent. -/
noncomputable def topList : List (Pt (c + 1)) :=
  (straight (c + 1) 0 (c + 1)).map (·, posName) ++ visited (visitStart c) p.afterStrand

/-- The named parent has the shape of the parent. -/
theorem shape_topList : shape p.topList = p.list := by
  obtain ⟨r, hr, -⟩ := p.exists_turns
  rw [topList, shape, List.map_append,
    show (visited (visitStart c) p.afterStrand).map (Prod.map id fun _ => ()) = p.afterStrand from
      shape_visited _ _]
  simp [Parent.list, word, path, afterStrand, hr, expand, startSlab, Function.comp_def]

/-- The crossings of the named parent have different sites. -/
theorem nodup_site_topList : (p.topList.map site).Nodup := by
  rw [topList, List.map_append]
  exact nodup_site_append_visited
    (nodup_straight (k := c + 1) (u := 0) (v := c + 1) (Nat.zero_le _) (Nat.le_succ _))
    (fun j => by unfold visitStart; split_ifs <;> omega) _

/-- The parent with its names. -/
noncomputable def outerTop : Family 1 (c + 1) :=
  Family.ofVec ![p.topList]
    (Fin.forall_fin_one.2 (isList_shape_iff.1 (p.shape_topList.symm ▸ p.list_spec.1)))
    (by simpa using p.nodup_site_topList)

/-- The named crossings of the child. -/
noncomputable def childList : List (Pt c) :=
  visited (fun _ => 1) (word c p.child.1 p.child.2)

/-- The child is a component. -/
theorem isList_childList : IsList p.childList :=
  isList_shape_iff.1 (by
    rw [childList, shape_visited]
    exact (word_spec (childWord_spec p.2.1 p.2.2.1).1.1).1)

/-- The strand and the child with their names. -/
noncomputable def outerBottom : Family 2 c :=
  Family.ofVec ![risingStrand c, p.childList]
    (Fin.forall_fin_two.2 ⟨isList_risingStrand c, p.isList_childList⟩)
    (by
      simpa [childList, risingStrand] using nodup_site_append_visited
        (nodup_straight (Nat.zero_le (c + 1)) le_rfl) (v := fun _ : Fin (c + 1) => 1)
        (fun _ => le_rfl) (word c p.child.1 p.child.2))

/-- The parent family has one component, of its shape. -/
theorem exists_lists_outerTop : ∃ l, p.outerTop.lists 0 = {l} ∧ shape l = p.list :=
  ⟨p.topList, rfl, p.shape_topList⟩

/-- The components of the strand and child family. -/
theorem exists_lists_outerBottom : ∃ s x, p.outerBottom.lists 0 = {s} ∧
    p.outerBottom.lists 1 = {x} ∧ shape s = word c true [] ∧
    shape x = word c p.child.1 p.child.2 :=
  ⟨_, _, rfl, rfl, shape_risingStrand c, shape_visited _ _⟩

/-- The part after the strand seen by new levels. -/
theorem pullSeq_afterStrand (θ : Fin (k + 1) →o Fin (c + 1 + 1)) :
    pullSeq θ p.afterStrand =
      expand k (p.1.map (slabMap θ) ++ [slabMap θ (finish (c + 1) true p.1)]) := by
  rw [afterStrand, pullSeq_expand _ fun s hs => ?_, List.map_append, List.map_singleton]
  rcases List.mem_append.1 hs with hs | hs
  · exact le_trans (p.2.1.1.mem_bounds hs).2 (Nat.le_succ _)
  · exact (List.mem_singleton.1 hs).trans_le (finish_le _ _ _)

/-- The child seen by new levels. -/
theorem pullSeq_childList {θ : Fin (k + 1) →o Fin (c + 1)} (hθ : Function.Injective θ) {r : List ℕ}
    (hc : p.child = (false, r)) (hr : ∀ s ∈ r, 1 ≤ s ∧ s ≤ c) :
    pullSeq θ p.childList =
      visited (fun _ => 1) (expand k ((k + 1) :: r.map (slabMap θ) ++
        [finish k false (r.map (slabMap θ))])) := by
  rw [childList, pullSeq_visited hθ, hc, word, path, pullSeq_expand _ fun s hs => ?_]
  · simp [slabMap_finish, startSlab, Function.comp_def]
  · simp only [startSlab, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil,
      or_false] at hs
    rcases hs with rfl | hs | rfl
    · exact le_rfl
    · exact le_trans (hr s hs).2 (Nat.le_succ _)
    · exact finish_le _ _ _

/-- The face of the parent opposite to the top level is the fold of the strand and the child. -/
theorem outerTop_face : p.outerTop.pull some (Lists.faceMap (Fin.last (c + 1))) =
    p.outerBottom.pull foldLabels OrderHom.id := by
  obtain ⟨r, hr, hc, -, -, hb⟩ := p.exists_turns
  set θ := Lists.faceMap (Fin.last (c + 1))
  have hslab : ∀ s ≤ c + 1, slabMap θ s = s := fun s hs => by
    rw [slabMap_faceMap _ (by omega), if_pos (by simpa using hs)]
  have hA : pullSeq θ ((straight (c + 1) 0 (c + 1)).map (·, posName)) = risingStrand c := by
    have := congrArg (List.map (·, posName))
      (flatMap_run_straight θ (u := 0) (v := c + 1) (Nat.zero_le _) (Nat.le_succ _))
    rw [slabMap_zero, hslab _ le_rfl, List.map_flatMap] at this
    simpa [pullSeq, risingStrand, runCrossing, List.flatMap_map] using this
  have hB : pullSeq θ (visited (visitStart c) p.afterStrand) = p.childList := by
    rw [pullSeq_visited Fin.succAbove_right_injective, p.pullSeq_afterStrand, childList, hc, hr,
      slabMap_finish, List.map_cons, hslab _ le_rfl,
      (List.map_congr_left fun s hs => hslab s (Nat.le_succ_of_le (hb s hs).2)).trans
        (List.map_id r)]
    refine congrArg₂ visited (funext fun j => if_neg ?_) rfl
    exact Fin.succAbove_ne (Fin.last (c + 1)) j
  refine Family.pull_ofVec_eq_pull_ofVec (Fin.forall_fin_one.2 ?_)
  have e : pieces θ p.topList = [risingStrand c, p.childList] := by
    rw [pieces, topList, pullSeq, List.flatMap_append, ← pullSeq, ← pullSeq, hA, hB,
      split_risingStrand_append, p.isList_childList.2]
    rfl
  simp [List.finRange_succ, e, pieces_id (isList_risingStrand c), pieces_id p.isList_childList]

/-- Without the child the strand and child family is the same over all levels. -/
theorem outerBottom_pull_eq (φ : Fin 2 → Option (Fin m)) (hφ : φ 1 = none)
    (θ θ' : Fin (k + 1) →o Fin (c + 1)) : p.outerBottom.pull φ θ = p.outerBottom.pull φ θ' := by
  refine Family.pull_ofVec_eq_pull_ofVec fun β => List.flatMap_congr fun i hi => ?_
  obtain rfl : i = 0 := by
    fin_cases i
    · rfl
    · simp [hφ] at hi
  exact (pieces_risingStrand θ).trans (pieces_risingStrand θ').symm

/-- Without the child only the point at the last level matters. -/
theorem outerBottom_strand {P₀ : Family 2 0}
    (h₀ : p.outerBottom.pull some (OrderHom.const (Fin 1) (Fin.last c)) = P₀)
    (φ : Fin 2 → Option (Fin m)) (hφ : φ 1 = none) (θ : Fin (k + 1) →o Fin (c + 1)) :
    p.outerBottom.pull φ θ = P₀.pull φ (toPoint k) := by
  rw [← h₀, Family.pull_pull]
  exact p.outerBottom_pull_eq φ hφ _ _

/-- At their last levels the families are one of the two pairing data. -/
theorem exists_datum : ∃ (P₀ : Family 2 0) (E₀ : Family 1 1),
    ((P₀, E₀) = (pointPair, capFamily posName_ne_negName) ∨
      (P₀, E₀) = (strandPoints, strandCell)) ∧
    p.outerBottom.pull some (OrderHom.const (Fin 1) (Fin.last c)) = P₀ ∧
    p.outerTop.pull some (lastEdge c) = E₀ := by
  obtain ⟨r, hr, hc, hne, -, hb⟩ := p.exists_turns
  obtain ⟨f, hf⟩ := exists_finish_eq false r
  have hfin : finish (c + 1) true p.1 = if f then c + 1 + 1 else 0 := by
    rw [hr, ← hf (c + 1) id, List.map_id]
    rfl
  have hinj : Function.Injective (lastEdge c) := fun i j e =>
    Fin.ext (Nat.add_left_cancel (congrArg Fin.val e :))
  have hinj₁ : Function.Injective (OrderHom.const (Fin 1) (Fin.last c)) := fun _ _ _ =>
    Subsingleton.elim _ _
  have hv : visitStart c ∘ lastEdge c = ![1, 2] := funext fun j => by
    fin_cases j
    · exact if_neg fun e => absurd (congrArg Fin.val e) (Nat.ne_of_lt (Nat.lt_succ_self c))
    · exact if_pos (Fin.ext rfl)
  have hA : pullSeq (lastEdge c) ((straight (c + 1) 0 (c + 1)).map (·, posName)) =
      [upAt 0 posName] := by
    have := congrArg (List.map (·, posName))
      (flatMap_run_straight (lastEdge c) (u := 0) (v := c + 1) (Nat.zero_le _)
        (Nat.le_succ _))
    rw [slabMap_zero, List.map_flatMap, slabMap_lastEdge, if_pos (Nat.lt_succ_self c),
      if_neg (lt_irrefl _)] at this
    simpa [pullSeq, runCrossing, List.flatMap_map, straight_cons_up (k := 1) (u := 0) (v := 1)]
      using this
  have hB : pullSeq (lastEdge c) (visited (visitStart c) p.afterStrand) =
      visited ![1, 2] ((straight 1 1 0).map (·, ()) ++
        (straight 1 0 (if f then 2 else 0)).map (·, ())) := by
    rw [pullSeq_visited hinj, hv, p.pullSeq_afterStrand, hfin, hr, List.map_cons,
      expand_cons_constant (x := 0) (by simpa using hne) (fun s hs => ?_)]
    · simp only [slabMap_lastEdge, lt_irrefl, Nat.lt_succ_self, if_true, if_false]
      cases f <;> simp
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
      have := (hb t ht).2
      rw [slabMap_lastEdge, if_neg (by omega), if_neg (by omega)]
  have htop : pieces (lastEdge c) p.topList =
      split ([upAt 0 posName] ++ visited ![1, 2] ((straight 1 1 0).map (·, ()) ++
        (straight 1 0 (if f then 2 else 0)).map (·, ()))) := by
    rw [pieces, topList, pullSeq, List.flatMap_append, ← pullSeq, ← pullSeq, hA, hB]
  have hbottom : pieces (OrderHom.const (Fin 1) (Fin.last c)) p.childList =
      split (visited (fun _ => 1) ((straight 0 1 0).map (·, ()) ++
        (straight 0 0 (if f then 1 else 0)).map (·, ()))) := by
    rw [pieces, p.pullSeq_childList hinj₁ hc hb,
      expand_cons_constant (x := 0) (by simpa using hne) (fun s hs => ?_), hf]
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
    rw [slabMap_const_last, if_neg (by have := (hb t ht).2; omega)]
  have hstrand : pieces (OrderHom.const (Fin 1) (Fin.last c)) (risingStrand c) =
      [[upAt 0 posName]] := (pieces_risingStrand _).trans rfl
  have hneg : (fun _ => ((1 : ℕ) : ℝ)) = negName := funext fun _ => Nat.cast_one
  have hthird : (fun _ => ((2 : ℕ) : ℝ)) = strandName := funext fun _ => Nat.cast_ofNat
  cases f
  · have hx : pieces (OrderHom.const (Fin 1) (Fin.last c)) p.childList = [[downAt 0 negName]] := by
      rw [hbottom, ← hneg]
      rfl
    have he : pieces (lastEdge c) p.topList = [[upAt 0 posName, downAt 0 negName]] := by
      rw [htop, ← hneg]
      rfl
    exact ⟨_, _, Or.inl rfl,
      Family.pull_ofVec_eq (Fin.forall_fin_two.2
        ⟨by simp [List.finRange_succ, hstrand], by simp [List.finRange_succ, hx]⟩),
      Family.pull_ofVec_eq (Fin.forall_fin_one.2 (by simp [List.finRange_succ, he]))⟩
  · have hx : pieces (OrderHom.const (Fin 1) (Fin.last c)) p.childList =
        [[downAt 0 negName], [upAt 0 strandName]] := by
      rw [hbottom, ← hneg, ← hthird]
      rfl
    have he : pieces (lastEdge c) p.topList =
        [[upAt 0 posName, downAt 0 negName], [upAt 0 strandName, upAt 1 strandName]] := by
      rw [htop, ← hneg, ← hthird]
      rfl
    refine ⟨_, _, Or.inr rfl,
      Family.pull_ofVec_eq_pull_ofVec (Fin.forall_fin_two.2 ⟨?_, ?_⟩),
      Family.pull_ofVec_eq_pull_ofVec (Fin.forall_fin_one.2 ?_)⟩
    · simp [List.finRange_succ, hstrand]
      rfl
    · simp [List.finRange_succ, hx]
      rfl
    · simp [List.finRange_succ, he]
      rfl

end Parent

end CobordismLow.DimensionOne.Cells
