/-
A plane map and a circle that crosses four of its arcs.
-/
import Canon.Lemmas.CombinatorialMap.CutCircle
import Canon.Lemmas.CombinatorialMap.GenusZeroCycles
import Canon.Lemmas.Graph.PlaneFrontier

/-!
# A plane map cut along a circle through four arcs

A circle crosses a combinatorial map of genus zero in four arcs, no two crossing points on one arc.
The map need not be connected.  Inside and outside, the ends of the cut arcs are gathered at one new
vertex each.

The cut map arises from the map with four new vertices of valence two on the arcs by three merges of
neighbouring vertices and one cut of the vertex of valence eight so obtained.  A merge along a
segment of the circle keeps genus zero when the segment runs in a face or joins two pieces of the
map.

## Main results

* `CombinatorialMapB.CircleArcs.isGenusZero_cut`: the cut map has genus zero if neighbouring points
  of the circle that lie in one piece border one face, and a colouring of the faces changes at every
  point of the circle.
* `CombinatorialMapB.CircleArcs.sameFace`: if the cut map has genus zero, neighbouring points of the
  circle that lie in one piece border one face.
-/

namespace CombinatorialMapB

open Equiv

/-- If two vertices of one piece can be merged without leaving genus zero, they border one face. -/
theorem IsGenusZero.sameCycle_of_mul_swap {D : Type*} [Finite D] [DecidableEq D] {σ α : Perm D}
    (hα : ∀ d, α (α d) = d) {x y : D} (hσ : ¬σ.SameCycle x y)
    (hr : (Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid α) x y) (h : IsGenusZero σ α)
    (h' : IsGenusZero (σ * swap x y) α) : (σ * α).SameCycle (α x) (α y) := by
  by_contra hφ
  rw [isGenusZero_iff] at h h'
  have h1 := Perm.card_cycles_mul_swap_of_not_sameCycle σ hσ
  have h2 := Perm.card_cycles_mul_swap_of_not_sameCycle (σ * α) hφ
  rw [← mul_swap_mul_eq σ α hα] at h2
  have hS : Perm.SameCycle.setoid (σ * swap x y) ⊔ Perm.SameCycle.setoid α =
      Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid α := by
    refine le_antisymm (sup_le (fun u v huv => ?_) le_sup_right)
      (sup_le (fun u v huv => (le_sup_left : Perm.SameCycle.setoid (σ * swap x y) ≤ _)
        (Perm.SameCycle.mul_swap_of_not_sameCycle hσ huv)) le_sup_right)
    rcases sameCycle_mul_swap_merge (Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid α)
      le_sup_left huv with h3 | ⟨h4, h5⟩ | ⟨h4, h5⟩
    · exact h3
    · exact Setoid.trans' _ h4 (Setoid.trans' _ hr (Setoid.symm' _ h5))
    · exact Setoid.trans' _ h4 (Setoid.trans' _ (Setoid.symm' _ hr) (Setoid.symm' _ h5))
  rw [hS] at h'
  omega

/-- A cycle on which two permutations agree is a cycle of both. -/
theorem sameCycle_of_agree_on {D : Type*} [Finite D] {f g : Perm D} (P : D → Prop)
    (hf : ∀ d, P d → P (f d)) (hfg : ∀ d, P d → g d = f d) {a b : D} (ha : P a)
    (h : f.SameCycle a b) : g.SameCycle a b := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  have key : ∀ n : ℕ, P ((f ^ n) a) ∧ (g ^ n) a = (f ^ n) a := by
    intro n
    induction n with
    | zero => exact ⟨ha, rfl⟩
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply, ih.2]
      exact ⟨hf _ ih.1, hfg _ ih.1⟩
  exact ⟨n, by rw [zpow_natCast, (key n).2]⟩

namespace CircleArcs

variable {H : Type*} {σ α : Perm H} (K : CircleArcs σ α 4)

/-- The turn that joins the two new ends at each point of the circle to a vertex on the arc. -/
def throughTurn : Perm (Bool × Fin 4) := Equiv.prodCongr boolNot (Equiv.refl _)

/-- The exchange of new ends that merges the vertices at the two ends of a segment. -/
def segmentSwap (k : Fin 4) : Perm (Bool × Fin 4) := swap (false, k) (true, k + 1)

/-- The new vertices of the cut map arise by three merges and a cut. -/
theorem throughTurn_mul_segmentSwap : throughTurn * segmentSwap 0 * segmentSwap 2 * segmentSwap 1 *
    segmentSwap 3 = endTurn 4 := by
  refine Equiv.ext ?_
  decide

/-- The two new ends at a point, after the arcs of the cut map are followed. -/
theorem edge_ends_not (hα : ∀ d, α (α d) = d) (q : Bool × Fin 4) :
    α (K.ends (throughTurn q)) = K.ends q := by
  rw [K.edge_ends hα]
  exact congrArg K.ends (Prod.ext (Bool.not_not _) rfl)

variable [Finite H]

/-- New vertices of valence two on the four arcs keep genus zero. -/
theorem isGenusZero_through (hα : ∀ d, α (α d) = d) (hα' : ∀ d, α d ≠ d) (h : IsGenusZero σ α) :
    IsGenusZero (Perm.sumCongr σ throughTurn) (K.cutPerm hα) := by
  classical
  cases nonempty_fintype H
  rw [isGenusZero_iff_euler _ _ hα hα'] at h
  rw [isGenusZero_iff_euler _ _ (K.cutPerm_cutPerm hα) (K.cutPerm_ne hα hα'),
    ← hasFacePotentials_iff_euler _ _ (K.cutPerm_cutPerm hα) (K.cutPerm_ne hα hα'),
    ← hasPotentials_iff_hasFacePotentials]
  intro z hz hc
  have hend : ∀ q, z (.inl (K.ends q)) = -z (.inr q) := fun q => by
    have := hz (.inr q)
    exact this
  have hthrough : ∀ q, z (.inr (throughTurn q)) = -z (.inr q) := fun q => by
    have := hc (Sum.elim 0 fun r => if r.2 = q.2 then 1 else 0) (by rintro (d | r) <;> rfl)
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, zero_add, Fintype.sum_prod_type, Fintype.sum_bool, ite_mul, one_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    obtain ⟨_ | _, k⟩ := q
    · exact eq_neg_of_add_eq_zero_left this
    · exact eq_neg_of_add_eq_zero_right this
  obtain ⟨g, hg, hzg⟩ := hasPotentials_of_euler σ α hα hα' h (fun d => z (.inl d)) (fun d => by
    by_cases hd : ∃ q, K.ends q = d
    · obtain ⟨q, rfl⟩ := hd
      rw [K.edge_ends hα, hend, hend]
      exact congrArg Neg.neg (hthrough q)
    · have := hz (.inl d)
      rwa [show K.cutPerm hα (.inl d) = .inl (α d) from K.cutMap_of_ne fun q hq => hd ⟨q, hq⟩]
        at this) (fun u hu => by
    have := hc (Sum.elim u 0) (by rintro (d | r) <;> simp [hu])
    simpa [Fintype.sum_sum_type] using this)
  have hgσ : ∀ q, g (σ (K.ends q)) = g (K.ends (throughTurn q)) := fun q => by
    rw [← K.edge_ends_not hα q, hg]
  refine ⟨Sum.elim g fun q => g (K.ends (throughTurn q)), ?_, ?_⟩
  · rintro (d | q)
    · by_cases hd : ∃ q, K.ends q = d
      · obtain ⟨q, rfl⟩ := hd
        rw [show K.cutPerm hα (.inl (K.ends q)) = .inr q from K.cutMap_ends q]
        exact congrArg (fun r => g (K.ends r)) (Prod.ext (Bool.not_not _) rfl)
      · rw [show K.cutPerm hα (.inl d) = .inl (α d) from K.cutMap_of_ne fun q hq => hd ⟨q, hq⟩]
        exact hg d
    · exact hgσ q
  · rintro (d | q)
    · refine (hzg d).trans ?_
      by_cases hd : ∃ q, K.ends q = d
      · obtain ⟨q, rfl⟩ := hd
        rw [show K.cutPerm hα (.inl (K.ends q)) = .inr q from K.cutMap_ends q, K.edge_ends hα]
        rfl
      · rw [show K.cutPerm hα (.inl d) = .inl (α d) from K.cutMap_of_ne fun q hq => hd ⟨q, hq⟩]
        rfl
    · have h1 := hzg (K.ends q)
      rw [hend, K.edge_ends hα] at h1
      exact (neg_eq_iff_eq_neg.1 h1).trans (neg_sub _ _)

omit [Finite H] in
/-- The vertices at the ends of a segment of the circle are merged, or cut apart. -/
theorem sumCongr_mul_segmentSwap [DecidableEq H] (R : Perm (Bool × Fin 4)) (k : Fin 4) :
    Perm.sumCongr σ (R * segmentSwap k) =
      Perm.sumCongr σ R * swap (.inr (false, k)) (.inr (true, k + 1)) := by
  rw [← Perm.sumCongr_refl_swap, Perm.sumCongr_mul]
  rfl

/-- A merge of two vertices along a segment that runs in a face or joins two pieces keeps genus
zero. -/
theorem isGenusZero_merge [DecidableEq H] (hα : ∀ d, α (α d) = d) {R : Perm (Bool × Fin 4)}
    {k : Fin 4} (P : Bool × Fin 4 → Bool) (hP : ∀ q, P (R q) = P q)
    (hk : P (false, k) ≠ P (true, k + 1))
    (h : IsGenusZero (Perm.sumCongr σ R) (K.cutPerm hα))
    (h' : (Perm.sumCongr σ R * K.cutPerm hα).SameCycle (.inl (K.ends (false, k)))
        (.inl (K.ends (true, k + 1))) ∨
      ¬(Perm.SameCycle.setoid (Perm.sumCongr σ R) ⊔ Perm.SameCycle.setoid (K.cutPerm hα))
        (.inr (false, k)) (.inr (true, k + 1))) :
    IsGenusZero (Perm.sumCongr σ (R * segmentSwap k)) (K.cutPerm hα) := by
  have hR : ¬(Perm.sumCongr σ R).SameCycle (.inr (false, k)) (.inr (true, k + 1)) := fun hc =>
    hk (hc.apply_eq_of_invariant (u := Sum.elim (fun _ => false) P) (by
      rintro (d | q)
      · rfl
      · exact hP q))
  rw [sumCongr_mul_segmentSwap]
  rcases h' with h' | h'
  · exact h.mul_swap_left_of_sameCycle_face (K.cutPerm_cutPerm hα) hR h'
  · exact h.mul_swap_left_of_not_rel (K.cutPerm_cutPerm hα) h'

/-- A cut of a vertex along a segment keeps genus zero. -/
theorem isGenusZero_split [DecidableEq H] (hα : ∀ d, α (α d) = d) {R : Perm (Bool × Fin 4)}
    {k : Fin 4} (hk : ∃ n : Fin 8, (R ^ (n : ℕ)) (false, k) = (true, k + 1))
    (h : IsGenusZero (Perm.sumCongr σ R) (K.cutPerm hα)) :
    IsGenusZero (Perm.sumCongr σ (R * segmentSwap k)) (K.cutPerm hα) := by
  rw [sumCongr_mul_segmentSwap]
  refine h.mul_swap_left_split (K.cutPerm_cutPerm hα) (by simp) ?_
  obtain ⟨n, hn⟩ := hk
  refine ⟨(n : ℕ), ?_⟩
  rw [zpow_natCast, ← hn]
  generalize (n : ℕ) = m
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply]; rfl

omit [Finite H] in
/-- The side of a dart of the cut map. -/
def side : H ⊕ Bool × Fin 4 → Bool := Sum.elim K.inside Prod.fst

omit [Finite H] in
/-- The vertices of the cut map lie on one side. -/
theorem side_cutRot (x : H ⊕ Bool × Fin 4) : K.side (cutRot σ 4 x) = K.side x := by
  rcases x with d | q
  · exact K.inside_rot d
  · rfl

omit [Finite H] in
/-- The edges of the cut map lie on one side. -/
theorem side_cutPerm (hα : ∀ d, α (α d) = d) (x : H ⊕ Bool × Fin 4) :
    K.side (K.cutPerm hα x) = K.side x := by
  rcases x with d | q
  · by_cases hd : ∃ q, K.ends q = d
    · obtain ⟨q, rfl⟩ := hd
      exact (congrArg K.side (K.cutMap_ends q)).trans (K.inside_ends q).symm
    · have hd : ∀ q, K.ends q ≠ d := fun q hq => hd ⟨q, hq⟩
      exact (congrArg K.side (K.cutMap_of_ne hd)).trans (K.inside_edge hd)
  · exact K.inside_ends q

omit [Finite H] in
/-- The face walk of the subdivided map off the circle. -/
theorem through_apply_of_ne (hα : ∀ d, α (α d) = d) {d : H} (hd : ∀ q, K.ends q ≠ d) :
    (Perm.sumCongr σ throughTurn * K.cutPerm hα) (.inl d) = .inl (σ (α d)) := by
  show Perm.sumCongr σ throughTurn (K.cutMap (.inl d)) = _
  rw [K.cutMap_of_ne hd]
  rfl

omit [Finite H] in
/-- The face walk of the subdivided map turns around the new vertices. -/
theorem through_apply_ends (hα : ∀ d, α (α d) = d) (q : Bool × Fin 4) :
    (Perm.sumCongr σ throughTurn * K.cutPerm hα) (.inl (K.ends q)) = .inr (throughTurn q) := by
  show Perm.sumCongr σ throughTurn (K.cutMap (.inl (K.ends q))) = _
  rw [K.cutMap_ends]
  rfl

omit [Finite H] in
/-- The subdivided map has the faces of the map. -/
theorem sameCycle_through_iff (hα : ∀ d, α (α d) = d) {a b : H} :
    (Perm.sumCongr σ throughTurn * K.cutPerm hα).SameCycle (.inl a) (.inl b) ↔
      (σ * α).SameCycle a b := by
  set F := Perm.sumCongr σ throughTurn * K.cutPerm hα
  constructor
  · refine fun h => Perm.SameCycle.rel_of_forall_rel_apply
      (r := fun x y => (σ * α).SameCycle (Sum.elim id (fun q => K.ends (throughTurn q)) x)
        (Sum.elim id (fun q => K.ends (throughTurn q)) y))
      ⟨fun _ => .refl _ _, fun h => h.symm, fun h h' => h.trans h'⟩ ?_ h
    rintro (d | q)
    · by_cases hd : ∃ q, K.ends q = d
      · obtain ⟨q, rfl⟩ := hd
        rw [K.through_apply_ends hα]
        show (σ * α).SameCycle (K.ends q) (K.ends (!!q.1, q.2))
        rw [Bool.not_not]
      · rw [K.through_apply_of_ne hα fun q hq => hd ⟨q, hq⟩]
        exact ⟨1, by rw [zpow_one]; rfl⟩
    · refine ⟨1, ?_⟩
      show σ (α (K.ends (throughTurn q))) = σ (K.ends q)
      rw [K.edge_ends_not hα]
  · refine fun h => Perm.SameCycle.rel_of_forall_rel_apply
      (r := fun a b => F.SameCycle (.inl a) (.inl b))
      ⟨fun _ => .refl _ _, fun h => h.symm, fun h h' => h.trans h'⟩ (fun d => ?_) h
    by_cases hd : ∃ q, K.ends q = d
    · obtain ⟨q, rfl⟩ := hd
      refine ⟨((2 : ℕ) : ℤ), ?_⟩
      rw [zpow_natCast, pow_two, Perm.mul_apply, K.through_apply_ends hα]
      show Sum.inl (σ (K.ends (throughTurn q))) = Sum.inl (σ (α (K.ends q)))
      rw [K.edge_ends hα]
      rfl
    · exact ⟨1, by rw [zpow_one, K.through_apply_of_ne hα fun q hq => hd ⟨q, hq⟩]; rfl⟩

omit [Finite H] in
/-- The subdivided map has the pieces of the map. -/
theorem rel_through_iff (hα : ∀ d, α (α d) = d) (p q : Bool × Fin 4) :
    (Perm.SameCycle.setoid (Perm.sumCongr σ throughTurn) ⊔ Perm.SameCycle.setoid (K.cutPerm hα))
        (.inr p) (.inr q) ↔
      (Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid α) (K.ends p) (K.ends q) := by
  set r := Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid α
  set r' := Perm.SameCycle.setoid (Perm.sumCongr σ throughTurn) ⊔
    Perm.SameCycle.setoid (K.cutPerm hα)
  have hσ : ∀ d, r d (σ d) := fun d => (le_sup_left : Perm.SameCycle.setoid σ ≤ r)
    ⟨1, by rw [zpow_one]⟩
  have hσ' : ∀ x, r' x (Perm.sumCongr σ throughTurn x) := fun d =>
    (le_sup_left : Perm.SameCycle.setoid (Perm.sumCongr σ throughTurn) ≤ r') ⟨1, by rw [zpow_one]⟩
  have hα₁ : ∀ d, r d (α d) := sup_rel_apply_right σ α
  have hα₂ : ∀ x, r' x (K.cutPerm hα x) := sup_rel_apply_right _ _
  constructor
  · refine fun h => (sup_le (c := r.comap (Sum.elim id K.ends)) (fun x y hxy => ?_)
      fun x y hxy => ?_) h
    · refine Perm.SameCycle.rel_of_forall_rel_apply (r.comap (Sum.elim id K.ends)).iseqv
        (fun x => ?_) hxy
      rcases x with d | q
      · exact hσ d
      · have := hα₁ (K.ends q)
        rwa [K.edge_ends hα] at this
    · refine Perm.SameCycle.rel_of_forall_rel_apply (r.comap (Sum.elim id K.ends)).iseqv
        (fun x => ?_) hxy
      rcases x with d | q
      · by_cases hd : ∃ q, K.ends q = d
        · obtain ⟨q, rfl⟩ := hd
          show r (K.ends q) (Sum.elim id K.ends (K.cutMap (.inl (K.ends q))))
          rw [K.cutMap_ends]
          exact r.refl _
        · show r d (Sum.elim id K.ends (K.cutMap (.inl d)))
          rw [K.cutMap_of_ne fun q hq => hd ⟨q, hq⟩]
          exact hα₁ d
      · exact r.refl _
  · intro h
    have key : r ≤ r'.comap Sum.inl := by
      refine sup_le (fun a b hab => ?_) fun a b hab => ?_
      · exact Perm.SameCycle.rel_of_forall_rel_apply (r'.comap Sum.inl).iseqv
          (fun d => hσ' (.inl d)) hab
      · refine Perm.SameCycle.rel_of_forall_rel_apply (r'.comap Sum.inl).iseqv (fun d => ?_) hab
        by_cases hd : ∃ q, K.ends q = d
        · obtain ⟨q, rfl⟩ := hd
          show r' (.inl (K.ends q)) (.inl (α (K.ends q)))
          rw [K.edge_ends hα]
          exact r'.trans (r'.symm (hα₂ (.inr q)))
            (r'.trans (hσ' (.inr q)) (hα₂ (.inr (throughTurn q))))
        · have := hα₂ (.inl d)
          rwa [show K.cutPerm hα (.inl d) = .inl (α d) from K.cutMap_of_ne fun q hq => hd ⟨q, hq⟩]
            at this
    exact r'.trans (hα₂ (.inr p)) (r'.trans (key h) (r'.symm (hα₂ (.inr q))))

/-- In a union `U` of pieces the circle crosses equally many arcs with either colour on their left
side. -/
theorem sum_colour_eq_zero {χ : H → Bool} (hχσ : ∀ d, χ (σ d) = !χ d) (hχα : ∀ d, χ (α d) = !χ d)
    (hα : ∀ d, α (α d) = d) (U : H → Prop) [DecidablePred U] (hUσ : ∀ d, U (σ d) ↔ U d)
    (hUα : ∀ d, U (α d) ↔ U d) :
    ∑ k, (if U (K.innerEnd k) then if χ (K.innerEnd k) then 1 else -1 else 0 : ℤ) = 0 := by
  classical
  cases nonempty_fintype H
  let s : H → ℤ := fun d => if U d then if χ d then 1 else -1 else 0
  have hsσ : ∀ d, s (σ d) = -s d := fun d => by
    simp only [s, hUσ, hχσ]
    split_ifs <;> simp_all
  have hsα : ∀ d, s (α d) = -s d := fun d => by
    simp only [s, hUα, hχα]
    split_ifs <;> simp_all
  have h0 : ∑ d, (if K.inside d then s d else 0) = 0 := by
    have h1 := Equiv.sum_comp σ fun d => if K.inside d then s d else 0
    simp only [K.inside_rot, hsσ] at h1
    have h2 : ∑ d, (if K.inside d then -s d else 0) = -∑ d, (if K.inside d then s d else 0) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun d _ => by split_ifs <;> simp
    omega
  have h1 : ∑ d, (if K.inside (α d) then s d else 0) = 0 := by
    have h1 := Equiv.sum_comp α fun d => if K.inside d then s d else 0
    simp only [hsα] at h1
    have h2 : ∑ d, (if K.inside (α d) then -s d else 0) =
        -∑ d, (if K.inside (α d) then s d else 0) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun d _ => by split_ifs <;> simp
    omega
  have h2 : ∑ q, ((if K.inside (K.ends q) then s (K.ends q) else 0) -
      if K.inside (α (K.ends q)) then s (K.ends q) else 0) = 0 :=
    (Fintype.sum_of_injective K.ends K.ends_injective _
      (fun d => (if K.inside d then s d else 0) - if K.inside (α d) then s d else 0) (fun d hd => by
        rw [K.inside_edge fun q hq => hd ⟨q, hq⟩, sub_self]) fun q => rfl).trans
      (by rw [Finset.sum_sub_distrib, h0, h1, sub_self])
  rw [Fintype.sum_prod_type, Fintype.sum_bool] at h2
  have h3 : ∀ k, ((if K.inside (K.ends (true, k)) then s (K.ends (true, k)) else 0) -
      if K.inside (α (K.ends (true, k))) then s (K.ends (true, k)) else 0) = s (K.innerEnd k) :=
    fun k => by
      rw [K.edge_ends hα, K.inside_ends, K.inside_ends]
      exact sub_zero _
  have h4 : ∀ k, ((if K.inside (K.ends (false, k)) then s (K.ends (false, k)) else 0) -
      if K.inside (α (K.ends (false, k))) then s (K.ends (false, k)) else 0) = s (K.innerEnd k) :=
    fun k => by
      rw [K.edge_ends hα, K.inside_ends, K.inside_ends]
      exact (zero_sub _).trans ((congrArg Neg.neg (hsα _)).trans (neg_neg _))
  simp only [h3, h4] at h2
  change ∑ k, s (K.innerEnd k) = 0
  omega

/-- **A map of genus zero cut along a circle through four arcs.**  The faces have a colouring that
changes at every arc and agrees at the two ends of each segment of the circle, and neighbouring
points of the circle that lie in one piece of the map border one face.  Then the map cut along the
circle, with the two new vertices, has genus zero. -/
theorem isGenusZero_cut (hα : ∀ d, α (α d) = d) (hα' : ∀ d, α d ≠ d) (h : IsGenusZero σ α)
    {χ : H → Bool} (hχ : ∀ d, χ (σ (α d)) = χ d) (hχ' : ∀ d, χ (α d) = !χ d)
    (hseg : ∀ k, χ (α (K.innerEnd k)) = χ (K.innerEnd (k + 1)))
    (hsame : ∀ k, (σ * α).SameCycle (α (K.innerEnd k)) (K.innerEnd (k + 1)) ∨
      ¬(Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid α) (K.innerEnd k) (K.innerEnd (k + 1))) :
    IsGenusZero (cutRot σ 4) (K.cutPerm hα) := by
  classical
  let F : Perm (Bool × Fin 4) → Perm (H ⊕ Bool × Fin 4) := fun R =>
    Perm.sumCongr σ R * K.cutPerm hα
  let p : Fin 4 → H ⊕ Bool × Fin 4 := fun k => .inl (K.ends (false, k))
  let q : Fin 4 → H ⊕ Bool × Fin 4 := fun k => .inl (K.ends (true, k + 1))
  have hF : ∀ R k, F (R * segmentSwap k) = F R * swap (p k) (q k) := fun R k => by
    show Perm.sumCongr σ (R * segmentSwap k) * K.cutPerm hα = _
    rw [sumCongr_mul_segmentSwap, mul_swap_mul_eq _ _ (K.cutPerm_cutPerm hα)]
    rfl
  -- the colour of a face
  let c : H ⊕ Bool × Fin 4 → Bool := Sum.elim χ fun r => χ (K.ends (throughTurn r))
  have hχσ : ∀ d, χ (σ d) = !χ d := fun d => by
    conv_lhs => rw [← hα d, hχ, hχ']
  have hc0 : ∀ x, c (F throughTurn x) = c x := by
    rintro (d | r)
    · by_cases hd : ∃ r, K.ends r = d
      · obtain ⟨r, rfl⟩ := hd
        rw [K.through_apply_ends hα]
        exact congrArg (fun r => χ (K.ends r)) (Prod.ext (Bool.not_not _) rfl)
      · rw [K.through_apply_of_ne hα fun r hr => hd ⟨r, hr⟩]
        exact hχ d
    · show χ (σ (K.ends r)) = χ (K.ends (throughTurn r))
      rw [hχσ, ← hχ', K.edge_ends hα]
      rfl
  have hpq : ∀ k, c (p k) = c (q k) := hseg
  have hp : ∀ k, c (p k) ≠ c (p (k + 1)) := fun k => by
    rw [hpq k]
    exact (Bool.not_ne_self _).symm.trans_eq (hχ' _).symm
  have hcF : ∀ R k, (∀ x, c (F R x) = c x) → ∀ x, c (F (R * segmentSwap k) x) = c x :=
    fun R k hR x => by
      rw [hF, Perm.mul_apply, hR, swap_apply_def]
      split_ifs with h1 h2
      · rw [h1, hpq]
      · rw [h2, hpq]
      · rfl
  have hagree : ∀ R k x, c x ≠ c (p k) → F (R * segmentSwap k) x = F R x := fun R k x hx => by
    rw [hF, Perm.mul_apply, swap_apply_of_ne_of_ne (fun e => hx (by rw [e]))
      fun e => hx (by rw [e, hpq])]
  -- the merge along the first segment
  have h0 := K.isGenusZero_merge hα (R := throughTurn) (k := 0) (fun r => decide (r.2 = 0))
    (by decide) (by decide) (K.isGenusZero_through hα hα' h) (by
      refine (hsame 0).imp (K.sameCycle_through_iff hα).2 fun hn hr => hn ?_
      exact Setoid.trans' _ (sup_rel_apply_right σ α _) ((K.rel_through_iff hα _ _).1 hr))
  -- the merge along the third segment
  have h2 := K.isGenusZero_merge hα (k := 2) (fun r => decide (r.2 = 2)) (by decide) (by decide) h0
    (Or.inl (by
      by_contra hn
      have h := Perm.sameCycle_mul_swap_self_of_not_sameCycle hn
      have h' : (F (throughTurn * segmentSwap 0 * segmentSwap 2 * segmentSwap 1 *
          segmentSwap 3)).SameCycle (p 2) (q 2) :=
        sameCycle_of_agree_on (fun x => c x = c (p 2)) (fun x hx => by
          rw [← hx]
          exact hcF _ 2 (hcF _ 0 hc0) x) (fun x hx => by
            rw [hagree _ 3 x (hx.trans_ne (hp 2)), hagree _ 1 x (hx.trans_ne (hp 1).symm)]) rfl
          (by rw [hF]; exact h)
      rw [throughTurn_mul_segmentSwap] at h'
      have := h'.apply_eq_of_invariant (u := K.side) fun x =>
        (K.side_cutRot (K.cutPerm hα x)).trans (K.side_cutPerm hα x)
      exact Bool.false_ne_true ((K.inside_ends _).symm.trans (this.trans (K.inside_ends _)))))
  -- the merge along the second segment
  have h1 := K.isGenusZero_merge hα (k := 1) (fun r => decide (r.2 = 0 ∨ r.2 = 1)) (by decide)
    (by decide) h2 (by
      refine (hsame 1).imp (fun h => ?_) fun hn hr => ?_
      · exact sameCycle_of_agree_on (fun x => c x = c (p 1)) (fun x hx => (hc0 x).trans hx)
          (fun x hx => (hagree _ 2 x (hx.trans_ne (hp 1))).trans
            (hagree _ 0 x (hx.trans_ne (hp 0).symm))) rfl
              ((K.sameCycle_through_iff hα).2 h)
      · let r := Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid α
        have hrσ : ∀ d, r (K.innerEnd 1) (σ d) ↔ r (K.innerEnd 1) d := fun d =>
          have hd : r d (σ d) := (le_sup_left : Perm.SameCycle.setoid σ ≤ r) ⟨1, by rw [zpow_one]⟩
          ⟨fun h => r.trans h (r.symm hd), fun h => r.trans h hd⟩
        have hrα : ∀ d, r (K.innerEnd 1) (α d) ↔ r (K.innerEnd 1) d := fun d =>
          have hd : r d (α d) := sup_rel_apply_right σ α d
          ⟨fun h => r.trans h (r.symm hd), fun h => r.trans h hd⟩
        have hU := K.sum_colour_eq_zero hχσ hχ' hα (r (K.innerEnd 1)) hrσ hrα
        have hχk : ∀ k, χ (K.innerEnd (k + 1)) = !χ (K.innerEnd k) := fun k =>
          (hseg k).symm.trans (hχ' _)
        have hn' : ¬r (K.innerEnd 1) (K.innerEnd 2) := hn
        have e1 : χ (K.innerEnd 1) = !χ (K.innerEnd 0) := hχk 0
        have e3 : χ (K.innerEnd 3) = χ (K.innerEnd 1) := by
          have e2 := hχk 1
          exact (hχk 2).trans (by rw [show (2 : Fin 4) = 1 + 1 from rfl, e2, Bool.not_not])
        have h03 : r (K.innerEnd 1) (K.innerEnd 0) ∧ ¬r (K.innerEnd 1) (K.innerEnd 3) := by
          rw [Fin.sum_univ_four, if_pos (r.refl _), if_neg hn', e3, e1] at hU
          by_cases h0 : r (K.innerEnd 1) (K.innerEnd 0) <;>
            by_cases h3 : r (K.innerEnd 1) (K.innerEnd 3) <;>
            cases hc : χ (K.innerEnd 0) <;> simp [h0, h3, hc] at hU ⊢
        have hends : ∀ s : Bool × Fin 4, r (K.innerEnd 1) (K.ends s) ↔ s.2 = 0 ∨ s.2 = 1 := by
          have hk : ∀ k : Fin 4, r (K.innerEnd 1) (K.innerEnd k) ↔ k = 0 ∨ k = 1 := by
            intro k
            fin_cases k
            · exact iff_of_true h03.1 (Or.inl rfl)
            · exact iff_of_true (r.refl _) (Or.inr rfl)
            · exact iff_of_false hn' (by decide)
            · exact iff_of_false h03.2 (by decide)
          rintro ⟨_ | _, k⟩
          · exact (hrα _).trans (hk k)
          · exact hk k
        refine hn' ((sup_rel_iff_of_closed (P := Sum.elim (r (K.innerEnd 1)) fun s =>
          r (K.innerEnd 1) (K.ends s)) ?_ ?_ hr).1 ((hends _).2 (Or.inr rfl)))
        · rintro (d | s)
          · exact hrσ d
          · refine (hends _).trans (Iff.trans ?_ (hends s).symm)
            revert s
            decide
        · rintro (d | s)
          · by_cases hd : ∃ s, K.ends s = d
            · obtain ⟨s, rfl⟩ := hd
              rw [show K.cutPerm hα (.inl (K.ends s)) = .inr s from K.cutMap_ends s]
              rfl
            · rw [show K.cutPerm hα (.inl d) = .inl (α d) from
                K.cutMap_of_ne fun s hs => hd ⟨s, hs⟩]
              exact hrα d
          · rfl)
  have h3 := K.isGenusZero_split hα (k := 3) (by decide) h1
  rwa [throughTurn_mul_segmentSwap] at h3

/-- **Neighbouring points of the circle border one face** if they lie in one piece of the map and
the map cut along the circle has genus zero. -/
theorem sameFace (hα : ∀ d, α (α d) = d) (h : IsGenusZero (cutRot σ 4) (K.cutPerm hα)) (k : Fin 4) :
    (σ * α).SameCycle (α (K.innerEnd k)) (K.innerEnd (k + 1)) ∨
      ¬(Perm.SameCycle.setoid σ ⊔ Perm.SameCycle.setoid α) (K.innerEnd k) (K.innerEnd (k + 1)) := by
  classical
  -- the two new vertices are merged and then cut into the vertices on the arcs
  have ht : ∀ k : Fin 4, endTurn 4 * segmentSwap (k + 1) * segmentSwap (k + 2) *
        segmentSwap (k + 3) = throughTurn * segmentSwap k ∧
      (∃ n : Fin 8, ((endTurn 4 * segmentSwap (k + 1)) ^ (n : ℕ)) (false, k + 2) =
        (true, k + 2 + 1)) ∧
      (∃ n : Fin 8, ((endTurn 4 * segmentSwap (k + 1) * segmentSwap (k + 2)) ^ (n : ℕ))
        (false, k + 3) = (true, k + 3 + 1)) ∧
      ∃ n : Fin 8, ((throughTurn * segmentSwap k) ^ (n : ℕ)) (false, k) = (true, k + 1) := by
    simp only [Equiv.ext_iff]
    decide
  obtain ⟨t1, t2, t3, t4⟩ := ht k
  have h1 := K.isGenusZero_merge hα (R := endTurn 4) (k := k + 1) Prod.fst (fun _ => rfl)
    Bool.false_ne_true h (Or.inr fun hr => Bool.false_ne_true ((sup_rel_iff_of_closed
      (P := fun x => K.side x = true) (fun x => by rw [← cutRot, K.side_cutRot])
      (fun x => by rw [K.side_cutPerm]) hr).2 rfl))
  have h3 := K.isGenusZero_split hα t3 (K.isGenusZero_split hα t2 h1)
  rw [t1] at h3
  have h4 := K.isGenusZero_split hα t4 h3
  rw [show throughTurn * segmentSwap k * segmentSwap k = throughTurn by
    rw [segmentSwap, Perm.mul_swap_mul_swap]] at h4
  rw [sumCongr_mul_segmentSwap] at h3
  refine or_iff_not_imp_right.2 fun hr => (K.sameCycle_through_iff hα).1
    (h4.sameCycle_of_mul_swap (K.cutPerm_cutPerm hα) (x := .inr (false, k))
      (y := .inr (true, k + 1)) (fun hc => ?_) ((K.rel_through_iff hα _ _).2 ?_) h3)
  · exact (by decide : ∀ k : Fin 4, k ≠ k + 1) k
      (hc.apply_eq_of_invariant (u := Sum.elim (fun _ => k) Prod.snd) (by rintro (d | q) <;> rfl))
  · exact Setoid.trans' _ (Setoid.symm' _ (sup_rel_apply_right σ α _)) (not_not.1 hr)

end CircleArcs

end CombinatorialMapB
