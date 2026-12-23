import Canon.Lemmas.CombinatorialMap.EdgeWord
import Mathlib.Tactic.Group

/-!
# Flat connections on the sphere are pure gauge

On a combinatorial map of genus zero every flat function on the darts with values in a group, not
necessarily abelian, is the difference of a potential at the vertices.  The proof gauges away the
values along a spanning tree.  The other edges form a spanning tree of the dual map, and the face
relations, read from the leaves of that tree to its root, make their values trivial as well.

## Main results

* `CombinatorialMapB.exists_parent`: a spanning tree, given by parent darts of decreasing rank.
* `CombinatorialMapB.IsFlat.exists_potential`: on genus zero a flat function has a potential.
* `CombinatorialMapB.isFlat_of_potential`: a difference of a potential is flat.
* `CombinatorialMapB.potential_unique`: on a connected map two potentials of the same function
  differ by a constant on the left.
-/

namespace CombinatorialMapB

/-- If every set that contains a root and is closed under taking the start of an arrow ending in it
is everything, then every other point has a parent arrow that leads to a point of smaller rank. -/
theorem exists_parent {X D : Type*} (src tgt : D → X) (r : X)
    (h : ∀ S : Set X, r ∈ S → (∀ d, tgt d ∈ S → src d ∈ S) → ∀ x, x ∈ S) :
    ∃ (rk : X → ℕ) (p : {x // x ≠ r} → D),
      ∀ x, src (p x) = x.1 ∧ rk (tgt (p x)) < rk x.1 := by
  classical
  let reach : ℕ → Set X :=
    fun n => Nat.rec (motive := fun _ => Set X) {r}
      (fun _ R => R ∪ {x | ∃ d, src d = x ∧ tgt d ∈ R}) n
  have hall : ∀ x, ∃ n, x ∈ reach n :=
    h {x | ∃ n, x ∈ reach n} ⟨0, rfl⟩
      fun d ⟨n, hn⟩ => ⟨n + 1, Or.inr ⟨d, rfl, hn⟩⟩
  let rk : X → ℕ := fun x => Nat.find (p := fun n => x ∈ reach n) (hall x)
  have hp : ∀ x : {x // x ≠ r}, ∃ d, src d = x.1 ∧ rk (tgt d) < rk x.1 := by
    intro x
    have hx : x.1 ∈ reach (rk x.1) := Nat.find_spec (hall x.1)
    cases hk : rk x.1 with
    | zero =>
      rw [hk] at hx
      exact absurd hx x.2
    | succ n =>
      rw [hk] at hx
      rcases hx with hx | ⟨d, hd, hd'⟩
      · exact absurd hx (Nat.find_min (hall x.1) (show n < rk x.1 by omega))
      · exact ⟨d, hd, Nat.lt_succ_of_le (Nat.find_min' (hall (tgt d)) hd')⟩
  choose p hp using hp
  exact ⟨rk, p, hp⟩

variable {D V E F : Type*} [Finite D]

/-- A function on the darts of a connected map that is unchanged by `rot` and by `flip` is
constant. -/
theorem eq_of_invariant (M : CombinatorialMapB D V E F)
    (hconn : ∀ d d' : D, ∃ s ∈ Subgroup.closure {M.rot, M.flip}, s d = d') {β : Type*}
    (s : D → β) (hr : ∀ d, s (M.rot d) = s d) (hf : ∀ d, s (M.flip d) = s d) (d d' : D) :
    s d = s d' := by
  obtain ⟨g, hg, rfl⟩ := hconn d d'
  induction hg using Subgroup.closure_induction generalizing d with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact (hr d).symm
    · exact (hf d).symm
  | one => rfl
  | mul x y _ _ hx hy => rw [Equiv.Perm.mul_apply, ← hx, ← hy]
  | inv x _ hx => exact (by simpa using hx (x⁻¹ d) : s (x⁻¹ d) = s d).symm

/-- The parent edges of a tree given by parent darts of decreasing rank are distinct. -/
theorem edge_parent_injective (M : CombinatorialMapB D V E F) {X : Type*} (src : D → X) {r : X}
    {rk : X → ℕ} {p : {x // x ≠ r} → D}
    (hp : ∀ x, src (p x) = x.1 ∧ rk (src (M.flip (p x))) < rk x.1) :
    Function.Injective fun x => M.edge (p x) := by
  intro x y hxy
  rcases (M.edge_eq_iff (p x) (p y)).1 hxy with h | h
  · exact Subtype.ext (by rw [← (hp x).1, ← (hp y).1, h])
  · have h1 := (hp x).2
    have h2 := (hp y).2
    rw [← h, (hp y).1] at h1
    rw [h, M.flip_flip, (hp x).1, ← (hp y).1, h] at h2
    rw [← (hp y).1, h] at h1
    omega

/-- A set of faces that is preserved across every edge outside a spanning tree of the vertices is
preserved across every edge: a cycle contained in a tree is empty. -/
theorem face_flip_iff_of_tree (M : CombinatorialMapB D V E F) {r : V} {rk : V → ℕ}
    {p : {v // v ≠ r} → D}
    (hp : ∀ v, M.vert (p v) = v.1 ∧ rk (M.vert (M.flip (p v))) < rk v.1) (S : Set F)
    (hS : ∀ d, (∀ v, M.edge (p v) ≠ M.edge d) → (M.face d ∈ S ↔ M.face (M.flip d) ∈ S)) (d : D) :
    M.face d ∈ S ↔ M.face (M.flip d) ∈ S := by
  by_contra hd
  have hbad : ∃ v, ¬(M.face (p v) ∈ S ↔ M.face (M.flip (p v)) ∈ S) := by
    by_cases hT : ∀ v, M.edge (p v) ≠ M.edge d
    · exact absurd (hS d hT) hd
    push Not at hT
    obtain ⟨v, hv⟩ := hT
    refine ⟨v, ?_⟩
    rcases (M.edge_eq_iff (p v) d).1 hv with h | h
    · exact h ▸ hd
    · rw [h, M.flip_flip] at hd
      exact fun hh => hd hh.symm
  classical
  have : Finite V := Finite.of_surjective _ M.vert_surjective
  have : Fintype {v // v ≠ r} := Fintype.ofFinite _
  obtain ⟨v, hv, hmax⟩ := (Finset.univ.filter fun v : {v // v ≠ r} =>
    ¬(M.face (p v) ∈ S ↔ M.face (M.flip (p v)) ∈ S)).exists_max_image (fun v => rk v.1)
      (let ⟨v, hv⟩ := hbad; ⟨v, by simpa using hv⟩)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv hmax
  -- the only edge at `v` whose sides differ is the parent edge
  have hstep : ∀ e, M.vert e = v.1 → e ≠ p v →
      (M.face e ∈ S ↔ M.face (M.rot.symm e) ∈ S) := by
    intro e he hne
    rw [← face_flip_eq]
    by_contra hbade
    obtain ⟨w, hw⟩ : ∃ w, M.edge (p w) = M.edge e := by
      by_contra hno
      exact hbade (hS e fun w hw => hno ⟨w, hw⟩)
    rcases (M.edge_eq_iff (p w) e).1 hw with h | h
    · have : w = v := Subtype.ext (by rw [← (hp w).1, ← h, he])
      exact hne (this ▸ h)
    · have hlt := (hp w).2
      rw [← h, he] at hlt
      have hle := hmax w (by
        intro hh
        apply hbade
        rw [h, M.flip_flip]
        exact hh.symm)
      omega
  apply hv
  rw [face_flip_eq]
  -- so the side is constant on a full turn around `v`
  set m := Function.minimalPeriod M.rot (p v) with hm
  have hm0 : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts
    (M.rot.injective.mem_periodicPts _)
  have hk : ∀ k, k < m → (M.face (M.rot^[k] (p v)) ∈ S ↔ M.face (p v) ∈ S) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [← ih (by omega)]
      have h1 := hstep (M.rot^[k + 1] (p v)) (by rw [vert_iterate_rot, (hp v).1]) (fun he =>
        Nat.succ_ne_zero k
          (Function.iterate_injOn_Iio_minimalPeriod (f := M.rot) (x := p v)
            (show k + 1 < m from hk) (show 0 < m from hm0) he))
      rwa [show M.rot.symm (M.rot^[k + 1] (p v)) = M.rot^[k] (p v) by
        rw [Function.iterate_succ_apply', Equiv.symm_apply_apply]] at h1
  have hlast : M.rot.symm (p v) = M.rot^[m - 1] (p v) := by
    rw [Equiv.symm_apply_eq, ← Function.iterate_succ_apply' M.rot, Nat.succ_eq_add_one,
      Nat.sub_add_cancel hm0, hm, Function.iterate_minimalPeriod]
  rw [hlast]
  exact (hk (m - 1) (by omega)).symm

variable {G : Type*} [Group G]

/-- A flat function whose values at all darts of a face except one are trivial is trivial at that
dart as well. -/
theorem IsFlat.eq_one_of_face {M : CombinatorialMapB D V E F} {c : D → G} (hc : M.IsFlat c)
    (d : D) (h : ∀ e, M.face e = M.face d → e ≠ d → c e = 1) : c d = 1 := by
  set φ : Equiv.Perm D := M.rot⁻¹ * M.flip with hφ
  set m := Function.minimalPeriod φ d with hm
  have hm0 : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts (φ.injective.mem_periodicPts _)
  have hret : (φ ^ m) d = d := by
    rw [← Equiv.Perm.iterate_eq_pow]
    exact Function.iterate_minimalPeriod
  have hprod := hc.2 d m hret
  obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [hk, List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map] at hprod
  have htail : ((List.range k).map ((fun j => c ((φ ^ j) d)) ∘ Nat.succ)).prod = 1 := by
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    rw [List.mem_range] at hj
    refine h _ ((M.face_eq_iff _ _).2 ⟨-((j + 1 : ℕ) : ℤ), ?_⟩) ?_
    · rw [zpow_neg, zpow_natCast, Equiv.Perm.inv_def, Equiv.symm_apply_eq]
    · intro he
      refine Nat.succ_ne_zero j (Function.iterate_injOn_Iio_minimalPeriod (f := φ) (x := d)
        (show j + 1 < m by omega) (show 0 < m from hm0) ?_)
      simpa only [Equiv.Perm.iterate_eq_pow, pow_zero, Equiv.Perm.one_apply] using he
  rw [htail] at hprod
  simpa using hprod

/-- A difference of a potential on the vertices is flat. -/
theorem isFlat_of_potential (M : CombinatorialMapB D V E F) (g : V → G) :
    M.IsFlat fun d => (g (M.vert d))⁻¹ * g (M.vert (M.flip d)) := by
  refine ⟨fun d => ?_, fun d n hn => ?_⟩
  · simp [M.flip_flip]
  · have key : ∀ n, (((List.range n).map fun k => (g (M.vert (((M.rot⁻¹ * M.flip) ^ k) d)))⁻¹ *
        g (M.vert (M.flip (((M.rot⁻¹ * M.flip) ^ k) d))))).prod =
        (g (M.vert d))⁻¹ * g (M.vert (((M.rot⁻¹ * M.flip) ^ n) d)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.prod_append, ih, List.map_singleton,
          List.prod_singleton, pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
          mul_assoc, mul_inv_cancel_left]
        congr 2
        rw [← vert_rot_eq M (M.rot⁻¹ _), Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    rw [key, hn, inv_mul_cancel]

/-- **Flat functions on a sphere are pure gauge.** On a combinatorial map of genus zero every flat
function with values in a group is the difference of a potential on the vertices. -/
theorem IsFlat.exists_potential {M : CombinatorialMapB D V E F} {c : D → G} (hM : M.HasGenus 0)
    (hc : M.IsFlat c) :
    ∃ g : V → G, ∀ d, c d = (g (M.vert d))⁻¹ * g (M.vert (M.flip d)) := by
  classical
  obtain ⟨⟨d₀⟩, hconn, heuler⟩ := hM
  have : Finite V := Finite.of_surjective _ M.vert_surjective
  have : Finite E := Finite.of_surjective _ M.edge_surjective
  have : Finite F := Finite.of_surjective _ M.face_surjective
  -- the spanning tree
  obtain ⟨rk, p, hp⟩ := exists_parent (X := V) M.vert (fun d => M.vert (M.flip d)) (M.vert d₀) (by
    intro S hr hclosed x
    obtain ⟨d, rfl⟩ := M.vert_surjective x
    refine (eq_of_invariant M hconn (fun e => M.vert e ∈ S) (fun e => by rw [vert_rot_eq])
      (fun e => propext ⟨fun h => hclosed e h, fun h => hclosed (M.flip e) ?_⟩) d₀ d) ▸ hr
    rwa [M.flip_flip])
  -- the potential that trivialises the tree
  obtain ⟨g, hg⟩ : ∃ g : V → G, ∀ v : {v // v ≠ M.vert d₀},
      c (p v) = (g (M.vert (p v)))⁻¹ * g (M.vert (M.flip (p v))) := by
    have key : ∀ n, ∃ g : V → G, ∀ v : {v // v ≠ M.vert d₀}, rk v.1 < n →
        c (p v) = (g (M.vert (p v)))⁻¹ * g (M.vert (M.flip (p v))) := by
      intro n
      induction n with
      | zero => exact ⟨fun _ => 1, fun v hv => absurd hv (Nat.not_lt_zero _)⟩
      | succ n ih =>
        obtain ⟨g, hg⟩ := ih
        refine ⟨fun x => if h : x ≠ M.vert d₀ ∧ rk x = n then
          g (M.vert (M.flip (p ⟨x, h.1⟩))) * (c (p ⟨x, h.1⟩))⁻¹ else g x, fun v hv => ?_⟩
        have hlow : rk (M.vert (M.flip (p v))) < n := by have := (hp v).2; omega
        by_cases hn : rk v.1 = n
        · simp only [(hp v).1]
          rw [dif_pos ⟨v.2, hn⟩, dif_neg (fun h => by omega)]
          simp
        · simp only [(hp v).1]
          rw [dif_neg (fun h => hn h.2), dif_neg (fun h => by omega)]
          have := hg v (by omega)
          rwa [(hp v).1] at this
    have : Fintype V := Fintype.ofFinite V
    obtain ⟨g, hg⟩ := key (Finset.univ.sup rk + 1)
    exact ⟨g, fun v => hg v (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ _)))⟩
  refine ⟨g, ?_⟩
  -- the gauge transformed function
  set c' : D → G := fun d => g (M.vert d) * c d * (g (M.vert (M.flip d)))⁻¹ with hc'
  have hflat : M.IsFlat c' := by
    refine ⟨fun d => ?_, fun d n hn => ?_⟩
    · simp only [hc', M.flip_flip, hc.1 d]
      group
    · have key : ∀ n, ((List.range n).map fun k => c' (((M.rot⁻¹ * M.flip) ^ k) d)).prod =
          g (M.vert d) * ((List.range n).map fun k => c (((M.rot⁻¹ * M.flip) ^ k) d)).prod *
            (g (M.vert (((M.rot⁻¹ * M.flip) ^ n) d)))⁻¹ := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          have hv : M.vert (((M.rot⁻¹ * M.flip) ^ (n + 1)) d) =
              M.vert (M.flip (((M.rot⁻¹ * M.flip) ^ n) d)) := by
            rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← vert_rot_eq M (M.rot⁻¹ _),
              Equiv.Perm.inv_def, Equiv.apply_symm_apply]
          simp only [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
            List.prod_singleton]
          rw [ih, hv]
          simp only [hc', mul_assoc, inv_mul_cancel_left]
      rw [key, hn, hc.2 d n hn, mul_one, mul_inv_cancel]
  suffices h1 : ∀ d, c' d = 1 by
    intro d
    have h := h1 d
    simp only [hc', mul_inv_eq_one] at h
    rw [← h, inv_mul_cancel_left]
  have htree : ∀ d v, M.edge (p v) = M.edge d → c' d = 1 := by
    intro d v hv
    have h0 : c' (p v) = 1 := by simp only [hc', hg v]; group
    rcases (M.edge_eq_iff (p v) d).1 hv with h | h
    · rwa [h]
    · rw [h, hflat.1, h0, inv_one]
  -- the tree of the other edges in the dual map
  obtain ⟨rkF, q, hq⟩ := exists_parent (X := F) (D := {d // ∀ v, M.edge (p v) ≠ M.edge d})
    (fun d => M.face d.1) (fun d => M.face (M.flip d.1)) (M.face d₀) (by
    intro S hr hclosed x
    obtain ⟨d, rfl⟩ := M.face_surjective x
    have hside : ∀ e, M.face e ∈ S ↔ M.face (M.flip e) ∈ S := by
      refine face_flip_iff_of_tree M hp S fun e he => ⟨fun h => ?_, fun h => hclosed ⟨e, he⟩ h⟩
      exact hclosed ⟨M.flip e, fun v => by rw [edge_flip_eq]; exact he v⟩ (by rwa [M.flip_flip])
    refine (eq_of_invariant M hconn (fun e => M.face e ∈ S) (fun e => propext ?_)
      (fun e => propext (hside e).symm) d₀ d) ▸ hr
    conv_lhs => rw [hside (M.rot e), face_flip_eq, Equiv.symm_apply_apply])
  -- every edge lies in one of the two trees
  have hcover : ∀ d, (∀ v, M.edge (p v) ≠ M.edge d) → ∃ f, M.edge (q f).1 = M.edge d := by
    intro d hd
    by_contra hno
    push Not at hno
    let j : {v // v ≠ M.vert d₀} ⊕ {f // f ≠ M.face d₀} ⊕ Unit → E :=
      Sum.elim (fun v => M.edge (p v)) (Sum.elim (fun f => M.edge (q f).1) fun _ => M.edge d)
    have hj : Function.Injective j := by
      refine (edge_parent_injective M M.vert hp).sumElim
        ((?_ : Function.Injective fun f => M.edge (q f).1).sumElim
          (fun _ _ _ => rfl) fun f _ => hno f) ?_
      · exact edge_parent_injective M M.face (p := fun f => (q f).1) hq
      · rintro v (f | u)
        · exact (q f).2 v
        · exact hd v
    have hcard := Nat.card_le_card_of_injective j hj
    have : Fintype V := Fintype.ofFinite V
    have : Fintype F := Fintype.ofFinite F
    rw [Nat.card_sum, Nat.card_sum, Nat.card_unique (α := Unit), Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq, Fintype.card_subtype_eq] at hcard
    have hV : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨M.vert d₀⟩
    have hF : 0 < Fintype.card F := Fintype.card_pos_iff.2 ⟨M.face d₀⟩
    simp only [Nat.card_eq_fintype_card] at heuler hcard
    omega
  -- from the leaves of the dual tree to the root
  have : Fintype F := Fintype.ofFinite F
  have hq1 : ∀ k, ∀ f : {f // f ≠ M.face d₀}, Finset.univ.sup rkF ≤ rkF f.1 + k →
      c' (q f).1 = 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro f hf
      refine hflat.eq_one_of_face _ fun e he hne => ?_
      rw [(hq f).1] at he
      by_cases hT : ∃ v, M.edge (p v) = M.edge e
      · obtain ⟨v, hv⟩ := hT
        exact htree e v hv
      · push Not at hT
        obtain ⟨f', hf'⟩ := hcover e hT
        rcases (M.edge_eq_iff (q f').1 e).1 hf' with h | h
        · have : f' = f := Subtype.ext (by rw [← (hq f').1, ← h, he])
          exact absurd (this ▸ h) hne
        · have hlt := (hq f').2
          rw [← h, he] at hlt
          have hle : rkF f'.1 ≤ Finset.univ.sup rkF := Finset.le_sup (Finset.mem_univ _)
          rw [h, hflat.1, ih (k - (rkF f'.1 - rkF f.1)) (by omega) f' (by omega), inv_one]
  intro d
  by_cases hT : ∃ v, M.edge (p v) = M.edge d
  · obtain ⟨v, hv⟩ := hT
    exact htree d v hv
  · push Not at hT
    obtain ⟨f, hf⟩ := hcover d hT
    have h0 := hq1 (Finset.univ.sup rkF) f le_add_self
    rcases (M.edge_eq_iff (q f).1 d).1 hf with h | h
    · rwa [h]
    · rw [h, hflat.1, h0, inv_one]

/-- On a connected map two potentials of the same function differ by a constant on the left. -/
theorem potential_unique (M : CombinatorialMapB D V E F)
    (hconn : ∀ d d' : D, ∃ s ∈ Subgroup.closure {M.rot, M.flip}, s d = d') {g g' : V → G}
    (h : ∀ d, (g (M.vert d))⁻¹ * g (M.vert (M.flip d)) =
      (g' (M.vert d))⁻¹ * g' (M.vert (M.flip d))) (u w : V) :
    g' u * (g u)⁻¹ = g' w * (g w)⁻¹ := by
  obtain ⟨d, rfl⟩ := M.vert_surjective u
  obtain ⟨d', rfl⟩ := M.vert_surjective w
  refine eq_of_invariant M hconn (fun e => g' (M.vert e) * (g (M.vert e))⁻¹)
    (fun e => by rw [vert_rot_eq]) (fun e => ?_) d d'
  have he : g' (M.vert (M.flip e)) =
      g' (M.vert e) * ((g (M.vert e))⁻¹ * g (M.vert (M.flip e))) := by
    rw [h e, mul_inv_cancel_left]
  simp only [he]
  group

end CombinatorialMapB
