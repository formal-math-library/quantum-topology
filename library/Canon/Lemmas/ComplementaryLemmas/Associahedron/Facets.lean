import Canon.AlgebraicTopology.Operad.Augmentation

/-!
# The facets of the associahedron are products

A planar tree with an inner edge of length `1` is the same as a pair of trees: the one above the
edge and the one below it, in which the edge is a leaf.

* `ComplementaryLemmas.StasheffAssociahedron.facetHomeomorph`: the homeomorphism of a facet with the
  product of two associahedra.
-/

open Associahedron unitInterval

namespace ComplementaryLemmas.StasheffAssociahedron

variable {a s c : ℕ}

/-- The vertices `a, …, a + s`. -/
def inner (a s c : ℕ) : Fin (s + 1) ↪o Fin (a + s + c + 1) :=
  .ofStrictMono (fun i => ⟨a + i, by omega⟩) fun _ _ h => Nat.add_lt_add_left h a

/-- The vertices `0, …, a` and `a + s, …, a + s + c`. -/
def outer (c : ℕ) (hs : 2 ≤ s) : Fin (a + 1 + c + 1) ↪o Fin (a + s + c + 1) :=
  .ofStrictMono (fun i => ⟨if i ≤ a then i else i + s - 1, by split <;> omega⟩)
    fun i j (h : i.1 < j.1) => by simp only [Fin.lt_def]; split_ifs <;> omega

theorem val_inner (i : Fin (s + 1)) : (inner a s c i).val = a + i.val :=
  rfl

theorem val_outer (hs : 2 ≤ s) (i : Fin (a + 1 + c + 1)) :
    (outer c hs i).val = if i.val ≤ a then i.val else i.val + s - 1 :=
  rfl

theorem diagonal_injective {m n : ℕ} (φ : Fin (m + 1) ↪o Fin (n + 1)) :
    Function.Injective (diagonal φ) := fun d e h => by
  have h' := congrArg Subtype.val h
  exact Subtype.ext (Prod.ext (φ.injective (congrArg Prod.fst h'))
    (φ.injective (congrArg Prod.snd h')))

theorem eq_edge_iff {hs : 2 ≤ s} {hr : 1 ≤ a + c} {d : Diagonal (a + s + c)} :
    d = edge hs hr ↔ d.1.1.val = a ∧ d.1.2.val = a + s :=
  ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun h => Subtype.ext (Prod.ext (Fin.ext h.1) (Fin.ext h.2))⟩

/-- The edges above the edge `edge hs hr`. -/
theorem mem_range_inner {hs : 2 ≤ s} {hr : 1 ≤ a + c} {d : Diagonal (a + s + c)} :
    d ∈ Set.range (diagonal (inner a s c)) ↔ a ≤ d.1.1 ∧ d.1.2 ≤ a + s ∧ d ≠ edge hs hr := by
  rw [Ne, eq_edge_iff]
  constructor
  · rintro ⟨⟨⟨i, j⟩, hij, h⟩, rfl⟩
    dsimp only at hij h
    simp only [diagonal, val_inner]
    omega
  · rintro ⟨h₁, h₂, h⟩
    have := d.2
    refine ⟨⟨(⟨d.1.1 - a, by omega⟩, ⟨d.1.2 - a, by omega⟩), by dsimp only; omega⟩,
      Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_))⟩ <;>
    · simp only [diagonal, val_inner]
      omega

/-- The edges that are neither above that edge nor in its place. -/
theorem mem_range_outer {hs : 2 ≤ s} {hr : 1 ≤ a + c} {d : Diagonal (a + s + c)} :
    d ∈ Set.range (diagonal (outer c hs)) ↔ (d.1.1.val ≤ a ∨ a + s ≤ d.1.1) ∧
      (d.1.2.val ≤ a ∨ a + s ≤ d.1.2) ∧ d ≠ edge hs hr := by
  rw [Ne, eq_edge_iff]
  constructor
  · rintro ⟨⟨⟨i, j⟩, hij, h⟩, rfl⟩
    dsimp only at hij h
    simp only [diagonal, val_outer]
    split_ifs <;> omega
  · rintro ⟨h₁, h₂, h⟩
    have hd := d.2
    have key (i : ℕ) (hi : i ≤ a ∨ a + s ≤ i) :
        ∃ j, (j ≤ a ∧ j = i) ∨ (a < j ∧ j + s = i + 1) :=
      hi.elim (fun h => ⟨i, .inl ⟨h, rfl⟩⟩) fun h => ⟨i + 1 - s, .inr ⟨by omega, by omega⟩⟩
    obtain ⟨i, hi⟩ := key _ h₁
    obtain ⟨j, hj⟩ := key _ h₂
    refine ⟨⟨(⟨i, by omega⟩, ⟨j, by omega⟩), by dsimp only; omega⟩,
      Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_))⟩ <;>
    · simp only [diagonal, val_outer]
      split_ifs <;> omega

/-- The tree with an edge of length `1` between the tree `k.1` and a leaf of `k.2`. -/
noncomputable def graft (hs : 2 ≤ s) (hr : 1 ≤ a + c)
    (k : StasheffAssociahedron s × StasheffAssociahedron (a + 1 + c)) : Diagonal (a + s + c) → I :=
  Function.extend (diagonal (inner a s c)) k.1.1
    (Function.extend (diagonal (outer c hs)) k.2.1 fun d => if d = edge hs hr then 1 else 0)

section

variable (hs : 2 ≤ s) (hr : 1 ≤ a + c)
  (k : StasheffAssociahedron s × StasheffAssociahedron (a + 1 + c))

theorem graft_inner (d : Diagonal s) : graft hs hr k (diagonal (inner a s c) d) = k.1.1 d :=
  (diagonal_injective _).extend_apply _ _ _

include hr in
theorem outer_notMem_range (d : Diagonal (a + 1 + c)) :
    diagonal (outer c hs) d ∉ Set.range (diagonal (inner a s c)) := fun h => by
  have h₁ := (mem_range_inner (hs := hs) (hr := hr)).1 h
  have h₂ := (mem_range_outer (hs := hs) (hr := hr)).1 ⟨d, rfl⟩
  rw [Ne, eq_edge_iff] at h₁
  have := (diagonal (outer c hs) d).2
  omega

theorem graft_outer (d : Diagonal (a + 1 + c)) :
    graft hs hr k (diagonal (outer c hs) d) = k.2.1 d :=
  (Function.extend_apply' _ _ _ (outer_notMem_range hs hr d)).trans
    ((diagonal_injective _).extend_apply _ _ _)

theorem graft_of_notMem {d : Diagonal (a + s + c)}
    (h₁ : d ∉ Set.range (diagonal (inner a s c))) (h₂ : d ∉ Set.range (diagonal (outer c hs))) :
    graft hs hr k d = if d = edge hs hr then 1 else 0 :=
  (Function.extend_apply' _ _ _ h₁).trans (Function.extend_apply' _ _ _ h₂)

theorem graft_edge : graft hs hr k (edge hs hr) = 1 :=
  (graft_of_notMem hs hr k (fun h => (mem_range_inner.1 h).2.2 rfl)
    fun h => (mem_range_outer.1 h).2.2 rfl).trans (if_pos rfl)

theorem graft_crosses (d e : Diagonal (a + s + c)) (h : d.Crosses e) :
    graft hs hr k d = 0 ∨ graft hs hr k e = 0 := by
  have key {m : ℕ} (φ : Fin (m + 1) ↪o Fin (a + s + c + 1)) (d e : Diagonal m)
      (h : (diagonal φ d).Crosses (diagonal φ e)) : d.Crosses e := by
    simpa only [Diagonal.Crosses, diagonal, φ.lt_iff_lt] using h
  have cases (d : Diagonal (a + s + c)) (hd : graft hs hr k d ≠ 0) :
      d ∈ Set.range (diagonal (inner a s c)) ∨ d ∈ Set.range (diagonal (outer c hs)) ∨
        d = edge hs hr := by
    by_contra! h
    exact hd ((graft_of_notMem hs hr k h.1 h.2.1).trans (if_neg h.2.2))
  by_contra! h₀
  rcases cases d h₀.1 with hd | hd | hd <;> rcases cases e h₀.2 with he | he | he
  · obtain ⟨d, rfl⟩ := hd
    obtain ⟨e, rfl⟩ := he
    rw [graft_inner, graft_inner] at h₀
    exact (k.1.2 d e (key _ d e h)).elim h₀.1 h₀.2
  on_goal 4 =>
    obtain ⟨d, rfl⟩ := hd
    obtain ⟨e, rfl⟩ := he
    rw [graft_outer, graft_outer] at h₀
    exact (k.2.2 d e (key _ d e h)).elim h₀.1 h₀.2
  all_goals
    have h' : (d.1.1.val < e.1.1.val ∧ e.1.1.val < d.1.2.val ∧ d.1.2.val < e.1.2.val) ∨
      (e.1.1.val < d.1.1.val ∧ d.1.1.val < e.1.2.val ∧ e.1.2.val < d.1.2.val) := h
    simp only [mem_range_inner (hs := hs) (hr := hr), mem_range_outer (hr := hr), eq_edge_iff]
      at hd he
    omega

end

theorem continuous_restrict {m n : ℕ} (φ : Fin (m + 1) ↪o Fin (n + 1)) :
    Continuous (restrict φ) :=
  .subtype_mk (f := fun (k : StasheffAssociahedron n) d => k.1 (diagonal φ d))
    (continuous_pi fun d => (continuous_apply (diagonal φ d)).comp continuous_subtype_val) _

/-- The trees in which the edge `edge hs hr` has length `1` are the pairs of trees, by the parts
above and below that edge. -/
noncomputable def facetHomeomorph (hs : 2 ≤ s) (hr : 1 ≤ a + c) :
    {k : StasheffAssociahedron (a + s + c) // k.1 (edge hs hr) = 1} ≃ₜ
      StasheffAssociahedron s × StasheffAssociahedron (a + 1 + c) where
  toFun k := (k.1.above, k.1.below hs)
  invFun k := ⟨⟨graft hs hr k, graft_crosses hs hr k⟩, graft_edge hs hr k⟩
  left_inv k := by
    refine Subtype.ext (Subtype.ext (funext fun d => ?_))
    by_cases h₁ : d ∈ Set.range (diagonal (inner a s c))
    · obtain ⟨d, rfl⟩ := h₁
      exact graft_inner hs hr _ d
    by_cases h₂ : d ∈ Set.range (diagonal (outer c hs))
    · obtain ⟨d, rfl⟩ := h₂
      exact graft_outer hs hr _ d
    refine (graft_of_notMem hs hr _ h₁ h₂).trans ?_
    split_ifs with h
    · rw [h, k.2]
    · refine ((k.1.2 d (edge hs hr) ?_).resolve_right fun h => zero_ne_one (h.symm.trans k.2)).symm
      rw [mem_range_inner (hs := hs) (hr := hr), Ne, eq_edge_iff] at h₁
      rw [mem_range_outer (hr := hr), Ne, eq_edge_iff] at h₂
      rw [eq_edge_iff] at h
      have hd := d.2
      change (d.1.1.val < a ∧ a < d.1.2.val ∧ d.1.2.val < a + s) ∨
        (a < d.1.1.val ∧ d.1.1.val < a + s ∧ a + s < d.1.2.val)
      omega
  right_inv k := Prod.ext (Subtype.ext (funext (graft_inner hs hr k)))
    (Subtype.ext (funext (graft_outer hs hr k)))
  continuous_toFun := ((continuous_restrict _).comp continuous_subtype_val).prodMk
    ((continuous_restrict _).comp continuous_subtype_val)
  continuous_invFun := by
    refine ((continuous_pi fun d => ?_).subtype_mk _).subtype_mk _
    by_cases h₁ : d ∈ Set.range (diagonal (inner a s c))
    · obtain ⟨d, rfl⟩ := h₁
      simp only [graft_inner]
      exact (continuous_apply d).comp (continuous_subtype_val.comp continuous_fst)
    by_cases h₂ : d ∈ Set.range (diagonal (outer c hs))
    · obtain ⟨d, rfl⟩ := h₂
      simp only [graft_outer]
      exact (continuous_apply d).comp (continuous_subtype_val.comp continuous_snd)
    simp only [graft_of_notMem hs hr _ h₁ h₂]
    exact continuous_const

theorem facetHomeomorph_apply (hs : 2 ≤ s) (hr : 1 ≤ a + c)
    (k : {k : StasheffAssociahedron (a + s + c) // k.1 (edge hs hr) = 1}) :
    facetHomeomorph hs hr k = (k.1.above, k.1.below hs) :=
  rfl

end ComplementaryLemmas.StasheffAssociahedron
