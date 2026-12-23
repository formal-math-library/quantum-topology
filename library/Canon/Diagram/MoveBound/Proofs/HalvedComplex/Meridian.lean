/-
The meridian round an arc of the exterior of a grid diagram.
-/
import Canon.Diagram.MoveBound.Proofs.HalvedComplex.Exact
import Canon.Diagram.MoveBound.Proofs.HalvedComplex.Linking

/-!
# A meridian of the exterior of a grid diagram

The vertices over the arc at the `O` of a column form a circle of eight, one for each square, side
and corner face round the decorated point.  The core of an edge cocycle changes round the point by
the sum of the cocycle round this circle, and the linking cocycle is odd on it.

## Main definitions

* `LowDimensionalTopology.GridJoin.meridianFace`, `linkParity`.

## Main results

* `LowDimensionalTopology.GridJoin.exists_meridian`: the circle.
* `LowDimensionalTopology.GridJoin.sum_meridian_eq_dualSum`: the sum round it.
* `LowDimensionalTopology.GridJoin.sum_meridian_linkValue`: the linking number of the meridian.
-/

open Finset

namespace LowDimensionalTopology.GridJoin

variable {n : ℕ} [NeZero n] {G : Grid.Diagram n}

/-- The faces round the decorated point at the `O` of a column. -/
def meridianFace (G : Grid.Diagram n) (c : Fin n) : Fin 8 → Finset (Vertex n) :=
  ![insert (.inl c) (slabFace (G.O c)), squareFace c (G.O c), insert (.inr (G.O c)) (gapFace c),
    squareFace c (G.O c - 1), insert (.inl c) (slabFace (G.O c - 1)),
    squareFace (c - 1) (G.O c - 1), insert (.inr (G.O c)) (gapFace (c - 1)),
    squareFace (c - 1) (G.O c)]

/-- The linking cocycle mod two on an edge. -/
noncomputable def linkParity (G : Grid.Diagram n) (e : Finset (Fin (exterior G).numVertices)) :
    ZMod 2 :=
  ((∑ v ∈ e, ∑ w ∈ e with v < w, linkValue G v w : ℤ) : ZMod 2)

/-- The parity of the linking cocycle on an edge. -/
theorem linkParity_pair (hn : 3 ≤ n) {v w : Fin (exterior G).numVertices}
    (h : ({v, w} : Finset _) ∈ (exterior G).complex.faces) :
    linkParity G {v, w} = (linkValue G v w : ZMod 2) := by
  have hs := linkValue_add (a := v) (b := w) (c := v) hn h (mem_insert_self v _)
    (mem_insert_of_mem (mem_singleton_self w)) (mem_insert_self v _)
  rw [linkValue_self] at hs
  rcases lt_trichotomy v w with hlt | rfl | hlt
  · rw [linkParity, sum_pair hlt.ne, sum_filter, sum_filter, sum_pair hlt.ne, sum_pair hlt.ne]
    simp [hlt, hlt.not_gt]
  · simp [linkParity, linkValue_self, sum_filter]
  · rw [linkParity, sum_pair hlt.ne', sum_filter, sum_filter, sum_pair hlt.ne', sum_pair hlt.ne']
    simp only [hlt, hlt.not_gt, lt_irrefl, if_true, if_false, zero_add, add_zero]
    rw [show linkValue G w v = -linkValue G v w by linarith, Int.cast_neg, ZMod.neg_eq_self_mod_two]

/-- At an `O` the rows pass once more over the gap before the column than over the gap after. -/
theorem rowCross_O (hn : 3 ≤ n) (c : Fin n) :
    rowCross G c (G.O c) - rowCross G (c - 1) (G.O c) = -1 := by
  have hx : (G.X.symm (G.O c)).val ≠ c.val := fun e => G.O_ne_X c (by
    conv_rhs => rw [← Fin.ext e, Equiv.apply_symm_apply])
  have h1 : (1 : Fin n).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by omega)]
  have hc := c.isLt
  have hd := congrArg Fin.val (sub_add_cancel c 1)
  rw [Fin.val_add, h1] at hd
  have hdlt := (c - 1).isLt
  have := (G.X.symm (G.O c)).isLt
  simp only [rowCross, Equiv.symm_apply_apply, Fin.le_def]
  by_cases h : (c - 1).val + 1 = n
  · rw [h, Nat.mod_self] at hd
    split_ifs <;> omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hd
    split_ifs <;> omega

/-- The gap and the slab of the faces round a point, and their numbers of columns and rows. -/
theorem meridianFace_data (hn : 3 ≤ n) (c : Fin n) (i : Fin 8) :
    faceGap (meridianFace G c i) = (![c, c, c, c, c, c - 1, c - 1, c - 1] : Fin 8 → Fin n) i ∧
      faceSlab (meridianFace G c i) =
        (![G.O c, G.O c, G.O c, G.O c - 1, G.O c - 1, G.O c - 1, G.O c, G.O c] :
          Fin 8 → Fin n) i ∧
      (meridianFace G c i).toLeft.card = (![1, 2, 2, 2, 1, 2, 2, 2] : Fin 8 → ℕ) i ∧
      (meridianFace G c i).toRight.card = (![2, 2, 1, 2, 2, 2, 1, 2] : Fin 8 → ℕ) i := by
  have hB : ∀ k, (insert (Sum.inl c) (slabFace k) : Finset (Vertex n)).toLeft = {c} ∧
      (insert (Sum.inl c) (slabFace k) : Finset (Vertex n)).toRight = {k, k + 1} := fun k => by
    constructor <;> ext x <;> simp [slabFace, eq_comm]
  have hA : ∀ g, (insert (Sum.inr (G.O c)) (gapFace g) : Finset (Vertex n)).toLeft = {g, g + 1} ∧
      (insert (Sum.inr (G.O c)) (gapFace g) : Finset (Vertex n)).toRight = {G.O c} := fun g => by
    constructor <;> ext x <;> simp [gapFace, eq_comm]
  have h2 : ∀ a : Fin n, ({a, a + 1} : Finset (Fin n)).card = 2 := fun a =>
    card_pair (add_one_ne hn a).symm
  have dB : ∀ k, faceGap (insert (Sum.inl c) (slabFace k) : Finset (Vertex n)) = c ∧
      faceSlab (insert (Sum.inl c) (slabFace k) : Finset (Vertex n)) = k := fun k =>
    ⟨faceGap_of_column hn (hB k).1, faceSlab_of_slab hn (hB k).2⟩
  have dA : ∀ g, faceGap (insert (Sum.inr (G.O c)) (gapFace g) : Finset (Vertex n)) = g ∧
      faceSlab (insert (Sum.inr (G.O c)) (gapFace g) : Finset (Vertex n)) = G.O c := fun g =>
    ⟨faceGap_of_gap hn (hA g).1, faceSlab_of_row hn (hA g).2⟩
  have dT : ∀ g k : Fin n, faceGap (squareFace g k) = g ∧ faceSlab (squareFace g k) = k :=
    fun g k => ⟨faceGap_of_gap hn (toLeft_squareFace g k),
      faceSlab_of_slab hn (toRight_squareFace g k)⟩
  have h2' : ∀ a : Fin n, ({a - 1, a} : Finset (Fin n)).card = 2 := fun a => by
    simpa using h2 (a - 1)
  fin_cases i <;>
    simp [meridianFace, hB, hA, h2, h2', dB, dA, dT, toLeft_squareFace, toRight_squareFace]

/-- The faces round a point are off the arcs and contain the arc at it. -/
theorem meridianFace_spec (hn : 3 ≤ n) (c : Fin n) (i : Fin 8) :
    IsOffArcs G (meridianFace G c i) ∧
      ({.inl c, .inr (G.O c)} : Finset (Vertex n)) ⊆ meridianFace G c i := by
  have hsub : ∀ i, ∃ s k, meridianFace G c i ⊆ squareFace s k := fun i => by
    fin_cases i
    exacts [⟨c, G.O c, insert_subset (by simp [squareFace, gapFace]) subset_union_right⟩,
      ⟨_, _, subset_rfl⟩,
      ⟨c, G.O c, insert_subset (by simp [squareFace, slabFace]) subset_union_left⟩,
      ⟨_, _, subset_rfl⟩,
      ⟨c, G.O c - 1, insert_subset (by simp [squareFace, gapFace]) subset_union_right⟩,
      ⟨_, _, subset_rfl⟩,
      ⟨c - 1, G.O c, insert_subset (by simp [squareFace, slabFace]) subset_union_left⟩,
      ⟨_, _, subset_rfl⟩]
  refine ⟨?_, by fin_cases i <;>
    simp [meridianFace, squareFace, gapFace, slabFace, insert_subset_iff]⟩
  obtain ⟨s, k, h⟩ := hsub i
  refine isOffArcs_of_subset h ?_
  obtain ⟨-, -, hl, hr⟩ := meridianFace_data (G := G) hn c i
  by_cases h2 : (meridianFace G c i).toLeft.card = 2
  · obtain ⟨a, b, hab, he⟩ := card_eq_two.1 h2
    exact .inl ⟨a, by simp [he], b, by simp [he], hab⟩
  · have hr2 : (meridianFace G c i).toRight.card = 2 := by
      rw [hl] at h2
      rw [hr]
      fin_cases i <;> simp at h2 ⊢
    obtain ⟨a, b, hab, he⟩ := card_eq_two.1 hr2
    exact .inr ⟨a, by simp [he], b, by simp [he], hab⟩

/-- The faces round a point differ. -/
theorem meridianFace_injective (hn : 3 ≤ n) (c : Fin n) :
    Function.Injective (meridianFace G c) := by
  intro i j h
  obtain ⟨g₁, s₁, l₁, r₁⟩ := meridianFace_data (G := G) hn c i
  obtain ⟨g₂, s₂, l₂, r₂⟩ := meridianFace_data (G := G) hn c j
  rw [h] at g₁ s₁ l₁ r₁
  have eg := g₁.symm.trans g₂
  have es := s₁.symm.trans s₂
  have el := l₁.symm.trans l₂
  have er := r₁.symm.trans r₂
  have hc : c - 1 ≠ c := fun e => add_one_ne hn c (sub_eq_iff_eq_add.1 e).symm
  have hk : G.O c - 1 ≠ G.O c := fun e => add_one_ne hn _ (sub_eq_iff_eq_add.1 e).symm
  fin_cases i <;> fin_cases j <;> simp [hc, hc.symm, hk, hk.symm] at eg es el er ⊢

/-- Each face round a point and the next are comparable. -/
theorem meridianFace_comparable (c : Fin n) (i : Fin 8) :
    meridianFace G c i ⊆ meridianFace G c (i + 1) ∨
      meridianFace G c (i + 1) ⊆ meridianFace G c i := by
  fin_cases i
  · exact .inl (insert_subset (by simp [meridianFace, squareFace, gapFace]) subset_union_right)
  · exact .inr (insert_subset (by simp [meridianFace, squareFace, slabFace]) subset_union_left)
  · exact .inl (insert_subset (by simp [meridianFace, squareFace, slabFace]) subset_union_left)
  · exact .inr (insert_subset (by simp [meridianFace, squareFace, gapFace]) subset_union_right)
  · exact .inl (insert_subset (by simp [meridianFace, squareFace, gapFace]) subset_union_right)
  · exact .inr (insert_subset (by simp [meridianFace, squareFace, slabFace]) subset_union_left)
  · exact .inl (insert_subset (by simp [meridianFace, squareFace, slabFace]) subset_union_left)
  · exact .inr (insert_subset (by simp [meridianFace, squareFace, gapFace]) subset_union_right)

/-- The faces of the sides of the circle lie in those of the squares next to them. -/
theorem meridianFace_subset (c : Fin n) (i : Fin 8)
    (hi : i = 0 ∨ i = 2 ∨ i = 4 ∨ i = 6) :
    meridianFace G c i ⊆ meridianFace G c (i + 1) ∧
      meridianFace G c i ⊆ meridianFace G c (i - 1) := by
  rcases hi with rfl | rfl | rfl | rfl <;> constructor <;>
    simp [meridianFace, squareFace, gapFace, slabFace, subset_iff]

/-- The circle of eight vertices over the arc at the `O` of a column. -/
theorem exists_meridian (hn : 3 ≤ n) (c : Fin n) :
    ∃ x : Fin 8 → Fin (exterior G).numVertices, Function.Injective x ∧
      ∀ i, vertexPair G (x i) = ({.inl c, .inr (G.O c)}, meridianFace G c i) := by
  have h : ∀ i, ∃ v, vertexPair G v = ({.inl c, .inr (G.O c)}, meridianFace G c i) := fun i => by
    obtain ⟨hoff, hsub⟩ := meridianFace_spec (G := G) hn c i
    exact exists_halvedPair_eq (.inr (mem_arcFaces.2
      ⟨insert_nonempty _ _, c, G.O c, .inl rfl, subset_rfl⟩)) hoff.1 hoff.2 hsub
  choose x hx using h
  exact ⟨x, fun i j e => meridianFace_injective hn c
    (congrArg Prod.snd (((hx i).symm.trans (e ▸ rfl)).trans (hx j))), hx⟩

/-- The edges of the circle are faces of the exterior. -/
theorem meridian_edge_mem (c : Fin n) {x : Fin 8 → Fin (exterior G).numVertices}
    (hx : ∀ i, vertexPair G (x i) = ({.inl c, .inr (G.O c)}, meridianFace G c i)) (i : Fin 8) :
    ({x i, x (i + 1)} : Finset _) ∈ (exterior G).complex.faces := by
  have key : ∀ a b, meridianFace G c a ⊆ meridianFace G c b →
      ({x a, x b} : Finset _) ∈ (exterior G).complex.faces := fun a b h => by
    have := mem_faces_of_le (G := G) (a := x a) (b := x b) (c := x b)
      (by rw [hx, hx]; exact ⟨le_rfl, h⟩) le_rfl
      (by
        rw [hx]
        exact (halvedPair_spec (x a)).2.2.2.trans' (le_of_eq (congrArg Prod.fst (hx a)).symm))
    simpa using this
  rcases meridianFace_comparable (G := G) c i with h | h
  · exact key _ _ h
  · rw [pair_comm]
    exact key _ _ h

variable (hpure : ∀ s ∈ (exterior G).complex.faces,
  ∃ t ∈ (exterior G).tetraComplex.tets, s ⊆ t)

include hpure in
/-- The sum of an even edge function round the circle is the change of its core round the point. -/
theorem sum_meridian_eq_dualSum (hn : 3 ≤ n)
    {m : Finset (Fin (exterior G).numVertices) → ZMod 2}
    (hm : ∀ F ∈ (exterior G).tetraComplex.triangles, ∑ e ∈ F.powersetCard 2, m e = 0)
    (c : Fin n) {x : Fin 8 → Fin (exterior G).numVertices}
    (hx : ∀ i, vertexPair G (x i) = ({.inl c, .inr (G.O c)}, meridianFace G c i)) :
    ∑ i, m {x i, x (i + 1)} = dualSum (coreCochain G m) c (G.O c) := by
  set g := coreCochain G m
  let d : Fin 8 → ZMod 2 := fun i => m (insert (x i) (coreVertex G (meridianFace G c i)))
  have hxne : ∀ {i} {p}, vertexPair G p = (∅, meridianFace G c i) → ∀ j, p ≠ x j :=
    fun {i p} hp j e => by
      have := congrArg Prod.fst ((hp.symm.trans (e ▸ rfl)).trans (hx j))
      exact absurd this.symm (insert_ne_empty _ _)
  -- an edge is the core between its faces, with the values down from its ends
  have hedge : ∀ a b, meridianFace G c a ⊆ meridianFace G c b → a ≠ b →
      m {x a, x b} = d a + d b + g (meridianFace G c a) (meridianFace G c b) := fun a b h hne => by
    obtain ⟨p, hp, cp⟩ := exists_coreVertex (meridianFace_spec (G := G) hn c a).1
    obtain ⟨q, hq, cq⟩ := exists_coreVertex (meridianFace_spec (G := G) hn c b).1
    have hne' : meridianFace G c a ≠ meridianFace G c b :=
      fun e => hne (meridianFace_injective hn c e)
    have hxab : x a ≠ x b := fun e => hne'
      (congrArg Prod.snd (((hx a).symm.trans (e ▸ rfl)).trans (hx b)))
    have hpq : p ≠ q := fun e => hne' (congrArg Prod.snd ((hp.symm.trans (e ▸ rfl)).trans hq))
    have harc : ({.inl c, .inr (G.O c)} : Finset (Vertex n)) ⊆ meridianFace G c a :=
      (meridianFace_spec hn c a).2
    have e₁ := edge_add_edge hpure hm (hxne hp a) hxab (hxne hp b)
      (mem_faces_of_le (by rw [hp, hx]; exact ⟨Finset.empty_subset _, le_rfl⟩)
        (by rw [hx, hx]; exact ⟨le_rfl, h⟩) (by rw [hx, hp]; exact harc))
    have e₂ := edge_add_edge hpure hm hpq (hxne hq b) (hxne hp b)
      (mem_faces_of_le (by rw [hp, hq]; exact ⟨le_rfl, h⟩)
        (by rw [hq, hx]; exact ⟨Finset.empty_subset _, le_rfl⟩) (by rw [hx, hp]; exact harc))
    simp only [d, g, coreCochain, if_neg hne', cp, cq, singleton_union]
    rw [pair_comm (x a) p, pair_comm (x b) q]
    revert e₁ e₂
    generalize m {x a, x b} = A
    generalize m {p, x a} = B
    generalize m {p, x b} = C
    generalize m {q, x b} = D
    generalize m {p, q} = E
    revert A B C D E
    decide
  have hup := meridianFace_subset (G := G) c
  have hodd : ∀ a b : Fin 8, meridianFace G c b ⊆ meridianFace G c a → b ≠ a →
      m {x a, x b} = d b + d a + g (meridianFace G c b) (meridianFace G c a) := fun a b h hne => by
    rw [pair_comm]
    exact hedge b a h hne
  have cocyc : ∀ {u v w : Finset (Vertex n)}, IsOffArcs G u → IsOffArcs G v → IsOffArcs G w →
      u ⊆ v → v ⊆ w → u ≠ v → v ≠ w → g u w = g u v + g v w :=
      fun {u v w} hu hv hw huv hvw e₁ e₂ => by
    have e₃ : u ≠ w := fun e => e₁ (subset_antisymm huv (e ▸ hvw))
    obtain ⟨a, ha, ca⟩ := exists_coreVertex hu
    obtain ⟨b, hb, cb⟩ := exists_coreVertex hv
    obtain ⟨z, hz, cz⟩ := exists_coreVertex hw
    simp only [g, coreCochain, if_neg e₁, if_neg e₂, if_neg e₃, ca, cb, cz, singleton_union]
    exact edge_add_edge hpure hm
      (fun e => e₁ (congrArg Prod.snd ((ha.symm.trans (e ▸ rfl)).trans hb)))
      (fun e => e₂ (congrArg Prod.snd ((hb.symm.trans (e ▸ rfl)).trans hz)))
      (fun e => e₃ (congrArg Prod.snd ((ha.symm.trans (e ▸ rfl)).trans hz)))
      (mem_faces_of_le (by rw [ha, hb]; exact ⟨le_rfl, huv⟩)
        (by rw [hb, hz]; exact ⟨le_rfl, hvw⟩) (by simp [hz]))
  have two : ∀ a : Fin n, ∃ x ∈ ({a, a + 1} : Finset (Fin n)),
      ∃ y ∈ ({a, a + 1} : Finset (Fin n)), x ≠ y :=
    fun a => ⟨a, by simp, a + 1, by simp, (add_one_ne hn a).symm⟩
  have hgap : ∀ s k, G.O c ∈ ({k, k + 1} : Finset (Fin n)) →
      g (gapFace s) (squareFace s k) = g (gapFace s) (insert (.inr (G.O c)) (gapFace s)) +
        g (insert (.inr (G.O c)) (gapFace s)) (squareFace s k) := fun s k hk => by
    have hsub : insert (Sum.inr (G.O c)) (gapFace s) ⊆ squareFace s k :=
      insert_subset (mem_union_right _ (mem_image_of_mem _ hk)) subset_union_left
    refine cocyc (isOffArcs_of_subset (s := s) (k := k) subset_union_left
        (.inl (by simpa [gapFace] using two s)))
      (isOffArcs_of_subset hsub (.inl (by simpa [gapFace] using two s)))
      (isOffArcs_of_subset subset_rfl (.inl (by simpa [toLeft_squareFace] using two s)))
      (subset_insert _ _) hsub
      (fun e => by simpa [gapFace] using (Finset.ext_iff.1 e (.inr (G.O c))).2 (by simp))
      (fun e => ?_)
    have h₁ := (Finset.ext_iff.1 e (.inr k)).2 (by simp [squareFace, slabFace])
    have h₂ := (Finset.ext_iff.1 e (.inr (k + 1))).2 (by simp [squareFace, slabFace])
    simp [gapFace] at h₁ h₂
    exact add_one_ne hn k (h₂.trans h₁.symm)
  have hslab : ∀ s k, c ∈ ({s, s + 1} : Finset (Fin n)) →
      g (slabFace k) (squareFace s k) = g (slabFace k) (insert (.inl c) (slabFace k)) +
        g (insert (.inl c) (slabFace k)) (squareFace s k) := fun s k hc => by
    have hsub : insert (Sum.inl c) (slabFace k) ⊆ squareFace s k :=
      insert_subset (mem_union_left _ (mem_image_of_mem _ hc)) subset_union_right
    refine cocyc (isOffArcs_of_subset (s := s) (k := k) subset_union_right
        (.inr (by simpa [slabFace] using two k)))
      (isOffArcs_of_subset hsub (.inr (by simpa [slabFace] using two k)))
      (isOffArcs_of_subset subset_rfl (.inl (by simpa [toLeft_squareFace] using two s)))
      (subset_insert _ _) hsub
      (fun e => by simpa [slabFace] using (Finset.ext_iff.1 e (.inl c)).2 (by simp))
      (fun e => ?_)
    have h₁ := (Finset.ext_iff.1 e (.inl s)).2 (by simp [squareFace, gapFace])
    have h₂ := (Finset.ext_iff.1 e (.inl (s + 1))).2 (by simp [squareFace, gapFace])
    simp [slabFace] at h₁ h₂
    exact add_one_ne hn s (h₂.trans h₁.symm)
  simp only [Fin.sum_univ_eight, Fin.reduceAdd]
  rw [hedge 0 1 (hup 0 (.inl rfl)).1 (by decide), hodd 1 2 (hup 2 (.inr (.inl rfl))).2 (by decide),
    hedge 2 3 (hup 2 (.inr (.inl rfl))).1 (by decide),
    hodd 3 4 (hup 4 (.inr (.inr (.inl rfl)))).2 (by decide),
    hedge 4 5 (hup 4 (.inr (.inr (.inl rfl)))).1 (by decide),
    hodd 5 6 (hup 6 (.inr (.inr (.inr rfl)))).2 (by decide),
    hedge 6 7 (hup 6 (.inr (.inr (.inr rfl)))).1 (by decide),
    hodd 7 0 (hup 0 (.inl rfl)).2 (by decide)]
  simp only [dualSum, dualDiff]
  rw [hgap (c - 1) (G.O c - 1) (by simp), hgap c (G.O c - 1) (by simp), hgap c (G.O c) (by simp),
    hgap (c - 1) (G.O c) (by simp), hslab (c - 1) (G.O c - 1) (by simp),
    hslab c (G.O c - 1) (by simp), hslab c (G.O c) (by simp), hslab (c - 1) (G.O c) (by simp)]
  simp only [meridianFace, Matrix.cons_val]
  abel_nf
  simp only [two_smul, CharTwo.add_self_eq_zero, zero_add, add_zero]

/-- Round the meridian the linking cocycle adds up to one. -/
theorem sum_meridian_linkValue (hn : 3 ≤ n) (c : Fin n)
    {x : Fin 8 → Fin (exterior G).numVertices}
    (hx : ∀ i, vertexPair G (x i) = ({.inl c, .inr (G.O c)}, meridianFace G c i)) :
    ∑ i, linkValue G (x i) (x (i + 1)) = 1 := by
  have hval : ∀ a b, meridianFace G c a ⊆ meridianFace G c b → a ≠ b →
      linkValue G (x a) (x b) = crossings G (meridianFace G c a) (meridianFace G c b) ∧
        linkValue G (x b) (x a) = -crossings G (meridianFace G c a) (meridianFace G c b) :=
    fun a b h hne => by
      have hnot : ¬ meridianFace G c b ⊆ meridianFace G c a := fun h' =>
        hne (meridianFace_injective hn c (subset_antisymm h h'))
      simp [linkValue, hx, h, hnot]
  have hup := meridianFace_subset (G := G) c
  have data := meridianFace_data (G := G) hn c
  simp only [Fin.sum_univ_eight, Fin.reduceAdd]
  rw [(hval 0 1 (hup 0 (.inl rfl)).1 (by decide)).1,
    (hval 2 1 (hup 2 (.inr (.inl rfl))).2 (by decide)).2,
    (hval 2 3 (hup 2 (.inr (.inl rfl))).1 (by decide)).1,
    (hval 4 3 (hup 4 (.inr (.inr (.inl rfl)))).2 (by decide)).2,
    (hval 4 5 (hup 4 (.inr (.inr (.inl rfl)))).1 (by decide)).1,
    (hval 6 5 (hup 6 (.inr (.inr (.inr rfl)))).2 (by decide)).2,
    (hval 6 7 (hup 6 (.inr (.inr (.inr rfl)))).1 (by decide)).1,
    (hval 0 7 (hup 0 (.inl rfl)).2 (by decide)).2]
  simp only [crossings, (data _).1, (data _).2.1, Matrix.cons_val]
  have e₁ := squareWinding_succ G c (G.O c - 1)
  have e₂ := squareWinding_succ G (c - 1) (G.O c - 1)
  rw [sub_add_cancel] at e₁ e₂
  have e₃ := rowCross_O (G := G) hn c
  linarith

end LowDimensionalTopology.GridJoin
