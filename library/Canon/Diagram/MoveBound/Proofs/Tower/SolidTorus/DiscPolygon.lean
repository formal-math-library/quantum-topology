/-
Parametrising a disc of triangles with boundedly many pieces.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SolidTorus.CellMaps
import Canon.Other.Proofs.Lemmas.Manifold.PL.DiscMap

/-!
# Discs as polygons

A disc of `t` triangles realised in a normed space is the image of a convex polygon with one
corner for each corner of the rim by a cell map with `4 ^ t` pieces, affinely on each side.

## Main results

* `LowDimensionalTopology.Tower.exists_cellMap_modelPolygon`.

Route: the induction of `Canon.exists_bijOn_modelPolygon`, by chords and free triangles, with
counts.
-/

open Set
open Canon Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {α : Type*} {g : α → E}

/-- A disc of triangles realised by affinely independent triangles which meet only in common faces
is the image of the model polygon on the numbers of its rim by a cell map with `4 ^ t` pieces,
`t` triangles, affinely on each side. -/
theorem exists_cellMap_modelPolygon [DecidableEq α] {T : Finset (Finset α)} {S : Finset ℝ}
    {v : ℝ → α} (hT : IsDisc T) (hl : IsLabelledRim T S v)
    (hind : ∀ t ∈ T, AffineIndependent ℝ fun x : t => g x)
    (hint : ∀ s ∈ T, ∀ t ∈ T, convexHull ℝ (g '' s) ∩ convexHull ℝ (g '' t) ⊆
      convexHull ℝ (g '' ↑(s ∩ t))) :
    ∃ j, IsCellMap (4 ^ T.card) j (modelPolygon S) (⋃ t ∈ T, convexHull ℝ (g '' t)) ∧
      ∀ a b, IsCyclicSide S a b → ∀ θ ∈ Icc (0 : ℝ) 1,
        j (AffineMap.lineMap (parabolaVertex a) (parabolaVertex b) θ) =
          AffineMap.lineMap (g (v a)) (g (v b)) θ := by
  induction hn : T.card using Nat.strong_induction_on generalizing T S v with
  | _ n ih =>
  subst hn
  have hne : S.Nonempty := Finset.card_pos.1 (by have := hl.three_le; omega)
  by_cases hone : T.card = 1
  · -- a single triangle
    obtain ⟨t, rfl⟩ := Finset.card_eq_one.1 hone
    have htc : t.card = 3 := hT.card_eq t (Finset.mem_singleton_self t)
    have hsub : S.image v ⊆ t := by
      rw [← hl.vertices_boundary]
      intro x hx
      obtain ⟨e, he, hxe⟩ := mem_vertices.1 hx
      obtain ⟨-, u, hu, heu⟩ := mem_edges.1 (boundary_subset_edges he)
      rw [Finset.mem_singleton] at hu
      exact hu ▸ heu hxe
    have hcard : (S.image v).card = S.card := Finset.card_image_of_injOn hl.injOn
    have hS3 : S.card = 3 := by
      have := Finset.card_le_card hsub
      have := hl.three_le
      omega
    have himg : S.image v = t := Finset.eq_of_subset_of_card_le hsub (by omega)
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hS3
    have hmem : ∀ {x}, x ∈ ({a, b, c} : Finset ℝ) → v x ∈ t := fun {x} hx =>
      himg ▸ Finset.mem_image_of_mem v hx
    have hne' : ∀ {x y}, x ∈ ({a, b, c} : Finset ℝ) → y ∈ ({a, b, c} : Finset ℝ) → x ≠ y →
        v x ≠ v y := fun hx hy h e => h (hl.injOn hx hy e)
    have hp := affineIndependent_triple (g := g) (hind t (Finset.mem_singleton_self t))
      (hmem (x := a) (by simp)) (hmem (x := b) (by simp)) (hmem (x := c) (by simp))
      (hne' (by simp) (by simp) hab) (hne' (by simp) (by simp) hac) (hne' (by simp) (by simp) hbc)
    have hr : range ![g (v a), g (v b), g (v c)] = g '' (t : Set α) := by
      rw [range_triple, ← himg]
      simp
    have hj := (isCellMap_affine _ (bijOn_simplexMap hp)).comp
      (isCellMap_affine _ (bijOn_parabolaWeights hab hac hbc))
    rw [hr] at hj
    refine ⟨simplexMap ![g (v a), g (v b), g (v c)] ∘ parabolaWeights a b c, ?_, ?_⟩
    · convert hj.mono (L := 4 ^ ({t} : Finset (Finset α)).card) (by simp) using 2 <;> simp
    intro p q hpq θ _
    have hidx : ∀ x ∈ ({a, b, c} : Finset ℝ), ∃ i : Fin 3,
        ![parabolaVertex a, parabolaVertex b, parabolaVertex c] i = parabolaVertex x ∧
          ![g (v a), g (v b), g (v c)] i = g (v x) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      exacts [⟨0, rfl, rfl⟩, ⟨1, rfl, rfl⟩, ⟨2, rfl, rfl⟩]
    obtain ⟨i, hi, hi'⟩ := hidx p hpq.1
    obtain ⟨k, hk, hk'⟩ := hidx q hpq.2.1
    rw [Function.comp_apply, ← hi, ← hk, parabolaWeights_lineMap hab hac hbc, simplexMap_lineMap,
      hi', hk']
  by_cases hch : ∃ c ∈ S, ∃ d ∈ S, c < d ∧ ({v c, v d} : Finset α) ∈ edges T ∧
      ¬ IsCyclicSide S c d
  · -- a chord cuts off two smaller discs
    obtain ⟨c, hc, d, hd, hcd, he, hns⟩ := hch
    obtain ⟨A, B, hA, hB, hAB, hAc, hBc, hV, hlA, hlB⟩ :=
      hl.exists_chord_split hT hc hd hcd hns he
    have hAT : ∀ t ∈ A, t ∈ T := fun t ht => hAB ▸ Finset.mem_union_left _ ht
    have hBT : ∀ t ∈ B, t ∈ T := fun t ht => hAB ▸ Finset.mem_union_right _ ht
    obtain ⟨j₁, hj₁, hs₁⟩ := ih A.card hAc hA hlA (fun t ht => hind t (hAT t ht))
      (fun s hs t ht => hint s (hAT s hs) t (hAT t ht)) rfl
    obtain ⟨j₂, hj₂, hs₂⟩ := ih B.card hBc hB hlB (fun t ht => hind t (hBT t ht))
      (fun s hs t ht => hint s (hBT s hs) t (hBT t ht)) rfl
    have hcoe : ∀ (P : ℝ → Prop) [DecidablePred P],
        (↑(S.filter P) : Set ℝ) = {x ∈ (S : Set ℝ) | P x} := fun P _ => by ext; simp
    rw [hcoe] at hj₁ hj₂
    have hseg : ∀ {S' : Set ℝ} {p q θ : ℝ}, θ ∈ Icc (0 : ℝ) 1 → p ∈ S' → q ∈ S' →
        AffineMap.lineMap (parabolaVertex p) (parabolaVertex q) θ ∈ modelPolygon S' :=
      fun {S' p q θ} hθ hp hq => (convex_convexHull ℝ _).lineMap_mem
        (subset_convexHull ℝ (parabolaVertex '' S') (mem_image_of_mem _ hp))
        (subset_convexHull ℝ (parabolaVertex '' S') (mem_image_of_mem _ hq)) hθ
    have hcA : c ∈ S.filter fun x => c ≤ x ∧ x ≤ d := Finset.mem_filter.2 ⟨hc, le_rfl, hcd.le⟩
    have hdA : d ∈ S.filter fun x => c ≤ x ∧ x ≤ d := Finset.mem_filter.2 ⟨hd, hcd.le, le_rfl⟩
    have hcB : c ∈ S.filter fun x => x ≤ c ∨ d ≤ x := Finset.mem_filter.2 ⟨hc, Or.inl le_rfl⟩
    have hdB : d ∈ S.filter fun x => x ≤ c ∨ d ≤ x := Finset.mem_filter.2 ⟨hd, Or.inr le_rfl⟩
    have hcdA : IsCyclicSide (S.filter fun x => c ≤ x ∧ x ≤ d) c d :=
      ⟨hcA, hdA, hcd, Or.inr fun x hx => (Finset.mem_filter.1 hx).2⟩
    have hcdB : IsCyclicSide (S.filter fun x => x ≤ c ∨ d ≤ x) c d :=
      ⟨hcB, hdB, hcd, Or.inl fun x hx => (Finset.mem_filter.1 hx).2⟩
    have hfin : ∀ p : ℝ → Prop, {x ∈ (S : Set ℝ) | p x}.Finite := fun p =>
      S.finite_toSet.subset fun x hx => hx.1
    obtain ⟨j, hj, hj₁', hj₂'⟩ := IsCellMap.exists_union hj₁ hj₂
      (isClosed_modelPolygon (hfin _)) (isClosed_modelPolygon (hfin _))
      (fun z hz => by
        have hz' := modelPolygon_inter_subset (S := (S : Set ℝ)) hcd hz
        rw [segment_eq_image_lineMap] at hz'
        obtain ⟨θ, hθ, rfl⟩ := hz'
        rw [hs₁ c d hcdA θ hθ, hs₂ c d hcdB θ hθ])
      (by
        rintro x ⟨hxA, hxB⟩
        rw [mem_iUnion₂] at hxA hxB
        obtain ⟨s, hs, hxs⟩ := hxA
        obtain ⟨t, ht, hxt⟩ := hxB
        have hx := hint s (hAT s hs) t (hBT t ht) ⟨hxs, hxt⟩
        have hsub : (↑(s ∩ t) : Set α) ⊆ {v c, v d} := by
          intro y hy
          obtain ⟨hys, hyt⟩ := Finset.mem_inter.1 (Finset.mem_coe.1 hy)
          have : y ∈ vertices A ∩ vertices B := Finset.mem_inter.2
            ⟨mem_vertices.2 ⟨s, hs, hys⟩, mem_vertices.2 ⟨t, ht, hyt⟩⟩
          simpa [hV] using this
        replace hx := convexHull_mono (image_mono hsub) hx
        rw [image_pair, convexHull_pair, segment_eq_image_lineMap] at hx
        obtain ⟨θ, hθ, rfl⟩ := hx
        exact ⟨_, ⟨hseg hθ (Finset.mem_filter.1 hcA) (Finset.mem_filter.1 hdA),
          hseg hθ (Finset.mem_filter.1 hcB) (Finset.mem_filter.1 hdB)⟩, hs₁ c d hcdA θ hθ⟩)
    rw [← modelPolygon_eq_union (S := (S : Set ℝ)) hc hd hcd,
      ← Finset.set_biUnion_union, hAB] at hj
    refine ⟨j, hj.mono ?_, fun p q hpq θ hθ => ?_⟩
    · calc 4 ^ A.card + 4 ^ B.card ≤ 4 ^ (T.card - 1) + 4 ^ (T.card - 1) := Nat.add_le_add
            (Nat.pow_le_pow_right (by norm_num) (by omega))
            (Nat.pow_le_pow_right (by norm_num) (by omega))
        _ ≤ 4 ^ (T.card - 1 + 1) := by rw [pow_succ]; omega
        _ = 4 ^ T.card := by rw [Nat.sub_add_cancel (by omega)]
    rcases hpq.2.2.2 with hx | hx
    · have hout : (q ≤ c ∨ d ≤ p) ∨ c ≤ p ∧ q ≤ d := by
        rcases hx c hc with h | h
        · rcases hx d hd with h' | h'
          exacts [Or.inl (Or.inr h'), Or.inr ⟨h, h'⟩]
        · exact Or.inl (Or.inl h)
      rcases hout with h | ⟨h₁, h₂⟩
      · have hp : p ≤ c ∨ d ≤ p := h.imp_left hpq.2.2.1.le.trans
        have hq : q ≤ c ∨ d ≤ q := h.imp_right fun h => h.trans hpq.2.2.1.le
        rw [hj₂' (hseg hθ ⟨hpq.1, hp⟩ ⟨hpq.2.1, hq⟩)]
        exact hs₂ p q ⟨Finset.mem_filter.2 ⟨hpq.1, hp⟩, Finset.mem_filter.2 ⟨hpq.2.1, hq⟩,
          hpq.2.2.1, Or.inl fun x hx' => hx x (Finset.mem_filter.1 hx').1⟩ θ hθ
      · have hp : c ≤ p ∧ p ≤ d := ⟨h₁, hpq.2.2.1.le.trans h₂⟩
        have hq : c ≤ q ∧ q ≤ d := ⟨h₁.trans hpq.2.2.1.le, h₂⟩
        rw [hj₁' (hseg hθ ⟨hpq.1, hp⟩ ⟨hpq.2.1, hq⟩)]
        exact hs₁ p q ⟨Finset.mem_filter.2 ⟨hpq.1, hp⟩, Finset.mem_filter.2 ⟨hpq.2.1, hq⟩,
          hpq.2.2.1, Or.inl fun x hx' => hx x (Finset.mem_filter.1 hx').1⟩ θ hθ
    · have hp : p ≤ c ∨ d ≤ p := Or.inl (hx c hc).1
      have hq : q ≤ c ∨ d ≤ q := Or.inr (hx d hd).2
      rw [hj₂' (hseg hθ ⟨hpq.1, hp⟩ ⟨hpq.2.1, hq⟩)]
      exact hs₂ p q ⟨Finset.mem_filter.2 ⟨hpq.1, hp⟩, Finset.mem_filter.2 ⟨hpq.2.1, hq⟩,
        hpq.2.2.1, Or.inr fun x hx' => hx x (Finset.mem_filter.1 hx').1⟩ θ hθ
  · -- the triangle at the first side is removed
    push Not at hch
    set a := S.min' hne
    set o := S.max' hne
    have ha : a ∈ S := S.min'_mem hne
    have ho : o ∈ S := S.max'_mem hne
    have hao : a < o := Finset.min'_lt_max'_of_card S (by have := hl.three_le; omega)
    obtain ⟨b, hbo', hab, hnext⟩ := exists_next ha ho hao
    have hbo : b < o := by
      refine hbo'.lt_of_ne fun e => ?_
      have : S ⊆ {a, o} := fun x hx => by
        rw [Finset.mem_insert, Finset.mem_singleton]
        exact (hnext x hx).imp (fun h => h.antisymm (S.min'_le x hx))
          fun h => (S.le_max' x hx).antisymm (e.symm.le.trans h)
      have := (Finset.card_le_card this).trans Finset.card_le_two
      have := hl.three_le
      omega
    obtain ⟨w, hw, htT, hD, hbd, hI⟩ := hl.exists_ear hT hab hone hch
    set q := (a + b) / 2 with hq
    have haq : a < q := by rw [hq]; linarith [hab.2.2.1]
    have hqb : q < b := by rw [hq]; linarith [hab.2.2.1]
    have hS : ∀ x ∈ S, x = a ∨ b ≤ x ∧ x ≤ o := fun x hx =>
      (hnext x hx).imp (fun h => h.antisymm (S.min'_le x hx)) fun h => ⟨h, S.le_max' x hx⟩
    have hqS : q ∉ S := fun h => by
      rcases hS q h with e | e <;> linarith [e]
    set v' := Function.update v q w
    have hv'q : v' q = w := Function.update_self q w v
    have hv'S : ∀ {x}, x ∈ S → v' x = v x := fun {x} hx =>
      Function.update_of_ne (by rintro rfl; exact hqS hx) w v
    have hiff : ∀ {c d}, IsCyclicSide (insert q S) c d ↔
        c = a ∧ d = q ∨ c = q ∧ d = b ∨ IsCyclicSide S c d ∧ ¬ (c = a ∧ d = b) :=
      fun {c d} => isCyclicSide_insert_iff ha hab.2.1 ho haq hqb hbo
        fun x hx => (hS x hx).imp_right And.left
    have haqS : IsCyclicSide (insert q S) a q := hiff.2 (Or.inl ⟨rfl, rfl⟩)
    have hqbS : IsCyclicSide (insert q S) q b := hiff.2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have hl' : IsLabelledRim (T.erase {v a, v b, w}) (insert q S) v' := by
      refine ⟨?_, ?_, fun e => ?_⟩
      · rw [Finset.card_insert_of_notMem hqS]
        have := hl.three_le
        omega
      · intro x hx y hy e
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · rfl
        · exact absurd (Finset.mem_image.2 ⟨y, hy, (hv'S hy).symm.trans (e.symm.trans hv'q)⟩) hw
        · exact absurd (Finset.mem_image.2 ⟨x, hx, (hv'S hx).symm.trans (e.trans hv'q)⟩) hw
        · exact hl.injOn hx hy ((hv'S hx).symm.trans (e.trans (hv'S hy)))
      rw [hbd, Finset.mem_insert, Finset.mem_insert, Finset.mem_erase, hl.boundary_iff]
      refine ⟨?_, ?_⟩
      · rintro (rfl | rfl | ⟨hne₂, c, d, hcd, rfl⟩)
        · exact ⟨a, q, haqS, by rw [hv'q, hv'S ha]⟩
        · exact ⟨q, b, hqbS, by rw [hv'q, hv'S hab.2.1]⟩
        · exact ⟨c, d, hiff.2 (Or.inr (Or.inr ⟨hcd, fun h => hne₂ (by rw [h.1, h.2])⟩)),
            by rw [hv'S hcd.1, hv'S hcd.2.1]⟩
      · rintro ⟨c, d, hcd, rfl⟩
        rcases hiff.1 hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hcd, hne₂⟩
        · exact Or.inl (by rw [hv'q, hv'S ha])
        · exact Or.inr (Or.inl (by rw [hv'q, hv'S hab.2.1]))
        rw [hv'S hcd.1, hv'S hcd.2.1]
        exact Or.inr (Or.inr ⟨fun e => hne₂
          (hl.eq_of_pair_eq hcd.1 hcd.2.1 ha hab.2.1 hcd.2.2.1 hab.2.2.1 e), c, d, hcd, rfl⟩)
    have hsubT : ∀ t ∈ T.erase {v a, v b, w}, t ∈ T := fun t => Finset.mem_of_mem_erase
    obtain ⟨φ, hφ, hsφ⟩ := ih _ (Finset.card_erase_lt_of_mem htT) hD hl'
      (fun t ht => hind t (hsubT t ht))
      (fun s hs t ht => hint s (hsubT s hs) t (hsubT t ht)) rfl
    rw [Finset.coe_insert] at hφ
    have hAB : v a ≠ v b := fun e => hab.2.2.1.ne (hl.injOn ha hab.2.1 e)
    have hp := affineIndependent_triple (g := g) (hind _ htT) (x := v a) (y := v b) (z := w)
      (by simp) (by simp) (by simp) hAB (fun e => hw (e ▸ Finset.mem_image_of_mem v ha))
      (fun e => hw (e ▸ Finset.mem_image_of_mem v hab.2.1))
    obtain ⟨j, hj, hjR, hjo, hjab⟩ := exists_cellMap_attach S.finite_toSet ha hab.2.1 ho haq hqb
      hbo hS (Nat.one_le_pow _ _ (by norm_num)) hφ hp
      (fun θ hθ => by rw [hsφ a q haqS θ hθ, hv'q, hv'S ha])
      (fun θ hθ => by rw [hsφ q b hqbS θ hθ, hv'q, hv'S hab.2.1])
      (by
        rintro x ⟨hx, hxt⟩
        rw [mem_iUnion₂] at hx
        obtain ⟨s, hs, hxs⟩ := hx
        rw [range_triple] at hxt
        have hx := hint s (hsubT s hs) _ htT ⟨hxs, hxt⟩
        rw [← convexHull_pair, ← convexHull_pair, ← image_pair, ← image_pair]
        rcases hI s hs with h | h
        · exact Or.inl (convexHull_mono (image_mono (by simpa using Finset.coe_subset.2 h)) hx)
        · exact Or.inr (convexHull_mono (image_mono (by simpa using Finset.coe_subset.2 h)) hx))
    have hU : (⋃ t ∈ T.erase {v a, v b, w}, convexHull ℝ (g '' (t : Set α))) ∪
        convexHull ℝ (range ![g (v a), g (v b), g w]) =
          ⋃ t ∈ T, convexHull ℝ (g '' (t : Set α)) := by
      conv_rhs => rw [← Finset.insert_erase htT]
      rw [Finset.set_biUnion_insert, range_triple, union_comm]
    rw [hU] at hj
    refine ⟨j, hj.mono (le_of_eq ?_), fun c d hcd θ hθ => ?_⟩
    · rw [← pow_succ', Finset.card_erase_add_one htT]
    by_cases hcab : c = a ∧ d = b
    · obtain ⟨rfl, rfl⟩ := hcab
      exact hjab θ hθ
    have hval : φ (AffineMap.lineMap (parabolaVertex c) (parabolaVertex d) θ) =
        AffineMap.lineMap (g (v c)) (g (v d)) θ := by
      rw [hsφ c d (hiff.2 (Or.inr (Or.inr ⟨hcd, hcab⟩))) θ hθ, hv'S hcd.1, hv'S hcd.2.1]
    rw [← hval]
    rcases hcd.2.2.2 with hx | hx
    · have hc : c ≠ a := fun e => by
        refine hcab ⟨e, ?_⟩
        rcases hS d hcd.2.1 with e' | e'
        · exact absurd (e.trans e'.symm) hcd.2.2.1.ne
        · exact ((hx b hab.2.1).resolve_left (e ▸ hab.2.2.1.not_ge)).antisymm e'.1
      have hd : d ≠ a := fun e => absurd (hcd.2.2.1.trans_le e.le) (S.min'_le c hcd.1).not_gt
      exact hjR ((convex_convexHull ℝ _).lineMap_mem
        (subset_convexHull ℝ (parabolaVertex '' ((S : Set ℝ) \ {a}))
          (mem_image_of_mem _ ⟨hcd.1, hc⟩))
        (subset_convexHull ℝ (parabolaVertex '' ((S : Set ℝ) \ {a}))
          (mem_image_of_mem _ ⟨hcd.2.1, hd⟩)) hθ)
    · have e₁ : c = a := ((hx a ha).1).antisymm (S.min'_le c hcd.1)
      have e₂ : d = o := (S.le_max' d hcd.2.1).antisymm (hx o ho).2
      refine hjo ?_
      rw [segment_eq_image_lineMap, e₁, e₂]
      exact ⟨θ, hθ, rfl⟩

end LowDimensionalTopology.Tower
