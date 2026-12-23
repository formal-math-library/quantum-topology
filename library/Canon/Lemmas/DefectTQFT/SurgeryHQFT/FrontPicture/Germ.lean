/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.MoveSlabs
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.Branches

/-!
# Germs of pictures between spectators

A germ of a picture is a band of heights covered by some branches and by spectators, which go
through the band without meeting, some left of all the others and some right of them.  Its rows
are the spectators about a list of the branches, and a slab with one event among the branches has
the value of the event between the words of the spectators.

## Main definitions

* `RibbonGraphB.Diagram.Branch.LeftOn`: a branch left of another at common heights.
* `RibbonGraphB.Diagram.Germ`: a germ.
* `RibbonGraphB.Diagram.Germ.IsRow`: the branches of a row of a germ.

## Main results

* `RibbonGraphB.Diagram.Germ.row_word`: the word of a row.
* `RibbonGraphB.Diagram.Germ.hasSlabValue_id`, `hasSlabValue_cup`, `hasSlabValue_cap`,
  `hasSlabValue_crossing`, `hasSlabValue_coupon`: slabs with at most one event.
* `RibbonGraphB.Diagram.Germ.exists_meetWindow`: between two rows all double points are inside.
-/

open CategoryTheory MonoidalCategory Set Autonomous
open TangleB.RibbonCat
open DefectTQFT DefectTQFT.SurgeryHQFT
open DefectTQFT.FrobeniusNetwork (HasOneHorizontalBetween)
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B}

namespace Branch

/-- The colour and the direction of a branch. -/
def letter (β : Branch D) : C × Bool :=
  (D.colouring.ribbon β.ribbon, β.sign)

/-- A branch is left of another where both are at a height of `s`. -/
def LeftOn (s : Set ℝ) (β β' : Branch D) : Prop :=
  ∀ t ∈ Icc β.start β.stop, ∀ t' ∈ Icc β'.start β'.stop, β.height t ∈ s →
    β'.height t' = β.height t → (D.strand β.ribbon t).2.1 < (D.strand β'.ribbon t').2.1

theorem LeftOn.mono {s s' : Set ℝ} {β β' : Branch D} (h : β.LeftOn s β') (hs : s' ⊆ s) :
    β.LeftOn s' β' :=
  fun t ht t' ht' hm e => h t ht t' ht' (hs hm) e

end Branch

/-- **A germ of a picture** between two heights: branches and spectators on both sides. -/
structure Germ (D : Diagram A B) (a b : ℝ) (ι : Type*) where
  /-- The branches. -/
  branch : ι → Branch D
  /-- The spectators on the left, from left to right. -/
  left : List (Branch D)
  /-- The spectators on the right, from left to right. -/
  right : List (Branch D)
  covered : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ∈ Icc a b →
    ∃ β, (β ∈ left ++ right ∨ β ∈ range branch) ∧ β.ribbon = r ∧ s ∈ Icc β.start β.stop
  through : ∀ β ∈ left ++ right, β.bottom < a ∧ b < β.top
  ordered : (left ++ right).Pairwise (Branch.LeftOn (Icc a b))
  left_lt : ∀ β ∈ left, ∀ i, β.LeftOn (Icc a b) (branch i)
  lt_right : ∀ β ∈ right, ∀ i, (branch i).LeftOn (Icc a b) β

/-- A relation of all pairs of a list but two neighbours, from the lists without either. -/
private theorem pairwise_delete {α : Type*} {R : α → α → Prop} {X Y : List α} {a b x y : α}
    (ha : (X ++ a :: Y).Pairwise R) (hb : (X ++ b :: Y).Pairwise R) {k k' : ℕ} (hk : k < k')
    (h : ¬(k = X.length ∧ k' = X.length + 1)) (hx : (X ++ a :: b :: Y)[k]? = some x)
    (hy : (X ++ a :: b :: Y)[k']? = some y) : R x y := by
  have key : ∀ {L : List α}, L.Pairwise R → ∀ {m m'}, m < m' → L[m]? = some x → L[m']? = some y →
      R x y := fun {L} hL {m m'} hm h₁ h₂ => by
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 h₁
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 h₂
    exact List.pairwise_iff_getElem.1 hL m m' _ _ hm
  -- one of the two places is not taken: delete it
  by_cases hd : k ≠ X.length + 1 ∧ k' ≠ X.length + 1
  · refine key ha (m := if k ≤ X.length then k else k - 1)
      (m' := if k' ≤ X.length then k' else k' - 1) (by split_ifs <;> omega) ?_ ?_
    all_goals
      first | refine Eq.trans ?_ hx | refine Eq.trans ?_ hy
      simp only [List.getElem?_append, List.getElem?_cons]
      split_ifs <;> first | rfl | omega | (congr 1; omega)
  · have hn : k ≠ X.length ∧ k' ≠ X.length := by omega
    refine key hb (m := if k < X.length then k else k - 1)
      (m' := if k' < X.length then k' else k' - 1) (by split_ifs <;> omega) ?_ ?_
    all_goals
      first | refine Eq.trans ?_ hx | refine Eq.trans ?_ hy
      simp only [List.getElem?_append, List.getElem?_cons]
      split_ifs <;> first | rfl | omega | (congr 1; omega)

namespace Germ

variable {a b : ℝ} {ι : Type*} (G : Germ D a b ι)

/-- The word of the spectators on the left. -/
def leftWord : List (C × Bool) :=
  G.left.map Branch.letter

/-- The word of the spectators on the right. -/
def rightWord : List (C × Bool) :=
  G.right.map Branch.letter

/-- The colour and direction of a branch of the germ. -/
def letter (i : ι) : C × Bool :=
  (G.branch i).letter

/-- The branches of a row. -/
def rowList (es : List ι) : List (Branch D) :=
  G.left ++ (es.map G.branch ++ G.right)

/-- The branches of the germ and its spectators together. -/
def allBranches : ι ⊕ Fin (G.left ++ G.right).length → Branch D :=
  Sum.elim G.branch (G.left ++ G.right).get

theorem isCoveredBy : D.IsCoveredBy a b G.allBranches := fun r s hs hz => by
  obtain ⟨β, hβ | ⟨i, rfl⟩, hr, hm⟩ := G.covered r s hs hz
  · obtain ⟨k, rfl⟩ := List.mem_iff_get.1 hβ
    exact ⟨Sum.inr k, hr, hm⟩
  · exact ⟨Sum.inl i, hr, hm⟩

/-- The branches `es` are those of the germ at the height `z`, from left to right. -/
structure IsRow (G : Germ D a b ι) (z : ℝ) (es : List ι) : Prop where
  mem : z ∈ Icc a b
  crosses : ∀ i ∈ es, (G.branch i).Crosses z
  off : ∀ i ∉ es, z ∉ Icc (G.branch i).bottom (G.branch i).top
  ordered : es.Pairwise fun i j => (G.branch i).LeftOn {z} (G.branch j)

variable {G} {z z' : ℝ} {es es' l r : List ι} {i j : ι}

theorem pairwise_rowList {R : Branch D → Branch D → Prop}
    (hR : ∀ β β', β.LeftOn (Icc a b) β' → R β β')
    (ho : es.Pairwise fun i j => R (G.branch i) (G.branch j)) : (G.rowList es).Pairwise R := by
  have hG := List.pairwise_append.1 G.ordered
  refine List.pairwise_append.2 ⟨hG.1.imp (hR _ _), List.pairwise_append.2
    ⟨List.pairwise_map.2 ho, hG.2.1.imp (hR _ _), ?_⟩, ?_⟩
  · intro β hβ β' hβ'
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hβ
    exact hR _ _ (G.lt_right β' hβ' i)
  · intro β hβ β' hβ'
    rcases List.mem_append.1 hβ' with hm | hm
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hm
      exact hR _ _ (G.left_lt β hβ i)
    · exact hR _ _ (hG.2.2 β hβ β' hm)

/-- **The row of a germ at a height.** -/
theorem IsRow.isRowOf (h : G.IsRow z es) : D.IsRowOf z (G.rowList es).get := by
  refine ⟨fun k => ?_, fun r s hs e => ?_, fun k k' hk t ht t' ht' e e' => ?_⟩
  · rcases List.mem_append.1 (List.get_mem (G.rowList es) k) with hm | hm
    · exact Branch.crosses_of_mem _ ⟨(G.through _ (List.mem_append_left _ hm)).1.trans_le h.mem.1,
        h.mem.2.trans_lt (G.through _ (List.mem_append_left _ hm)).2⟩
    · rcases List.mem_append.1 hm with hm | hm
      · obtain ⟨i, hi, hi'⟩ := List.mem_map.1 hm
        rw [← hi']
        exact h.crosses i hi
      · exact Branch.crosses_of_mem _
          ⟨(G.through _ (List.mem_append_right _ hm)).1.trans_le h.mem.1,
            h.mem.2.trans_lt (G.through _ (List.mem_append_right _ hm)).2⟩
  · obtain ⟨β, hβ, rfl, hm⟩ := G.covered r s hs (e ▸ h.mem)
    obtain ⟨k, rfl⟩ : ∃ k, (G.rowList es).get k = β := by
      refine List.mem_iff_get.1 (List.mem_append.2 ?_)
      rcases hβ with hβ | ⟨i, rfl⟩
      · exact (List.mem_append.1 hβ).imp_right fun h => List.mem_append_right _ h
      · refine Or.inr (List.mem_append_left _ (List.mem_map.2 ⟨i, ?_, rfl⟩))
        by_contra hi
        exact h.off i hi (e ▸ (G.branch i).height_mem hm)
    exact ⟨k, rfl, hm⟩
  · exact List.pairwise_iff_get.1 (G.pairwise_rowList (R := Branch.LeftOn {z})
      (fun β β' hl => hl.mono (singleton_subset_iff.2 h.mem)) h.ordered) k k' hk t ht t' ht' e
      (e'.trans e.symm)

/-- **The word of a row of a germ.** -/
theorem IsRow.row_word (h : G.IsRow z es) :
    h.isRowOf.row.word = G.leftWord ++ (es.map G.letter ++ G.rightWord) := by
  rw [h.isRowOf.row_word, show (fun k => (D.colouring.ribbon ((G.rowList es).get k).ribbon,
    ((G.rowList es).get k).sign)) = Branch.letter ∘ (G.rowList es).get from rfl,
    ← List.map_ofFn, List.ofFn_get]
  simp [rowList, leftWord, rightWord, letter, Function.comp_def]

/-- The word of a row split about some of its branches. -/
theorem IsRow.word_split (h : G.IsRow z (l ++ (es ++ r))) {w : List (C × Bool)}
    (hw : es.map G.letter = w) : h.isRowOf.row.word =
      (G.leftWord ++ l.map G.letter) ++ (w ++ (r.map G.letter ++ G.rightWord)) := by
  rw [h.row_word, ← hw]
  simp

/-- The ends of the spectators are outside the band. -/
theorem height_end_notMem {β : Branch D} (hβ : β ∈ G.left ++ G.right) {s : ℝ}
    (hs : s = β.start ∨ s = β.stop) : β.height s ∉ Icc a b := fun hm => by
  have h := G.through β hβ
  have e : β.height s = β.bottom ∨ β.height s = β.top := by
    unfold Branch.bottom Branch.top
    rcases hs with rfl | rfl <;> cases β.up <;> simp
  rcases e with e | e <;> rw [e] at hm
  · exact h.1.not_ge hm.1
  · exact h.2.not_ge hm.2

/-- **Nothing is horizontal** where no end of a branch of the germ is. -/
theorem deriv_height_ne_zero (hz : Icc z z' ⊆ Icc a b)
    (hends : ∀ k, ∀ s, s = (G.branch k).start ∨ s = (G.branch k).stop →
      (G.branch k).height s ∈ Icc z z' → (deriv (D.strand (G.branch k).ribbon) s).2.2 ≠ 0)
    (r : Fin D.graph.ribbons) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
    (hm : (D.strand r s).2.2 ∈ Icc z z') : (deriv (D.strand r) s).2.2 ≠ 0 := by
  rcases lt_or_ge z' z with h | h
  · exact absurd (hm.1.trans hm.2) h.not_ge
  refine (G.isCoveredBy.mono (hz (left_mem_Icc.2 h)).1 (hz (right_mem_Icc.2 h)).2)
    |>.deriv_height_ne_zero (fun k s hk hm' => ?_) r s hs hm
  rcases k with k | k
  · exact hends k s hk hm'
  · exact absurd (hz hm') (G.height_end_notMem (List.get_mem _ k) hk)

/-- The branches `i` and `j` join at the time `c` in a turn, the only one between two heights. -/
structure Joins (G : Germ D a b ι) (z z' : ℝ) (i j : ι) (c : ℝ) : Prop where
  ribbon : (G.branch i).ribbon = (G.branch j).ribbon
  mem_left : c ∈ Icc (G.branch i).start (G.branch i).stop
  mem_right : c ∈ Icc (G.branch j).start (G.branch j).stop
  height : (G.branch i).height c ∈ Ioo z z'
  nondegenerate : iteratedDeriv 2 (G.branch i).height c ≠ 0
  only : ∀ k, ∀ s, s = (G.branch k).start ∨ s = (G.branch k).stop →
    (G.branch k).height s ∈ Icc z z' → (deriv (D.strand (G.branch k).ribbon) s).2.2 = 0 →
      (G.branch k).ribbon = (G.branch i).ribbon ∧ s = c

theorem Joins.hasOneHorizontalBetween {c : ℝ} (h : G.Joins z z' i j c) (hz : Icc z z' ⊆ Icc a b) :
    HasOneHorizontalBetween D z z' := by
  have hlt : z ≤ z' := (h.height.1.trans h.height.2).le
  refine (G.isCoveredBy.mono (hz (left_mem_Icc.2 hlt)).1 (hz (right_mem_Icc.2 hlt)).2)
    |>.hasOneHorizontalBetween h.height h.nondegenerate fun k s hk hm h0 => ?_
  rcases k with k | k
  · exact h.only k s hk hm h0
  · exact absurd (hz hm) (G.height_end_notMem (List.get_mem _ k) hk)

/-- The place of a branch in the middle of a row. -/
theorem rowList_get (k : Fin (G.rowList (l ++ (es ++ r))).length) {m : ℕ}
    (hk : k.1 = G.leftWord.length + l.length + m) (hm : m < es.length) :
    (G.rowList (l ++ (es ++ r))).get k = G.branch es[m] := by
  simp only [leftWord, List.length_map] at hk
  refine Option.some.inj ?_
  rw [List.get_eq_getElem, ← List.getElem?_eq_getElem k.2, hk, rowList,
    List.getElem?_append_right (by omega)]
  simp [List.getElem?_append, add_assoc, hm]

/-! ### Slabs -/

/-- Two branches of a germ do not meet in a row. -/
theorem IsRow.not_meet (h : G.IsRow z es) {k k' : ι ⊕ Fin (G.left ++ G.right).length}
    (hk : k ≠ k') {t t' : ℝ} (ht : t ∈ Icc (G.allBranches k).start (G.allBranches k).stop)
    (ht' : t' ∈ Icc (G.allBranches k').start (G.allBranches k').stop)
    (hm : (G.allBranches k).height t = z)
    (e : (D.strand (G.allBranches k).ribbon t).2 = (D.strand (G.allBranches k').ribbon t').2) :
    False := by
  have hm' : (G.allBranches k').height t' = z := (congrArg Prod.snd e).symm.trans hm
  have key : ∀ {β β' : Branch D} {u u' : ℝ}, β.LeftOn {z} β' → u ∈ Icc β.start β.stop →
      u' ∈ Icc β'.start β'.stop → β.height u = z →
      (D.strand β.ribbon u).2 = (D.strand β'.ribbon u').2 → False :=
    fun hl hu hu' hh he => (hl _ hu _ hu' hh (congrArg Prod.snd he).symm).ne (congrArg Prod.fst he)
  have hrow : ∀ {i : ι} {u : ℝ}, u ∈ Icc (G.branch i).start (G.branch i).stop →
      (G.branch i).height u = z → i ∈ es := fun {i u} hu hh =>
    not_not.1 fun hi => h.off i hi (hh ▸ (G.branch i).height_mem hu)
  have hz : ({z} : Set ℝ) ⊆ Icc a b := singleton_subset_iff.2 h.mem
  rcases k with i | k <;> rcases k' with j | k'
  · have : Std.Symm fun i j => (G.branch i).LeftOn {z} (G.branch j) ∨
        (G.branch j).LeftOn {z} (G.branch i) := ⟨fun _ _ h => h.symm⟩
    have hord : es.Pairwise fun i j => (G.branch i).LeftOn {z} (G.branch j) ∨
        (G.branch j).LeftOn {z} (G.branch i) := h.ordered.imp fun h => Or.inl h
    rcases hord.forall (hrow ht hm) (hrow ht' hm') (fun e => hk (congrArg Sum.inl e)) with hl | hl
    exacts [key hl ht ht' hm e, key hl ht' ht hm' e.symm]
  · rcases List.mem_append.1 (List.get_mem (G.left ++ G.right) k') with hl | hl
    exacts [key ((G.left_lt _ hl i).mono hz) ht' ht hm' e.symm,
      key ((G.lt_right _ hl i).mono hz) ht ht' hm e]
  · rcases List.mem_append.1 (List.get_mem (G.left ++ G.right) k) with hl | hl
    exacts [key ((G.left_lt _ hl j).mono hz) ht ht' hm e,
      key ((G.lt_right _ hl j).mono hz) ht' ht hm' e.symm]
  · rcases lt_or_gt_of_ne (fun e => hk (congrArg Sum.inr e)) with hlt | hlt
    exacts [key ((List.pairwise_iff_get.1 G.ordered k k' hlt).mono hz) ht ht' hm e,
      key ((List.pairwise_iff_get.1 G.ordered k' k hlt).mono hz) ht' ht hm' e.symm]

/-- **A window in a slab**: between two rows all double points of the picture are in an interval
strictly inside. -/
theorem exists_meetWindow [Finite ι] (hP : G.IsRow z es) (hQ : G.IsRow z' es') (hlt : z < z') :
    ∃ w : ℝ × ℝ, z < w.1 ∧ w.1 < w.2 ∧ w.2 < z' ∧ ∀ r r', ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ s' ∈ Icc (0 : ℝ) 1, (D.strand r s).2 = (D.strand r' s').2 → (r, s) ≠ (r', s') →
        (D.strand r s).2.2 ∈ Icc z z' → (D.strand r s).2.2 ∈ Ioo w.1 w.2 := by
  let J := {q : (ι ⊕ Fin (G.left ++ G.right).length) × (ι ⊕ Fin (G.left ++ G.right).length) //
    q.1 ≠ q.2}
  let K : J → Set (ℝ × ℝ) := fun q =>
    Icc (G.allBranches q.1.1).start (G.allBranches q.1.1).stop ×ˢ
        Icc (G.allBranches q.1.2).start (G.allBranches q.1.2).stop ∩
      {x | (D.strand (G.allBranches q.1.1).ribbon x.1).2 =
          (D.strand (G.allBranches q.1.2).ribbon x.2).2} ∩
      (fun x => (G.allBranches q.1.1).height x.1) ⁻¹' Icc z z'
  let S : Set ℝ := ⋃ q : J, (fun x => (G.allBranches q.1.1).height x.1) '' K q
  have hS : IsCompact S := isCompact_iUnion fun q => by
    have hc : ∀ r, Continuous (D.strand r) := fun r => (D.strand_contDiff r).continuous
    have hh := (G.allBranches q.1.1).continuous_height.comp (continuous_fst (Y := ℝ))
    refine IsCompact.image ((((isCompact_Icc (α := ℝ)).prod (isCompact_Icc (α := ℝ))).inter_right
      (isClosed_eq ((hc _).comp continuous_fst).snd ((hc _).comp continuous_snd).snd)).inter_right
      (isClosed_Icc.preimage hh)) hh
  have hsub : S ⊆ Ioo z z' := by
    intro x hx
    obtain ⟨⟨⟨k, k'⟩, hne⟩, ⟨t, t'⟩, ⟨⟨⟨ht, ht'⟩, he⟩, hm⟩, rfl⟩ := mem_iUnion.1 hx
    exact ⟨lt_of_le_of_ne hm.1 fun e => hP.not_meet hne ht ht' e.symm he,
      lt_of_le_of_ne hm.2 fun e => hQ.not_meet hne ht ht' e he⟩
  obtain ⟨u, v, hzu, huv, hvz, hS'⟩ : ∃ u v, z < u ∧ u < v ∧ v < z' ∧ S ⊆ Ioo u v := by
    rcases S.eq_empty_or_nonempty with h | h
    · exact ⟨z + (z' - z) / 3, z + 2 * (z' - z) / 3, by linarith, by linarith, by linarith,
        h ▸ empty_subset _⟩
    obtain ⟨u, hu⟩ := hS.exists_isLeast h
    obtain ⟨v, hv⟩ := hS.exists_isGreatest h
    have h₁ := (hsub hu.1).1
    have h₂ := (hsub hv.1).2
    have h₃ := hu.2 hv.1
    exact ⟨(z + u) / 2, (v + z') / 2, by linarith, by linarith, by linarith, fun x hx =>
      ⟨by linarith [hu.2 hx], by linarith [hv.2 hx]⟩⟩
  refine ⟨(u, v), hzu, huv, hvz, fun r r' s hs s' hs' e hne hm => hS' ?_⟩
  have hab : Icc z z' ⊆ Icc a b := Icc_subset_Icc hP.mem.1 hQ.mem.2
  obtain ⟨k, rfl, hk⟩ := G.isCoveredBy r s hs (hab hm)
  obtain ⟨k', rfl, hk'⟩ := G.isCoveredBy r' s' hs' (hab (by rwa [← e]))
  have hkk : k ≠ k' := by
    rintro rfl
    exact hne (Prod.ext rfl ((G.allBranches k).injOn hk hk' (congrArg Prod.snd e)))
  exact mem_iUnion.2 ⟨⟨(k, k'), hkk⟩, (s, s'), ⟨⟨⟨hk, hk'⟩, e⟩, hm⟩, rfl⟩

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {hθ : TensorCat.IsRibbon θ} {W : Finset (ℝ × ℝ)} {L : Set ℝ}

/-- **A slab of a germ with one cup.** -/
theorem hasSlabValue_cup (hP : G.IsRow z (l ++ r)) (hQ : G.IsRow z' (l ++ ([i, j] ++ r)))
    (hlt : z < z') (hW : ∀ x ∈ Icc z z', ∀ w ∈ W, x ∉ Icc w.1 w.2)
    (hc : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∉ Icc z z')
    {c : ℝ} (hJ : G.Joins z z' i j c) {V : C} {d : Bool} (hi : G.letter i = (V, d))
    (hj : G.letter j = (V, !d)) :
    HasSlabValue hθ D W L hP.isRowOf.row hQ.isRowOf.row
      ((castIso signedObj (hP.word_split (es := []) rfl)).hom ≫
      cupSlab θ (G.leftWord ++ l.map G.letter) V d (r.map G.letter ++ G.rightWord) ≫
        (castIso signedObj (hQ.word_split (w := [(V, d), (V, !d)]) (by simp [hi, hj]))).inv) := by
  have hz : Icc z z' ⊆ Icc a b := Icc_subset_Icc hP.mem.1 hQ.mem.2
  refine hasSlabValue_cup_of_branches hP.isRowOf hQ.isRowOf hlt hW hc
    (hJ.hasOneHorizontalBetween hz) V d _ _ fun p q hp' hq' => ?_
  simp only [List.length_append, List.length_map] at hp' hq'
  have e₁ := G.rowList_get (l := l) (es := [i, j]) (r := r) p (m := 0) hp' (by simp)
  have e₂ := G.rowList_get (l := l) (es := [i, j]) (r := r) q (m := 1) hq' (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at e₁ e₂
  rw [e₁, e₂]
  exact ⟨hJ.ribbon, c, hJ.mem_left, hJ.mem_right, Ioo_subset_Icc_self hJ.height⟩

/-- **A slab of a germ with one cap.** -/
theorem hasSlabValue_cap (hP : G.IsRow z (l ++ ([i, j] ++ r))) (hQ : G.IsRow z' (l ++ r))
    (hlt : z < z') (hW : ∀ x ∈ Icc z z', ∀ w ∈ W, x ∉ Icc w.1 w.2)
    (hc : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∉ Icc z z')
    {c : ℝ} (hJ : G.Joins z z' i j c) {V : C} {d : Bool} (hi : G.letter i = (V, !d))
    (hj : G.letter j = (V, d)) :
    HasSlabValue hθ D W L hP.isRowOf.row hQ.isRowOf.row
      ((castIso signedObj (hP.word_split (w := [(V, !d), (V, d)]) (by simp [hi, hj]))).hom ≫
      capSlab θ (G.leftWord ++ l.map G.letter) V d (r.map G.letter ++ G.rightWord) ≫
        (castIso signedObj (hQ.word_split (es := []) rfl)).inv) := by
  have hz : Icc z z' ⊆ Icc a b := Icc_subset_Icc hP.mem.1 hQ.mem.2
  refine hasSlabValue_cap_of_branches hP.isRowOf hQ.isRowOf hlt hW hc
    (hJ.hasOneHorizontalBetween hz) V d _ _ fun p q hp' hq' => ?_
  simp only [List.length_append, List.length_map] at hp' hq'
  have e₁ := G.rowList_get (l := l) (es := [i, j]) (r := r) p (m := 0) hp' (by simp)
  have e₂ := G.rowList_get (l := l) (es := [i, j]) (r := r) q (m := 1) hq' (by simp)
  simp only [List.getElem_cons_zero, List.getElem_cons_succ] at e₁ e₂
  rw [e₁, e₂]
  exact ⟨hJ.ribbon, c, hJ.mem_left, hJ.mem_right, Ioo_subset_Icc_self hJ.height⟩

/-- **A slab of a germ with no event.** -/
theorem hasSlabValue_id (hP : G.IsRow z es) (hQ : G.IsRow z' es) (hlt : z < z')
    (hc : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∉ Icc z z')
    (hends : ∀ k, ∀ s, s = (G.branch k).start ∨ s = (G.branch k).stop →
      (G.branch k).height s ∈ Icc z z' → (deriv (D.strand (G.branch k).ribbon) s).2.2 ≠ 0)
    (hord : es.Pairwise fun i j => (G.branch i).LeftOn (Icc z z') (G.branch j)) :
    HasSlabValue hθ D W L hP.isRowOf.row hQ.isRowOf.row
      (castIso signedObj (hP.row_word.trans hQ.row_word.symm)).hom := by
  have hz : Icc z z' ⊆ Icc a b := Icc_subset_Icc hP.mem.1 hQ.mem.2
  have hy : braidList [] hP.isRowOf.row.word = hQ.isRowOf.row.word :=
    hP.row_word.trans hQ.row_word.symm
  rw [show (castIso signedObj (hP.row_word.trans hQ.row_word.symm)).hom = braidTo signedObj [] hy
    from (Category.id_comp _).symm]
  refine hasSlabValue_braid_of_branches hP.isRowOf hQ.isRowOf hlt hc
    (G.deriv_height_ne_zero hz hends) (d := fun _ => 0) rfl hy (fun k k' h => ?_)
    fun k k' s hs s' hs' hm e hx => absurd hx ?_
  · have e : List.finRange (G.rowList es).length = _ := rfl
    simp only [braidList, List.getElem?_eq_some_iff, List.getElem_finRange] at h
    obtain ⟨_, rfl⟩ := h
    rfl
  · have hpw := G.pairwise_rowList (R := Branch.LeftOn (Icc z z')) (fun _ _ h => h.mono hz) hord
    rcases lt_trichotomy k k' with hk | rfl | hk
    · exact absurd (congrArg Prod.fst e)
        (List.pairwise_iff_get.1 hpw k k' hk s hs s' hs' hm (congrArg Prod.snd e).symm).ne
    · rw [((G.rowList es).get k).injOn hs hs' (congrArg Prod.snd e)]
      exact lt_irrefl _
    · exact absurd (congrArg Prod.fst e).symm
        (List.pairwise_iff_get.1 hpw k' k hk s' hs' s hs
          (Eq.subst (motive := (· ∈ Icc z z')) (congrArg Prod.snd e) hm) (congrArg Prod.snd e)).ne

/-- **A slab of a germ with one crossing** of neighbours, the left one in front on its way to
the right for `p = true`. -/
theorem hasSlabValue_crossing (hP : G.IsRow z (l ++ ([i, j] ++ r)))
    (hQ : G.IsRow z' (l ++ ([j, i] ++ r))) (hlt : z < z')
    (hc : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∉ Icc z z')
    (hends : ∀ k, ∀ s, s = (G.branch k).start ∨ s = (G.branch k).stop →
      (G.branch k).height s ∈ Icc z z' → (deriv (D.strand (G.branch k).ribbon) s).2.2 ≠ 0)
    (hi : (l ++ i :: r).Pairwise fun k k' => (G.branch k).LeftOn (Icc z z') (G.branch k'))
    (hj : (l ++ j :: r).Pairwise fun k k' => (G.branch k).LeftOn (Icc z z') (G.branch k'))
    (p : Bool)
    (hfront : ∀ t ∈ Icc (G.branch i).start (G.branch i).stop,
      ∀ t' ∈ Icc (G.branch j).start (G.branch j).stop, (G.branch i).height t ∈ Icc z z' →
        (D.strand (G.branch i).ribbon t).2 = (D.strand (G.branch j).ribbon t').2 →
          if p then (D.strand (G.branch j).ribbon t').1 < (D.strand (G.branch i).ribbon t).1
          else (D.strand (G.branch i).ribbon t).1 < (D.strand (G.branch j).ribbon t').1) :
    HasSlabValue hθ D W L hP.isRowOf.row hQ.isRowOf.row
      ((castIso signedObj (hP.word_split (w := [G.letter i, G.letter j]) rfl)).hom ≫
        listWhiskerLeft signedObj (G.leftWord ++ l.map G.letter)
          (passMap signedObj p (G.letter i) [G.letter j] (r.map G.letter ++ G.rightWord)) ≫
        (castIso signedObj (hQ.word_split (w := [G.letter j, G.letter i]) rfl)).inv) := by
  have hz : Icc z z' ⊆ Icc a b := Icc_subset_Icc hP.mem.1 hQ.mem.2
  set X := G.left ++ l.map G.branch
  set Y := r.map G.branch ++ G.right
  have eP : G.rowList (l ++ ([i, j] ++ r)) = X ++ G.branch i :: G.branch j :: Y := by
    simp [rowList, X, Y]
  have eQ : G.rowList (l ++ ([j, i] ++ r)) = X ++ G.branch j :: G.branch i :: Y := by
    simp [rowList, X, Y]
  have hX : (G.leftWord ++ l.map G.letter).length = X.length := by simp [leftWord, X]
  have hrest : ∀ {k}, (l ++ k :: r).Pairwise (fun k k' =>
      (G.branch k).LeftOn (Icc z z') (G.branch k')) →
      (X ++ G.branch k :: Y).Pairwise (Branch.LeftOn (Icc z z')) := fun {k} h => by
    have := G.pairwise_rowList (R := Branch.LeftOn (Icc z z')) (fun _ _ h => h.mono hz) h
    simpa [rowList, X, Y] using this
  refine hasSlabValue_crossing_of_branches hP.isRowOf hQ.isRowOf hlt hc
    (G.deriv_height_ne_zero hz hends) p _ _ (fun k k' hk => ?_)
    fun k k' t ht t' ht' hm e hx => ?_
  · refine Option.some.inj ?_
    rw [List.get_eq_getElem, List.get_eq_getElem, ← List.getElem?_eq_getElem k.2,
      ← List.getElem?_eq_getElem k'.2, hk, hX]
    exact (congrArg (·[_]?) eQ).trans ((getElem?_exchange X _ _ Y _).trans
      ((congrArg (_[·]?) (Equiv.swap_apply_self _ _ _)).trans (congrArg (·[k.1]?) eP).symm))
  rw [hX]
  have hget : ∀ m : Fin (G.rowList (l ++ ([i, j] ++ r))).length,
      (X ++ G.branch i :: G.branch j :: Y)[m.1]? =
        some ((G.rowList (l ++ ([i, j] ++ r))).get m) :=
    fun m => (congrArg (·[m.1]?) eP).symm.trans (List.getElem?_eq_getElem m.2)
  have hfst : (X ++ G.branch i :: G.branch j :: Y)[X.length]? = some (G.branch i) := by simp
  have hsnd : (X ++ G.branch i :: G.branch j :: Y)[X.length + 1]? = some (G.branch j) := by
    simp
  rcases lt_trichotomy k.1 k'.1 with hk | hk | hk
  · by_cases hpos : k.1 = X.length ∧ k'.1 = X.length + 1
    · have e₁ := hget k
      have e₂ := hget k'
      rw [hpos.1, hfst, Option.some.injEq] at e₁
      rw [hpos.2, hsnd, Option.some.injEq] at e₂
      rw [← e₁] at ht hm e hx
      rw [← e₂] at ht' e hx
      have h := hfront t ht t' ht' hm e
      cases p <;> simp at h ⊢
      · exact hpos
      · exact absurd h hx.not_gt
    · exact absurd (congrArg Prod.fst e) (pairwise_delete (hrest hi) (hrest hj) hk hpos (hget k)
        (hget k') t ht t' ht' hm (congrArg Prod.snd e).symm).ne
  · obtain rfl : k = k' := Fin.ext hk
    exact absurd hx (by
      rw [((G.rowList (l ++ ([i, j] ++ r))).get k).injOn ht ht' (congrArg Prod.snd e)]
      exact lt_irrefl _)
  · have hm' : ((G.rowList (l ++ ([i, j] ++ r))).get k').height t' ∈ Icc z z' :=
      Eq.subst (motive := (· ∈ Icc z z')) (congrArg Prod.snd e) hm
    by_cases hpos : k'.1 = X.length ∧ k.1 = X.length + 1
    · have e₁ := hget k'
      have e₂ := hget k
      rw [hpos.1, hfst, Option.some.injEq] at e₁
      rw [hpos.2, hsnd, Option.some.injEq] at e₂
      rw [← e₂] at ht e hx
      rw [← e₁] at ht' hm' e hx
      have h := hfront t' ht' t ht hm' e.symm
      cases p <;> simp at h ⊢
      · exact absurd h hx.not_gt
      · exact ⟨hpos.2, hpos.1⟩
    · exact absurd (congrArg Prod.fst e).symm (pairwise_delete (hrest hi) (hrest hj) hk hpos
        (hget k') (hget k) t' ht' t ht hm' (congrArg Prod.snd e)).ne

/-- **A slab of a germ with one coupon**, at which the branches below it end. -/
theorem hasSlabValue_coupon (hP : G.IsRow z (l ++ (es ++ r)))
    (hQ : G.IsRow z' (l ++ (es' ++ r))) (hlt : z < z')
    (hW : ∀ x ∈ Icc z z', ∀ w ∈ W, x ∉ Icc w.1 w.2)
    (hends : ∀ k, ∀ s, s = (G.branch k).start ∨ s = (G.branch k).stop →
      (G.branch k).height s ∈ Icc z z' → (deriv (D.strand (G.branch k).ribbon) s).2.2 ≠ 0)
    {c₀ : Fin D.graph.coupons}
    (hout : ∀ r e top, (r, e) ∈ D.graph.legs c₀ top → e = !top ∧ D.graph.dir r = true)
    (hin : ∀ q ∈ unitSquare, (D.plaque c₀ q).2.2 ∈ Ioo z z')
    (honly : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∈ Icc z z' → c = c₀)
    {Mc Mc' : List (C × Bool)}
    (f : tensorList (Mc.map signedObj) ⟶ tensorList (Mc'.map signedObj))
    (hf : Arrow.mk f = Arrow.mk (D.colouring.coupon c₀))
    (hlegs : ∀ top, (D.graph.legs c₀ top).map (fun p => (D.colouring.ribbon p.1, true)) =
      if top then Mc' else Mc)
    (hMc : Mc ≠ []) (hes : es.map G.letter = Mc) (hes' : es'.map G.letter = Mc')
    (hend : ∀ i ∈ es, ((G.branch i).ribbon, true) ∈ D.graph.legs c₀ false ∧
      (G.branch i).stop = 1 ∧ (D.strand (G.branch i).ribbon 1).2.2 ∈ Icc z z') :
    HasSlabValue hθ D W L hP.isRowOf.row hQ.isRowOf.row
      ((castIso signedObj (hP.word_split hes)).hom ≫
        couponSlab (G.leftWord ++ l.map G.letter) Mc Mc' (r.map G.letter ++ G.rightWord) f ≫
          (castIso signedObj (hQ.word_split hes')).inv) := by
  have hlen : es.length = Mc.length := by rw [← hes, List.length_map]
  have hpos : 0 < es.length := hlen ▸ List.length_pos_iff.2 hMc
  refine hasSlabValue_coupon_of_branches hP.isRowOf hQ.isRowOf hlt hW
    (G.deriv_height_ne_zero (Icc_subset_Icc hP.mem.1 hQ.mem.2) hends) hout hin honly f hf hlegs
    hMc _ _ fun p hp => ?_
  simp only [List.length_append, List.length_map, ← hlen] at hp
  obtain ⟨m, hm, e⟩ : ∃ m, m < es.length ∧ p.1 = G.leftWord.length + l.length + m := by
    rcases hp with hp | hp
    exacts [⟨0, hpos, hp⟩, ⟨es.length - 1, by omega, by omega⟩]
  rw [G.rowList_get p e hm]
  exact ⟨(hend _ (List.getElem_mem hm)).1, Or.inl (hend _ (List.getElem_mem hm)).2.1,
    (hend _ (List.getElem_mem hm)).2.2⟩

end Germ

end RibbonGraphB.Diagram

end
