import Canon.AlgebraicTopology.Quasicategory.Operad.EkModule.ConeSlice
import Canon.AlgebraicTopology.Quasicategory.Operad.LittleCubes.NerveProj

universe u

open CategoryTheory Limits MonoidalCategory Simplicial Topology

noncomputable section

namespace Operad.LittleCubesTensor

variable {m n : ℕ}

/-- A point of `ℝ¹` lies in the open interval of a little `1`-cube iff its coordinate does.

See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem mem_openBox_one {c : LittleCube 1} {x : Fin 1 → ℝ} :
    x ∈ c.openBox ↔ c.lo 0 < x 0 ∧ x 0 < c.hi 0 := by
  simp only [LittleCube.openBox, Set.mem_univ_pi, Set.mem_Ioo, Fin.forall_fin_one]

/-- Two disjoint open intervals, the left end of the first not after that of the second: the
first ends before the second begins.

See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem hi_le_lo_of_disjoint {c d : LittleCube 1} (h : Disjoint c.openBox d.openBox)
    (hle : c.lo 0 ≤ d.lo 0) : c.hi 0 ≤ d.lo 0 := by
  by_contra hne
  rw [not_le] at hne
  have h1 : d.lo 0 < min (c.hi 0) (d.hi 0) := lt_min hne (d.lo_lt_hi 0)
  have h2 := min_le_left (c.hi 0) (d.hi 0)
  have h3 := min_le_right (c.hi 0) (d.hi 0)
  have hc : (fun _ : Fin 1 ↦ (d.lo 0 + min (c.hi 0) (d.hi 0)) / 2) ∈ c.openBox :=
    mem_openBox_one.2 ⟨by linarith, by linarith⟩
  have hd : (fun _ : Fin 1 ↦ (d.lo 0 + min (c.hi 0) (d.hi 0)) / 2) ∈ d.openBox :=
    mem_openBox_one.2 ⟨by linarith, by linarith⟩
  exact Set.disjoint_left.1 h hc hd

/-- Two disjoint open intervals have different left ends.

See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem lo_ne_of_disjoint {c d : LittleCube 1} (h : Disjoint c.openBox d.openBox) :
    c.lo 0 ≠ d.lo 0 := fun he ↦ by
  have := hi_le_lo_of_disjoint h he.le
  have := c.lo_lt_hi 0
  linarith

/-- The print's order of Example 5.1.0.7: for disjoint intervals, `c` comes before `d` (the print's
clause `f(t, i) < f(t', j)` for all `t, t'`) iff the left end of `c` is below that of `d`.

See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem lo_lt_iff_forall_lt {c d : LittleCube 1} (h : Disjoint c.openBox d.openBox) :
    c.lo 0 < d.lo 0 ↔ ∀ x ∈ c.openBox, ∀ y ∈ d.openBox, x 0 < y 0 := by
  constructor
  · intro hlt x hx y hy
    have := hi_le_lo_of_disjoint h hlt.le
    have := (mem_openBox_one.1 hx).2
    have := (mem_openBox_one.1 hy).1
    linarith
  · intro hall
    by_contra hge
    rw [not_lt] at hge
    have hd := hi_le_lo_of_disjoint h.symm hge
    have hc := c.lo_lt_hi 0
    have hd' := d.lo_lt_hi 0
    have := hall (fun _ ↦ (c.lo 0 + c.hi 0) / 2)
      (mem_openBox_one.2 ⟨by linarith, by linarith⟩)
      (fun _ ↦ (d.lo 0 + d.hi 0) / 2)
      (mem_openBox_one.2 ⟨by linarith, by linarith⟩)
    linarith

/-- The image `α(a) ∈ ⟨n⟩` of `a ∈ ⟨m⟩°` under a morphism of `tE⊗_1` (`none` the base point).

See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
def fibreOf (f : Hom 1 m n) (a : Fin m) : Option (Fin n) := (f.1 a).map Prod.fst

/-- The left end of the interval of `a` (`0`, a junk value, if `a` goes to the base point; the
order compares left ends of points of one fibre only, so it never compares that value).

See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
def leftEnd (f : Hom 1 m n) (a : Fin m) : ℝ := ((f.1 a).map fun p ↦ p.2.lo 0).getD 0

/-- Auxiliary lemma: `leftEnd` at a point with its interval.
See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem leftEnd_of {f : Hom 1 m n} {a : Fin m} {j : Fin n} {c : LittleCube 1}
    (h : f.1 a = some (j, c)) : leftEnd f a = c.lo 0 := by
  unfold leftEnd; rw [h]; rfl

/-- Auxiliary lemma: a point over `j` has an interval.
See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem exists_of_fibreOf {f : Hom 1 m n} {a : Fin m} {j : Fin n} (h : fibreOf f a = some j) :
    ∃ c, f.1 a = some (j, c) := by
  obtain ⟨⟨j', c⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
  exact ⟨c, h1.trans (by rw [show j' = j from h2])⟩

/-- Distinct points of one fibre have distinct left ends (their intervals are disjoint).

See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem leftEnd_ne {f : Hom 1 m n} {a b : Fin m} {j : Fin n} (hab : a ≠ b)
    (ha : fibreOf f a = some j) (hb : fibreOf f b = some j) : leftEnd f a ≠ leftEnd f b := by
  obtain ⟨c, hc⟩ := exists_of_fibreOf ha
  obtain ⟨d, hd⟩ := exists_of_fibreOf hb
  rw [leftEnd_of hc, leftEnd_of hd]
  exact lo_ne_of_disjoint (f.2 a b j c d hab hc hd)

/-- The fibre `α⁻¹{j}` listed in the order of Example 5.1.0.7: by the left ends of the intervals.

See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
def fibreList (f : Hom 1 m n) (j : Fin n) : List (Fin m) :=
  ((List.finRange m).filter fun a ↦ fibreOf f a = some j).mergeSort
    fun a b ↦ decide (leftEnd f a ≤ leftEnd f b)

/-- Auxiliary lemma: the members of `fibreList f j` are the points over `j`.
See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem mem_fibreList (f : Hom 1 m n) {j : Fin n} {a : Fin m} :
    a ∈ fibreList f j ↔ fibreOf f a = some j := by
  simp only [fibreList, List.mem_mergeSort, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq]

/-- Auxiliary lemma: `fibreList f j` has no repetition.
See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem nodup_fibreList (f : Hom 1 m n) (j : Fin n) : (fibreList f j).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.2 ((List.nodup_finRange m).filter _)

/-- Auxiliary lemma: `fibreList f j` is strictly increasing in left ends.
See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem pairwise_fibreList (f : Hom 1 m n) (j : Fin n) :
    (fibreList f j).Pairwise fun a b ↦ leftEnd f a < leftEnd f b := by
  have hs := List.pairwise_mergeSort (le := fun a b ↦ decide (leftEnd f a ≤ leftEnd f b))
    (fun a b c hab hbc ↦ by
      simp only [decide_eq_true_eq] at hab hbc ⊢; exact hab.trans hbc)
    (fun a b ↦ by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
    ((List.finRange m).filter fun a ↦ fibreOf f a = some j)
  refine ((hs.and (nodup_fibreList f j)).imp_of_mem ?_)
  intro a b ha hb ⟨hle, hne⟩
  simp only [decide_eq_true_eq] at hle
  exact lt_of_le_of_ne hle
    (leftEnd_ne hne ((mem_fibreList f).1 ha) ((mem_fibreList f).1 hb))

/-- A duplicate-free list whose members are exactly the fibre over `j`, ordered by increasing
left ends, is `fibreList f j`.
See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem eq_fibreList {f : Hom 1 m n} {j : Fin n} {l : List (Fin m)} (hnd : l.Nodup)
    (hmem : ∀ a, a ∈ l ↔ fibreOf f a = some j)
    (hp : l.Pairwise fun a b ↦ leftEnd f a < leftEnd f b) : l = fibreList f j :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ absurd (h1.trans h2) (lt_irrefl _)) hp
    (pairwise_fibreList f j) ((List.perm_ext_iff_of_nodup hnd (nodup_fibreList f j)).2
      fun a ↦ by rw [hmem, mem_fibreList])

/-- The morphism of `Assoc` of a morphism `(α, f)` of `tE⊗_1`: `α`, each fibre in the order of its
intervals.

See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
def toAssMap (f : Hom 1 m n) : Ass.Hom m n where
  toFinPointed := FinPointed.ofPartial (fibreOf f)
  fibre := fibreList f
  nodup := nodup_fibreList f
  mem_fibre _ _ := mem_fibreList f

/-- The value of a composite in `tE⊗_1` at a point, given the values (with their intervals) of
the two factors.
See more: Lurie, Higher Algebra, Definition 5.1.0.2, pdf pp. 758-759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem comp_apply_of {l : ℕ} {f : Hom 1 l m} {g : Hom 1 m n} {x : Fin l} {b : Fin m}
    {k : Fin n} {cx cb : LittleCube 1} (hf : f.1 x = some (b, cx)) (hg : g.1 b = some (k, cb)) :
    (Hom.comp f g).1 x = some (k, cb.comp cx) := by
  change Option.bind (f.1 x) _ = _
  rw [hf]
  change Option.map _ (g.1 b) = _
  rw [hg]
  rfl

/-- The fibres of a composite in `tE⊗_1` are ordered lexicographically, as in composition in
`Assoc`.
See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem pairwise_flatMap_fibreList {l : ℕ} (f : Hom 1 l m) (g : Hom 1 m n) (k : Fin n) :
    ((fibreList g k).flatMap (fibreList f)).Pairwise
      fun a b ↦ leftEnd (Hom.comp f g) a < leftEnd (Hom.comp f g) b := by
  rw [List.pairwise_flatMap]
  constructor
  · intro b hb
    obtain ⟨cb, hcb⟩ := exists_of_fibreOf ((mem_fibreList g).1 hb)
    refine (pairwise_fibreList f b).imp_of_mem fun {x y} hx hy hxy ↦ ?_
    obtain ⟨cx, hcx⟩ := exists_of_fibreOf ((mem_fibreList f).1 hx)
    obtain ⟨cy, hcy⟩ := exists_of_fibreOf ((mem_fibreList f).1 hy)
    rw [leftEnd_of hcx] at hxy
    rw [leftEnd_of hcy] at hxy
    rw [leftEnd_of (comp_apply_of hcx hcb), leftEnd_of (comp_apply_of hcy hcb)]
    simp only [LittleCube.comp]
    have := mul_lt_mul_of_pos_left hxy (sub_pos.2 (cb.lo_lt_hi 0))
    linarith
  · refine (pairwise_fibreList g k).imp_of_mem fun {b₁ b₂} hb₁ hb₂ hlt ↦ ?_
    intro x hx y hy
    obtain ⟨c₁, hc₁⟩ := exists_of_fibreOf ((mem_fibreList g).1 hb₁)
    obtain ⟨c₂, hc₂⟩ := exists_of_fibreOf ((mem_fibreList g).1 hb₂)
    obtain ⟨cx, hcx⟩ := exists_of_fibreOf ((mem_fibreList f).1 hx)
    obtain ⟨cy, hcy⟩ := exists_of_fibreOf ((mem_fibreList f).1 hy)
    have hne : b₁ ≠ b₂ := fun h ↦ by rw [h] at hlt; exact lt_irrefl _ hlt
    rw [leftEnd_of hc₁, leftEnd_of hc₂] at hlt
    have hsep := hi_le_lo_of_disjoint (g.2 b₁ b₂ k c₁ c₂ hne hc₁ hc₂) hlt.le
    rw [leftEnd_of (comp_apply_of hcx hc₁), leftEnd_of (comp_apply_of hcy hc₂)]
    simp only [LittleCube.comp]
    have hx1 : cx.lo 0 < 1 := lt_of_lt_of_le (cx.lo_lt_hi 0) (cx.hi_le_one 0)
    have h1 := mul_lt_mul_of_pos_left hx1 (sub_pos.2 (c₁.lo_lt_hi 0))
    have h2 := mul_nonneg (sub_pos.2 (c₂.lo_lt_hi 0)).le (cy.zero_le_lo 0)
    linarith

/-- The functor `tE⊗_1 → Assoc⊗` of Example 5.1.0.7: `⟨n⟩ ↦ ⟨n⟩`, a morphism `(α, f)` to `α` with
each fibre `α⁻¹{j}` ordered by `i < i'` iff `f(t, i) < f(t', i')` for all `t, t'` (the left ends of
the intervals, `lo_lt_iff_forall_lt`).

See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
def toAss : LittleCubesTensor 1 ⥤ Assoc where
  obj n := show Assoc from (n : ℕ)
  map {m n} f := toAssMap (show Hom 1 m n from f)
  map_id n := by
    refine Ass.Hom.ext ?_ (funext fun j ↦ ?_)
    · exact (forget 1).map_id n
    · refine (eq_fibreList (List.nodup_singleton j) (fun a ↦ ?_)
        (List.pairwise_singleton _ _)).symm
      simp only [List.mem_singleton, fibreOf]
      change a = j ↔ some a = some j
      exact ⟨fun h ↦ h ▸ rfl, fun h ↦ Option.some_injective _ h⟩
  map_comp {l m n} f g := by
    let P := @CategoryStruct.comp Assoc _ l m n (toAssMap (show Hom 1 l m from f))
      (toAssMap (show Hom 1 m n from g))
    have h1 : (toAssMap (Hom.comp (show Hom 1 l m from f) (show Hom 1 m n from g))).toFinPointed =
        P.toFinPointed := (forget 1).map_comp f g
    refine Ass.Hom.ext h1 (funext fun k ↦ ?_)
    refine (eq_fibreList (P.nodup k) (fun a ↦ (P.mem_fibre a k).trans ?_)
      (pairwise_flatMap_fibreList _ _ k)).symm
    rw [← h1]
    rfl

/-- Over `Fin∗`, `toAss` is the standing forgetful functor: `toAss ⋙ (Assoc → Fin∗) = forget 1`.

See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem toAss_comp_toFinPointed : toAss ⋙ Ass.toFinPointed = forget 1 := rfl

/-- An interval that ends before another begins is disjoint from it.
See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem disjoint_of_hi_le {c d : LittleCube 1} (h : c.hi 0 ≤ d.lo 0) :
    Disjoint c.openBox d.openBox :=
  Set.disjoint_left.2 fun x hx hy ↦ by
    have := (mem_openBox_one.1 hx).2
    have := (mem_openBox_one.1 hy).1
    linarith

/-- Every morphism of `Assoc` is the image of a morphism of `tE⊗_1`: each component `Rect_<` of the
print is nonempty (the `p`-th point of a fibre of length `N` goes to `(p/(N+1), (p+1)/(N+1))`).

See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem toAssMap_surjective (φ : Ass.Hom m n) : ∃ f : Hom 1 m n, toAssMap f = φ := by
  classical
  let α : Fin m → Option (Fin n) := fun a ↦ φ.toFinPointed.hom.toFun (some a)
  have hα : ∀ a j, α a = some j ↔ a ∈ φ.fibre j := fun a j ↦ (φ.mem_fibre a j).symm
  let N : Fin n → ℕ := fun j ↦ (φ.fibre j).length
  let pos : Fin m → Fin n → ℕ := fun a j ↦ (φ.fibre j).idxOf a
  have hle : ∀ a j, (pos a j : ℝ) ≤ N j := fun a j ↦ by exact_mod_cast List.idxOf_le_length
  have hN : ∀ j, (0 : ℝ) < N j + 1 := fun j ↦ by positivity
  let cube : Fin m → Fin n → LittleCube 1 := fun a j ↦
    ⟨fun _ ↦ (pos a j : ℝ) / (N j + 1), fun _ ↦ ((pos a j : ℝ) + 1) / (N j + 1),
      fun _ ↦ div_nonneg (Nat.cast_nonneg _) (hN j).le,
      fun _ ↦ div_lt_div_of_pos_right (by linarith) (hN j),
      fun _ ↦ (div_le_one (hN j)).2 (by linarith [hle a j])⟩
  have hpos : ∀ a b j, a ∈ φ.fibre j → b ∈ φ.fibre j → pos a j < pos b j →
      Disjoint (cube a j).openBox (cube b j).openBox := fun a b j _ _ hlt ↦
    disjoint_of_hi_le (by
      change ((pos a j : ℝ) + 1) / (N j + 1) ≤ (pos b j : ℝ) / (N j + 1)
      refine div_le_div_of_nonneg_right ?_ (hN j).le
      exact_mod_cast hlt)
  let f : Hom 1 m n := ⟨fun a ↦ (α a).map fun j ↦ (j, cube a j), by
    intro a b j c d hab ha hb
    obtain ⟨j₁, h₁, hj₁⟩ := Option.map_eq_some_iff.1 ha
    obtain ⟨j₂, h₂, hj₂⟩ := Option.map_eq_some_iff.1 hb
    simp only [Prod.mk.injEq] at hj₁ hj₂
    obtain ⟨h1j, rfl⟩ := hj₁
    obtain ⟨h2j, rfl⟩ := hj₂
    have ma : a ∈ φ.fibre j := (hα a j).1 (h1j ▸ h₁)
    have mb : b ∈ φ.fibre j := (hα b j).1 (h2j ▸ h₂)
    rw [h1j, h2j]
    have hne : pos a j ≠ pos b j := fun h ↦ hab ((List.idxOf_inj ma).1 h)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hpos a b j ma mb hlt
    · exact (hpos b a j mb ma hlt).symm⟩
  have hfo : ∀ a, fibreOf f a = α a := fun a ↦ by
    change ((α a).map fun j ↦ (j, cube a j)).map Prod.fst = α a
    rcases α a with _ | j <;> rfl
  refine ⟨f, Ass.Hom.ext ?_ (funext fun j ↦ ?_)⟩
  · refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o ↦ ?_))
    rcases o with _ | a
    · exact φ.toFinPointed.hom.map_point.symm
    · exact hfo a
  · refine (eq_fibreList (φ.nodup j) (fun a ↦ by rw [hfo, hα]) ?_).symm
    refine List.pairwise_iff_getElem.2 fun i k hi hk hik ↦ ?_
    have hget : ∀ (t : ℕ) (ht : t < (φ.fibre j).length), pos (φ.fibre j)[t] j = t :=
      fun t ht ↦ (φ.nodup j).getElem_inj_iff.1 (List.getElem_idxOf (List.idxOf_lt_length_of_mem
        (List.getElem_mem ht)))
    have hend : ∀ (t : ℕ) (ht : t < (φ.fibre j).length),
        leftEnd f (φ.fibre j)[t] = (t : ℝ) / (N j + 1) := fun t ht ↦ by
      have hm : α (φ.fibre j)[t] = some j := (hα _ j).2 (List.getElem_mem ht)
      rw [leftEnd_of (j := j) (c := cube (φ.fibre j)[t] j)
        (by change (α _).map _ = _; rw [hm]; rfl)]
      change (pos (φ.fibre j)[t] j : ℝ) / (N j + 1) = _
      rw [hget t ht]
    rw [hend i hi, hend k hk]
    exact div_lt_div_of_pos_right (by exact_mod_cast hik) (hN j)

/-- The image in `⟨n⟩` of a point is locally constant on `Hom(⟨m⟩, ⟨n⟩)`.
See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem eventually_fibreOf (f : Hom 1 m n) (a : Fin m) :
    ∀ᶠ f' in 𝓝 f, fibreOf f' a = fibreOf f a := by
  have hind : Continuous fun (φ : Hom 1 m n) (a : Fin m) ↦
      Equiv.optionEquivSumPUnit.{0} _ (φ.1 a) := continuous_induced_dom
  have hψ : Continuous fun f : Hom 1 m n ↦ Equiv.optionEquivSumPUnit.{0} _ (f.1 a) :=
    (continuous_apply a).comp hind
  rcases hfa : f.1 a with _ | ⟨j, c⟩
  · have hopen := isOpen_range_inr (X := Fin n × LittleCube 1) (Y := PUnit.{1})
    have hmem : Equiv.optionEquivSumPUnit.{0} _ (f.1 a) ∈ Set.range Sum.inr := by
      rw [hfa]; exact ⟨PUnit.unit, rfl⟩
    refine (hψ.continuousAt.eventually_mem (hopen.mem_nhds hmem)).mono fun f' hf' ↦ ?_
    obtain ⟨_, hu⟩ := hf'
    rw [show fibreOf f a = none by unfold fibreOf; rw [hfa]; rfl]
    unfold fibreOf
    rcases hfa' : f'.1 a with _ | ⟨j', c'⟩
    · rfl
    · rw [hfa'] at hu; exact absurd hu (by simp)
  · have hopen : IsOpen (Sum.inl '' (Prod.fst ⁻¹' {j} : Set (Fin n × LittleCube 1)) :
        Set ((Fin n × LittleCube 1) ⊕ PUnit.{1})) :=
      isOpenMap_inl _ ((isOpen_discrete {j}).preimage continuous_fst)
    have hmem : Equiv.optionEquivSumPUnit.{0} _ (f.1 a) ∈
        Sum.inl '' (Prod.fst ⁻¹' {j} : Set (Fin n × LittleCube 1)) := by
      rw [hfa]; exact ⟨(j, c), rfl, rfl⟩
    refine (hψ.continuousAt.eventually_mem (hopen.mem_nhds hmem)).mono fun f' hf' ↦ ?_
    obtain ⟨⟨j', c'⟩, hj', hu⟩ := hf'
    rw [show fibreOf f a = some j by unfold fibreOf; rw [hfa]; rfl]
    unfold fibreOf
    rcases hfa' : f'.1 a with _ | ⟨j'', c''⟩
    · rw [hfa'] at hu; exact absurd hu (by simp)
    · rw [hfa'] at hu
      simp only [Equiv.optionEquivSumPUnit_some, Sum.inl.injEq, Prod.mk.injEq] at hu
      change j' = j at hj'
      change some j'' = some j
      rw [← hu.1, hj']

/-- The left end of `a` is continuous on `Hom(⟨m⟩, ⟨n⟩)`.
See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem continuous_leftEnd (a : Fin m) : Continuous fun f : Hom 1 m n ↦ leftEnd f a := by
  have hind : Continuous fun (φ : Hom 1 m n) (a : Fin m) ↦
      Equiv.optionEquivSumPUnit.{0} _ (φ.1 a) := continuous_induced_dom
  have hψ : Continuous fun f : Hom 1 m n ↦ Equiv.optionEquivSumPUnit.{0} _ (f.1 a) :=
    (continuous_apply a).comp hind
  have hc : Continuous fun c : LittleCube 1 ↦ (c.lo, c.hi) := continuous_induced_dom
  have hlo : Continuous fun p : Fin n × LittleCube 1 ↦ p.2.lo 0 :=
    ((continuous_apply 0).comp (continuous_fst.comp hc)).comp continuous_snd
  refine ((hlo.sumElim (continuous_const (y := (0 : ℝ)))).comp hψ).congr fun f ↦ ?_
  change Sum.elim _ _ (Equiv.optionEquivSumPUnit.{0} _ (f.1 a)) = ((f.1 a).map _).getD 0
  rcases f.1 a with _ | ⟨j, c⟩ <;> rfl

/-- `toAssMap` is locally constant on `Hom(⟨m⟩, ⟨n⟩)`.
See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem eventually_toAssMap (f : Hom 1 m n) : ∀ᶠ f' in 𝓝 f, toAssMap f' = toAssMap f := by
  have hα : ∀ᶠ f' in 𝓝 f, fibreOf f' = fibreOf f :=
    (Filter.eventually_all.2 fun a ↦ eventually_fibreOf f a).mono fun _ h ↦ funext h
  have hlt : ∀ᶠ f' in 𝓝 f, ∀ a b, leftEnd f a < leftEnd f b → leftEnd f' a < leftEnd f' b :=
    Filter.eventually_all.2 fun a ↦ Filter.eventually_all.2 fun b ↦ by
      by_cases h : leftEnd f a < leftEnd f b
      · exact (Filter.Tendsto.eventually_lt (continuous_leftEnd a).continuousAt
          (continuous_leftEnd b).continuousAt h).mono fun _ h' _ ↦ h'
      · exact Filter.Eventually.of_forall fun _ h' ↦ absurd h' h
  refine (hα.and hlt).mono fun f' ⟨h1, h2⟩ ↦ ?_
  refine Ass.Hom.ext (congrArg FinPointed.ofPartial h1) (funext fun j ↦ ?_)
  exact (eq_fibreList (nodup_fibreList f j) (fun a ↦ by rw [mem_fibreList, h1])
    ((pairwise_fibreList f j).imp fun {a b} h ↦ h2 a b h)).symm

/-- `toAss`, into the locally discrete `Assoc`, is continuous on hom-spaces: the order of a fibre
is locally constant, as the print's decomposition into the components `Rect_<` has it.

See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem continuous_toAss_map (m n : ℕ) :
    Continuous ((toAss ⋙ LocallyDiscreteTop.of Assoc).map :
      ((show LittleCubesTensor 1 from m) ⟶ (show LittleCubesTensor 1 from n)) → _) := by
  refine continuous_def.2 fun s _ ↦ isOpen_iff_mem_nhds.2 fun f hf ↦ ?_
  refine (eventually_toAssMap (show Hom 1 m n from f)).mono fun f' h ↦ ?_
  have h' : (toAss ⋙ LocallyDiscreteTop.of Assoc).map f' =
      (toAss ⋙ LocallyDiscreteTop.of Assoc).map f := h
  rw [h']
  exact hf

/-- The little interval at time `t` on the segment from `c` to `d`: corners `(1 - t) c + t d`.

See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
def cubeLerp (c d : LittleCube 1) (t : unitInterval) : LittleCube 1 where
  lo i := (1 - (t : ℝ)) * c.lo i + t * d.lo i
  hi i := (1 - (t : ℝ)) * c.hi i + t * d.hi i
  zero_le_lo i := by
    have h0 := t.2.1
    have h1 := t.2.2
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (c.zero_le_lo i), mul_nonneg h0 (d.zero_le_lo i)]
  lo_lt_hi i := by
    have h0 := t.2.1
    have h1 := t.2.2
    have hA := sub_pos.2 (c.lo_lt_hi i)
    have hB := sub_pos.2 (d.lo_lt_hi i)
    have hm := lt_min hA hB
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 (min_le_left (c.hi i - c.lo i)
      (d.hi i - d.lo i))), mul_nonneg h0 (sub_nonneg.2 (min_le_right (c.hi i - c.lo i)
      (d.hi i - d.lo i)))]
  hi_le_one i := by
    have h0 := t.2.1
    have h1 := t.2.2
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 (c.hi_le_one i)),
      mul_nonneg h0 (sub_nonneg.2 (d.hi_le_one i))]

/-- `cubeLerp` is continuous in `t`.
See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem continuous_cubeLerp (c d : LittleCube 1) : Continuous (cubeLerp c d) := by
  refine continuous_induced_rng.2 ?_
  refine Continuous.prodMk (continuous_pi fun i ↦ ?_) (continuous_pi fun i ↦ ?_)
  · change Continuous fun t : unitInterval ↦ (1 - (t : ℝ)) * c.lo i + t * d.lo i
    fun_prop
  · change Continuous fun t : unitInterval ↦ (1 - (t : ℝ)) * c.hi i + t * d.hi i
    fun_prop

/-- Auxiliary lemma: two distinct elements of a list that is pairwise related by `R` are related
by `R` one way or the other.
See more: Lurie, Higher Algebra, Example 5.1.0.7.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem pairwise_or_of_mem {α : Type*} {R : α → α → Prop} {l : List α} (h : l.Pairwise R)
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) : R a b ∨ R b a := by
  induction l with
  | nil => cases ha
  | cons x l ih =>
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.1 ha with rfl | ha'
    · rcases List.mem_cons.1 hb with rfl | hb'
      · exact absurd rfl hab
      · exact Or.inl (h.1 b hb')
    · rcases List.mem_cons.1 hb with rfl | hb'
      · exact Or.inr (h.1 a ha')
      · exact ih h.2 ha' hb'

/-- Auxiliary lemma: morphisms with the same image in `Assoc` have the same image in `Fin∗`.
See more: Lurie, Higher Algebra, Example 5.1.0.7.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem fibreOf_eq_of_toAssMap_eq {f g : Hom 1 m n} (h : toAssMap f = toAssMap g) (a : Fin m) :
    fibreOf f a = fibreOf g a :=
  congrArg (fun φ : Ass.Hom m n ↦ φ.toFinPointed.hom.toFun (some a)) h

/-- Auxiliary lemma: morphisms with the same image in `Assoc` order each fibre in the same way.
See more: Lurie, Higher Algebra, Example 5.1.0.7.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem leftEnd_lt_of_toAssMap_eq {f g : Hom 1 m n} (h : toAssMap f = toAssMap g) {a b : Fin m}
    {j : Fin n} (ha : fibreOf f a = some j) (hb : fibreOf f b = some j)
    (hlt : leftEnd f a < leftEnd f b) : leftEnd g a < leftEnd g b := by
  have hl : fibreList f j = fibreList g j := congrFun (congrArg Ass.Hom.fibre h) j
  have hp := (pairwise_fibreList f j).and (hl ▸ pairwise_fibreList g j)
  have hab : a ≠ b := fun e ↦ by rw [e] at hlt; exact lt_irrefl _ hlt
  rcases pairwise_or_of_mem hp ((mem_fibreList f).2 ha) ((mem_fibreList f).2 hb) hab with
    h' | h'
  · exact h'.2
  · exact absurd (h'.1.trans hlt) (lt_irrefl _)

/-- The interval of `a` at time `t` on the segment from `f` to `g` (`f`'s own where `g` has
none, a case that does not arise when `f`, `g` have one image in `Assoc`).

See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
def segmentAt (f g : Hom 1 m n) (t : unitInterval) (a : Fin m) : Option (Fin n × LittleCube 1) :=
  (f.1 a).map fun p ↦ (p.1, cubeLerp p.2 (((g.1 a).map Prod.snd).getD p.2) t)

/-- Auxiliary lemma: the value of `segmentAt` at a point `a` where both `f` and `g` are defined.
See more: Lurie, Higher Algebra, Example 5.1.0.7.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem segmentAt_of {f g : Hom 1 m n} {t : unitInterval} {a : Fin m} {j j' : Fin n}
    {c d : LittleCube 1} (hf : f.1 a = some (j, c)) (hg : g.1 a = some (j', d)) :
    segmentAt f g t a = some (j, cubeLerp c d t) := by
  unfold segmentAt
  rw [hf, hg]
  rfl

/-- The segment from `f` to `g`, two morphisms of `tE⊗_1` with one image in `Assoc`, at time `t`:
a morphism of `tE⊗_1` (the intervals of a fibre stay in one order, hence disjoint).

See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
def segment (f g : Hom 1 m n) (h : toAssMap f = toAssMap g) (t : unitInterval) : Hom 1 m n :=
  ⟨segmentAt f g t, by
    intro a b j c' d' hab ha hb
    obtain ⟨⟨ja, ca⟩, hfa, hja⟩ := Option.map_eq_some_iff.1 ha
    obtain ⟨⟨jb, cb⟩, hfb, hjb⟩ := Option.map_eq_some_iff.1 hb
    simp only [Prod.mk.injEq] at hja hjb
    rw [hja.1] at hfa
    rw [hjb.1] at hfb
    rw [← hja.2, ← hjb.2]
    have hfa' : fibreOf f a = some j := by unfold fibreOf; rw [hfa]; rfl
    have hfb' : fibreOf f b = some j := by unfold fibreOf; rw [hfb]; rfl
    obtain ⟨da, hga⟩ := exists_of_fibreOf ((fibreOf_eq_of_toAssMap_eq h a).symm.trans hfa')
    obtain ⟨db, hgb⟩ := exists_of_fibreOf ((fibreOf_eq_of_toAssMap_eq h b).symm.trans hfb')
    simp only [hga, hgb, Option.map_some, Option.getD_some]
    have key : ∀ x y : Fin m, ∀ cx cy dx dy : LittleCube 1, x ≠ y → f.1 x = some (j, cx) →
        f.1 y = some (j, cy) → g.1 x = some (j, dx) → g.1 y = some (j, dy) →
        cx.lo 0 < cy.lo 0 → Disjoint (cubeLerp cx dx t).openBox (cubeLerp cy dy t).openBox := by
      intro x y cx cy dx dy hxy hfx hfy hgx hgy hlt
      have hfx' : fibreOf f x = some j := by unfold fibreOf; rw [hfx]; rfl
      have hfy' : fibreOf f y = some j := by unfold fibreOf; rw [hfy]; rfl
      have hglt := leftEnd_lt_of_toAssMap_eq h hfx' hfy'
        (by rw [leftEnd_of hfx, leftEnd_of hfy]; exact hlt)
      rw [leftEnd_of hgx, leftEnd_of hgy] at hglt
      have h1 := hi_le_lo_of_disjoint (f.2 x y j cx cy hxy hfx hfy) hlt.le
      have h2 := hi_le_lo_of_disjoint (g.2 x y j dx dy hxy hgx hgy) hglt.le
      refine disjoint_of_hi_le ?_
      change (1 - (t : ℝ)) * cx.hi 0 + t * dx.hi 0 ≤ (1 - (t : ℝ)) * cy.lo 0 + t * dy.lo 0
      nlinarith [t.2.1, t.2.2]
    rcases lt_or_gt_of_ne (lo_ne_of_disjoint (f.2 a b j ca cb hab hfa hfb)) with hlt | hlt
    · exact key a b ca cb da db hab hfa hfb hga hgb hlt
    · exact (key b a cb ca db da hab.symm hfb hfa hgb hga hlt).symm⟩

/-- Auxiliary lemma: the segment preserves the underlying map in `Fin∗`.
See more: Lurie, Higher Algebra, Example 5.1.0.7.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem fibreOf_segment (f g : Hom 1 m n) (h : toAssMap f = toAssMap g) (t : unitInterval)
    (a : Fin m) : fibreOf (segment f g h t) a = fibreOf f a := by
  change (segmentAt f g t a).map Prod.fst = (f.1 a).map Prod.fst
  unfold segmentAt
  rw [Option.map_map]
  rcases f.1 a with _ | ⟨j, c⟩ <;> rfl

/-- The segment stays in one component `Rect_<`: its image in `Assoc` is the image of `f`, for
every `t`.
See more: Lurie, Higher Algebra, Example 5.1.0.7.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem toAssMap_segment (f g : Hom 1 m n) (h : toAssMap f = toAssMap g) (t : unitInterval) :
    toAssMap (segment f g h t) = toAssMap f := by
  have hα : fibreOf (segment f g h t) = fibreOf f := funext (fibreOf_segment f g h t)
  refine Ass.Hom.ext (congrArg FinPointed.ofPartial hα) (funext fun j ↦ ?_)
  refine (eq_fibreList (nodup_fibreList f j) (fun a ↦ by rw [mem_fibreList, hα]) ?_).symm
  refine (pairwise_fibreList f j).imp_of_mem fun {x y} hx hy hlt ↦ ?_
  have hx' := (mem_fibreList f).1 hx
  have hy' := (mem_fibreList f).1 hy
  obtain ⟨cx, hfx⟩ := exists_of_fibreOf hx'
  obtain ⟨cy, hfy⟩ := exists_of_fibreOf hy'
  obtain ⟨dx, hgx⟩ := exists_of_fibreOf ((fibreOf_eq_of_toAssMap_eq h x).symm.trans hx')
  obtain ⟨dy, hgy⟩ := exists_of_fibreOf ((fibreOf_eq_of_toAssMap_eq h y).symm.trans hy')
  have hglt := leftEnd_lt_of_toAssMap_eq h hx' hy' hlt
  rw [leftEnd_of hfx, leftEnd_of hfy] at hlt
  rw [leftEnd_of hgx, leftEnd_of hgy] at hglt
  rw [leftEnd_of (f := segment f g h t) (segmentAt_of (t := t) hfx hgx),
    leftEnd_of (f := segment f g h t) (segmentAt_of (t := t) hfy hgy)]
  change (1 - (t : ℝ)) * cx.lo 0 + t * dx.lo 0 < (1 - (t : ℝ)) * cy.lo 0 + t * dy.lo 0
  have hA := sub_pos.2 hlt
  have hB := sub_pos.2 hglt
  nlinarith [mul_nonneg (sub_nonneg.2 t.2.2) (sub_nonneg.2 (min_le_left (cy.lo 0 - cx.lo 0)
    (dy.lo 0 - dx.lo 0))), mul_nonneg t.2.1 (sub_nonneg.2 (min_le_right (cy.lo 0 - cx.lo 0)
    (dy.lo 0 - dx.lo 0))), lt_min hA hB]

/-- Auxiliary lemma: the segment starts at `f`.
See more: Lurie, Higher Algebra, Example 5.1.0.7.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem segment_zero (f g : Hom 1 m n) (h : toAssMap f = toAssMap g) : segment f g h 0 = f := by
  refine Subtype.ext (funext fun a ↦ ?_)
  change segmentAt f g 0 a = f.1 a
  unfold segmentAt
  rcases f.1 a with _ | ⟨j, c⟩
  · rfl
  · refine congrArg some (Prod.ext rfl (LittleCube.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)))
    · change (1 - ((0 : unitInterval) : ℝ)) * c.lo i + ((0 : unitInterval) : ℝ) * _ = c.lo i
      simp only [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
    · change (1 - ((0 : unitInterval) : ℝ)) * c.hi i + ((0 : unitInterval) : ℝ) * _ = c.hi i
      simp only [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]

/-- Auxiliary lemma: the segment ends at `g`.
See more: Lurie, Higher Algebra, Example 5.1.0.7.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem segment_one (f g : Hom 1 m n) (h : toAssMap f = toAssMap g) : segment f g h 1 = g := by
  refine Subtype.ext (funext fun a ↦ ?_)
  change segmentAt f g 1 a = g.1 a
  have hfa := fibreOf_eq_of_toAssMap_eq h a
  unfold segmentAt
  unfold fibreOf at hfa
  rcases hf : f.1 a with _ | ⟨j, c⟩ <;> rcases hg : g.1 a with _ | ⟨j', d⟩ <;>
    rw [hf, hg] at hfa
  · rfl
  · exact absurd hfa (by simp)
  · exact absurd hfa (by simp)
  · have hj : j = j' := Option.some_injective _ hfa
    subst hj
    refine congrArg some (Prod.ext rfl (LittleCube.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)))
    · change (1 - ((1 : unitInterval) : ℝ)) * c.lo i + ((1 : unitInterval) : ℝ) * d.lo i = d.lo i
      simp only [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
    · change (1 - ((1 : unitInterval) : ℝ)) * c.hi i + ((1 : unitInterval) : ℝ) * d.hi i = d.hi i
      simp only [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]

/-- Auxiliary lemma: the segment is continuous in `t`.
See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem continuous_segment (f g : Hom 1 m n) (h : toAssMap f = toAssMap g) :
    Continuous (segment f g h) := by
  refine continuous_induced_rng.2 (continuous_pi fun a ↦ ?_)
  change Continuous fun t : unitInterval ↦ Equiv.optionEquivSumPUnit.{0} _ (segmentAt f g t a)
  unfold segmentAt
  rcases f.1 a with _ | ⟨j, c⟩
  · exact continuous_const
  · simp only [Option.map_some, Equiv.optionEquivSumPUnit_some]
    exact continuous_inl.comp (continuous_const.prodMk (continuous_cubeLerp _ _))

/-- Each component `Rect_<` of Example 5.1.0.7 is path-connected, as asserted in the source:
the morphisms of `tE⊗_1` with a given image `φ` in `Assoc` form a nonempty path-connected
subspace of `Hom(⟨m⟩, ⟨n⟩)`, any two points being joined by a segment. Together with
`continuous_toAss_map` (the components are open) this would make `toAss` a bijection from the
path components of `Hom(⟨m⟩, ⟨n⟩)` onto `Hom_Ass(⟨m⟩, ⟨n⟩)`; that corollary is not stated here.

See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
theorem isPathConnected_toAssMap_fibre (φ : Ass.Hom m n) :
    IsPathConnected (Set.ofPred fun f : Hom 1 m n ↦ toAssMap f = φ) := by
  obtain ⟨f₀, hf₀⟩ := toAssMap_surjective φ
  refine ⟨f₀, hf₀, fun {g} hg ↦ ?_⟩
  have h : toAssMap f₀ = toAssMap g := hf₀.trans hg.symm
  exact ⟨⟨⟨segment f₀ g h, continuous_segment f₀ g h⟩, segment_zero f₀ g h, segment_one f₀ g h⟩,
    fun t ↦ (toAssMap_segment f₀ g h t).trans hf₀⟩

/-- The map `E⊗_1 → Assoc⊗ = N(Assoc)` of Example 5.1.0.7: the homotopy coherent nerve of
`toAss : tE⊗_1 → Assoc` (into the locally discrete `Assoc`), then the comparison with `N(Assoc)`.

See more: Lurie, Higher Algebra, Example 5.1.0.7, pdf p. 759.
See more: Lurie, Higher Algebra, Notation 5.1.4.1, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
def e1ToAssoc : topCoherentNerve (LittleCubesTensor 1) ⟶ SSet.assNerve.{0} :=
  topCoherentNerve.map (EnrichedFunctor.ofContinuousMap (continuous_eComp 1)
    (fun _ _ _ ↦ continuous_of_discreteTopology)
    (toAss ⋙ LocallyDiscreteTop.of Assoc) (fun X Y ↦ continuous_toAss_map X Y)) ≫
    LocallyDiscreteTop.toNerve ≫ { app _ := ↾fun σ ↦ ULift.up σ, naturality _ _ _ := rfl }

end Operad.LittleCubesTensor

namespace SSet

open Operad.LittleCubesTensor

variable {C S : SSet.{0}}

/-- `Alg²(C)` for a coCartesian `S`-family `q : C⊗ → E⊗_1 × S`, with every datum of the print
fixed: `Assoc² = N(Δ)ᵒᵖ ×_{Assoc⊗} E⊗_1` over `Cut` and the map `E⊗_1 → Assoc⊗` of
Example 5.1.0.7, inert morphisms read in `LM⊗`, `E⊗_1 → N(Fin∗)` the print's. The hypotheses on
`q` (a coCartesian `S`-family) are not carried, as in `SSet.algSq`.
See more: Lurie, Higher Algebra, Construction 5.1.4.2, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
abbrev algSqE1 (q : C ⟶ topCoherentNerve (Operad.LittleCubesTensor 1) ⊗ S) :
    (familyFunctorSpace (pullback.snd cutNerve.{0} e1ToAssoc) q).Subcomplex :=
  algSqTied e1ToAssoc q

/-- The hypotheses on `q` are not carried, as in
`SSet.rmodSq`.
See more: Lurie, Higher Algebra, Construction 5.1.4.2, pdf p. 793.
Catalogue: ht-con-the-categories-alg-2-c-and-rmod-2-c. -/
abbrev rmodSqE1
    (x : {x : (pullback rmSqMap.{0} (pullback.fst EkModule.rmToAss e1ToAssoc)) _⦋0⦌ //
      (pullback.fst rmSqMap (pullback.fst EkModule.rmToAss e1ToAssoc)).app _ x = lmSqInitialVertex})
    (q : C ⟶ topCoherentNerve (Operad.LittleCubesTensor 1) ⊗ S) :
    (familyFunctorSpace (lmSq.toE rmSqMap EkModule.rmToAss e1ToAssoc x) q).Subcomplex :=
  rmodSqTied e1ToAssoc x q

end SSet
