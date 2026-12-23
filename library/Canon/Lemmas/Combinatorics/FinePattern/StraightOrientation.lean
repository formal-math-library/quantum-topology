/-
The orientation of a complex mapped straight and one to one into an oriented one.
-/
import Canon.Lemmas.Combinatorics.FinePattern.RefinedOrientation
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Orientations along straight embeddings

A complex mapped one to one and straight on each simplex into an oriented surface complex is
oriented: a triangle is positive when its corners have a positive determinant in the coordinates
of the positive triangle around them.  The orientation is coherent, as triangles on one edge that
are on one side of it overlap.  On an edge of the old complex it runs as the old orientation does.

## Main definitions and results

* `FinePattern.straightPositive`, `FinePattern.isOrientation_straightPositive`.
* `FinePattern.eq_of_straightPositive`: it is coherent.
* `FinePattern.exists_followsOn_straightPositive`: it follows the old one along old edges.
* `FinePattern.isRefinedOrientation_straightPositive`: it refines it on edges inside old edges.
* `FinePattern.exists_straightPositive_forward`: forward on an old boundary edge is positive.
-/

open AbstractSimplicialComplex (closedFace)

namespace FinePattern

variable {ι κ : Type}

/-- The determinant of three points in three coordinates. -/
def cornerDet (i j w : ι) (x y z : ι → ℝ) : ℝ :=
  x i * (y j * z w - y w * z j) - x j * (y i * z w - y w * z i) + x w * (y i * z j - y j * z i)

theorem cornerDet_rotate (i j w : ι) (x y z : ι → ℝ) :
    cornerDet j w i x y z = cornerDet i j w x y z := by
  unfold cornerDet; ring

theorem cornerDet_swap (i j w : ι) (x y z : ι → ℝ) :
    cornerDet i j w y x z = -cornerDet i j w x y z ∧
      cornerDet j i w x y z = -cornerDet i j w x y z ∧
        cornerDet i j w y z x = cornerDet i j w x y z := by
  unfold cornerDet
  exact ⟨by ring, by ring, by ring⟩

section

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {K : AbstractSimplicialComplex ι}
  {L : AbstractSimplicialComplex κ} {f : L.stdRealization → K.stdRealization}
  {P : ι → ι → ι → Prop}

/-- A triangle is positive when its corners are so in a positive triangle around them. -/
def straightPositive (f : L.stdRealization → K.stdRealization) (P : ι → ι → ι → Prop)
    (k l m : κ) : Prop :=
  ({k, l, m} : Finset κ) ∈ L.faces ∧ ∃ i j w, P i j w ∧
    (∀ o ∈ ({k, l, m} : Finset κ), (f (L.vertex o) : ι → ℝ) ∈ closedFace {i, j, w}) ∧
    0 < cornerDet i j w (f (L.vertex k) : ι → ℝ) (f (L.vertex l)) (f (L.vertex m))

variable (hf : Function.Injective f)
  (hstr : ∀ (y : L.stdRealization) (i : ι), (f y : ι → ℝ) i =
    ∑ o, (y : κ → ℝ) o * (f (L.vertex o) : ι → ℝ) i)

omit [DecidableEq ι] in
include hstr in
/-- The point with given weights on a triangle. -/
theorem exists_combination {k l m : κ} (hkl : k ≠ l) (hkm : k ≠ m) (hlm : l ≠ m)
    (hs : ({k, l, m} : Finset κ) ∈ L.faces) {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (h1 : α + β + γ = 1) :
    ∃ y : L.stdRealization, (y : κ → ℝ) ∈ closedFace {k, l, m} ∧ (y : κ → ℝ) k = α ∧
      (y : κ → ℝ) l = β ∧ (y : κ → ℝ) m = γ ∧ ∀ c, (f y : ι → ℝ) c =
        α * (f (L.vertex k) : ι → ℝ) c + β * (f (L.vertex l) : ι → ℝ) c +
          γ * (f (L.vertex m) : ι → ℝ) c := by
  let v : κ → ℝ := fun o => (if o = k then α else 0) + (if o = l then β else 0) +
    if o = m then γ else 0
  have hv : v ∈ closedFace ({k, l, m} : Finset κ) := by
    refine ⟨⟨fun o => by simp only [v]; split_ifs <;> linarith, ?_⟩, fun o ho => ?_⟩
    · simpa [v, Finset.sum_add_distrib] using h1
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ho
      simp [v, ho]
  refine ⟨⟨v, AbstractSimplicialComplex.closedFace_subset_realization L hs hv⟩, hv, ?_, ?_, ?_,
    fun c => ?_⟩
  · simp [v, hkl, hkm]
  · simp [v, hkl.symm, hlm]
  · simp [v, hkm.symm, hlm.symm]
  · rw [hstr]
    simp [v, add_mul, Finset.sum_add_distrib]

include hf hstr in
/-- **The corners of a triangle are independent in every triple around them.** -/
theorem cornerDet_ne_zero {k l m : κ} (hkl : k ≠ l) (hkm : k ≠ m) (hlm : l ≠ m)
    (hs : ({k, l, m} : Finset κ) ∈ L.faces) {i j w : ι}
    (hin : ∀ o ∈ ({k, l, m} : Finset κ), (f (L.vertex o) : ι → ℝ) ∈ closedFace {i, j, w}) :
    cornerDet i j w (f (L.vertex k) : ι → ℝ) (f (L.vertex l)) (f (L.vertex m)) ≠ 0 := by
  intro h0
  set x := (f (L.vertex k) : ι → ℝ)
  set y := (f (L.vertex l) : ι → ℝ)
  set z := (f (L.vertex m) : ι → ℝ)
  obtain ⟨v, hv, hvM⟩ := (Matrix.exists_vecMul_eq_zero_iff
    (M := !![x i, x j, x w; y i, y j, y w; z i, z j, z w])).2 (by
      rw [Matrix.det_fin_three]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Matrix.empty_val', Matrix.cons_val_fin_one]
      rw [← h0]
      unfold cornerDet
      ring)
  have hcol : ∀ c, v 0 * x c + v 1 * y c + v 2 * z c = 0 := by
    intro c
    by_cases hc : c ∈ ({i, j, w} : Finset ι)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl
      · simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three] using congrFun hvM 0
      · simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three] using congrFun hvM 1
      · simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three] using congrFun hvM 2
    · simp [x, y, z, (hin k (by simp)).2 c hc, (hin l (by simp)).2 c hc, (hin m (by simp)).2 c hc]
  have hsum : v 0 + v 1 + v 2 = 0 := by
    have h := Finset.sum_eq_zero (s := Finset.univ) fun c _ => hcol c
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, x, y, z, (hin k (by simp)).1.2,
      (hin l (by simp)).1.2, (hin m (by simp)).1.2, mul_one] at h
    exact h
  set s := |v 0| + |v 1| + |v 2| + 1
  have hs0 : 0 < s := by positivity
  have hb : ∀ t : Fin 3, 0 ≤ 1 / 3 + v t / (3 * s) := fun t => by
    rw [div_add_div _ _ (by norm_num) (by positivity)]
    refine div_nonneg ?_ (by positivity)
    have : |v t| ≤ s := by
      have h0 := abs_nonneg (v 0)
      have h1 := abs_nonneg (v 1)
      have h2 := abs_nonneg (v 2)
      fin_cases t <;> simp [s] <;> linarith
    nlinarith [abs_le.1 this]
  obtain ⟨p, -, hp0, hp1, hp2, hp⟩ := exists_combination (f := f) hstr hkl hkm hlm hs (hb 0)
    (hb 1) (hb 2) (by linear_combination hsum / (3 * s))
  obtain ⟨q, -, hq0, hq1, hq2, hq⟩ := exists_combination (f := f) hstr hkl hkm hlm hs
    (α := 1 / 3) (β := 1 / 3) (γ := 1 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hpq : p = q := hf (Subtype.ext (funext fun c => by
    rw [hp, hq]
    linear_combination (1 / (3 * s)) * hcol c))
  refine hv (funext fun t => ?_)
  have hdiv : ∀ a : ℝ, 1 / 3 + a / (3 * s) = 1 / 3 → a = 0 := fun a h => by
    rcases div_eq_zero_iff.1 (show a / (3 * s) = 0 by linarith) with h | h
    · exact h
    · exact absurd h (by positivity)
  fin_cases t
  · show v 0 = 0
    exact hdiv _ (by rw [← hp0, hpq, hq0])
  · show v 1 = 0
    exact hdiv _ (by rw [← hp1, hpq, hq1])
  · show v 2 = 0
    exact hdiv _ (by rw [← hp2, hpq, hq2])

include hf hstr in
/-- A face around the corners of a triangle holds any triple around them. -/
theorem subset_of_corners {k l m : κ} (hkl : k ≠ l) (hkm : k ≠ m) (hlm : l ≠ m)
    (hs : ({k, l, m} : Finset κ) ∈ L.faces) {i j w : ι}
    (hin : ∀ o ∈ ({k, l, m} : Finset κ), (f (L.vertex o) : ι → ℝ) ∈ closedFace {i, j, w})
    {u : Finset ι} (hu : ∀ o ∈ ({k, l, m} : Finset κ), (f (L.vertex o) : ι → ℝ) ∈ closedFace u) :
    ({i, j, w} : Finset ι) ⊆ u := by
  intro c hc
  by_contra hcu
  refine cornerDet_ne_zero hf hstr hkl hkm hlm hs hin ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  have hz := fun o ho => (hu o ho).2 c hcu
  rcases hc with rfl | rfl | rfl <;>
    simp [cornerDet, hz k (by simp), hz l (by simp), hz m (by simp)]

include hf hstr in
/-- **Each triangle lies in one of the old complex.** -/
theorem exists_triangle_around (hdim : ∀ s ∈ K.faces, s.card ≤ 3) {k l m : κ} (hkl : k ≠ l)
    (hkm : k ≠ m) (hlm : l ≠ m) (hs : ({k, l, m} : Finset κ) ∈ L.faces) :
    ∃ i j w, i ≠ j ∧ i ≠ w ∧ j ≠ w ∧ ({i, j, w} : Finset ι) ∈ smallFaces K ∧
      ∀ o ∈ ({k, l, m} : Finset κ), (f (L.vertex o) : ι → ℝ) ∈ closedFace {i, j, w} := by
  obtain ⟨q, -, -, -, -, hq⟩ := exists_combination (f := f) hstr hkl hkm hlm hs
    (α := 1 / 3) (β := 1 / 3) (γ := 1 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨u, hu, hqu⟩ := Set.mem_iUnion₂.1 (f q).2
  have hnn : ∀ o c, 0 ≤ (f (L.vertex o) : ι → ℝ) c := fun o =>
    (K.realization_subset_stdSimplex (f (L.vertex o)).2).1
  have hin : ∀ o ∈ ({k, l, m} : Finset κ), (f (L.vertex o) : ι → ℝ) ∈ closedFace u :=
    fun o ho => ⟨K.realization_subset_stdSimplex (f (L.vertex o)).2, fun c hc => by
      have h := (hq c).symm.trans (hqu.2 c hc)
      have := hnn k c
      have := hnn l c
      have := hnn m c
      simp only [Finset.mem_insert, Finset.mem_singleton] at ho
      rcases ho with rfl | rfl | rfl <;> linarith⟩
  obtain ⟨i, hi⟩ := (K.isRelLowerSet_faces hu).1
  have h3 : u.card = 3 := by
    refine le_antisymm (hdim u hu) (Nat.succ_le_iff.2 ?_)
    by_contra hle
    obtain ⟨j, hj⟩ : ∃ j, u ⊆ {i, j} := by
      rcases (show (u.erase i).card = 0 ∨ (u.erase i).card = 1 by
        rw [Finset.card_erase_of_mem hi]; omega) with h | h
      · refine ⟨i, fun c hc => ?_⟩
        by_contra hci
        simp at hci
        exact Finset.notMem_empty c (Finset.card_eq_zero.1 h ▸ Finset.mem_erase.2 ⟨hci, hc⟩)
      · obtain ⟨j, hj⟩ := Finset.card_eq_one.1 h
        refine ⟨j, fun c hc => ?_⟩
        by_cases hci : c = i
        · simp [hci]
        · have := hj ▸ Finset.mem_erase.2 ⟨hci, hc⟩
          simp [Finset.mem_singleton.1 this]
    refine cornerDet_ne_zero hf hstr hkl hkm hlm hs (i := i) (j := j) (w := i)
      (fun o ho => AbstractSimplicialComplex.closedFace_mono (hj.trans (fun c hc => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc ⊢
        tauto)) (hin o ho)) ?_
    unfold cornerDet
    ring
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 h3
  exact ⟨a, b, c, hab, hac, hbc, ⟨hu, .inr h3⟩, hin⟩

variable (hP : IsOrientation (smallFaces K) P)

omit [Fintype ι] in
include hP in
/-- The positive orders of a triangle are the cyclic ones. -/
theorem cyclic_of_positive {a b c i j w : ι} (h : P i j w) (h' : P a b c)
    (he : ({a, b, c} : Finset ι) = {i, j, w}) :
    (a = i ∧ b = j ∧ c = w) ∨ (a = j ∧ b = w ∧ c = i) ∨ (a = w ∧ b = i ∧ c = j) := by
  obtain ⟨hab, hac, hbc, -⟩ := hP.mem h'
  have hr := hP.rotate h'
  have hrr := hP.rotate hr
  have hn := hP.not_swap h
  have hn' := hP.not_swap (hP.rotate h)
  have hn'' := hP.not_swap (hP.rotate (hP.rotate h))
  have ha : a ∈ ({i, j, w} : Finset ι) := he ▸ by simp
  have hb : b ∈ ({i, j, w} : Finset ι) := he ▸ by simp
  have hc : c ∈ ({i, j, w} : Finset ι) := he ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
  grind

include hP hf hstr in
/-- A positive triangle is positive in each positive triple around it. -/
theorem straightPositive.cornerDet_pos (hdim : ∀ s ∈ K.faces, s.card ≤ 3) {k l m : κ}
    (h : straightPositive f P k l m) {a b c : ι} (hp : P a b c)
    (hin : ∀ o ∈ ({k, l, m} : Finset κ), (f (L.vertex o) : ι → ℝ) ∈ closedFace {a, b, c}) :
    0 < cornerDet a b c (f (L.vertex k) : ι → ℝ) (f (L.vertex l)) (f (L.vertex m)) := by
  obtain ⟨hs, i, j, w, hijw, hin', hd⟩ := h
  have hne : k ≠ l ∧ k ≠ m ∧ l ≠ m := by
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> refine hd.ne' ?_ <;> unfold cornerDet <;> ring
  obtain ⟨h₁, h₂, h₃, hK⟩ := hP.mem hijw
  have he : ({a, b, c} : Finset ι) = {i, j, w} := (Finset.eq_of_subset_of_card_le
    (subset_of_corners hf hstr hne.1 hne.2.1 hne.2.2 hs hin' hin)
    ((hdim _ (hP.mem hp).2.2.2.1).trans_eq
      (Finset.card_eq_three.2 ⟨i, j, w, h₁, h₂, h₃, rfl⟩).symm)).symm
  rcases cyclic_of_positive hP hijw hp he with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact hd
  · rwa [cornerDet_rotate]
  · rwa [cornerDet_rotate, cornerDet_rotate]

theorem straightPositive.ne {k l m : κ} (h : straightPositive f P k l m) :
    k ≠ l ∧ k ≠ m ∧ l ≠ m := by
  obtain ⟨-, i, j, w, -, -, hd⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> refine hd.ne' ?_ <;> unfold cornerDet <;> ring

include hP hf hstr in
/-- **The orientation of a straight embedded complex.** -/
theorem isOrientation_straightPositive (hdim : ∀ s ∈ K.faces, s.card ≤ 3) :
    IsOrientation (smallFaces L) (straightPositive f P) where
  mem := fun h => ⟨h.ne.1, h.ne.2.1, h.ne.2.2, h.1,
    .inr (Finset.card_eq_three.2 ⟨_, _, _, h.ne.1, h.ne.2.1, h.ne.2.2, rfl⟩)⟩
  rotate := fun {k l m} ⟨hs, i, j, w, hp, hin, hd⟩ => by
    have e : ({l, m, k} : Finset κ) = {k, l, m} := by
      rw [Finset.pair_comm m k, Finset.insert_comm]
    exact ⟨e ▸ hs, i, j, w, hp, e ▸ hin, by rwa [(cornerDet_swap i j w _ _ _).2.2]⟩
  not_swap := fun {k l m} h h' => by
    obtain ⟨hs, i, j, w, hp, hin, hd⟩ := id h
    have := h'.cornerDet_pos hf hstr hP hdim hp (by rwa [Finset.insert_comm])
    rw [(cornerDet_swap i j w _ _ _).1] at this
    linarith
  total := fun {k l m} hkl hkm hlm hs => by
    obtain ⟨i, j, w, hij, hiw, hjw, hK, hin⟩ :=
      exists_triangle_around hf hstr hdim hkl hkm hlm hs.1
    obtain ⟨a, b, c, hp, hin⟩ : ∃ a b c, P a b c ∧
        ∀ o ∈ ({k, l, m} : Finset κ), (f (L.vertex o) : ι → ℝ) ∈ closedFace {a, b, c} :=
      (hP.total hij hiw hjw hK).elim (fun h => ⟨i, j, w, h, hin⟩) fun h =>
        ⟨j, i, w, h, fun o ho => Finset.insert_comm j i {w} ▸ hin o ho⟩
    rcases lt_or_gt_of_ne (cornerDet_ne_zero hf hstr hkl hkm hlm hs.1 hin) with hd | hd
    · refine .inr ⟨by rw [Finset.insert_comm]; exact hs.1, a, b, c, hp,
        fun o ho => hin o (Finset.insert_comm k l {m} ▸ ho), ?_⟩
      rw [(cornerDet_swap a b c _ _ _).1]
      linarith
    · exact .inl ⟨hs.1, a, b, c, hp, hin, hd⟩

include hP hf hstr in
/-- **It is coherent**: triangles on one edge and on one side of it overlap. -/
theorem eq_of_straightPositive (hdim : ∀ s ∈ K.faces, s.card ≤ 3)
    (hco : ∀ a b c d, P a b c → P a b d → c = d) {k l m m' : κ}
    (h : straightPositive f P k l m) (h' : straightPositive f P k l m') : m = m' := by
  by_contra hmm
  obtain ⟨hs, i, j, w, hp, hin, hd⟩ := id h
  obtain ⟨hs', i', j', w', hp', hin', hd'⟩ := id h'
  obtain ⟨hkl, hkm, hlm⟩ := h.ne
  obtain ⟨-, hkm', hlm'⟩ := h'.ne
  set x := (f (L.vertex k) : ι → ℝ)
  set y := (f (L.vertex l) : ι → ℝ)
  set z := (f (L.vertex m) : ι → ℝ) with hz
  set z' := (f (L.vertex m') : ι → ℝ) with hz'
  by_cases hsame : ({i', j', w'} : Finset ι) ⊆ {i, j, w}
  · have hin'' : ∀ o ∈ ({k, l, m'} : Finset κ),
        (f (L.vertex o) : ι → ℝ) ∈ closedFace {i, j, w} :=
      fun o ho => AbstractSimplicialComplex.closedFace_mono hsame (hin' o ho)
    have hg := h'.cornerDet_pos hf hstr hP hdim hp hin''
    set α := cornerDet i j w z' y z / cornerDet i j w x y z
    set β := cornerDet i j w x z' z / cornerDet i j w x y z
    set γ := cornerDet i j w x y z' / cornerDet i j w x y z
    have hγ : 0 < γ := div_pos hg hd
    have hcomb : ∀ c, z' c = α * x c + β * y c + γ * z c := fun c => by
      by_cases hc : c ∈ ({i, j, w} : Finset ι)
      · simp only [α, β, γ, div_mul_eq_mul_div, ← add_div]
        rw [eq_div_iff hd.ne']
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl | rfl <;> (unfold cornerDet; ring)
      · simp [x, y, z, z', (hin k (by simp)).2 c hc, (hin l (by simp)).2 c hc,
          (hin m (by simp)).2 c hc, (hin'' m' (by simp)).2 c hc]
    have hsum : α + β + γ = 1 := by
      have hz1 := (hin'' m' (by simp)).1.2
      rw [← hz', Finset.sum_congr rfl fun c _ => hcomb c] at hz1
      simpa [Finset.sum_add_distrib, ← Finset.mul_sum, x, y, z, (hin k (by simp)).1.2,
        (hin l (by simp)).1.2, (hin m (by simp)).1.2] using hz1
    set ε := 1 / (2 * (1 + |α| + |β|))
    have hε : 0 < ε := by positivity
    have hεle : ε * (1 + |α| + |β|) = 1 / 2 := by
      simp only [ε]
      field_simp
    have hα := mul_le_mul_of_nonneg_left (neg_abs_le α) hε.le
    have hβ := mul_le_mul_of_nonneg_left (neg_abs_le β) hε.le
    have hA := abs_nonneg α
    have hB := abs_nonneg β
    obtain ⟨p, hp3, -, -, -, hpc⟩ := exists_combination (f := f) hstr hkl hkm hlm hs
      (α := (1 - ε) / 2 + ε * α) (β := (1 - ε) / 2 + ε * β) (γ := ε * γ) (by nlinarith)
      (by nlinarith) (by positivity) (by linear_combination ε * hsum)
    obtain ⟨q, -, -, -, hq2, hqc⟩ := exists_combination (f := f) hstr hkl hkm' hlm' hs'
      (α := (1 - ε) / 2) (β := (1 - ε) / 2) (γ := ε) (by nlinarith) (by nlinarith) hε.le (by ring)
    have hpq : p = q := hf (Subtype.ext (funext fun c => by
      rw [hpc, hqc, ← hz', hcomb c]
      ring))
    have h0 : (q : κ → ℝ) m' = 0 :=
      hpq ▸ hp3.2 m' (by simp [hkm'.symm, hlm'.symm, Ne.symm hmm])
    exact hε.ne' (hq2 ▸ h0)
  · -- the common edge
    obtain ⟨d, hd₀, hdn⟩ := Finset.not_subset.1 hsame
    obtain ⟨a', b', hp₂, hin₂⟩ : ∃ a b, P a b d ∧
        ∀ o ∈ ({k, l, m'} : Finset κ), (f (L.vertex o) : ι → ℝ) ∈ closedFace {a, b, d} := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd₀
      rcases hd₀ with rfl | rfl | rfl
      · exact ⟨j', w', hP.rotate hp', fun o ho => by
          rw [Finset.pair_comm w' d, Finset.insert_comm]; exact hin' o ho⟩
      · exact ⟨w', i', hP.rotate (hP.rotate hp'), fun o ho => by
          rw [Finset.insert_comm]
          rw [Finset.pair_comm w' d]
          exact hin' o ho⟩
      · exact ⟨i', j', hp', hin'⟩
    obtain ⟨hab', had', hbd', -⟩ := hP.mem hp₂
    have hd₂ : 0 < cornerDet a' b' d x y z' := h'.cornerDet_pos hf hstr hP hdim hp₂ hin₂
    have hxd : x d = 0 := (hin k (by simp)).2 d hdn
    have hyd : y d = 0 := (hin l (by simp)).2 d hdn
    have hbr : 0 < x a' * y b' - x b' * y a' := by
      have : 0 < z' d * (x a' * y b' - x b' * y a') := by
        have := hd₂
        simp only [cornerDet, hxd, hyd] at this
        linarith
      exact pos_of_mul_pos_right this ((hin₂ m' (by simp)).1.1 d)
    -- the other triangle holds the edge
    have hmem : a' ∈ ({i, j, w} : Finset ι) ∧ b' ∈ ({i, j, w} : Finset ι) := by
      constructor <;> by_contra hc <;>
        simp [x, y, (hin k (by simp)).2 _ hc, (hin l (by simp)).2 _ hc] at hbr
    have hcard : ({i, j, w} : Finset ι).card = 3 :=
      Finset.card_eq_three.2 ⟨i, j, w, (hP.mem hp).1, (hP.mem hp).2.1, (hP.mem hp).2.2.1, rfl⟩
    obtain ⟨c, hc, hca, hcb⟩ : ∃ c ∈ ({i, j, w} : Finset ι), c ≠ a' ∧ c ≠ b' := by
      by_contra hall
      push Not at hall
      have : ({i, j, w} : Finset ι) ⊆ {a', b'} := fun c hc => by
        by_cases hca : c = a'
        · simp [hca]
        · simp [hall c hc hca]
      exact absurd ((Finset.card_le_card this).trans Finset.card_le_two) (by omega)
    have he : ({a', b', c} : Finset ι) = {i, j, w} := Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hmem.1 (Finset.insert_subset hmem.2 (Finset.singleton_subset_iff.2 hc)))
      (hcard.trans_le (Finset.card_eq_three.2 ⟨a', b', c, hab', hca.symm, hcb.symm, rfl⟩).ge)
    have hK : ({a', b', c} : Finset ι) ∈ smallFaces K := he ▸ (hP.mem hp).2.2.2
    rcases hP.total hab' hca.symm hcb.symm hK with hq | hq
    · exact hdn (hco _ _ _ _ hp₂ hq ▸ hc)
    · have hd₁ : 0 < cornerDet b' a' c x y z :=
        h.cornerDet_pos hf hstr hP hdim hq (by rwa [Finset.insert_comm b' a', he])
      have hxc : x c = 0 := (AbstractSimplicialComplex.closedFace_mono subset_rfl
        (hin₂ k (by simp))).2 c (by simp [hca, hcb, ne_of_mem_of_not_mem hc hdn])
      have hyc : y c = 0 := (hin₂ l (by simp)).2 c
        (by simp [hca, hcb, ne_of_mem_of_not_mem hc hdn])
      have hzc := (hin m (by simp)).1.1 c
      simp only [cornerDet, hxc, hyc] at hd₁
      nlinarith

include hP hf hstr in
/-- **Along an old edge it runs as the old orientation**, inside the triangle on it. -/
theorem exists_followsOn_straightPositive (hdim : ∀ s ∈ K.faces, s.card ≤ 3) {k l m : κ}
    (h : straightPositive f P k l m) {U : Finset ι} (hU : U.card = 2)
    (hk : (f (L.vertex k) : ι → ℝ) ∈ closedFace U) (hl : (f (L.vertex l) : ι → ℝ) ∈ closedFace U) :
    ∃ i j w, P i j w ∧ ({i, j} : Finset ι) = U ∧
      (∀ y : L.stdRealization, (y : κ → ℝ) ∈ closedFace {k, l, m} →
        (f y : ι → ℝ) ∈ closedFace {i, j, w} ∧
          ((f y : ι → ℝ) w = 0 → (y : κ → ℝ) m = 0)) ∧
      ∀ y y' : L.stdRealization, (y : κ → ℝ) ∈ closedFace {k, l} →
        (y' : κ → ℝ) ∈ closedFace {k, l} → (y : κ → ℝ) l < (y' : κ → ℝ) l →
          (f y : ι → ℝ) j < (f y' : ι → ℝ) j := by
  obtain ⟨hkl, hkm, hlm⟩ := h.ne
  obtain ⟨hs, i₀, j₀, w₀, hp₀, hin₀, hd₀⟩ := id h
  have hcard : ({i₀, j₀, w₀} : Finset ι).card = 3 :=
    Finset.card_eq_three.2 ⟨_, _, _, (hP.mem hp₀).1, (hP.mem hp₀).2.1, (hP.mem hp₀).2.2.1, rfl⟩
  obtain ⟨c, hc, hcU⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show U.card < ({i₀, j₀, w₀} : Finset ι).card by omega)
  obtain ⟨i, j, hp, hin, he⟩ : ∃ i j, P i j c ∧
      (∀ o ∈ ({k, l, m} : Finset κ), (f (L.vertex o) : ι → ℝ) ∈ closedFace {i, j, c}) ∧
      ({i, j, c} : Finset ι) = {i₀, j₀, w₀} := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · have e : ({j₀, w₀, c} : Finset ι) = {c, j₀, w₀} := by
        rw [Finset.pair_comm w₀ c, Finset.insert_comm]
      exact ⟨j₀, w₀, hP.rotate hp₀, e ▸ hin₀, e⟩
    · have e : ({w₀, i₀, c} : Finset ι) = {i₀, c, w₀} := by
        rw [Finset.insert_comm, Finset.pair_comm w₀ c]
      exact ⟨w₀, i₀, hP.rotate (hP.rotate hp₀), e ▸ hin₀, e⟩
    · exact ⟨i₀, j₀, hp₀, hin₀, rfl⟩
  obtain ⟨hij, hic, hjc, -⟩ := hP.mem hp
  have hd := h.cornerDet_pos hf hstr hP hdim hp hin
  set x := (f (L.vertex k) : ι → ℝ)
  set y := (f (L.vertex l) : ι → ℝ)
  set z := (f (L.vertex m) : ι → ℝ)
  have hxc : x c = 0 := hk.2 c hcU
  have hyc : y c = 0 := hl.2 c hcU
  have hd' : 0 < z c * (x i * y j - x j * y i) := by
    simp only [cornerDet, hxc, hyc] at hd
    linarith
  have hz0 : 0 ≤ z c := (hin m (by simp)).1.1 c
  have hzc : 0 < z c := hz0.lt_of_ne' fun h0 => by simp [h0] at hd'
  have hbr := pos_of_mul_pos_right hd' hzc.le
  have hiU : i ∈ U := by_contra fun hn => by simp [x, y, hk.2 i hn, hl.2 i hn] at hbr
  have hjU : j ∈ U := by_contra fun hn => by simp [x, y, hk.2 j hn, hl.2 j hn] at hbr
  have hUe : ({i, j} : Finset ι) = U := Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hiU (Finset.singleton_subset_iff.2 hjU))
    (hU.trans_le (Finset.card_pair hij).ge)
  have hone : ∀ {v : ι → ℝ}, v ∈ closedFace U → v i = 1 - v j := fun {v} hv => by
    have h1 : ∑ o ∈ ({i, j} : Finset ι), v o = 1 := by
      rw [← hv.1.2]
      exact Finset.sum_subset (Finset.subset_univ _) fun o _ ho => hv.2 o (hUe ▸ ho)
    rw [Finset.sum_pair hij] at h1
    linarith
  have hlt : x j < y j := by
    rw [hone hk, hone hl] at hbr
    linarith
  refine ⟨i, j, c, hp, hUe, fun v hv => ⟨⟨K.realization_subset_stdSimplex (f v).2,
    fun o ho => ?_⟩, fun h0 => ?_⟩, fun v v' hv hv' hlv => ?_⟩
  · rw [hstr]
    refine Finset.sum_eq_zero fun n _ => ?_
    by_cases hn : n ∈ ({k, l, m} : Finset κ)
    · rw [(hin n hn).2 o ho, mul_zero]
    · rw [hv.2 n hn, zero_mul]
  · rw [hstr, Finset.sum_eq_single m (fun n _ hnm => ?_) (by simp)] at h0
    · exact (mul_eq_zero.1 h0).resolve_right hzc.ne'
    by_cases hn : n ∈ ({k, l, m} : Finset κ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      rcases hn with rfl | rfl | rfl
      · exact mul_eq_zero_of_right _ hxc
      · exact mul_eq_zero_of_right _ hyc
      · exact absurd rfl hnm
    · rw [hv.2 n hn, zero_mul]
  · have hval : ∀ {v : L.stdRealization}, (v : κ → ℝ) ∈ closedFace ({k, l} : Finset κ) →
        (f v : ι → ℝ) j = x j + (v : κ → ℝ) l * (y j - x j) := fun {v} hv => by
      have h1 : ∑ o ∈ ({k, l} : Finset κ), (v : κ → ℝ) o = 1 := by
        rw [← hv.1.2]
        exact Finset.sum_subset (Finset.subset_univ _) fun o _ ho => hv.2 o ho
      rw [hstr, ← Finset.sum_subset (Finset.subset_univ ({k, l} : Finset κ))
        (fun o _ ho => by rw [hv.2 o ho, zero_mul]), Finset.sum_pair hkl]
      rw [Finset.sum_pair hkl] at h1
      linear_combination (x j) * h1
    rw [hval hv, hval hv']
    nlinarith

include hP hf hstr in
/-- **It refines the old orientation** on two disjoint sets of edges inside old edges. -/
theorem isRefinedOrientation_straightPositive (hdim : ∀ s ∈ K.faces, s.card ≤ 3)
    {R' T' : Set (Finset κ)} {R T : Set (Finset ι)} (hd : Disjoint R' T')
    (hcard : ∀ U ∈ R ∪ T, U.card = 2)
    (hR : ∀ s ∈ R', ∃ U ∈ R, ∀ o ∈ s, (f (L.vertex o) : ι → ℝ) ∈ closedFace U)
    (hT : ∀ s ∈ T', ∃ U ∈ T, ∀ o ∈ s, (f (L.vertex o) : ι → ℝ) ∈ closedFace U) :
    IsRefinedOrientation f R' T' R T (straightPositive f P) P := by
  intro u v w h
  by_cases he : ({u, v} : Finset κ) ∈ R' ∪ T'
  · obtain ⟨U, hU, hU2, hin⟩ : ∃ U, ((({u, v} : Finset κ) ∈ R' → U ∈ R) ∧
        (({u, v} : Finset κ) ∈ T' → U ∈ T)) ∧ U.card = 2 ∧
        ∀ o ∈ ({u, v} : Finset κ), (f (L.vertex o) : ι → ℝ) ∈ closedFace U := by
      rcases he with he | he
      · obtain ⟨U, hU, hin⟩ := hR _ he
        exact ⟨U, ⟨fun _ => hU, fun h' => absurd h' (hd.notMem_of_mem_left he)⟩,
          hcard U (.inl hU), hin⟩
      · obtain ⟨U, hU, hin⟩ := hT _ he
        exact ⟨U, ⟨fun h' => absurd h' (hd.notMem_of_mem_right he), fun _ => hU⟩,
          hcard U (.inr hU), hin⟩
    obtain ⟨i, j, k, hp, rfl, hface, hmono⟩ := exists_followsOn_straightPositive hf hstr hP hdim
      h hU2 (hin u (by simp)) (hin v (by simp))
    have hedge : ∀ y : L.stdRealization, (y : κ → ℝ) ∈ closedFace {u, v} →
        (f y : ι → ℝ) ∈ closedFace {i, j} := fun y hy =>
      ⟨K.realization_subset_stdSimplex (f y).2, fun o ho => by
        rw [hstr]
        refine Finset.sum_eq_zero fun n _ => ?_
        by_cases hn : n ∈ ({u, v} : Finset κ)
        · rw [(hin n hn).2 o ho, mul_zero]
        · rw [hy.2 n hn, zero_mul]⟩
    exact ⟨i, j, k, hp, fun y hy => ⟨(hface y hy).1, fun _ => (hface y hy).2⟩,
      fun h' => ⟨hU.1 h', fun y hy => ⟨hedge y hy, fun y' hy' => hmono y y' hy hy'⟩⟩,
      fun h' => ⟨hU.2 h', fun y hy => ⟨hedge y hy, fun y' hy' => hmono y y' hy hy'⟩⟩⟩
  · obtain ⟨-, i, j, k, hp, hin, -⟩ := id h
    exact ⟨i, j, k, hp, fun y hy => ⟨⟨K.realization_subset_stdSimplex (f y).2, fun o ho => by
        rw [hstr]
        refine Finset.sum_eq_zero fun n _ => ?_
        by_cases hn : n ∈ ({u, v, w} : Finset κ)
        · rw [(hin n hn).2 o ho, mul_zero]
        · rw [hy.2 n hn, zero_mul]⟩, fun h' => absurd h' he⟩,
      fun h' => absurd (Or.inl h') he, fun h' => absurd (Or.inr h') he⟩

include hP hf hstr in
/-- **Forward on an old edge with positive triangles on one side only is positive.** -/
theorem exists_straightPositive_forward (hdim : ∀ s ∈ K.faces, s.card ≤ 3) {a b : ι}
    (hab : a ≠ b) (hone : ∀ c, ¬ P b a c) {u v w : κ} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hs : ({u, v, w} : Finset κ) ∈ smallFaces L)
    (hu : (f (L.vertex u) : ι → ℝ) ∈ closedFace {a, b})
    (hv : (f (L.vertex v) : ι → ℝ) ∈ closedFace {a, b})
    (hlt : (f (L.vertex u) : ι → ℝ) b < (f (L.vertex v) : ι → ℝ) b) :
    ∃ o, straightPositive f P u v o := by
  rcases (isOrientation_straightPositive hf hstr hP hdim).total huv huw hvw hs with h | h
  · exact ⟨w, h⟩
  obtain ⟨i, j, k, hp, he, -, hmono⟩ := exists_followsOn_straightPositive hf hstr hP hdim h
    (Finset.card_pair hab) hv hu
  have h' : s(i, j) = s(a, b) := Sym2.ext fun x => by simpa using congrArg (x ∈ ·) he
  rcases Sym2.eq_iff.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hm : ∀ o ∈ ({v, u} : Finset κ), (L.vertex o : κ → ℝ) ∈ closedFace {v, u} := fun o ho => by
      rw [AbstractSimplicialComplex.coe_vertex]
      exact AbstractSimplicialComplex.single_mem_closedFace ho
    have := hmono (L.vertex v) (L.vertex u) (hm v (by simp)) (hm u (by simp))
      (by simp [AbstractSimplicialComplex.coe_vertex, huv])
    exact absurd hlt this.not_gt
  · exact absurd hp (hone k)

end

end FinePattern
