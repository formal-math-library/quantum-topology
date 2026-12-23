/-
Stars at the edges of a complex.
-/
import Canon.Lemmas.DefectTQFT.Bord.StarEdge
import Canon.Lemmas.DefectTQFT.Bord.SubdividedEdges
import Canon.Lemmas.FurtherTheory.PointDefects.FineSubdivision

/-!
# Stars at the edges of a complex

The edges of a complex can be cut, one after the other, like the edges in a given subdivision.

## Main definitions

* `DefectTQFT.StratifiedComplex.IsStarring K K'`: an edge of `K` is cut in `K'`.

## Main results

* `DefectTQFT.StratifiedComplex.isLinearChart_starEdge`: a starred complex is a subdivision.
* `DefectTQFT.StratifiedComplex.IsLinearChart.exists_isStarring`: the edges are cut like in a given
  subdivision.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u}

/-- An edge of `K` is cut at a new vertex in `K'`. -/
def IsStarring (K K' : StratifiedComplex L c) : Prop :=
  ∃ a b w, a ≠ b ∧ {a, b} ∈ K.faces ∧ w ∉ K.vertices ∧ K' = K.starEdge a b w

variable {K R S : StratifiedComplex L c} {g : ℕ → ℕ → ℝ} {h : R.Space ≃ₜ S.Space} {p q w : ℕ}

/-- The starred complex is a subdivision, with the new vertex at the midpoint of the edge. -/
theorem isLinearChart_starEdge (hpq : p ≠ q) (hw : w ∉ K.vertices) (hedge : {p, q} ∈ K.faces) :
    IsLinearChart (K.starEdge p q w) K (starPosition p q w)
      (isoStarEdge hpq hw hedge).toHomeomorph.symm where
  eval x := by
    have e := evalAt_isoStarEdge hpq hw hedge ((isoStarEdge hpq hw hedge).toHomeomorph.symm x)
    rw [Homeomorph.apply_symm_apply] at e
    exact e.symm
  labelAt_eq x := by
    have e := (isoStarEdge hpq hw hedge).labelAt_eq
      ((isoStarEdge hpq hw hedge).toHomeomorph.symm x)
    rw [Homeomorph.apply_symm_apply] at e
    exact e.symm
  orient_pos s t k hs ht hsT htT hsupp _ := by
    rw [mul_comm ((_ : ℤ) : ℝ)]
    refine starEdge_orientation hpq hw hedge t s k ht hs _ htT hsT fun i => funext fun l => ?_
    rw [Finset.sum_apply]
    by_cases hl : l ∈ t
    · obtain ⟨j, rfl⟩ : ∃ j, t.orderEmbOfFin ht j = l :=
        Set.mem_range.1 (by rw [range_orderEmbOfFin]; exact hl)
      simp [Pi.single_apply, (t.orderEmbOfFin ht).injective.eq_iff]
    · rw [hsupp i l hl, sum_eq_zero fun j _ => ?_]
      rw [Pi.smul_apply, Pi.single_eq_of_ne fun e : l = _ => hl (e ▸ orderEmbOfFin_mem t ht j),
        smul_zero]

/-- An edge of `S` on which `q` lies, cut at the vertices of `K`, can be cut at `q` as well. -/
theorem IsLinearChart.exists_starEdge (H : IsLinearChart R S g h) {g' : ℕ → ℕ → ℝ}
    {h' : K.Space ≃ₜ S.Space} (H' : IsLinearChart K S g' h') (hKR : K.vertices ⊆ R.vertices)
    (hS : ∀ v ∈ S.vertices, v ∈ K.vertices ∧ g v = Pi.single v 1)
    (hsupp : ∀ i ∈ K.vertices, S.support (g' i) = S.support (g i))
    (hlt : ∀ i ∈ K.vertices, ∀ j ∈ K.vertices, ∀ a b, a ≠ b → g i a + g i b = 1 →
      g j a + g j b = 1 → g i b < g j b → g' i b < g' j b)
    (hq : q ∈ R.vertices) (hqK : q ∉ K.vertices) (hcard : (S.support (g q)).card ≤ 2) :
    ∃ i j, i ≠ j ∧ {i, j} ∈ K.faces ∧ ∃ (f : ℕ → ℕ → ℝ) (e : (K.starEdge i j q).Space ≃ₜ S.Space),
      IsLinearChart (K.starEdge i j q) S f e ∧ (∀ v ∈ K.vertices, f v = g' v) ∧
      S.support (f q) = S.support (g q) ∧
      ∀ l ∈ K.vertices, ∀ a b, a ≠ b → g l a + g l b = 1 → g q a + g q b = 1 →
        (g l b < g q b → g' l b < f q b) ∧ (g q b < g l b → f q b < g' l b) := by
  have hgq := H.mem_points hq
  have hgK : ∀ i ∈ K.vertices, g i ∈ S.points := fun i hi => H.mem_points (hKR hi)
  have hgK' : ∀ i ∈ K.vertices, g' i ∈ S.points := fun i hi => H'.mem_points hi
  obtain ⟨a, b, hab, hs⟩ : ∃ a b, a ≠ b ∧ S.support (g q) = {a, b} := by
    refine card_eq_two.1 (le_antisymm hcard ?_)
    by_contra h1
    obtain ⟨a, ha⟩ := card_eq_one.1 (show (S.support (g q)).card = 1 by
      have := (nonempty_of_mem_faces hgq.2.2.1).card_pos
      omega)
    obtain ⟨haK, hga⟩ := hS a (mem_vertices_of_mem hgq.2.2.1 (ha ▸ mem_singleton_self a))
    exact hqK (H.injOn hq (hKR haK) ((eq_single_of_support_eq hgq ha).trans hga.symm) ▸ haK)
  have hface : {a, b} ∈ S.faces := hs ▸ hgq.2.2.1
  have hqe : g q a + g q b = 1 := (add_eq_one_iff hgq hab).2 hs.subset
  have hqa : 0 < g q a := (hgq.1 a).lt_of_ne'
    ((ne_zero_iff_mem_support ⟨_, hgq⟩ a).2 (hs ▸ mem_insert_self a _))
  have hqb : 0 < g q b := (hgq.1 b).lt_of_ne'
    ((ne_zero_iff_mem_support ⟨_, hgq⟩ b).2 (hs ▸ by simp))
  obtain ⟨haK, hga⟩ := hS a (mem_vertices_of_mem hface (by simp))
  obtain ⟨hbK, hgb⟩ := hS b (mem_vertices_of_mem hface (by simp))
  obtain ⟨i, hi, him⟩ := exists_max_image
    (K.vertexFinset.filter fun i => g i a + g i b = 1 ∧ g i b < g q b) (fun i => g i b)
    ⟨a, mem_filter.2 ⟨mem_vertexFinset.2 haK, by simp [hga, hab.symm, hqb]⟩⟩
  obtain ⟨j, hj, hjm⟩ := exists_min_image
    (K.vertexFinset.filter fun i => g i a + g i b = 1 ∧ g q b < g i b) (fun i => g i b)
    ⟨b, mem_filter.2 ⟨mem_vertexFinset.2 hbK, by simp [hgb, hab]; linarith⟩⟩
  rw [mem_filter, mem_vertexFinset] at hi hj
  obtain ⟨hiK, hie, hiq⟩ := hi
  obtain ⟨hjK, hje, hjq⟩ := hj
  have hiff : ∀ l ∈ K.vertices, (g' l a + g' l b = 1 ↔ g l a + g l b = 1) := fun l hl => by
    rw [add_eq_one_iff (hgK' l hl) hab, add_eq_one_iff (hgK l hl) hab, hsupp l hl]
  have hside : ∀ l ∈ K.vertices, g l a + g l b = 1 →
      g l b < g q b ∧ g' l b ≤ g' i b ∨ g q b < g l b ∧ g' j b ≤ g' l b := fun l hl hle => by
    rcases lt_trichotomy (g l b) (g q b) with hlq | hlq | hlq
    · refine Or.inl ⟨hlq, ?_⟩
      rcases (him l (mem_filter.2 ⟨mem_vertexFinset.2 hl, hle, hlq⟩)).lt_or_eq with h1 | h1
      · exact (hlt l hl i hiK a b hab hle hie h1).le
      · rw [H.eq_of_apply_eq hab (hKR hl) (hKR hiK) hle hie h1]
    · exact absurd (H.eq_of_apply_eq hab (hKR hl) hq hle hqe hlq ▸ hl) hqK
    · refine Or.inr ⟨hlq, ?_⟩
      rcases (hjm l (mem_filter.2 ⟨mem_vertexFinset.2 hl, hle, hlq⟩)).lt_or_eq with h1 | h1
      · exact (hlt j hjK l hl a b hab hje hle h1).le
      · rw [H.eq_of_apply_eq hab (hKR hjK) (hKR hl) hje hle h1]
  have hij : g' i b < g' j b := hlt i hiK j hjK a b hab hie hje (hiq.trans hjq)
  have hne : i ≠ j := fun e => hij.ne (by rw [e])
  have hie' := (hiff i hiK).2 hie
  have hje' := (hiff j hjK).2 hje
  have hedge : {i, j} ∈ K.faces := (H'.pair_mem_faces_iff hab hface hiK hjK hie' hje' hij).2
    fun l hl hle hl' => by
      rcases hside l hl ((hiff l hl).1 hle) with h1 | h1 <;> linarith [h1.2, hl'.1, hl'.2]
  have hf := (isLinearChart_starEdge hne hqK hedge).trans H'
  set f : ℕ → ℕ → ℝ := fun v => ∑ w ∈ K.vertexFinset, starPosition i j q v w • g' w
  have hfq : ∀ l, f q l = (g' i l + g' j l) / 2 := fun l => by
    simp only [f, starPosition, if_true, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp only [div_mul_eq_mul_div, add_mul, ite_mul, one_mul, zero_mul, ← sum_div,
      sum_add_distrib, sum_ite_eq', mem_vertexFinset.2 hiK, mem_vertexFinset.2 hjK, if_true]
  have hi0 := (hgK' i hiK).1 b
  have hj0 := (hgK' j hjK).1 a
  refine ⟨i, j, hne, hedge, f, _, hf, fun v hv => ?_, ?_, fun l hl c d hcd hle hqe' => ?_⟩
  · have hvq : v ≠ q := fun e => hqK (e ▸ hv)
    simp only [f, starPosition, if_neg hvq, Pi.single_apply, ite_smul, one_smul, zero_smul,
      sum_ite_eq', mem_vertexFinset.2 hv, if_true]
  · have hfS : f q ∈ S.points := hf.mem_points (mem_vertexFinset.1
      (vertexFinset_starEdge hne hqK hedge ▸ mem_insert_self q _))
    rw [hs]
    refine ((add_eq_one_iff hfS hab).1 (by rw [hfq, hfq]; linarith)).antisymm ?_
    refine insert_subset ((ne_zero_iff_mem_support ⟨_, hfS⟩ a).1 ?_)
      (singleton_subset_iff.2 ((ne_zero_iff_mem_support ⟨_, hfS⟩ b).1 ?_))
    · exact (show 0 < f q a by rw [hfq]; linarith).ne'
    · exact (show 0 < f q b by rw [hfq]; linarith).ne'
  · have hsub : {a, b} ⊆ ({c, d} : Finset ℕ) := hs ▸ (add_eq_one_iff hgq hcd).1 hqe'
    have ha := hsub (mem_insert_self a _)
    have hb := hsub (mem_insert_of_mem (mem_singleton_self b))
    rw [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · rcases hside l hl hle with h1 | h1 <;> rw [hfq] <;> constructor <;> intro h2 <;> linarith
    · have hle' := (hiff l hl).2 (by linarith)
      rcases hside l hl (by linarith) with h1 | h1 <;> rw [hfq] <;> constructor <;> intro h2 <;>
        linarith
    · exact absurd rfl hab

/-- A complex is a subdivision of itself. -/
theorem isLinearChart_refl (S : StratifiedComplex L c) :
    IsLinearChart S S (fun v => Pi.single v 1) (Homeomorph.refl _) where
  eval x := (evalAt_unit S x).symm
  labelAt_eq _ := rfl
  orient_pos s t k hs ht _ _ hsupp _ := by
    obtain rfl : s = t := eq_of_subset_of_card_le (fun v hv => by
      obtain ⟨j, rfl⟩ : ∃ j, s.orderEmbOfFin hs j = v :=
        Set.mem_range.1 (by rw [range_orderEmbOfFin]; exact hv)
      by_contra hvt
      simpa using hsupp j _ hvt) (by omega)
    have e : (Matrix.of fun i j => (Pi.single (s.orderEmbOfFin hs i) 1 : ℕ → ℝ)
        (s.orderEmbOfFin ht j)) = 1 := Matrix.ext fun i j => by
      simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [frameDet, e, Matrix.det_one, mul_one]
    exact mul_self_pos.2 (Int.cast_ne_zero.2 (Units.ne_zero _))

/-- The edges of `S` can be cut in the order of a given subdivision `R`: the vertices of `K` are
those of `R` on the edges of `S`, with places in the same order. -/
theorem IsLinearChart.exists_isStarring (H : IsLinearChart R S g h)
    (hg : ∀ v ∈ S.vertices, v ∈ R.vertices ∧ g v = Pi.single v 1) :
    ∃ (K : StratifiedComplex L c) (g' : ℕ → ℕ → ℝ) (h' : K.Space ≃ₜ S.Space),
      Relation.ReflTransGen IsStarring S K ∧ IsLinearChart K S g' h' ∧
      (∀ v ∈ S.vertices, v ∈ K.vertices ∧ g' v = Pi.single v 1) ∧ AreAligned K R S g' g := by
  classical
  have key : ∀ U : Finset ℕ, (∀ i ∈ U, i ∈ R.vertices ∧ (S.support (g i)).card ≤ 2) →
      ∃ (K : StratifiedComplex L c) (g' : ℕ → ℕ → ℝ) (h' : K.Space ≃ₜ S.Space),
        Relation.ReflTransGen IsStarring S K ∧ IsLinearChart K S g' h' ∧
        (∀ v, v ∈ K.vertices ↔ v ∈ S.vertices ∨ v ∈ U) ∧ (∀ v ∈ S.vertices, g' v = Pi.single v 1) ∧
        (∀ i ∈ K.vertices, S.support (g' i) = S.support (g i)) ∧
        ∀ i ∈ K.vertices, ∀ j ∈ K.vertices, ∀ a b, a ≠ b → g i a + g i b = 1 →
          g j a + g j b = 1 → g i b < g j b → g' i b < g' j b := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      exact fun _ => ⟨S, _, _, .refl, isLinearChart_refl S, by simp, fun _ _ => rfl,
        fun i hi => by rw [(hg i hi).2], fun i hi j hj a b _ _ _ hij => by
          rwa [(hg i hi).2, (hg j hj).2] at hij⟩
    | insert q U _ ih =>
      intro hU
      obtain ⟨K, g', h', hSK, H', hK, hS, hsupp, hlt⟩ := ih fun i hi => hU i (mem_insert_of_mem hi)
      by_cases hqK : q ∈ K.vertices
      · exact ⟨K, g', h', hSK, H', fun v => by
          rw [mem_insert, ← or_assoc, or_comm (b := v = q), or_assoc, ← hK]
          exact ⟨Or.inr, fun hv => hv.elim (fun e => e ▸ hqK) id⟩, hS, hsupp, hlt⟩
      obtain ⟨hq, hcard⟩ := hU q (mem_insert_self q U)
      obtain ⟨i, j, hne, hedge, f, e, hf, hfK, hfq, hft⟩ := H.exists_starEdge H'
        (fun v hv => ((hK v).1 hv).elim (fun h => (hg v h).1)
          fun h => (hU v (mem_insert_of_mem h)).1)
        (fun v hv => ⟨(hK v).2 (Or.inl hv), (hg v hv).2⟩) hsupp hlt hq hqK hcard
      have hV : ∀ v, v ∈ (K.starEdge i j q).vertices ↔ v = q ∨ v ∈ K.vertices := fun v => by
        rw [← mem_vertexFinset, vertexFinset_starEdge hne hqK hedge, mem_insert, mem_vertexFinset]
      refine ⟨_, f, e, hSK.tail ⟨i, j, q, hne, hedge, hqK, rfl⟩, hf, fun v => ?_, fun v hv => ?_,
        fun v hv => ?_, fun l hl m hm a b hab hle hme hlm => ?_⟩
      · rw [hV, hK, mem_insert]
        tauto
      · rw [hfK v ((hK v).2 (Or.inl hv)), hS v hv]
      · rcases (hV v).1 hv with rfl | hv
        · exact hfq
        · rw [hfK v hv, hsupp v hv]
      · rcases (hV l).1 hl with rfl | hlK <;> rcases (hV m).1 hm with rfl | hmK
        · exact absurd hlm (lt_irrefl _)
        · rw [hfK m hmK]
          exact (hft m hmK a b hab hme hle).2 hlm
        · rw [hfK l hlK]
          exact (hft l hlK a b hab hle hme).1 hlm
        · rw [hfK l hlK, hfK m hmK]
          exact hlt l hlK m hmK a b hab hle hme hlm
  obtain ⟨K, g', h', hSK, H', hK, hS, hsupp, hlt⟩ := key
    (R.vertexFinset.filter fun i => (S.support (g i)).card ≤ 2) fun i hi => by
      simpa [mem_vertexFinset] using hi
  have hK' : ∀ i, i ∈ K.vertices ↔ i ∈ R.vertices ∧ (S.support (g i)).card ≤ 2 := fun i => by
    rw [hK, mem_filter, mem_vertexFinset, or_iff_right_iff_imp]
    refine fun hi => ⟨(hg i hi).1, (card_le_card (t := {i}) fun l hl => ?_).trans (by simp)⟩
    by_contra hli
    exact (mem_support.1 hl).2 (by rw [(hg i hi).2, Pi.single_eq_of_ne (by simpa using hli)])
  refine ⟨K, g', h', hSK, H', fun v hv => ⟨(hK v).2 (Or.inl hv), hS v hv⟩, hK', hsupp,
    fun i hi j hj a b hab hie hje => ⟨fun hij => ?_, hlt i hi j hj a b hab hie hje⟩⟩
  by_contra hn
  rcases (not_lt.1 hn).lt_or_eq with h1 | h1
  · exact hij.not_gt (hlt j hj i hi a b hab hje hie h1)
  · exact hij.ne (by rw [H.eq_of_apply_eq hab ((hK' j).1 hj).1 ((hK' i).1 hi).1 hje hie h1])

end DefectTQFT.StratifiedComplex

end
