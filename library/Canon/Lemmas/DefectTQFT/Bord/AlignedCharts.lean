/-
Two subdivisions that cut the edges in the same way.
-/
import Canon.Lemmas.DefectTQFT.Bord.SubdividedEdges

/-!
# Two subdivisions that cut the edges in the same way

Two linear subdivisions of a complex that cut its edges at the same vertices, in the same order,
have the parts of these edges in common.

## Main definitions

* `DefectTQFT.StratifiedComplex.cutEdges R P g`: the edges of a subdivision along edges of `P`.

## Main results

* `DefectTQFT.StratifiedComplex.AreAligned.cutEdges_eq`: the edges along edges of `P` are the same.
* `DefectTQFT.StratifiedComplex.AreAligned.label_orient_eq`: they have the same labels and
  orientations.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {K R P : StratifiedComplex L c}
  {g g' : ℕ → ℕ → ℝ} {h : R.Space ≃ₜ P.Space} {h' : K.Space ≃ₜ P.Space} {a b u v : ℕ}

/-- The edges of a subdivision along edges of `P`. -/
def cutEdges (R P : StratifiedComplex L c) (g : ℕ → ℕ → ℝ) : Set (Finset ℕ) :=
  {e | e ∈ R.faces ∧ e.card = 2 ∧ (imageSimplex P g e).card = 2}

theorem IsLinearChart.pair_mem_cutEdges_iff (H : IsLinearChart R P g h) (hvu : v ≠ u) :
    {v, u} ∈ cutEdges R P g ↔ {v, u} ∈ R.faces ∧ ∃ a b, a ≠ b ∧ {a, b} ∈ P.faces ∧
      g v a + g v b = 1 ∧ g u a + g u b = 1 := by
  constructor
  · rintro ⟨hf, -, hc⟩
    have hv := H.mem_points (mem_vertices_of_mem hf (mem_insert_self v _))
    have hu := H.mem_points (mem_vertices_of_mem hf (mem_insert_of_mem (mem_singleton_self u)))
    obtain ⟨a, b, hab, e⟩ := card_eq_two.1 hc
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hf
    have hP : {a, b} ∈ P.faces := e ▸ mem_faces.2 (by rw [H.label_imageSimplex hx]; rfl)
    refine ⟨hf, a, b, hab, hP, (add_eq_one_iff hv hab).2 ?_,
      (add_eq_one_iff hu hab).2 ?_⟩ <;> rw [← e]
    exacts [subset_biUnion_of_mem (fun i => P.support (g i)) (by simp),
      subset_biUnion_of_mem (fun i => P.support (g i)) (by simp)]
  · rintro ⟨hf, a, b, hab, hP, hv, hu⟩
    have hv' := H.mem_points (mem_vertices_of_mem hf (mem_insert_self v _))
    have hu' := H.mem_points (mem_vertices_of_mem hf (mem_insert_of_mem (mem_singleton_self u)))
    refine ⟨hf, card_pair hvu, le_antisymm ?_ (card_pair hvu ▸ H.card_le_imageSimplex hf)⟩
    rw [← card_pair hab]
    refine card_le_card (biUnion_subset.2 fun i hi => ?_)
    rcases mem_insert.1 hi with rfl | hi
    · exact (add_eq_one_iff hv' hab).1 hv
    · exact mem_singleton.1 hi ▸ (add_eq_one_iff hu' hab).1 hu

/-- The edges at an old vertex along edges of `P`. -/
theorem IsLinearChart.pair_mem_cutEdges_iff_exists (H : IsLinearChart R P g h)
    (hv : g v = Pi.single v 1) (hvu : v ≠ u) (hf : {v, u} ∈ R.faces) :
    {v, u} ∈ cutEdges R P g ↔ ∃ a, a ≠ v ∧ g u v + g u a = 1 := by
  have hv₁ := mem_vertices_of_mem hf (mem_insert_self v _)
  have hu₁ := mem_vertices_of_mem hf (mem_insert_of_mem (mem_singleton_self u))
  have hu := H.mem_points hu₁
  rw [H.pair_mem_cutEdges_iff hvu]
  constructor
  · rintro ⟨-, a, b, hab, -, h₁, h₂⟩
    rw [hv] at h₁
    rcases eq_or_ne a v with rfl | ha
    · exact ⟨b, hab.symm, h₂⟩
    · rcases eq_or_ne b v with rfl | hb
      · exact ⟨a, ha, (add_comm _ _).trans h₂⟩
      · simp [ha, hb] at h₁
  · rintro ⟨a, hav, h₁⟩
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hf
    have hP : imageSimplex P g {v, u} ∈ P.faces :=
      mem_faces.2 (by rw [H.label_imageSimplex hx]; rfl)
    have hm {i l : ℕ} (hi : i ∈ ({v, u} : Finset ℕ)) (hl : g i l ≠ 0) :
        l ∈ imageSimplex P g {v, u} := by_contra fun h' => hl (H.apply_eq_zero hf hi h')
    refine ⟨hf, v, a, hav.symm, P.isSome_of_subset hP (insert_subset
      (hm (mem_insert_self v _) (by simp [hv])) (singleton_subset_iff.2 (hm (i := u) (by simp)
        fun h0 => hvu (H.injOn hv₁ hu₁ (hv.trans (eq_single_of_apply_eq_one hu ?_).symm)))))
      (insert_nonempty _ _), by simp [hv, hav], h₁⟩
    rw [← h₁, h0, add_zero]

/-- The vertices on an edge of `P` are joined along it. -/
theorem IsLinearChart.mem_of_cutEdges (H : IsLinearChart R P g h) (hab : a ≠ b)
    (hf : {a, b} ∈ P.faces) {s : Set ℕ} (hs : ∀ v u, {v, u} ∈ cutEdges R P g → v ∈ s → u ∈ s)
    (hv : v ∈ R.vertices) (hu : u ∈ R.vertices) (hv' : g v a + g v b = 1) (hu' : g u a + g u b = 1)
    (hvs : v ∈ s) : u ∈ s := by
  classical
  by_contra hus
  let W : Finset ℕ := R.vertexFinset.filter fun l => g l a + g l b = 1
  have hW {l : ℕ} : l ∈ W ↔ l ∈ R.vertices ∧ g l a + g l b = 1 := by
    rw [mem_filter, mem_vertexFinset]
  obtain ⟨⟨i, j⟩, hp, hmin⟩ := exists_min_image ((W ×ˢ W).filter fun p => p.1 ∈ s ∧ p.2 ∉ s)
    (fun p => |g p.1 b - g p.2 b|) ⟨(v, u), by simp [*]⟩
  simp only [mem_filter, mem_product, hW, Prod.forall, and_imp] at hp hmin
  obtain ⟨⟨⟨hi, hi'⟩, hj, hj'⟩, his, hjs⟩ := hp
  have hij : i ≠ j := fun e => hjs (e ▸ his)
  refine hjs (hs i j ((H.pair_mem_cutEdges_iff hij).2 ⟨?_, a, b, hab, hf, hi', hj'⟩) his)
  rcases lt_trichotomy (g i b) (g j b) with h | h | h
  · refine (H.pair_mem_faces_iff hab hf hi hj hi' hj' h).2 fun l hl hl' ⟨h₁, h₂⟩ => ?_
    by_cases hls : l ∈ s
    · have := hmin l j hl hl' hj hj' hls hjs
      rw [abs_of_neg (sub_neg.2 h), abs_of_neg (sub_neg.2 h₂)] at this
      linarith
    · have := hmin i l hi hi' hl hl' his hls
      rw [abs_of_neg (sub_neg.2 h), abs_of_neg (sub_neg.2 h₁)] at this
      linarith
  · exact absurd (H.eq_of_apply_eq hab hi hj hi' hj' h) hij
  · rw [pair_comm]
    refine (H.pair_mem_faces_iff hab hf hj hi hj' hi' h).2 fun l hl hl' ⟨h₁, h₂⟩ => ?_
    by_cases hls : l ∈ s
    · have := hmin l j hl hl' hj hj' hls hjs
      rw [abs_of_pos (sub_pos.2 h), abs_of_pos (sub_pos.2 h₁)] at this
      linarith
    · have := hmin i l hi hi' hl hl' his hls
      rw [abs_of_pos (sub_pos.2 h), abs_of_pos (sub_pos.2 h₂)] at this
      linarith

/-- A simplex with its places in one simplex, in the same order, has the same label and orientation
in two subdivisions. -/
theorem IsLinearChart.label_orient_eq (H : IsLinearChart R P g h) (H' : IsLinearChart K P g' h')
    {s : Finset ℕ} (hs : s ∈ R.faces) (hs' : s ∈ K.faces)
    (e : imageSimplex P g' s = imageSimplex P g s)
    (hd : ∀ (k : ℕ) (hk : s.card = k) (ht : (imageSimplex P g s).card = k),
      0 < frameDet _ ht (fun j => g (s.orderEmbOfFin hk j)) *
        frameDet _ ht fun j => g' (s.orderEmbOfFin hk j)) :
    R.label s = K.label s ∧ R.orient s = K.orient s := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨x', hx'⟩ := Option.isSome_iff_exists.1 hs'
  have hP := H.label_imageSimplex hx
  obtain rfl : x = x' := Option.some_injective _ (hP.symm.trans (e ▸ H'.label_imageSimplex hx'))
  refine ⟨hx.trans hx'.symm, ?_⟩
  by_cases hc : s.card + c = x.1 + 1
  · have ht : (imageSimplex P g s).card = s.card :=
      le_antisymm (by have := P.card_le hP; omega) (H.card_le_imageSimplex hs)
    have hTP : P.IsTop (imageSimplex P g s) := ⟨x, hP, by omega⟩
    have hd := hd _ rfl ht
    have h1 := H.orient_pos s _ _ rfl ht ⟨x, hx, hc⟩ hTP
      (fun j l hl => H.apply_eq_zero hs (orderEmbOfFin_mem s rfl j) hl) (left_ne_zero_of_mul hd.ne')
    have h2 := H'.orient_pos s _ _ rfl ht ⟨x, hx', hc⟩ hTP
      (fun j l hl => H'.apply_eq_zero hs' (orderEmbOfFin_mem s rfl j) (e ▸ hl))
      (right_ne_zero_of_mul hd.ne')
    generalize frameDet _ _ _ = D at hd h1
    generalize frameDet _ _ _ = D' at hd h2
    rcases Int.units_eq_one_or (R.orient s) with e₁ | e₁ <;>
      rcases Int.units_eq_one_or (K.orient s) with e₂ | e₂ <;>
      rcases Int.units_eq_one_or (P.orient (imageSimplex P g s)) with e₃ | e₃ <;>
      simp only [e₁, e₂, e₃, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg]
        at h1 h2 ⊢ <;>
      nlinarith
  · rw [R.orient_eq_one s fun y hy => by rwa [← Option.some_injective _ (hx.symm.trans hy)],
      K.orient_eq_one s fun y hy => by rwa [← Option.some_injective _ (hx'.symm.trans hy)]]

/-- The orientation of two points of an edge. -/
theorem frameDet_pair_mul_pos {t : Finset ℕ} (ht : t.card = 2) (e : t = {a, b})
    {p q : Fin 2 → ℕ → ℝ} (hp : ∀ i, p i a + p i b = 1) (hq : ∀ i, q i a + q i b = 1)
    (h : 0 < (p 1 b - p 0 b) * (q 1 b - q 0 b)) : 0 < frameDet t ht p * frameDet t ht q := by
  refine lt_of_lt_of_eq h ?_
  have h' (i : Fin 2) : t.orderEmbOfFin ht i = a ∨ t.orderEmbOfFin ht i = b := by
    simpa only [e, mem_insert, mem_singleton] using orderEmbOfFin_mem t ht i
  have h₁ := h' 0
  have h₂ := h' 1
  have h₃ : t.orderEmbOfFin ht 0 ≠ t.orderEmbOfFin ht 1 := by simp
  have hp' (i) : p i a = 1 - p i b := by linarith [hp i]
  have hq' (i) : q i a = 1 - q i b := by linarith [hq i]
  simp only [frameDet, Matrix.det_fin_two, Matrix.of_apply]
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> simp only [h₁, h₂, hp', hq'] at h₃ ⊢
  · exact absurd rfl h₃
  · ring
  · ring
  · exact absurd rfl h₃

namespace AreAligned

variable (A : AreAligned K R P g' g) (H : IsLinearChart R P g h) (H' : IsLinearChart K P g' h')
include A H

theorem mem_vertices (hab : a ≠ b) (hv : v ∈ R.vertices) (h : g v a + g v b = 1) : v ∈ K.vertices :=
  (A.mem_iff v).2 ⟨hv, (card_le_card ((add_eq_one_iff (H.mem_points hv) hab).1 h)).trans
    (card_pair hab).le⟩

include H'

theorem mem_edge_iff (hab : a ≠ b) (hv : v ∈ K.vertices) :
    g' v a + g' v b = 1 ↔ g v a + g v b = 1 := by
  rw [add_eq_one_iff (H'.mem_points hv) hab, A.support_eq v hv,
    add_eq_one_iff (H.mem_points ((A.mem_iff v).1 hv).1) hab]

/-- Two vertices on an edge are joined in both subdivisions or in none. -/
theorem pair_mem_faces_iff (hab : a ≠ b) (hf : {a, b} ∈ P.faces) (hv : v ∈ K.vertices)
    (hu : u ∈ K.vertices) (hv' : g v a + g v b = 1) (hu' : g u a + g u b = 1) :
    {v, u} ∈ K.faces ↔ {v, u} ∈ R.faces := by
  wlog hvu : g v b < g u b generalizing v u
  · obtain hvu | hvu := (not_lt.1 hvu).eq_or_lt
    · obtain rfl := H.eq_of_apply_eq hab ((A.mem_iff u).1 hu).1 ((A.mem_iff v).1 hv).1 hu' hv' hvu
      rw [pair_eq_singleton]
      exact iff_of_true hu ((A.mem_iff u).1 hu).1
    · rw [pair_comm]
      exact this hu hv hu' hv' hvu
  rw [H.pair_mem_faces_iff hab hf ((A.mem_iff v).1 hv).1 ((A.mem_iff u).1 hu).1 hv' hu' hvu,
    H'.pair_mem_faces_iff hab hf hv hu ((A.mem_edge_iff H H' hab hv).2 hv')
      ((A.mem_edge_iff H H' hab hu).2 hu') ((A.lt_iff v hv u hu a b hab hv' hu').2 hvu)]
  refine ⟨fun h l hl hl' => ?_, fun h l hl hl' => ?_⟩
  · have hK := A.mem_vertices H hab hl hl'
    rw [← A.lt_iff v hv l hK a b hab hv' hl', ← A.lt_iff l hK u hu a b hab hl' hu']
    exact h l hK ((A.mem_edge_iff H H' hab hK).2 hl')
  · have hR := (A.mem_edge_iff H H' hab hl).1 hl'
    rw [A.lt_iff v hv l hl a b hab hv' hR, A.lt_iff l hl u hu a b hab hR hu']
    exact h l ((A.mem_iff l).1 hl).1 hR

/-- The edges along edges of `P` are the same. -/
theorem cutEdges_eq : cutEdges K P g' = cutEdges R P g := by
  ext e
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> obtain ⟨v, u, hvu, rfl⟩ := card_eq_two.1 h.2.1
  · rw [H.pair_mem_cutEdges_iff hvu]
    obtain ⟨hf, a, b, hab, hP, hv, hu⟩ := (H'.pair_mem_cutEdges_iff hvu).1 h
    have hv' := mem_vertices_of_mem hf (mem_insert_self v _)
    have hu' := mem_vertices_of_mem hf (mem_insert_of_mem (mem_singleton_self u))
    have hv := (A.mem_edge_iff H H' hab hv').1 hv
    have hu := (A.mem_edge_iff H H' hab hu').1 hu
    exact ⟨(A.pair_mem_faces_iff H H' hab hP hv' hu' hv hu).1 hf, a, b, hab, hP, hv, hu⟩
  · rw [H'.pair_mem_cutEdges_iff hvu]
    obtain ⟨hf, a, b, hab, hP, hv, hu⟩ := (H.pair_mem_cutEdges_iff hvu).1 h
    have hv' := A.mem_vertices H hab (mem_vertices_of_mem hf (mem_insert_self v _)) hv
    have hu' := A.mem_vertices H hab
      (mem_vertices_of_mem hf (mem_insert_of_mem (mem_singleton_self u))) hu
    exact ⟨(A.pair_mem_faces_iff H H' hab hP hv' hu' hv hu).2 hf, a, b, hab, hP,
      (A.mem_edge_iff H H' hab hv').2 hv, (A.mem_edge_iff H H' hab hu').2 hu⟩

/-- The edges along edges of `P` have the same labels and orientations. -/
theorem label_orient_eq {e : Finset ℕ} (he : e ∈ cutEdges R P g) :
    R.label e = K.label e ∧ R.orient e = K.orient e := by
  have he' := (A.cutEdges_eq H H').symm ▸ he
  refine H.label_orient_eq H' he.1 he'.1 (biUnion_congr rfl fun i hi =>
    A.support_eq i (mem_vertices_of_mem he'.1 hi)) fun k hk ht => ?_
  obtain rfl : k = 2 := hk.symm.trans he.2.1
  obtain ⟨v, u, hvu, rfl⟩ := card_eq_two.1 hk
  obtain ⟨-, a, b, hab, hP, hv, hu⟩ := (H.pair_mem_cutEdges_iff hvu).1 he
  have hm (i : Fin 2) := orderEmbOfFin_mem _ hk i
  have hR (i : Fin 2) := mem_vertices_of_mem he.1 (hm i)
  have hK (i : Fin 2) := mem_vertices_of_mem he'.1 (hm i)
  have hg (i : Fin 2) : g (({v, u} : Finset ℕ).orderEmbOfFin hk i) a +
      g (({v, u} : Finset ℕ).orderEmbOfFin hk i) b = 1 := by
    rcases mem_insert.1 (hm i) with e | e
    · rwa [e]
    · rwa [mem_singleton.1 e]
  refine frameDet_pair_mul_pos ht (a := a) (b := b) (eq_of_subset_of_card_le
    (biUnion_subset.2 fun i hi => ?_) ((card_pair hab).trans ht.symm).le) hg
    (fun i => (A.mem_edge_iff H H' hab (hK i)).2 (hg i)) ?_
  · refine (add_eq_one_iff (H.mem_points (mem_vertices_of_mem he.1 hi)) hab).1 ?_
    rcases mem_insert.1 hi with rfl | e
    · exact hv
    · rwa [mem_singleton.1 e]
  · have h₁ := A.lt_iff _ (hK 0) _ (hK 1) a b hab (hg 0) (hg 1)
    have h₂ := A.lt_iff _ (hK 1) _ (hK 0) a b hab (hg 1) (hg 0)
    rcases lt_trichotomy (g (({v, u} : Finset ℕ).orderEmbOfFin hk 0) b)
      (g (({v, u} : Finset ℕ).orderEmbOfFin hk 1) b) with h | h | h
    · exact mul_pos (sub_pos.2 h) (sub_pos.2 (h₁.2 h))
    · simpa using H.eq_of_apply_eq hab (hR 0) (hR 1) (hg 0) (hg 1) h
    · exact mul_pos_of_neg_of_neg (sub_neg.2 h) (sub_neg.2 (h₂.2 h))

/-- The vertices on edges of `P` have the same labels and orientations. -/
theorem label_orient_singleton (hv : v ∈ K.vertices) :
    R.label {v} = K.label {v} ∧ R.orient {v} = K.orient {v} := by
  have hR := ((A.mem_iff v).1 hv).1
  refine H.label_orient_eq H' hR hv (by simp [imageSimplex, A.support_eq v hv]) fun k hk ht => ?_
  obtain rfl : k = 1 := hk.symm.trans (card_singleton v)
  obtain ⟨a, ha⟩ := card_eq_one.1 ht
  have hm : imageSimplex P g {v} = P.support (g v) := by simp [imageSimplex]
  have ho (i : Fin 1) : ({v} : Finset ℕ).orderEmbOfFin hk i = v := by simp
  have ho' : (imageSimplex P g {v}).orderEmbOfFin ht 0 = a := by simp [ha]
  simp only [frameDet, Matrix.det_fin_one, Matrix.of_apply, ho, ho']
  rw [eq_single_of_support_eq (H.mem_points hR) (hm ▸ ha),
    eq_single_of_support_eq (H'.mem_points hv) (A.support_eq v hv ▸ hm ▸ ha)]
  simp

end AreAligned

end DefectTQFT.StratifiedComplex

end
