/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Bord.Cofaces
import Canon.Lemmas.DefectTQFT.Bord.LinearSubdivision

/-!
# Linear charts on stratified complexes

A homeomorphism of complexes that is linear on the simplices of the first one and keeps strata
and orientations carries each open simplex into an open simplex.  The points over a simplex of
codimension one in a stratum determine, with one more point, a side in a simplex top in that
stratum.

## Main definitions

* `DefectTQFT.StratifiedComplex.IsLinearChart R P g h`;
* `DefectTQFT.StratifiedComplex.imageSimplex`: the simplex into which an open simplex goes;
* `DefectTQFT.StratifiedComplex.sideDet`: the determinant that tells the sides.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {R P : StratifiedComplex L c}
  {g : ℕ → ℕ → ℝ} {h : R.Space ≃ₜ P.Space}

/-- The homeomorphism `h` is linear on simplices, with the vertices at `g`, and keeps strata and
orientations. -/
structure IsLinearChart (R P : StratifiedComplex L c) (g : ℕ → ℕ → ℝ) (h : R.Space ≃ₜ P.Space) :
    Prop where
  /-- It is linear on simplices. -/
  eval : ∀ x, (h x).1 = evalAt R g x
  /-- It keeps strata. -/
  labelAt_eq : ∀ x, P.labelAt (h x) = R.labelAt x
  /-- It keeps the orientation of strata. -/
  orient_pos : ∀ (s t : Finset ℕ) (k : ℕ) (hs : s.card = k) (ht : t.card = k),
    R.IsTop s → P.IsTop t → (∀ j, ∀ l ∉ t, g (s.orderEmbOfFin hs j) l = 0) →
    frameDet t ht (fun j => g (s.orderEmbOfFin hs j)) ≠ 0 →
    0 < ((R.orient s : ℤ) : ℝ) * ((P.orient t : ℤ) : ℝ) *
      frameDet t ht fun j => g (s.orderEmbOfFin hs j)

/-- The vertices of the simplices at the places `g` of the vertices of `r`. -/
def imageSimplex (P : StratifiedComplex L c) (g : ℕ → ℕ → ℝ) (r : Finset ℕ) : Finset ℕ :=
  r.biUnion fun i => P.support (g i)

namespace IsLinearChart

variable (H : IsLinearChart R P g h)
include H

theorem mem_points {i : ℕ} (hi : i ∈ R.vertices) : g i ∈ P.points := by
  have e := H.eval ⟨_, single_mem_points hi⟩
  rw [evalAt_eq_sum R g _ (singleton_subset_iff.2 (mem_vertexFinset.2 hi)) fun j hj => by
    by_contra hji
    exact (mem_support.1 hj).2 (Pi.single_eq_of_ne (by simpa using hji) _)] at e
  simp only [sum_singleton, Pi.single_eq_same, one_smul] at e
  exact e ▸ (h _).2

theorem apply_eq_zero {r : Finset ℕ} (hr : r ∈ R.faces) {i : ℕ} (hi : i ∈ r) {l : ℕ}
    (hl : l ∉ imageSimplex P g r) : g i l = 0 := by
  by_contra h0
  exact hl (mem_biUnion.2 ⟨i, hi, (P.ne_zero_iff_mem_support
    ⟨_, H.mem_points (mem_vertices_of_mem hr hi)⟩ l).1 h0⟩)

theorem support_apply (x : R.Space) :
    P.support (h x).1 = imageSimplex P g (R.support x.1) := by
  rw [H.eval, evalAt_eq_sum R g x (filter_subset _ _) subset_rfl]
  refine support_sum_smul (fun i hi => (x.2.1 i).lt_of_ne' (mem_support.1 hi).2) fun i hi => ?_
  exact H.mem_points (mem_vertices_of_mem x.2.2.2.1 hi)

theorem label_imageSimplex {r : Finset ℕ} {x : Σ i, L i} (hr : R.label r = some x) :
    P.label (imageSimplex P g r) = some x := by
  obtain ⟨a, ha⟩ := exists_support_eq (P := R) (s := r) (by rw [mem_faces, hr]; rfl)
  have e := H.labelAt_eq a
  rw [labelAt, labelAt, H.support_apply, ha, hr] at e
  exact e

theorem injective_evalAt : Function.Injective (evalAt R g) := fun x y e =>
  h.injective (Subtype.ext ((H.eval x).trans (e.trans (H.eval y).symm)))

theorem eq_zero_of_sum_smul {r : Finset ℕ} (hr : r ∈ R.faces) {a : ℕ → ℝ}
    (ha : ∑ i ∈ r, a i • g i = 0) : ∀ i ∈ r, a i = 0 := by
  have h1 : ∑ i ∈ r, a i = 0 := by
    have e := congrArg (fun z : ℕ → ℝ => ∑ l ∈ P.vertexFinset, z l) ha
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sum_const_zero] at e
    rw [sum_comm] at e
    rw [← e]
    refine sum_congr rfl fun i hi => ?_
    rw [← mul_sum, (H.mem_points (mem_vertices_of_mem hr hi)).2.2.2, mul_one]
  have e := ker_eq_bot_of_injective H.injective_evalAt hr (q := fun i : r => a i)
    (by rw [← h1]; exact sum_coe_sort r a) (by rw [← ha]; exact sum_coe_sort r fun i => a i • g i)
  exact fun i hi => congrFun e ⟨i, hi⟩

theorem linearIndependent {r : Finset ℕ} (hr : r ∈ R.faces) {k : ℕ} (hk : r.card = k) :
    LinearIndependent ℝ fun j => g (r.orderEmbOfFin hk j) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha j
  let a' : ℕ → ℝ := fun i => ∑ j, if r.orderEmbOfFin hk j = i then a j else 0
  have hat : ∀ j, a' (r.orderEmbOfFin hk j) = a j := fun j => by
    simp [a', (r.orderEmbOfFin hk).injective.eq_iff]
  refine (hat j).symm.trans (H.eq_zero_of_sum_smul hr ?_ _ (orderEmbOfFin_mem r hk j))
  rw [← ha]
  conv_lhs => rw [← map_orderEmbOfFin_univ r hk, sum_map]
  exact sum_congr rfl fun j _ => by rw [RelEmbedding.coe_toEmbedding, hat]

theorem card_le_imageSimplex {r : Finset ℕ} (hr : r ∈ R.faces) :
    r.card ≤ (imageSimplex P g r).card :=
  card_le_of_linearIndependent (fun j _ hl => H.apply_eq_zero hr (orderEmbOfFin_mem r rfl j) hl)
    (H.linearIndependent hr rfl)

end IsLinearChart

/-- The determinant, in the coordinates of `T`, of the places of the vertices of `r` followed by
`y`. -/
def sideDet (g : ℕ → ℕ → ℝ) (r T : Finset ℕ) (hT : T.card = r.card + 1) (y : ℕ → ℝ) : ℝ :=
  frameDet T hT (Fin.snoc (fun j => g (r.orderEmbOfFin rfl j)) y)

theorem sideDet_linear {r T : Finset ℕ} (hT : T.card = r.card + 1) (a b : ℝ) (y z : ℕ → ℝ) :
    sideDet g r T hT (a • y + b • z) = a * sideDet g r T hT y + b * sideDet g r T hT z := by
  have key : ∀ w : ℕ → ℝ,
      (Matrix.of fun i j => Fin.snoc (α := fun _ => ℕ → ℝ) (fun j => g (r.orderEmbOfFin rfl j)) w i
        (T.orderEmbOfFin hT j)) =
      (Matrix.of fun i j => Fin.snoc (α := fun _ => ℕ → ℝ) (fun j => g (r.orderEmbOfFin rfl j))
        (0 : ℕ → ℝ) i (T.orderEmbOfFin hT j)).updateRow (Fin.last _)
        (fun j => w (T.orderEmbOfFin hT j)) := fun w => by
    ext i j
    refine i.lastCases ?_ fun i => ?_
    · rw [Matrix.updateRow_self, Matrix.of_apply, Fin.snoc_last]
    · rw [Matrix.updateRow_ne (Fin.castSucc_lt_last i).ne, Matrix.of_apply, Matrix.of_apply,
        Fin.snoc_castSucc, Fin.snoc_castSucc]
  unfold sideDet frameDet
  rw [key (a • y + b • z), key y, key z]
  rw [show (fun j => (a • y + b • z) (T.orderEmbOfFin hT j)) =
      a • (fun j => y (T.orderEmbOfFin hT j)) + b • fun j => z (T.orderEmbOfFin hT j) from rfl,
    Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul]

theorem sideDet_eq_zero {r T : Finset ℕ} (hT : T.card = r.card + 1) {i : ℕ} (hi : i ∈ r) :
    sideDet g r T hT (g i) = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, r.orderEmbOfFin rfl j = i :=
    Set.mem_range.1 (by rw [range_orderEmbOfFin]; exact hi)
  refine Matrix.det_zero_of_row_eq (Fin.castSucc_lt_last j).ne (funext fun l => ?_)
  simp only [Matrix.of_apply, Fin.snoc_castSucc, Fin.snoc_last]

theorem sideDet_sum {ι : Type*} {r T : Finset ℕ} (hT : T.card = r.card + 1) (S : Finset ι)
    (w : ι → ℝ) (y : ι → ℕ → ℝ) :
    sideDet g r T hT (∑ i ∈ S, w i • y i) = ∑ i ∈ S, w i * sideDet g r T hT (y i) := by
  classical
  induction S using Finset.induction with
  | empty => simpa using sideDet_linear (g := g) hT 0 0 0 0
  | @insert a S ha ih =>
    rw [sum_insert ha, sum_insert ha, ← ih]
    simpa using sideDet_linear hT (w a) 1 (y a) (∑ i ∈ S, w i • y i)

namespace IsLinearChart

variable (H : IsLinearChart R P g h) {r T : Finset ℕ} {x : Σ i, L i}
include H

/-- Beside the simplex, a point of `T` off its hyperplane. -/
theorem sideDet_ne_zero (hr : r ∈ R.faces) (hT : T.card = r.card + 1)
    (hsub : imageSimplex P g r ⊆ T) {y : ℕ → ℝ} (hy : ∀ l ∉ T, y l = 0)
    (hind : ∀ a : ℕ → ℝ, y ≠ ∑ i ∈ r, a i • g i) : sideDet g r T hT y ≠ 0 := by
  refine frameDet_ne_zero hT (fun i l hl => ?_) ?_
  · refine i.lastCases ?_ fun j => ?_
    · simpa using hy l hl
    · simpa using H.apply_eq_zero hr (orderEmbOfFin_mem r rfl j) fun h' => hl (hsub h')
  · refine linearIndependent_finSnoc.2 ⟨H.linearIndependent hr rfl, fun hmem => ?_⟩
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hmem
    refine hind (fun i => if h' : i ∈ r then a ((r.orderIsoOfFin rfl).symm ⟨i, h'⟩) else 0) ?_
    rw [← ha, ← sum_coe_sort r, ← (r.orderIsoOfFin rfl).toEquiv.sum_comp]
    refine sum_congr rfl fun j _ => ?_
    simp only [RelIso.coe_fn_toEquiv]
    rw [dif_pos ((r.orderIsoOfFin rfl j)).2, OrderIso.symm_apply_apply, coe_orderIsoOfFin_apply]

/-- The place of the new vertex of a coface is off the hyperplane of the simplex. -/
theorem sideDet_coface_ne_zero (hr : r ∈ R.faces) {a : ℕ} (ha : a ∉ r)
    (hra : insert a r ∈ R.faces) (hT : T.card = r.card + 1)
    (hsub : imageSimplex P g (insert a r) ⊆ T) : sideDet g r T hT (g a) ≠ 0 := by
  refine H.sideDet_ne_zero hr hT (fun l hl => hsub ?_)
    (fun l hl => H.apply_eq_zero hra (mem_insert_self a r) fun h' => hl (hsub h')) fun w hw => ?_
  · rw [imageSimplex, biUnion_insert]; exact mem_union_right _ hl
  · have e := H.eq_zero_of_sum_smul hra (a := Function.update w a (-1)) (by
      rw [sum_insert ha, Function.update_self, sum_congr rfl fun i hi => by
        rw [Function.update_of_ne (fun h' : i = a => ha (h' ▸ hi))], neg_one_smul, ← hw]
      abel) a (mem_insert_self a r)
    simp at e

/-- The sign of a coface against the orientation of the simplex into which it goes. -/
theorem cofaceSign_pos (hr : R.label r = some x) (hrc : r.card + c = x.1) {a : ℕ}
    (ha : R.IsCoface r a) (hT : (imageSimplex P g (insert a r)).card = r.card + 1) :
    0 < ((R.cofaceSign r a : ℤ) : ℝ) *
      ((P.orient (imageSimplex P g (insert a r)) : ℤ) : ℝ) *
      sideDet g r (imageSimplex P g (insert a r)) hT (g a) := by
  obtain ⟨har, hla⟩ := ha
  rw [hr] at hla
  have hra : insert a r ∈ R.faces := mem_faces.2 (by rw [hla]; rfl)
  have hs : (insert a r).card = r.card + 1 := card_insert_of_notMem har
  have hnd : (r.sort (· ≤ ·) ++ [a]).Nodup := by
    simp [List.nodup_append, sort_nodup, har]
  have hls : (r.sort (· ≤ ·) ++ [a]).toFinset = insert a r := by ext; simp
  set T := imageSimplex P g (insert a r)
  have hdet := det_listing hs hnd hls fun (i : Fin (r.card + 1)) v => g v (T.orderEmbOfFin hT i)
  have e1 : (Matrix.of fun i j : Fin (r.card + 1) =>
      g ((r.sort (· ≤ ·) ++ [a]).getD j 0) (T.orderEmbOfFin hT i)).det =
      sideDet g r T hT (g a) := by
    rw [sideDet, frameDet, ← Matrix.det_transpose]
    congr 1
    ext i j
    refine i.lastCases ?_ fun i => ?_
    · simp [length_sort]
    · simp [length_sort, orderEmbOfFin_apply]
  have e2 : (Matrix.of fun i j : Fin (r.card + 1) =>
      g ((insert a r).orderEmbOfFin hs j) (T.orderEmbOfFin hT i)).det =
      frameDet T hT fun j => g ((insert a r).orderEmbOfFin hs j) := by
    rw [frameDet, ← Matrix.det_transpose]
    rfl
  rw [e1, e2] at hdet
  have hTP : P.IsTop T := ⟨x, H.label_imageSimplex hla, by omega⟩
  have hne : sideDet g r T hT (g a) ≠ 0 :=
    H.sideDet_coface_ne_zero (mem_faces.2 (by rw [hr]; rfl)) har hra hT subset_rfl
  have hne' : frameDet T hT (fun j => g ((insert a r).orderEmbOfFin hs j)) ≠ 0 := fun h0 =>
    hne (by rw [hdet, h0, mul_zero])
  have key := H.orient_pos _ T _ hs hT ⟨x, hla, by omega⟩ hTP
    (fun j l hl => H.apply_eq_zero hra (orderEmbOfFin_mem _ hs j) hl) hne'
  rw [cofaceSign, natSign, hls, hdet]
  refine lt_of_lt_of_eq key ?_
  rcases neg_one_pow_eq_or ℤˣ (inversions (r.sort (· ≤ ·) ++ [a])) with e | e <;>
    rw [e] <;> push_cast <;> ring

/-- Two cofaces into one simplex on one side of the hyperplane are equal. -/
theorem coface_eq (hr : r ∈ R.faces) {a a' : ℕ} (ha : a ∉ r) (ha' : a' ∉ r)
    (hra : insert a r ∈ R.faces) (hra' : insert a' r ∈ R.faces) (hT : T.card = r.card + 1)
    (hsub : imageSimplex P g (insert a r) ⊆ T) (hsub' : imageSimplex P g (insert a' r) ⊆ T)
    (hside : 0 < sideDet g r T hT (g a) * sideDet g r T hT (g a')) : a = a' := by
  classical
  by_contra hne
  set q : Fin (r.card + 1) → ℕ → ℝ := Fin.snoc (fun j => g (r.orderEmbOfFin rfl j)) (g a) with hq
  have hD : frameDet T hT q ≠ 0 := H.sideDet_coface_ne_zero hr ha hra hT hsub
  have hqT : ∀ i, ∀ l ∉ T, q i l = 0 := fun i l hl => by
    refine i.lastCases ?_ fun j => ?_
    · simpa [q] using H.apply_eq_zero hra (mem_insert_self a r) fun h' => hl (hsub h')
    · simpa [q] using H.apply_eq_zero hra (mem_insert_of_mem (orderEmbOfFin_mem r rfl j))
        fun h' => hl (hsub h')
  obtain ⟨w, hw⟩ := (Matrix.vecMul_surjective_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hD)))
    fun j => g a' (T.orderEmbOfFin hT j)
  have hga' : g a' = ∑ i, w i • q i := by
    funext l
    by_cases hl : l ∈ T
    · obtain ⟨j, rfl⟩ : ∃ j, T.orderEmbOfFin hT j = l :=
        Set.mem_range.1 (by rw [range_orderEmbOfFin]; exact hl)
      simpa [Matrix.vecMul, dotProduct] using (congrFun hw j).symm
    · simp [H.apply_eq_zero hra' (mem_insert_self a' r) fun h' => hl (hsub' h'), hqT _ l hl]
  set μ : ℕ → ℝ := fun i => ∑ j, if r.orderEmbOfFin rfl j = i then w (Fin.castSucc j) else 0
  have hμ : ∀ j, μ (r.orderEmbOfFin rfl j) = w (Fin.castSucc j) := fun j => by
    simp [μ, (r.orderEmbOfFin rfl).injective.eq_iff]
  set lam := w (Fin.last _)
  have hga : g a' = lam • g a + ∑ i ∈ r, μ i • g i := by
    rw [hga', Fin.sum_univ_castSucc, add_comm]
    simp only [q, Fin.snoc_castSucc, Fin.snoc_last]
    congr 1
    conv_rhs => rw [← map_orderEmbOfFin_univ r rfl, sum_map]
    exact sum_congr rfl fun j _ => by rw [RelEmbedding.coe_toEmbedding, hμ]
  have hlam : 0 < lam := by
    rw [hga, show lam • g a + ∑ i ∈ r, μ i • g i =
        lam • g a + (1 : ℝ) • ∑ i ∈ r, μ i • g i by rw [one_smul],
      sideDet_linear, sideDet_sum, sum_eq_zero fun i hi => by rw [sideDet_eq_zero hT hi, mul_zero],
      mul_zero, add_zero, mul_left_comm] at hside
    exact (mul_pos_iff_of_pos_right (mul_self_pos.2 hD)).1 hside
  have hsum : lam + ∑ i ∈ r, μ i = 1 := by
    have e := congrArg (fun z : ℕ → ℝ => ∑ l ∈ P.vertexFinset, z l) hga
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, sum_add_distrib,
      ← mul_sum] at e
    rw [sum_comm, (H.mem_points (mem_vertices_of_mem hra' (mem_insert_self a' r))).2.2.2,
      (H.mem_points (mem_vertices_of_mem hra (mem_insert_self a r))).2.2.2, mul_one,
      sum_congr rfl fun i hi => by
        rw [← mul_sum, (H.mem_points (mem_vertices_of_mem hr hi)).2.2.2, mul_one]] at e
    exact e.symm
  have hd : (0 : ℝ) < r.card := by exact_mod_cast (nonempty_of_mem_faces hr).card_pos
  set δ : ℝ := (r.card : ℝ)⁻¹ with hδ
  have hδ0 : 0 < δ := inv_pos.2 hd
  set Mμ : ℝ := ∑ i ∈ r, |μ i| with hM
  obtain ⟨τ, hτ0, hτ1, hτμ⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 / 2 ∧ τ * Mμ ≤ δ / 2 := by
    have : 0 ≤ Mμ := sum_nonneg fun i _ => abs_nonneg _
    refine ⟨min (1 / 2) (δ / 2 / (Mμ + 1)), lt_min (by norm_num) (by positivity), min_le_left _ _,
      ?_⟩
    calc _ ≤ δ / 2 / (Mμ + 1) * Mμ := mul_le_mul_of_nonneg_right (min_le_right _ _) this
      _ ≤ _ := by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  let z : ℕ → ℝ := fun i => if i = a then τ * lam else
    if i ∈ r then (1 - τ) * δ + τ * μ i else 0
  let z' : ℕ → ℝ := fun i => if i = a' then τ else if i ∈ r then (1 - τ) * δ else 0
  have hzr : ∀ i ∈ r, z i = (1 - τ) * δ + τ * μ i := fun i hi => by
    simp [z, hi, show i ≠ a from fun e => ha (e ▸ hi)]
  have hzr' : ∀ i ∈ r, z' i = (1 - τ) * δ := fun i hi => by
    simp [z', hi, show i ≠ a' from fun e => ha' (e ▸ hi)]
  have hsum' : ∑ _i ∈ r, (1 - τ) * δ = 1 - τ := by
    rw [sum_const, nsmul_eq_mul, hδ]; field_simp
  have hz : z ∈ R.points := by
    refine mem_points_of_mem_faces hra (fun i => ?_) (fun i hi => ?_) ?_
    · simp only [z]
      split_ifs with h1 h2
      · exact (mul_pos hτ0 hlam).le
      · have h3 := neg_abs_le (μ i)
        have h4 : |μ i| ≤ Mμ := single_le_sum (fun i _ => abs_nonneg (μ i)) h2
        nlinarith
      · exact le_rfl
    · rw [mem_insert, not_or] at hi
      simp [z, hi.1, hi.2]
    · rw [sum_insert ha, sum_congr rfl hzr, sum_add_distrib, hsum', ← mul_sum]
      simp only [z, if_pos rfl]
      linear_combination τ * hsum
  have hz' : z' ∈ R.points := by
    refine mem_points_of_mem_faces hra' (fun i => ?_) (fun i hi => ?_) ?_
    · simp only [z']
      split_ifs
      · exact hτ0.le
      · have : 0 ≤ 1 - τ := by linarith
        positivity
      · exact le_rfl
    · rw [mem_insert, not_or] at hi
      simp [z', hi.1, hi.2]
    · rw [sum_insert ha', sum_congr rfl hzr', hsum']
      simp [z']
  have hsz : ∀ {w : ℕ → ℝ} (hw : w ∈ R.points) {s : Finset ℕ}, (∀ i ∉ s, w i = 0) →
      R.support w ⊆ s := fun {w} _ {s} h' i hi => by_contra fun h'' =>
    (mem_support.1 hi).2 (h' i h'')
  have e : evalAt R g ⟨z, hz⟩ = evalAt R g ⟨z', hz'⟩ := by
    rw [evalAt_eq_sum R g _ (subset_vertexFinset hra) (hsz hz fun i hi => by
        rw [mem_insert, not_or] at hi; simp [z, hi.1, hi.2]),
      evalAt_eq_sum R g _ (subset_vertexFinset hra') (hsz hz' fun i hi => by
        rw [mem_insert, not_or] at hi; simp [z', hi.1, hi.2]),
      sum_insert ha, sum_insert ha']
    have e1 : ∀ i ∈ r, z i • g i = ((1 - τ) * δ) • g i + τ • μ i • g i := fun i hi => by
      rw [hzr i hi, add_smul, mul_smul τ]
    have e2 : ∀ i ∈ r, z' i • g i = ((1 - τ) * δ) • g i := fun i hi => by rw [hzr' i hi]
    rw [sum_congr rfl e1, sum_congr rfl e2, sum_add_distrib, ← smul_sum,
      show (⟨z, hz⟩ : R.Space).1 a = τ * lam from if_pos rfl,
      show (⟨z', hz'⟩ : R.Space).1 a' = τ from if_pos rfl, hga, smul_add, mul_smul τ, ← smul_sum]
    abel
  have e' := congrFun (congrArg Subtype.val (H.injective_evalAt e)) a'
  simp [z, z', Ne.symm hne, ha', hτ0.ne] at e'

end IsLinearChart

end DefectTQFT.StratifiedComplex

end
