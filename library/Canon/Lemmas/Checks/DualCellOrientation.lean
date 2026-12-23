/-
The signs of boundary simplices and of dual cells as signs of determinants.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.CycleSigns
import Canon.Lemmas.PL.SimplexSign
import Mathlib.LinearAlgebra.AffineSpace.Centroid

/-!
# Orientations of boundary simplices and dual cells by determinants

The orientation of the boundary of a simplex and that of the dual cells of an ordered triangulation
are defined by signs of permutations.  For a simplex in a real vector space they are read here from
determinants: a vector that leaves the simplex through a facet, followed by the edges of the facet
at its first vertex, has the sign of the boundary orientation; and the vectors between the
barycentres of a flag, followed by the edges of the least simplex of the flag, have the sign of the
dual cell.

## Main results

* `det_outward_facet`, `simplexBoundaryOrientation_mul_det_pos`: the boundary with the outward
  normal first.
* `det_barycentres_simplex`, `dualOrientation_mul_det_pos`: the dual cell followed by the simplex.
-/

open Function Module Finset
open DefectTQFT PL

noncomputable section

namespace Checks.DualCellOrientation

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A permutation of numbers has as sign the parity of the inversions of its values. -/
theorem neg_one_pow_inversions_perm {m : ℕ} (π : Equiv.Perm (Fin m)) :
    (-1 : ℤˣ) ^ inversions (List.ofFn π) = Equiv.Perm.sign π := by
  rw [← neg_one_pow_inversions_ofFn (Fin.valOrderEmb m) π, ← inversions_map_val, List.map_ofFn]
  rfl

/-- A vector of the span of the others may be added to the first vector of a determinant. -/
theorem det_cons_add {m : ℕ} (b : Basis (Fin (m + 1)) ℝ E) (x : E) {y : E} {e : Fin m → E}
    (hy : y ∈ Submodule.span ℝ (Set.range e)) :
    b.det (Fin.cons (x + y) e : Fin (m + 1) → E) = b.det (Fin.cons x e : Fin (m + 1) → E) := by
  have h := b.det.toMultilinearMap.cons_add e x y
  have h0 : b.det (Fin.cons y e : Fin (m + 1) → E) = 0 :=
    AlternatingMap.map_linearDependent _ _ fun h => (linearIndependent_finCons.1 h).2 hy
  simp only [AlternatingMap.coe_multilinearMap] at h
  rw [h, h0, add_zero]

/-- The first vector may be added to the others. -/
theorem det_cons_add_others {m : ℕ} (b : Basis (Fin (m + 1)) ℝ E) (x : E) (e : Fin m → E) :
    b.det (Fin.cons x fun a => e a + x : Fin (m + 1) → E) =
      b.det (Fin.cons x e : Fin (m + 1) → E) := by
  rw [Basis.det_apply, Basis.det_apply, ← Matrix.det_transpose,
    ← Matrix.det_transpose (b.toMatrix _)]
  refine Matrix.det_eq_of_forall_row_eq_smul_add_const (Fin.cons 0 fun _ => 1) 0 rfl
    fun i j => ?_
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [Basis.toMatrix_apply]

/-- The members of a listing are its values. -/
theorem toFinset_ofFn_eq {α : Type*} [DecidableEq α] {k : ℕ} (g : Fin k → α) :
    (List.ofFn g).toFinset = univ.image g := by
  ext x
  rw [List.mem_toFinset, List.mem_ofFn, mem_image]
  exact ⟨fun ⟨a, h⟩ => ⟨a, mem_univ a, h⟩, fun ⟨a, _, h⟩ => ⟨a, h⟩⟩

/-- The number of values less than `i` of a listing of the other numbers. -/
theorem countP_lt_omitted {n : ℕ} {i : Fin (n + 2)} {f : Fin (n + 1) → Fin (n + 2)}
    (hf : Injective f) (hi : ∀ a, f a ≠ i) :
    (List.ofFn f).countP (fun j => decide (j < i)) = i := by
  have hnd : (List.ofFn f).Nodup := List.nodup_ofFn.2 hf
  have himg : univ.image f = {i}ᶜ := by
    refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨a, -, rfl⟩ := mem_image.1 hx
      simpa using hi a
    · rw [card_image_of_injective _ hf]
      simp [card_compl]
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _),
    List.toFinset_filter, toFinset_ofFn_eq, himg]
  rw [show ({i}ᶜ : Finset (Fin (n + 2))).filter (fun x => decide (x < i) = true) = Finset.Iio i by
    ext x
    simp only [mem_filter, mem_compl, mem_singleton, decide_eq_true_eq, mem_Iio,
      and_iff_right_iff_imp]
    exact fun h => h.ne]
  simp

/-- **The outward normal first.**  For a simplex with the vertices `p`, a vector from the vertex `i`
to a point `q` of the plane of the opposite facet, followed by the edges of the facet at its first
vertex, has a determinant that compares with that of the simplex by the boundary orientation. -/
theorem det_outward_facet {n : ℕ} (b : Basis (Fin (n + 1)) ℝ E) (p : Fin (n + 2) → E)
    {i : Fin (n + 2)} {f : Fin (n + 1) → Fin (n + 2)} (hf : Injective f) (hi : ∀ a, f a ≠ i)
    {q : E} (hq : q ∈ affineSpan ℝ (Set.range (p ∘ f))) :
    b.det (Fin.cons (q - p i) fun a : Fin n => p (f a.succ) - p (f 0) : Fin (n + 1) → E) =
      simplexBoundaryOrientation n 1 (List.ofFn f) • b.det (simplexFrame p) := by
  have hspan : q - p (f 0) ∈
      Submodule.span ℝ (Set.range fun a : Fin n => p (f a.succ) - p (f 0)) := by
    have h := AffineSubspace.vsub_mem_direction hq (mem_affineSpan ℝ ⟨0, rfl⟩)
    rw [direction_affineSpan, vectorSpan_range_eq_span_range_vsub_right ℝ (p ∘ f) 0] at h
    refine Submodule.span_le.2 ?_ h
    rintro _ ⟨a, rfl⟩
    refine Fin.cases ?_ (fun a => ?_) a
    · simp
    · exact Submodule.subset_span ⟨a, rfl⟩
  have hbij : Bijective (Fin.cons i f : Fin (n + 2) → Fin (n + 2)) :=
    Finite.injective_iff_bijective.1 (Fin.cons_injective_iff.2
      ⟨fun ⟨a, ha⟩ => hi a ha, hf⟩)
  have hframe : (Fin.cons (p (f 0) - p i) fun a : Fin n =>
      p (f a.succ) - p (f 0) + (p (f 0) - p i) : Fin (n + 1) → E) =
      simplexFrame (p ∘ Equiv.ofBijective _ hbij) := by
    funext a
    refine Fin.cases ?_ (fun a => ?_) a <;> simp [simplexFrame]
  have hsign : Equiv.Perm.sign (Equiv.ofBijective _ hbij) =
      simplexBoundaryOrientation n 1 (List.ofFn f) := by
    have homit : univ \ (List.ofFn f).toFinset = {i} := by
      have hi' : ∀ x, x ∉ Set.range f ↔ x = i := fun x => ⟨fun h => by
        obtain ⟨a, ha⟩ := hbij.2 x
        refine Fin.cases (fun ha => ?_) (fun a ha => ?_) a ha
        · exact ha.symm
        · exact absurd ⟨a, ha⟩ h, fun h ⟨a, ha⟩ => hi a (ha.trans h)⟩
      ext x
      rw [toFinset_ofFn_eq, mem_sdiff, mem_singleton, ← hi' x]
      simp
    rw [← neg_one_pow_inversions_perm, simplexBoundaryOrientation, homit, sum_singleton, one_mul,
      Equiv.coe_ofBijective, List.ofFn_succ, inversions]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [countP_lt_omitted hf hi]
  rw [show q - p i = p (f 0) - p i + (q - p (f 0)) by abel, det_cons_add b _ hspan,
    ← det_cons_add_others, hframe, det_simplexFrame_comp_perm, hsign]

/-- The boundary orientation of a simplex with the vertices `p` and the sign `ε`: a vector from the
vertex `i` to the opposite facet, followed by the edges of the facet at its first vertex, is
positive exactly when the facet is listed with the sign `1`. -/
theorem simplexBoundaryOrientation_mul_det_pos {n : ℕ} (b : Basis (Fin (n + 1)) ℝ E)
    (p : Fin (n + 2) → E) {i : Fin (n + 2)} {f : Fin (n + 1) → Fin (n + 2)} (hf : Injective f)
    (hi : ∀ a, f a ≠ i) {q : E} (hq : q ∈ affineSpan ℝ (Set.range (p ∘ f))) {ε : ℤˣ}
    (hε : 0 < ε • b.det (simplexFrame p)) :
    0 < simplexBoundaryOrientation n ε (List.ofFn f) •
      b.det (Fin.cons (q - p i) fun a : Fin n => p (f a.succ) - p (f 0) : Fin (n + 1) → E) := by
  have hmul : simplexBoundaryOrientation n ε (List.ofFn f) =
      simplexBoundaryOrientation n 1 (List.ofFn f) * ε := by
    rw [simplexBoundaryOrientation, simplexBoundaryOrientation, one_mul, mul_comm]
  rwa [det_outward_facet b p hf hi hq, hmul, smul_smul, mul_right_comm, Int.units_mul_self, one_mul]

/-- Exchanging two blocks of a listing changes the parity of the inversions by the product of their
lengths. -/
theorem neg_one_pow_inversions_append {V : Type*} [LinearOrder V] {x : V} {w₁ w₂ : List V}
    (h : (w₁ ++ w₂).Nodup) :
    (-1 : ℤˣ) ^ inversions (x :: (w₂ ++ w₁)) =
      (-1) ^ (w₁.length * w₂.length) * (-1) ^ inversions (x :: (w₁ ++ w₂)) := by
  obtain ⟨h₁, h₂, hd⟩ := List.nodup_append'.1 h
  have hcount : ((w₁.toFinset ×ˢ w₂.toFinset).filter fun p => p.2 < p.1).card +
      ((w₂.toFinset ×ˢ w₁.toFinset).filter fun p => p.2 < p.1).card = w₁.length * w₂.length := by
    rw [← List.toFinset_card_of_nodup h₁, ← List.toFinset_card_of_nodup h₂, ← card_product,
      ← card_filter_add_card_filter_not (s := w₁.toFinset ×ˢ w₂.toFinset) fun p => p.2 < p.1]
    congr 1
    refine card_bij (fun p _ => p.swap) (fun p hp => ?_) (fun p _ q _ e => Prod.swap_injective e)
      fun p hp => ?_
    · obtain ⟨hp, hlt⟩ := mem_filter.1 hp
      obtain ⟨ha, hb⟩ := mem_product.1 hp
      exact mem_filter.2 ⟨mem_product.2 ⟨hb, ha⟩, not_lt.2 hlt.le⟩
    · obtain ⟨hp, hlt⟩ := mem_filter.1 hp
      obtain ⟨ha, hb⟩ := mem_product.1 hp
      refine ⟨p.swap, mem_filter.2 ⟨mem_product.2 ⟨hb, ha⟩, ?_⟩, Prod.swap_swap p⟩
      refine lt_of_le_of_ne (not_lt.1 hlt) fun e => ?_
      exact hd (List.mem_toFinset.1 ha) ((show p.1 = p.2 from e) ▸ List.mem_toFinset.1 hb)
  rw [inversions, inversions, inversions_append h₂ h₁, inversions_append h₁ h₂,
    List.countP_append, List.countP_append, ← hcount]
  simp only [pow_add]
  generalize (-1 : ℤˣ) ^ ((w₁.toFinset ×ˢ w₂.toFinset).filter fun p => p.2 < p.1).card = A
  generalize (-1 : ℤˣ) ^ ((w₂.toFinset ×ˢ w₁.toFinset).filter fun p => p.2 < p.1).card = B
  rcases Int.units_eq_one_or A with rfl | rfl <;>
    simp only [one_mul, mul_one, neg_mul, mul_neg, neg_neg] <;> ac_rfl

/-- Vectors `x a` that are a positive multiple of `e a` up to the earlier `e a'` and the vectors `y`
have, followed by `y`, a positive multiple of the determinant of `e` and `y`. -/
theorem exists_det_append_eq {k j : ℕ} (b : Basis (Fin (k + j)) ℝ E) (x e : Fin k → E)
    (y : Fin j → E) (L : Matrix (Fin k) (Fin k) ℝ) (X : Matrix (Fin j) (Fin k) ℝ)
    (hL : ∀ a' a, a < a' → L a' a = 0) (hpos : ∀ a, 0 < L a a)
    (hx : ∀ a, x a = ∑ a', L a' a • e a' + ∑ r, X r a • y r) :
    ∃ c : ℝ, 0 < c ∧ b.det (Fin.append x y) = c * b.det (Fin.append e y) := by
  refine ⟨∏ a, L a a, prod_pos fun a _ => hpos a, ?_⟩
  have hmat : (b.toMatrix (Fin.append x y)).submatrix finSumFinEquiv finSumFinEquiv =
      (b.toMatrix (Fin.append e y)).submatrix finSumFinEquiv finSumFinEquiv *
        Matrix.fromBlocks L 0 X 1 := by
    ext i a
    rcases a with a | r
    · simp [Matrix.mul_apply, Basis.toMatrix_apply, hx, mul_comm]
    · simp [Matrix.mul_apply, Basis.toMatrix_apply, Matrix.one_apply]
  have hdet : L.det = ∏ a, L a a := Matrix.det_of_isUpperTriangular fun a' a h => hL a' a h
  have h := congrArg Matrix.det hmat
  rw [Matrix.det_mul, Matrix.det_submatrix_equiv_self, Matrix.det_submatrix_equiv_self,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one, hdet] at h
  rw [Basis.det_apply, Basis.det_apply, h, mul_comm]

/-- The barycentre of some vertices, seen from a point. -/
theorem centroid_sub {V : Type*} {t : Finset V} (p : V → E) (ht : t.card ≠ 0) (o : E) :
    t.centroid ℝ p - o = (t.card : ℝ)⁻¹ • ∑ i ∈ t, (p i - o) := by
  rw [centroid_def, t.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ p
    (t.sum_centroidWeights_eq_one_of_card_ne_zero ℝ ht) o, weightedVSubOfPoint_apply, smul_sum]
  simp

/-- The vertices gained along a flag that gains one vertex at each step. -/
theorem flagList_ofFn {V : Type*} [LinearOrder V] : ∀ {k : ℕ} {s : Fin (k + 1) → Finset V}
    {v : Fin k → V}, (∀ a : Fin k, s a.succ \ s a.castSucc = {v a}) →
      flagList (s 0) (List.ofFn fun a : Fin k => s a.succ) = List.ofFn v
  | 0, _, _, _ => by simp [flagList]
  | k + 1, s, v, h => by
    rw [List.ofFn_succ, List.ofFn_succ, flagList]
    have h0 := h 0
    have hs := flagList_ofFn (s := fun a => s a.succ) (v := fun a => v a.succ) fun a => by
      simpa using h a.succ
    rw [show s (Fin.succ 0) \ s 0 = {v 0} from h0, sort_singleton, hs]
    rfl

/-- The increasing listing of a finite set. -/
theorem sort_eq_ofFn {V : Type*} [LinearOrder V] (t : Finset V) {m : ℕ} (h : t.card = m) :
    t.sort (· ≤ ·) = List.ofFn (t.orderEmbOfFin h) := by
  refine List.ext_getElem (by simp [h]) fun i h₁ h₂ => ?_
  rw [List.getElem_ofFn]
  rfl

/-- **The dual cell followed by the simplex.**  Let `s 0 ⊂ s 1 ⊂ … ⊂ s k` be a flag of faces of a
simplex with the vertices `p` that gains one vertex at each step up to all of them.  The vectors
from the barycentre of `s 0` to those of the other members, followed by the edges of `s 0` at its
first vertex, have a determinant that compares with that of the simplex by the sign of the dual
cell. -/
theorem det_barycentres_simplex {k j : ℕ} (b : Basis (Fin (k + j)) ℝ E)
    (p : Fin (k + j + 1) → E) {s : Fin (k + 1) → Finset (Fin (k + j + 1))} (hs : Monotone s)
    (h0 : (s 0).card = j + 1) (hcard : ∀ a : Fin k, (s a.succ).card = (s a.castSucc).card + 1) :
    ∃ c : ℝ, 0 < c ∧
      b.det (Fin.append (fun a : Fin k => (s a.succ).centroid ℝ p - (s 0).centroid ℝ p)
        fun r : Fin j => p ((s 0).orderEmbOfFin h0 r.succ) - p ((s 0).orderEmbOfFin h0 0)) =
        c * (dualOrientation (fun _ => 1) (List.ofFn s) • b.det (simplexFrame p)) := by
  set u := (s 0).orderEmbOfFin h0 with hu
  have hgain : ∀ a : Fin k, ∃ x, s a.succ \ s a.castSucc = {x} := fun a => by
    refine card_eq_one.1 ?_
    rw [card_sdiff_of_subset (hs a.castSucc_le_succ), hcard, Nat.add_sub_cancel_left]
  choose v hv using hgain
  have hmem : ∀ a, v a ∈ s a.succ ∧ v a ∉ s a.castSucc := fun a =>
    mem_sdiff.1 (hv a ▸ mem_singleton_self _)
  have hvu : ∀ a r, v a ≠ u r := fun a r e =>
    (hmem a).2 (hs (Fin.zero_le _) (e ▸ orderEmbOfFin_mem _ _ r))
  have hvi : Injective v := by
    refine Injective.of_lt_imp_ne fun a a' h e => (hmem a').2 ?_
    exact hs (show a.succ ≤ a'.castSucc from h) (e ▸ (hmem a).1)
  have hinj : Injective (Fin.cons (u 0) (Fin.append v fun r : Fin j => u r.succ) :
      Fin (k + j + 1) → Fin (k + j + 1)) := by
    refine Fin.cons_injective_iff.2 ⟨?_, Fin.append_injective_iff.2
      ⟨hvi, u.injective.comp (Fin.succ_injective j), fun a r => hvu a r.succ⟩⟩
    rintro ⟨i, hi⟩
    refine Fin.addCases (fun a h => ?_) (fun r h => ?_) i hi
    · exact hvu a 0 (by simpa using h)
    · simp at h
  -- the determinant of the edges at the first vertex of `s 0`
  have hframe : (Fin.append (fun a : Fin k => p (v a) - p (u 0))
      fun r : Fin j => p (u r.succ) - p (u 0)) =
      simplexFrame (p ∘ Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj)) := by
    funext i
    refine Fin.addCases (fun a => ?_) (fun r => ?_) i <;> simp [simplexFrame]
  have hsign : Equiv.Perm.sign (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj)) =
      dualOrientation (fun _ => 1) (List.ofFn s) := by
    rw [← neg_one_pow_inversions_perm, Equiv.coe_ofBijective, List.ofFn_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [List.ofFn_fin_append, neg_one_pow_inversions_append]
    · rw [dualOrientation, List.ofFn_succ, flagSign, flagList, flagList_ofFn hv, sdiff_empty,
        sort_eq_ofFn (s 0) h0, listingSign, List.ofFn_succ (f := (s 0).orderEmbOfFin h0)]
      simp [h0, hu]
    · rw [← List.ofFn_fin_append, List.nodup_ofFn]
      exact Fin.append_injective_iff.2 ⟨u.injective.comp (Fin.succ_injective j), hvi,
        fun r a => (hvu a r.succ).symm⟩
  -- the barycentres seen from the first vertex of `s 0`
  have hsum : ∀ a : Fin (k + 1), ∑ i ∈ s a, (p i - p (u 0)) =
      ∑ a' : Fin k, (if a'.castSucc < a then p (v a') - p (u 0) else 0) +
        ∑ r : Fin j, (p (u r.succ) - p (u 0)) := by
    intro a
    induction a using Fin.induction with
    | zero =>
      rw [← map_orderEmbOfFin_univ (s 0) h0, sum_map, Fin.sum_univ_succ]
      simp [hu]
    | succ a ih =>
      have hins : s a.succ = insert (v a) (s a.castSucc) := by
        rw [insert_eq, ← hv a, sdiff_union_of_subset (hs a.castSucc_le_succ)]
      rw [hins, sum_insert (hmem a).2, ih, ← add_assoc]
      congr 1
      have hite : ∀ a' : Fin k, (if a'.castSucc < a.succ then p (v a') - p (u 0) else 0) =
          (if a' = a then p (v a') - p (u 0) else 0) +
            if a'.castSucc < a.castSucc then p (v a') - p (u 0) else 0 := fun a' => by
        rcases lt_trichotomy a' a with h | h | h
        · simp [h.ne, h, Fin.castSucc_lt_succ_iff, h.le]
        · simp [h]
        · simp [h.ne', Fin.castSucc_lt_succ_iff, not_le.2 h, h.le]
      rw [sum_congr rfl fun a' _ => hite a', sum_add_distrib, sum_ite_eq', if_pos (mem_univ a)]
  have hne : ∀ a, (s a).card ≠ 0 := fun a => by
    have := card_le_card (hs (Fin.zero_le a))
    omega
  have hx : ∀ a : Fin k, (s a.succ).centroid ℝ p - (s 0).centroid ℝ p =
      ∑ a' : Fin k, (if a' ≤ a then ((s a.succ).card : ℝ)⁻¹ else 0) • (p (v a') - p (u 0)) +
        ∑ r : Fin j, (((s a.succ).card : ℝ)⁻¹ - ((s 0).card : ℝ)⁻¹) •
          (p (u r.succ) - p (u 0)) := by
    intro a
    rw [← sub_sub_sub_cancel_right _ _ (p (u 0)), centroid_sub p (hne _), centroid_sub p (hne _),
      hsum, hsum]
    have h1 : ∑ a' : Fin k, (if a' ≤ a then ((s a.succ).card : ℝ)⁻¹ else 0) •
        (p (v a') - p (u 0)) = ((s a.succ).card : ℝ)⁻¹ •
          ∑ a' : Fin k, if a'.castSucc < a.succ then p (v a') - p (u 0) else 0 := by
      rw [smul_sum]
      refine sum_congr rfl fun a' _ => ?_
      by_cases h : a' ≤ a <;> simp [h, Fin.castSucc_lt_succ_iff]
    rw [h1, ← smul_sum, sum_eq_zero (f := fun a' : Fin k =>
      if a'.castSucc < 0 then p (v a') - p (u 0) else 0) fun a' _ => if_neg (Fin.not_lt_zero _)]
    module
  obtain ⟨c, hc, h⟩ := exists_det_append_eq b _ _ _ _ _
    (fun a' a h => if_neg (not_le.2 h)) (fun a => by
      rw [if_pos le_rfl]
      exact inv_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero (hne _)))) hx
  refine ⟨c, hc, h.trans ?_⟩
  rw [hframe, det_simplexFrame_comp_perm, hsign]

/-- The sign of a dual cell in a simplex with the vertices `p`, for the orientation in which the
increasing listing of the vertices has the sign `ε` of its determinant: the vectors from the
barycentre of the simplex `s 0` to those of the other members of the flag, followed by the edges of
`s 0`, are positive exactly when the sign of the dual cell is `1`. -/
theorem dualOrientation_mul_det_pos {k j : ℕ} (b : Basis (Fin (k + j)) ℝ E)
    (p : Fin (k + j + 1) → E) {s : Fin (k + 1) → Finset (Fin (k + j + 1))} (hs : Monotone s)
    (h0 : (s 0).card = j + 1) (hcard : ∀ a : Fin k, (s a.succ).card = (s a.castSucc).card + 1)
    {ε : ℤˣ} (hε : 0 < ε • b.det (simplexFrame p)) :
    0 < dualOrientation (fun _ => ε) (List.ofFn s) •
      b.det (Fin.append (fun a : Fin k => (s a.succ).centroid ℝ p - (s 0).centroid ℝ p)
        fun r : Fin j => p ((s 0).orderEmbOfFin h0 r.succ) - p ((s 0).orderEmbOfFin h0 0)) := by
  obtain ⟨c, hc, h⟩ := det_barycentres_simplex b p hs h0 hcard
  have hmul : dualOrientation (fun _ => ε) (List.ofFn s) =
      dualOrientation (fun _ => 1) (List.ofFn s) * ε := by
    rw [List.ofFn_succ, dualOrientation, dualOrientation, flagSign, flagSign, listingSign,
      listingSign, one_mul, mul_assoc, mul_comm ε]
  rw [h, hmul, mul_smul_comm, smul_smul, mul_right_comm, Int.units_mul_self, one_mul]
  rw [← mul_smul_comm]
  exact mul_pos hc hε

end Checks.DualCellOrientation
