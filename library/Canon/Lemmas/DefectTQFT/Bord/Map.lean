/-
Stratified complexes with renamed vertices.
-/
import Canon.Lemmas.DefectTQFT.Bord.Retriangulation
import Mathlib.GroupTheory.Perm.Fin

/-!
# Renamed complexes

* `DefectTQFT.det_of_relabel`: listing the rows of a square matrix by the images of the increasing
  listing of a set, instead of by the increasing listing of its image, multiplies the determinant
  by `relabelSign`.
* `DefectTQFT.StratifiedComplex.label_map_image`, `exists_of_isTop_map`: the data of the image.
* `DefectTQFT.StratifiedComplex.pushPoint`: the bijection of realisations of a renaming injective
  on the vertices, under which `evalAt` composes with the renaming.
* `DefectTQFT.StratifiedComplex.exists_iso_map`: the renamed complex is isomorphic to the complex.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT

/-- The sign of a permutation of `Fin k` counts the pairs that it puts out of order. -/
theorem sign_eq_neg_one_pow_card_inversions {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    Equiv.Perm.sign σ =
      (-1) ^ ((univ : Finset (Fin k × Fin k)).filter fun p => p.1 < p.2 ∧ σ p.2 < σ p.1).card := by
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi, ← Finset.prod_const, Finset.prod_filter,
    Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_filter, ← Finset.prod_filter_mul_prod_filter_not _ fun j => σ j < σ i]
  have h1 : (Ioi i).filter (fun j => σ j < σ i) = univ.filter fun j => i < j ∧ σ j < σ i := by
    ext j
    simp
  rw [h1, Finset.prod_eq_one (s := (Ioi i).filter fun j => ¬ σ j < σ i), mul_one]
  · exact Finset.prod_congr rfl fun j hj => if_neg (not_lt.2 (mem_filter.1 hj).2.2.le)
  · intro j hj
    obtain ⟨hij, h⟩ := mem_filter.1 hj
    exact if_pos ((not_lt.1 h).lt_of_ne fun he => (mem_Ioi.1 hij).ne (σ.injective he))

/-- Listing the rows of a square matrix by the images of the increasing listing of `s`, instead
of by the increasing listing of the image, multiplies the determinant by `relabelSign f s`. -/
theorem det_of_relabel {s : Finset ℕ} {f : ℕ → ℕ} (hf : Set.InjOn f s) {k : ℕ} (hs : s.card = k)
    (ht : (s.image f).card = k) (M : ℕ → Fin k → ℝ) :
    (Matrix.of fun i j => M (f (s.orderEmbOfFin hs i)) j).det =
      (((relabelSign f s : ℤˣ) : ℤ) : ℝ) *
        (Matrix.of fun i j => M ((s.image f).orderEmbOfFin ht i) j).det := by
  let e : Fin k → Fin k := fun i => ((s.image f).orderIsoOfFin ht).symm
    ⟨f (s.orderEmbOfFin hs i), mem_image_of_mem f (s.orderEmbOfFin_mem hs i)⟩
  have he : ∀ i, (s.image f).orderEmbOfFin ht (e i) = f (s.orderEmbOfFin hs i) := fun i => by
    rw [← Finset.coe_orderIsoOfFin_apply]
    exact congrArg Subtype.val (((s.image f).orderIsoOfFin ht).apply_symm_apply _)
  have hinj : Function.Injective e := fun a b h => by
    have h' := congrArg ((s.image f).orderEmbOfFin ht) h
    rw [he, he] at h'
    exact (s.orderEmbOfFin hs).injective (hf (s.orderEmbOfFin_mem hs a)
      (s.orderEmbOfFin_mem hs b) h')
  let σ : Equiv.Perm (Fin k) := Equiv.ofBijective e (Finite.injective_iff_bijective.1 hinj)
  have hσ : ∀ i, (s.image f).orderEmbOfFin ht (σ i) = f (s.orderEmbOfFin hs i) := he
  have hsign : Equiv.Perm.sign σ = relabelSign f s := by
    rw [sign_eq_neg_one_pow_card_inversions, relabelSign]
    congr 1
    refine Finset.card_bij (fun p _ => (s.orderEmbOfFin hs p.1, s.orderEmbOfFin hs p.2))
      (fun p hp => ?_) (fun p _ q _ h => ?_) fun p hp => ?_
    · obtain ⟨-, h1, h2⟩ := mem_filter.1 hp
      refine mem_filter.2 ⟨mem_product.2 ⟨s.orderEmbOfFin_mem hs _, s.orderEmbOfFin_mem hs _⟩,
        (s.orderEmbOfFin hs).lt_iff_lt.2 h1, ?_⟩
      rw [← hσ, ← hσ]
      exact ((s.image f).orderEmbOfFin ht).lt_iff_lt.2 h2
    · simpa [Prod.ext_iff] using h
    · obtain ⟨hpq, h1, h2⟩ := mem_filter.1 hp
      obtain ⟨ha, hb⟩ := mem_product.1 hpq
      obtain ⟨a, ha'⟩ : ∃ a, s.orderEmbOfFin hs a = p.1 :=
        Set.mem_range.1 (by rw [Finset.range_orderEmbOfFin]; exact ha)
      obtain ⟨b, hb'⟩ : ∃ b, s.orderEmbOfFin hs b = p.2 :=
        Set.mem_range.1 (by rw [Finset.range_orderEmbOfFin]; exact hb)
      refine ⟨(a, b), mem_filter.2 ⟨mem_univ _, ?_, ?_⟩, Prod.ext ha' hb'⟩
      · rw [← (s.orderEmbOfFin hs).lt_iff_lt]
        simpa [ha', hb'] using h1
      · rw [← ((s.image f).orderEmbOfFin ht).lt_iff_lt, hσ, hσ]
        simpa [ha', hb'] using h2
  rw [← hsign, ← Matrix.det_permute]
  congr 1
  funext i j
  change M (f (s.orderEmbOfFin hs i)) j = M ((s.image f).orderEmbOfFin ht (σ i)) j
  rw [hσ]

namespace StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P : StratifiedComplex L c} {f : ℕ → ℕ}

/-- The finite set of vertices holds exactly the vertices. -/
theorem mem_vertexFinset {v : ℕ} : v ∈ P.vertexFinset ↔ v ∈ P.vertices :=
  P.finite_vertices.mem_toFinset

theorem filter_image_of_injOn (hf : Set.InjOn f P.vertices) {s : Finset ℕ}
    (hs : s ⊆ P.vertexFinset) : P.vertexFinset.filter (f · ∈ s.image f) = s := by
  ext v
  refine ⟨fun hv => ?_, fun hv => mem_filter.2 ⟨hs hv, mem_image_of_mem f hv⟩⟩
  obtain ⟨hvV, hvs⟩ := mem_filter.1 hv
  obtain ⟨w, hw, he⟩ := mem_image.1 hvs
  exact hf (mem_vertexFinset.1 (hs hw)) (mem_vertexFinset.1 hvV) he ▸ hw

/-- The image of a set of vertices has its label. -/
theorem label_map_image (hf : Set.InjOn f P.vertices) {s : Finset ℕ} (hs : s ⊆ P.vertexFinset) :
    (P.map f).label (s.image f) = P.label s := by
  change (if (P.vertexFinset.filter (f · ∈ s.image f)).image f = s.image f
    then P.label (P.vertexFinset.filter (f · ∈ s.image f)) else none) = _
  rw [filter_image_of_injOn hf hs, if_pos rfl]

/-- A simplex of the image comes from one of the complex. -/
theorem exists_of_mem_faces_map {t : Finset ℕ} (ht : t ∈ (P.map f).faces) :
    ∃ s ∈ P.faces, s.image f = t := by
  change ((if (P.vertexFinset.filter (f · ∈ t)).image f = t
    then P.label (P.vertexFinset.filter (f · ∈ t)) else none)).isSome at ht
  split_ifs at ht with h
  · exact ⟨_, ht, h⟩
  · simp at ht

/-- The vertices of the image are the images of the vertices. -/
theorem vertexFinset_map (hf : Set.InjOn f P.vertices) :
    (P.map f).vertexFinset = P.vertexFinset.image f := by
  ext p
  rw [mem_vertexFinset, mem_image]
  refine ⟨fun hp => ?_, fun ⟨v, hv, hvp⟩ => ?_⟩
  · obtain ⟨s, hs, hsp⟩ := exists_of_mem_faces_map hp
    obtain ⟨v, hv, hvp⟩ := mem_image.1 (hsp.symm ▸ mem_singleton_self p)
    exact ⟨v, subset_vertexFinset hs hv, hvp⟩
  · change ({p} : Finset ℕ) ∈ (P.map f).faces
    rw [mem_faces, ← hvp, ← image_singleton, label_map_image hf (singleton_subset_iff.2 hv)]
    exact mem_vertexFinset.1 hv

/-- A top simplex of the image is the image of a top simplex, its sign corrected by the sorting of
its vertices. -/
theorem exists_of_isTop_map (hf : Set.InjOn f P.vertices) {t : Finset ℕ} (ht : (P.map f).IsTop t) :
    ∃ s, P.IsTop s ∧ s ⊆ P.vertexFinset ∧ s.image f = t ∧ s.card = t.card ∧
      (P.map f).orient t = P.orient s * relabelSign f s := by
  obtain ⟨x, hx, hc⟩ := ht
  obtain ⟨s, hs, rfl⟩ := exists_of_mem_faces_map (P := P) (f := f) (t := t)
    (by rw [mem_faces, hx]; rfl)
  have hsV := subset_vertexFinset hs
  have hcard : (s.image f).card = s.card :=
    card_image_of_injOn fun v hv w hw h =>
      hf (mem_vertexFinset.1 (hsV hv)) (mem_vertexFinset.1 (hsV hw)) h
  have hx' := (label_map_image hf hsV).symm.trans hx
  refine ⟨s, ⟨x, hx', hcard ▸ hc⟩, hsV, rfl, hcard.symm, ?_⟩
  simp only [map, topOrient]
  rw [if_pos ⟨x, hx, hc⟩, filter_image_of_injOn hf hsV]

/-- The coordinates of the image of a point. -/
theorem markPoint_apply (hf : Set.InjOn f P.vertices) {v : ℕ} (hv : v ∈ P.vertexFinset)
    (w : ℕ → ℝ) : markPoint f P.vertexFinset w (f v) = w v := by
  rw [markPoint, sum_filter, sum_eq_single_of_mem v hv fun b hb hbv => if_neg fun h =>
    hbv (hf (mem_vertexFinset.1 hb) (mem_vertexFinset.1 hv) h), if_pos rfl]

theorem markPoint_eq_zero {p : ℕ} (hp : p ∉ P.vertexFinset.image f) (w : ℕ → ℝ) :
    markPoint f P.vertexFinset w p = 0 :=
  sum_eq_zero fun v hv => (hp (mem_image.2 ⟨v, (mem_filter.1 hv).1, (mem_filter.1 hv).2⟩)).elim

theorem support_markPoint (hf : Set.InjOn f P.vertices) (w : ℕ → ℝ) :
    (P.map f).support (markPoint f P.vertexFinset w) = (P.support w).image f := by
  rw [support, vertexFinset_map hf, filter_image, support]
  congr 1
  refine filter_congr fun v hv => ?_
  rw [markPoint_apply hf hv]

/-- The point of the renamed complex with the coordinates of a point carried along. -/
def pushPoint (hf : Set.InjOn f P.vertices) (x : P.Space) : (P.map f).Space :=
  ⟨markPoint f P.vertexFinset x.1, fun _ => sum_nonneg fun v _ => x.2.1 v,
    fun p hp => markPoint_eq_zero (vertexFinset_map hf ▸ hp) _,
    by
      rw [support_markPoint hf, mem_faces, label_map_image hf (s := P.support x.1)
        (filter_subset _ _)]
      exact x.2.2.2.1,
    by
      rw [vertexFinset_map hf, sum_image fun v hv w hw h =>
        hf (mem_vertexFinset.1 hv) (mem_vertexFinset.1 hw) h]
      exact (sum_congr rfl fun v hv => markPoint_apply hf hv _).trans x.2.2.2.2⟩

theorem labelAt_pushPoint (hf : Set.InjOn f P.vertices) (x : P.Space) :
    (P.map f).labelAt (pushPoint hf x) = P.labelAt x := by
  rw [labelAt, labelAt, pushPoint, support_markPoint hf]
  exact label_map_image hf (s := P.support x.1) (filter_subset _ _)

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem evalAt_pushPoint (hf : Set.InjOn f P.vertices) (g : ℕ → V) (x : P.Space) :
    evalAt (P.map f) g (pushPoint hf x) = evalAt P (g ∘ f) x := by
  rw [evalAt, vertexFinset_map hf, sum_image fun v hv w hw h =>
    hf (mem_vertexFinset.1 hv) (mem_vertexFinset.1 hw) h]
  exact sum_congr rfl fun v hv =>
    congrArg (· • g (f v)) (markPoint_apply hf hv x.1)

theorem pushPoint_surjective (hf : Set.InjOn f P.vertices) (z : (P.map f).Space) :
    ∃ x, pushPoint hf x = z := by
  classical
  let w : ℕ → ℝ := fun v => if v ∈ P.vertexFinset then z.1 (f v) else 0
  have hw : markPoint f P.vertexFinset w = z.1 := funext fun p => by
    by_cases hp : p ∈ P.vertexFinset.image f
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 hp
      simp [markPoint_apply hf hv, w, hv]
    · rw [markPoint_eq_zero hp, z.2.2.1 p (vertexFinset_map hf ▸ hp)]
  refine ⟨⟨w, fun v => ?_, fun v hv => if_neg hv, ?_, ?_⟩, Subtype.ext hw⟩
  · simp only [w]
    split_ifs
    · exact z.2.1 _
    · exact le_rfl
  · have h := z.2.2.2.1
    rwa [← hw, support_markPoint hf, mem_faces, label_map_image hf (s := P.support w)
      (filter_subset _ _)] at h
  · refine (sum_congr rfl fun v hv => if_pos hv).trans ?_
    exact (sum_image fun v hv w hw h =>
      hf (mem_vertexFinset.1 hv) (mem_vertexFinset.1 hw) h).symm.trans
      (vertexFinset_map hf ▸ z.2.2.2.2)

variable (P) in
/-- A renaming injective on the vertices gives an isomorphism, carrying the coordinates along. -/
theorem exists_iso_map (hf : Set.InjOn f P.vertices) :
    ∃ e : Iso P (P.map f), ∀ x, (e.toHomeomorph x).1 = markPoint f P.vertexFinset x.1 := by
  let g' : ℕ → ℕ → ℝ := fun p => Pi.single p 1
  have hg' : ∀ (R : StratifiedComplex L c) (x : R.Space), evalAt R g' x = x.1 := fun R x => by
    funext p
    simp only [evalAt, g', Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
      mul_one, mul_zero, sum_ite_eq]
    split_ifs with h
    · rfl
    · exact (x.2.2.1 p h).symm
  have hg : ∀ x, evalAt P (g' ∘ f) x = markPoint f P.vertexFinset x.1 := fun x =>
    (evalAt_pushPoint hf g' x).symm.trans (hg' _ _)
  have hinj : Function.Injective (evalAt (P.map f) g') := fun x y h => by
    rw [hg', hg'] at h
    exact Subtype.ext h
  have hinj' : Function.Injective (evalAt P (g' ∘ f)) := fun x y h => by
    rw [hg, hg] at h
    refine Subtype.ext (funext fun v => ?_)
    by_cases hv : v ∈ P.vertexFinset
    · rw [← markPoint_apply hf hv x.1, h, markPoint_apply hf hv]
    · rw [x.2.2.1 v hv, y.2.2.1 v hv]
  have hrange : Set.range (evalAt P (g' ∘ f)) = Set.range (evalAt (P.map f) g') := by
    refine Set.Subset.antisymm (Set.range_subset_iff.2 fun x =>
      ⟨pushPoint hf x, evalAt_pushPoint hf g' x⟩) (Set.range_subset_iff.2 fun z => ?_)
    obtain ⟨x, rfl⟩ := pushPoint_surjective hf z
    exact ⟨x, (evalAt_pushPoint hf g' x).symm⟩
  have hlab : ∀ x z, evalAt P (g' ∘ f) x = evalAt (P.map f) g' z →
      (P.map f).labelAt z = P.labelAt x := fun x z h => by
    obtain rfl : pushPoint hf x = z := hinj ((evalAt_pushPoint hf g' x).trans h)
    exact labelAt_pushPoint hf x
  have horient : ∀ (s t : Finset ℕ) (k : ℕ) (hs : s.card = k) (ht : t.card = k)
      (M : Matrix (Fin k) (Fin k) ℝ), P.IsTop s → (P.map f).IsTop t → M.det ≠ 0 →
      (∀ i, ∑ j, M i j = 1) →
      (∀ i, g' (t.orderEmbOfFin ht i) = ∑ j, M i j • (g' ∘ f) (s.orderEmbOfFin hs j)) →
      0 < ((P.orient s : ℤ) : ℝ) * (((P.map f).orient t : ℤ) : ℝ) * M.det := by
    intro s t k hs ht M hsT htT hM _ hrow
    obtain ⟨s', -, hs'V, hst, hcard, ho⟩ := exists_of_isTop_map hf htT
    obtain ⟨y, hy, -⟩ := hsT
    have hsV : s ⊆ P.vertexFinset := subset_vertexFinset (mem_faces.2 (by rw [hy]; rfl))
    have hsub : t ⊆ s.image f := fun p hp => by
      obtain ⟨i, rfl⟩ : ∃ i, t.orderEmbOfFin ht i = p :=
        Set.mem_range.1 (by rw [Finset.range_orderEmbOfFin]; exact hp)
      by_contra hp
      have h := congrFun (hrow i) (t.orderEmbOfFin ht i)
      rw [Finset.sum_apply, sum_eq_zero fun j _ => ?_] at h
      · simp [g'] at h
      · have he : t.orderEmbOfFin ht i ≠ f (s.orderEmbOfFin hs j) := fun he =>
          hp (he ▸ mem_image_of_mem f (s.orderEmbOfFin_mem hs j))
        simp [g', Pi.single_eq_of_ne he]
    have ht' : (s.image f).card = k :=
      le_antisymm (card_image_le.trans hs.le) (ht ▸ card_le_card hsub)
    obtain rfl : t = s.image f := eq_of_subset_of_card_le hsub (ht'.trans ht.symm).le
    have hss : s' = s := by
      rw [← filter_image_of_injOn hf hs'V, hst, filter_image_of_injOn hf hsV]
    let N : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun j l =>
      g' (f (s.orderEmbOfFin hs j)) ((s.image f).orderEmbOfFin ht l)
    have hMN : M * N = 1 := by
      ext i l
      have h := congrFun (hrow i) ((s.image f).orderEmbOfFin ht l)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply] at h
      rw [Matrix.mul_apply]
      exact h.symm.trans (by simp [g', Matrix.one_apply, Pi.single_apply, eq_comm])
    have hN : N.det = ((relabelSign f s : ℤ) : ℝ) :=
      (det_of_relabel (hf.mono fun v hv => mem_vertexFinset.1 (hsV hv)) hs ht fun p l =>
        g' p ((s.image f).orderEmbOfFin ht l)).trans (by
        rw [show (Matrix.of fun i j => g' ((s.image f).orderEmbOfFin ht i)
          ((s.image f).orderEmbOfFin ht j)) = 1 from Matrix.ext fun i j => by
            simp [g', Matrix.one_apply, Pi.single_apply, eq_comm], Matrix.det_one, mul_one])
    have h1 := congrArg Matrix.det hMN
    rw [Matrix.det_mul, Matrix.det_one, hN] at h1
    rw [ho, hss]
    rcases Int.units_eq_one_or (P.orient s) with h2 | h2 <;>
      rcases Int.units_eq_one_or (relabelSign f s) with h3 | h3 <;> rw [h3] at h1 <;>
      simp [h2, h3] at h1 ⊢ <;> linarith
  let e := isoOfEmbeddings P (P.map f) (g' ∘ f) g' hinj' hinj hrange hlab horient
  refine ⟨e, fun x => ?_⟩
  rw [← hg' (P.map f) (e.toHomeomorph x), evalAt_isoOfEmbeddings, hg]

end StratifiedComplex

end DefectTQFT

end
