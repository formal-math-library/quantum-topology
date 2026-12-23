/-
Refining a complex along a full subcomplex.
-/
import Canon.Lemmas.SimplicialComplex.StellarPoint

/-!
# Refinement along a full subcomplex

The simplices of a complex whose vertices lie in a set `V` form a full subcomplex, and every simplex
is the join of its part in `V` with the opposite face.  Hence a subdivision of that subcomplex
extends to one of the whole complex without new vertices: the joins of its simplices with the
opposite faces.

* `Geometry.SimplicialComplex.fillFaces`: these joins.
* `Geometry.SimplicialComplex.exists_fill`: they form a complex with the same space.
-/

open Finset Finsupp

noncomputable section

namespace Geometry.SimplicialComplex

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

open Classical in
/-- The joins of a simplex of `T` lying in the part in `V` of a simplex of `K`, or of the empty
set, with a face of that simplex outside `V`. -/
def fillFaces (K T : SimplicialComplex ℝ E) (V : Set E) : Set (Finset E) :=
  {ρ | ρ.Nonempty ∧ ∃ τ r s : Finset E, ρ = τ ∪ r ∧ (τ = ∅ ∨ τ ∈ T.faces) ∧ s ∈ K.faces ∧ r ⊆ s ∧
    (∀ v ∈ r, v ∉ V) ∧ convexHull ℝ (τ : Set E) ⊆ convexHull ℝ (s.filter (· ∈ V) : Set E)}

/-- A positive mean that lies in a face has all its points in the face. -/
theorem subset_convexHull_of_sum_mem {K : SimplicialComplex ℝ E} {s s₀ τ : Finset E}
    (hs : s ∈ K.faces) (hs₀ : s₀ ∈ K.faces)
    (hτ : convexHull ℝ (τ : Set E) ⊆ convexHull ℝ (s₀ : Set E))
    {u : E → ℝ} (hu : ∀ v ∈ τ, 0 < u v) (hu1 : ∑ v ∈ τ, u v = 1)
    (hmem : ∑ v ∈ τ, u v • v ∈ convexHull ℝ (s : Set E)) {v : E} (hv : v ∈ τ) :
    v ∈ convexHull ℝ (s : Set E) := by
  classical
  choose c hcs hc0 hc1 hcv using fun v : τ =>
    mem_convexHull_iff_exists_finsupp.1 (hτ (subset_convexHull ℝ _ v.2))
  obtain ⟨d, hds, hd0, hd1, hdx⟩ := mem_convexHull_iff_exists_finsupp.1 hmem
  have hsum : ∑ w : τ, u w.1 • c w = d := by
    refine K.injOn_weights (mem_weights_of_support_subset hs₀ (fun x hx => ?_) (fun x => ?_) ?_)
      (mem_weights_of_support_subset hs hds hd0 hd1) ?_
    · by_contra h
      refine Finsupp.mem_support_iff.1 hx ?_
      rw [Finset.sum_apply', Finset.sum_eq_zero fun w _ => ?_]
      rw [Finsupp.smul_apply, Finsupp.notMem_support_iff.1 fun h' => h (hcs w h'), smul_zero]
    · rw [Finset.sum_apply']
      exact Finset.sum_nonneg fun w _ => smul_nonneg (hu _ w.2).le (hc0 w x)
    · simp only [map_sum, map_smul, hc1, smul_eq_mul, mul_one]
      rw [Finset.sum_coe_sort τ u, hu1]
    · simp only [map_sum, map_smul, hcv, hdx]
      exact Finset.sum_coe_sort τ fun w => u w • w
  refine mem_convexHull_iff_exists_finsupp.2
    ⟨c ⟨v, hv⟩, fun x hx => by_contra fun hxs => ?_, hc0 _, hc1 _, hcv _⟩
  have h0 : d x = 0 := Finsupp.notMem_support_iff.1 fun h => hxs (hds h)
  rw [← hsum, Finset.sum_apply'] at h0
  simp only [Finsupp.smul_apply] at h0
  rw [Finset.sum_eq_zero_iff_of_nonneg fun w _ =>
    smul_nonneg (hu _ w.2).le (hc0 w x)] at h0
  exact Finsupp.mem_support_iff.1 hx
    ((smul_eq_zero.1 (h0 ⟨v, hv⟩ (Finset.mem_univ _))).resolve_left (hu v hv).ne')

open Classical in
/-- The weights in `K` of a combination of the points of a join: outside `V` they are the weights
given, inside they are those of the combination of the part in `T`. -/
theorem exists_weights_of_join {τ r s : Finset E} {V : Set E} (hr : r ⊆ s) (hrV : ∀ v ∈ r, v ∉ V)
    (hτ : convexHull ℝ (τ : Set E) ⊆ convexHull ℝ (s.filter (· ∈ V) : Set E)) (u : E → ℝ) :
    ∃ d : E →₀ ℝ, d.support ⊆ s ∧
      linearCombination ℝ id d = ∑ v ∈ τ, u v • v + ∑ v ∈ r, u v • v ∧
      linearCombination ℝ (fun _ => (1 : ℝ)) d = ∑ v ∈ τ, u v + ∑ v ∈ r, u v ∧
      linearCombination ℝ id (d.filter (· ∈ V)) = ∑ v ∈ τ, u v • v ∧
      linearCombination ℝ (fun _ => (1 : ℝ)) (d.filter (· ∈ V)) = ∑ v ∈ τ, u v ∧
      (∀ v, v ∉ V → d v = if v ∈ r then u v else 0) ∧
      ((∀ v ∈ τ ∪ r, 0 ≤ u v) → ∀ v, 0 ≤ d v) := by
  choose c hcs hc0 hc1 hcv using fun v : τ =>
    mem_convexHull_iff_exists_finsupp.1 (hτ (subset_convexHull ℝ _ v.2))
  let a : E →₀ ℝ := ∑ w : τ, u w.1 • c w
  let b : E →₀ ℝ := ∑ v ∈ r, Finsupp.single v (u v)
  have ha : a.support ⊆ s.filter (· ∈ V) := fun x hx => by
    by_contra h
    refine Finsupp.mem_support_iff.1 hx ?_
    rw [Finset.sum_apply', Finset.sum_eq_zero fun w _ => ?_]
    rw [Finsupp.smul_apply, Finsupp.notMem_support_iff.1 fun h' => h (hcs w h'), smul_zero]
  have hb : ∀ x, b x = if x ∈ r then u x else 0 := fun x => by
    simp [b, Finset.sum_apply', Finsupp.single_apply]
  have haV : ∀ x, x ∉ V → a x = 0 := fun x hx =>
    Finsupp.notMem_support_iff.1 fun h => hx (Finset.mem_filter.1 (ha h)).2
  have hfilter : (a + b).filter (· ∈ V) = a := by
    ext x
    by_cases hx : x ∈ V
    · rw [Finsupp.filter_apply_pos _ _ hx, Finsupp.add_apply, hb,
        if_neg fun h => hrV x h hx, add_zero]
    · rw [Finsupp.filter_apply_neg _ _ hx, haV x hx]
  have la : linearCombination ℝ id a = ∑ v ∈ τ, u v • v := by
    simp only [a, map_sum, map_smul, hcv]
    exact Finset.sum_coe_sort τ fun w => u w • w
  have la1 : linearCombination ℝ (fun _ => (1 : ℝ)) a = ∑ v ∈ τ, u v := by
    simp only [a, map_sum, map_smul, hc1, smul_eq_mul, mul_one]
    exact Finset.sum_coe_sort τ u
  refine ⟨a + b, fun x hx => ?_, ?_, ?_, by rw [hfilter, la], by rw [hfilter, la1],
    fun x hx => by rw [Finsupp.add_apply, haV x hx, hb, zero_add], fun h x => ?_⟩
  · rcases Finset.mem_union.1 (Finsupp.support_add hx) with h | h
    · exact Finset.mem_of_mem_filter x (ha h)
    · refine hr (by_contra fun h' => Finsupp.mem_support_iff.1 h ?_)
      rw [hb, if_neg h']
  · rw [map_add, la]
    simp [b, map_sum]
  · rw [map_add, la1]
    simp [b, map_sum]
  · rw [Finsupp.add_apply, hb, Finset.sum_apply']
    refine add_nonneg (Finset.sum_nonneg fun w _ =>
      smul_nonneg (h _ (Finset.mem_union_left _ w.2)) (hc0 w x)) ?_
    split_ifs with hxr
    exacts [h x (Finset.mem_union_right _ hxr), le_rfl]

open Classical in
/-- A subdivision of the full subcomplex on the vertices in `V` extends to a subdivision of the
complex by joins with the opposite faces. -/
theorem exists_fill (K T : SimplicialComplex ℝ E) (hK : K.faces.Finite) (hT : T.faces.Finite)
    (V : Set E) (hTV : ∀ x, (∃ s ∈ K.faces, (↑s : Set E) ⊆ V ∧ x ∈ convexHull ℝ (s : Set E)) →
      x ∈ T.space)
    (href : ∀ τ ∈ T.faces, ∃ s ∈ K.faces, (↑s : Set E) ⊆ V ∧
      convexHull ℝ (τ : Set E) ⊆ convexHull ℝ (s : Set E)) :
    ∃ K' : SimplicialComplex ℝ E, K'.faces = fillFaces K T V ∧ K'.faces.Finite ∧
      K'.space = K.space := by
  classical
  have hdisj : ∀ {τ r s : Finset E}, s ∈ K.faces → r ⊆ s → (∀ v ∈ r, v ∉ V) →
      convexHull ℝ (τ : Set E) ⊆ convexHull ℝ (s.filter (· ∈ V) : Set E) → Disjoint τ r := by
    intro τ r s hs hr hrV hτ
    refine Finset.disjoint_left.2 fun v hvτ hvr => hrV v hvr ?_
    have hv := hτ (subset_convexHull ℝ _ (Finset.mem_coe.2 hvτ))
    have hne : (s.filter (· ∈ V)).Nonempty := by
      by_contra h
      simp [Finset.not_nonempty_iff_eq_empty.1 h] at hv
    exact (Finset.mem_filter.1 ((vertex_mem_convexHull_iff
      (K.down_closed hs (Finset.singleton_subset_iff.2 (hr hvr)) (singleton_nonempty v))
      (K.down_closed hs (Finset.filter_subset _ _) hne)).1 hv)).2
  have hindep : ∀ {ρ}, ρ ∈ fillFaces K T V → AffineIndependent ℝ ((↑) : ρ → E) := by
    rintro ρ ⟨-, τ, r, s, rfl, hτ, hs, hr, hrV, hτs⟩
    rw [affineIndependent_iff_of_fintype]
    intro w hw hsum
    rw [Finset.univ.weightedVSub_eq_linear_combination hw] at hsum
    let u : E → ℝ := fun v => if h : v ∈ τ ∪ r then w ⟨v, h⟩ else 0
    have hu : ∀ v : (τ ∪ r : Finset E), u v.1 = w v := fun v => dif_pos v.2
    have hd := hdisj hs hr hrV hτs
    have h1 : ∑ v ∈ τ, u v + ∑ v ∈ r, u v = 0 := by
      rw [← Finset.sum_union hd, ← Finset.sum_coe_sort, Finset.sum_congr rfl fun v _ => hu v, hw]
    have h2 : ∑ v ∈ τ, u v • v + ∑ v ∈ r, u v • v = 0 := by
      rw [← Finset.sum_union hd, ← Finset.sum_coe_sort (τ ∪ r) fun v => u v • v,
        Finset.sum_congr rfl fun v _ => by rw [hu v]]
      exact hsum
    obtain ⟨d, hds, hdx, hd1, hdV, hdV1, hdr, -⟩ := exists_weights_of_join hr hrV hτs u
    have hd0 : d = 0 := by
      ext v
      by_cases hv : v ∈ s
      swap
      · exact Finsupp.notMem_support_iff.1 fun h => hv (hds h)
      refine affineIndependent_iff.1 (K.indep hs) Finset.univ (fun x => d x.1) ?_ ?_ ⟨v, hv⟩
        (Finset.mem_univ _)
      · rw [Finset.sum_coe_sort s d]
        refine Eq.trans ?_ (hd1.trans h1)
        rw [linearCombination_apply, Finsupp.sum_of_support_subset d hds _ (by simp)]
        simp
      · rw [Finset.sum_coe_sort s fun x => d x • x]
        refine Eq.trans ?_ (hdx.trans h2)
        rw [linearCombination_apply, Finsupp.sum_of_support_subset d hds _ (by simp)]
        rfl
    have hr0 : ∀ v ∈ r, u v = 0 := fun v hv => by
      have := hdr v (hrV v hv)
      rw [hd0, if_pos hv] at this
      exact this.symm
    intro v
    rw [← hu v]
    rcases Finset.mem_union.1 v.2 with hv | hv
    · rcases hτ with rfl | hτ
      · simp at hv
      rw [hd0, Finsupp.filter_zero, map_zero] at hdV hdV1
      exact affineIndependent_iff.1 (T.indep hτ) Finset.univ (fun x => u x.1)
        ((Finset.sum_coe_sort τ u).trans hdV1.symm)
        ((Finset.sum_coe_sort τ fun x => u x • x).trans hdV.symm) ⟨v.1, hv⟩ (Finset.mem_univ _)
    · exact hr0 _ hv
  have hdown : ∀ {ρ ρ' : Finset E}, ρ ∈ fillFaces K T V → ρ' ⊆ ρ → ρ'.Nonempty →
      ρ' ∈ fillFaces K T V := by
    rintro ρ ρ' ⟨-, τ, r, s, rfl, hτ, hs, hr, hrV, hτs⟩ hsub hne
    refine ⟨hne, τ ∩ ρ', r ∩ ρ', s, by rw [← Finset.union_inter_distrib_right,
      Finset.inter_eq_right.2 hsub], ?_, hs, Finset.inter_subset_left.trans hr,
      fun v hv => hrV v (Finset.mem_inter.1 hv).1,
      (convexHull_mono (Finset.coe_subset.2 Finset.inter_subset_left)).trans hτs⟩
    rcases hτ with rfl | hτ
    · simp
    · rcases (τ ∩ ρ').eq_empty_or_nonempty with h | h
      exacts [Or.inl h, Or.inr (T.down_closed hτ Finset.inter_subset_left h)]
  have hinter : ∀ {ρ ρ' : Finset E}, ρ ∈ fillFaces K T V → ρ' ∈ fillFaces K T V →
      convexHull ℝ (ρ : Set E) ∩ convexHull ℝ (ρ' : Set E) ⊆
        convexHull ℝ ((ρ : Set E) ∩ (ρ' : Set E)) := by
    rintro ρ ρ' ⟨-, τ, r, s, rfl, hτ, hs, hr, hrV, hτs⟩ ⟨-, τ', r', s', rfl, hτ', hs', hr', hrV',
      hτs'⟩ x ⟨hx, hx'⟩
    obtain ⟨u, hu0, hu1, hux⟩ := Finset.mem_convexHull'.1 hx
    obtain ⟨u', hu0', hu1', hux'⟩ := Finset.mem_convexHull'.1 hx'
    have hd := hdisj hs hr hrV hτs
    have hd' := hdisj hs' hr' hrV' hτs'
    rw [Finset.sum_union hd] at hu1 hux
    rw [Finset.sum_union hd'] at hu1' hux'
    obtain ⟨d, hds, hdx, hd1, hdV, hdV1, hdr, hdpos⟩ := exists_weights_of_join hr hrV hτs u
    obtain ⟨d', hds', hdx', hd1', hdV', hdV1', hdr', hdpos'⟩ :=
      exists_weights_of_join hr' hrV' hτs' u'
    obtain rfl : d = d' := K.injOn_weights
      (mem_weights_of_support_subset hs hds (hdpos hu0) (hd1.trans hu1))
      (mem_weights_of_support_subset hs' hds' (hdpos' hu0') (hd1'.trans hu1'))
      (by rw [hdx, hux, hdx', hux'])
    have hrr : ∀ v ∈ r, v ∉ r' → u v = 0 := fun v hv hv' => by
      have h := hdr v (hrV v hv)
      rw [hdr' v (hrV v hv), if_pos hv, if_neg hv'] at h
      exact h.symm
    rw [← Finset.coe_inter]
    set p := ∑ v ∈ τ, u v
    have hτne : τ ∈ T.faces ∨ p = 0 := hτ.symm.imp_right fun h => by simp [p, h]
    have hsumr : ∀ (f : E → ℝ → E), (∀ v, f v 0 = 0) →
        ∑ v ∈ r ∩ r', f v (u v) = ∑ v ∈ r, f v (u v) := fun f hf =>
      Finset.sum_subset Finset.inter_subset_left fun v hv hv' => by
        rw [hrr v hv fun h => hv' (Finset.mem_inter.2 ⟨hv, h⟩), hf]
    have hsumr1 : ∑ v ∈ r ∩ r', u v = ∑ v ∈ r, u v :=
      Finset.sum_subset Finset.inter_subset_left fun v hv hv' =>
        hrr v hv fun h => hv' (Finset.mem_inter.2 ⟨hv, h⟩)
    have hp0 : 0 ≤ p := Finset.sum_nonneg fun v hv => hu0 v (Finset.mem_union_left _ hv)
    obtain ⟨e, he0, he1, hey⟩ : ∃ e : E → ℝ, (∀ v ∈ τ ∩ τ', 0 ≤ e v) ∧
        ∑ v ∈ τ ∩ τ', e v = p ∧ ∑ v ∈ τ ∩ τ', e v • v = ∑ v ∈ τ, u v • v := by
      rcases hp0.eq_or_lt with hp | hp
      · refine ⟨0, fun _ _ => le_rfl, by simpa using hp, ?_⟩
        have hz := (Finset.sum_eq_zero_iff_of_nonneg fun v hv =>
          hu0 v (Finset.mem_union_left _ hv)).1 hp.symm
        rw [Finset.sum_eq_zero (s := τ) fun v hv => by rw [hz v hv, zero_smul]]
        simp
      have hτT := hτne.resolve_right hp.ne'
      have hp' : ∑ v ∈ τ', u' v = p := by rw [← hdV1', hdV1]
      have hτT' : τ' ∈ T.faces := hτ'.resolve_left fun h => hp.ne' (by simp [← hp', h])
      have hyeq : ∑ v ∈ τ', u' v • v = ∑ v ∈ τ, u v • v := by rw [← hdV', hdV]
      have hmem : ∀ (t : Finset E) (a : E → ℝ), (∀ v ∈ t, 0 ≤ a v) → ∑ v ∈ t, a v = p →
          p⁻¹ • ∑ v ∈ t, a v • v ∈ convexHull ℝ (t : Set E) := fun t a ha hsum =>
        Finset.mem_convexHull'.2 ⟨fun v => p⁻¹ * a v,
          fun v hv => mul_nonneg (inv_nonneg.2 hp.le) (ha v hv),
          by rw [← Finset.mul_sum, hsum, inv_mul_cancel₀ hp.ne'],
          by simp [Finset.smul_sum, mul_smul]⟩
      have hy := T.inter_subset_convexHull hτT hτT'
        ⟨hmem τ u (fun v hv => hu0 v (Finset.mem_union_left _ hv)) rfl,
          hyeq ▸ hmem τ' u' (fun v hv => hu0' v (Finset.mem_union_left _ hv)) hp'⟩
      rw [← Finset.coe_inter, Finset.mem_convexHull'] at hy
      obtain ⟨e, he0, he1, hey⟩ := hy
      refine ⟨fun v => p * e v, fun v hv => mul_nonneg hp.le (he0 v hv),
        by rw [← Finset.mul_sum, he1, mul_one], ?_⟩
      simp only [mul_smul, ← Finset.smul_sum, hey]
      rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
    have hdd : Disjoint (τ ∩ τ') (r ∩ r') :=
      hd.mono Finset.inter_subset_left Finset.inter_subset_left
    refine convexHull_mono (Finset.coe_subset.2 (show (τ ∩ τ') ∪ (r ∩ r') ⊆ (τ ∪ r) ∩ (τ' ∪ r') from
      fun v hv => by simp only [Finset.mem_union, Finset.mem_inter] at hv ⊢; tauto)) ?_
    refine Finset.mem_convexHull'.2 ⟨fun v => if v ∈ r then u v else e v, fun v hv => ?_, ?_, ?_⟩
    · dsimp only
      split_ifs with h
      · exact hu0 v (Finset.mem_union_right _ h)
      · exact he0 v ((Finset.mem_union.1 hv).resolve_right fun h' => h (Finset.mem_inter.1 h').1)
    · rw [Finset.sum_union hdd, Finset.sum_congr rfl fun v hv =>
        if_neg (Finset.disjoint_left.1 hd (Finset.mem_inter.1 hv).1), he1,
        Finset.sum_congr rfl fun v hv => if_pos (Finset.mem_inter.1 hv).1, hsumr1, hu1]
    · dsimp only
      rw [Finset.sum_union hdd, Finset.sum_congr rfl fun v hv => by
        rw [if_neg (Finset.disjoint_left.1 hd (Finset.mem_inter.1 hv).1)], hey,
        Finset.sum_congr (s₁ := r ∩ r') rfl fun v hv => by rw [if_pos (Finset.mem_inter.1 hv).1],
        hsumr (fun v a => a • v) (fun v => zero_smul ℝ v), hux]
  let K' : SimplicialComplex ℝ E :=
    { faces := fillFaces K T V
      indep := hindep
      isRelLowerSet_faces := fun ρ hρ => ⟨hρ.1, fun ρ' hsub hne => hdown hρ hsub hne⟩
      inter_subset_convexHull := hinter }
  refine ⟨K', rfl, ?_, ?_⟩
  · refine ((hK.toFinset.biUnion id ∪ hT.toFinset.biUnion id).powerset.finite_toSet).subset ?_
    rintro ρ ⟨-, τ, r, s, rfl, hτ, hs, hr, -, -⟩
    refine Finset.mem_coe.2 (Finset.mem_powerset.2 fun v hv => ?_)
    rcases Finset.mem_union.1 hv with hv | hv
    · rcases hτ with rfl | hτ
      · simp at hv
      exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨τ, hT.mem_toFinset.2 hτ, hv⟩)
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨s, hK.mem_toFinset.2 hs, hr hv⟩)
  ext x
  simp only [mem_space_iff]
  constructor
  · rintro ⟨ρ, ⟨-, τ, r, s, rfl, -, hs, hr, -, hτs⟩, hx⟩
    refine ⟨s, hs, convexHull_min (fun v hv => ?_) (convex_convexHull ℝ _) hx⟩
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hv) with hv | hv
    · exact convexHull_mono (Finset.coe_subset.2 (Finset.filter_subset _ _))
        (hτs (subset_convexHull ℝ _ hv))
    · exact subset_convexHull ℝ _ (hr hv)
  rintro ⟨s, hs, hx⟩
  obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.1 hx
  set a := s.filter (· ∈ V)
  set r := s.filter (· ∉ V)
  set p := ∑ v ∈ a, w v
  have hp0 : 0 ≤ p := Finset.sum_nonneg fun v hv => hw0 v (Finset.mem_of_mem_filter v hv)
  rw [← Finset.sum_filter_add_sum_filter_not s (· ∈ V)] at hw1 hwx
  rcases hp0.eq_or_lt with hp | hp
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg fun v hv =>
      hw0 v (Finset.mem_of_mem_filter v hv)).1 hp.symm
    rw [show ∑ v ∈ a, w v = 0 from hp.symm, zero_add] at hw1
    rw [Finset.sum_eq_zero fun v hv => by rw [hz v hv, zero_smul], zero_add] at hwx
    have hne : r.Nonempty := Finset.nonempty_of_sum_ne_zero (hw1.trans_ne one_ne_zero)
    refine ⟨r, ⟨hne, ∅, r, s, (Finset.empty_union r).symm, Or.inl rfl, hs,
      Finset.filter_subset _ _, fun v hv => (Finset.mem_filter.1 hv).2, by simp⟩, ?_⟩
    exact Finset.mem_convexHull'.2
      ⟨w, fun v hv => hw0 v (Finset.mem_of_mem_filter v hv), hw1, hwx⟩
  have hane : a.Nonempty := Finset.nonempty_of_sum_ne_zero hp.ne'
  have haK := K.down_closed hs (Finset.filter_subset _ _) hane
  have hy : p⁻¹ • ∑ v ∈ a, w v • v ∈ convexHull ℝ (a : Set E) :=
    Finset.mem_convexHull'.2 ⟨fun v => p⁻¹ * w v,
      fun v hv => mul_nonneg (inv_nonneg.2 hp.le) (hw0 v (Finset.mem_of_mem_filter v hv)),
      by rw [← Finset.mul_sum, inv_mul_cancel₀ hp.ne'], by simp [Finset.smul_sum, mul_smul]⟩
  obtain ⟨τ₀, hτ₀, hyτ⟩ := mem_space_iff.1
    (hTV _ ⟨a, haK, fun v hv => (Finset.mem_filter.1 hv).2, hy⟩)
  obtain ⟨e, he0, he1, hey⟩ := Finset.mem_convexHull'.1 hyτ
  set τ := τ₀.filter fun v => e v ≠ 0
  have he1' : ∑ v ∈ τ, e v = 1 := by rw [Finset.sum_filter_ne_zero, he1]
  have hey' : ∑ v ∈ τ, e v • v = p⁻¹ • ∑ v ∈ a, w v • v := by
    rw [Finset.sum_filter_of_ne (p := fun v => e v ≠ 0)
      fun v _ hv h => hv (by rw [h, zero_smul]), hey]
  have hτ : τ ∈ T.faces := T.down_closed hτ₀ (Finset.filter_subset _ _)
    (Finset.nonempty_of_sum_ne_zero (he1'.trans_ne one_ne_zero))
  obtain ⟨s₀, hs₀, -, hτs₀⟩ := href τ hτ
  have hτa : convexHull ℝ (τ : Set E) ⊆ convexHull ℝ (a : Set E) :=
    convexHull_min (fun v hv => subset_convexHull_of_sum_mem haK hs₀ hτs₀
      (fun v hv => (he0 v (Finset.mem_of_mem_filter v hv)).lt_of_ne' (Finset.mem_filter.1 hv).2)
      he1' (hey' ▸ hy) hv) (convex_convexHull ℝ _)
  have hd := hdisj hs (Finset.filter_subset (· ∉ V) s)
    (fun v hv => (Finset.mem_filter.1 hv).2) hτa
  refine ⟨τ ∪ r, ⟨(T.nonempty_of_mem_faces hτ).mono Finset.subset_union_left, τ, r, s, rfl,
    Or.inr hτ, hs, Finset.filter_subset _ _, fun v hv => (Finset.mem_filter.1 hv).2, hτa⟩, ?_⟩
  refine Finset.mem_convexHull'.2 ⟨fun v => if v ∈ r then w v else p * e v, fun v hv => ?_, ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · exact hw0 v (Finset.mem_of_mem_filter v h)
    · exact mul_nonneg hp.le (he0 v (Finset.mem_of_mem_filter v
        ((Finset.mem_union.1 hv).resolve_right h)))
  · rw [Finset.sum_union hd, Finset.sum_congr rfl fun v hv =>
      if_neg (Finset.disjoint_left.1 hd hv), ← Finset.mul_sum, he1', mul_one,
      Finset.sum_congr rfl fun v hv => if_pos hv, hw1]
  · dsimp only
    rw [Finset.sum_union hd, Finset.sum_congr rfl fun v hv => by
      rw [if_neg (Finset.disjoint_left.1 hd hv), mul_smul], ← Finset.smul_sum, hey', smul_smul,
      mul_inv_cancel₀ hp.ne', one_smul,
      Finset.sum_congr (s₁ := r) rfl fun v hv => by rw [if_pos hv], hwx]

end Geometry.SimplicialComplex

end
