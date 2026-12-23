/-
Homeomorphisms of labelled complexes that are linear on the simplices at some vertices.
-/
import Canon.Lemmas.DefectTQFT.Bord.MapLaws
import Canon.Lemmas.DefectTQFT.Bord.NewVertices
import Canon.Lemmas.DefectTQFT.Bord.TopIso

/-!
# Homeomorphisms that are linear near some vertices

A homeomorphism that is linear on the simplices that meet a set of vertices takes the stars of these
vertices onto the stars of their images, so the inverse has the same property.

## Main results

* `DefectTQFT.StratifiedComplex.apply_eq_markPoint`: it is linear on the closed stars.
* `DefectTQFT.StratifiedComplex.exists_symm_apply_eq_markPoint`: the inverse is linear as well.
* `DefectTQFT.DefectBordism.IsIdNearEnds.symm`.
-/

open Finset Topology
open scoped unitInterval

noncomputable section

universe u

namespace DefectTQFT

namespace StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L c}

theorem ray_mem_points_of_insert {x : P.Space} {v : ℕ} (hx : insert v (P.support x.1) ∈ P.faces)
    (r : I) : ray v r x.1 ∈ P.points := by
  refine mem_points_of_mem_faces hx (fun u => ?_) (fun u hu => ?_) ?_
  · refine add_nonneg (mul_nonneg (sub_nonneg.2 r.2.2) ?_) (mul_nonneg r.2.1 (x.2.1 u))
    by_cases h : u = v <;> simp [h]
  · rw [mem_insert, not_or] at hu
    rw [ray_of_ne hu.1, eq_zero_of_support_subset x subset_rfl hu.2, mul_zero]
  · simp only [ray, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
    rw [sum_eq_one P x (subset_vertexFinset hx) (subset_insert _ _), sum_pi_single',
      if_pos (mem_insert_self _ _)]
    ring

/-- The segment from a vertex to a point of its closed star. -/
def segmentTo {x : P.Space} {v : ℕ} (hx : insert v (P.support x.1) ∈ P.faces) (r : I) : P.Space :=
  ⟨ray v r x.1, ray_mem_points_of_insert hx r⟩

theorem continuous_segmentTo {x : P.Space} {v : ℕ} (hx : insert v (P.support x.1) ∈ P.faces) :
    Continuous (segmentTo hx) := by
  refine Continuous.subtype_mk ?_ _
  unfold ray
  fun_prop

/-- The coordinates after a marking, as sums over all vertices. -/
theorem markPoint_support_eq_markPoint (κ : ℕ → ℕ) (x : P.Space) :
    markPoint κ (P.support x.1) x.1 = markPoint κ P.vertexFinset x.1 :=
  funext fun _ => sum_subset (filter_subset_filter _ (filter_subset _ _)) fun v hv hv' =>
    by_contra fun h => hv' (mem_filter.2 ⟨(ne_zero_iff_mem_support x v).1 h, (mem_filter.1 hv).2⟩)

variable {h : P.Space ≃ₜ Q.Space} {κ : ℕ → ℕ} {E : Set ℕ}
  (hE : ∀ x, (∃ v ∈ E, x.1 v ≠ 0) → (h x).1 = markPoint κ (P.support x.1) x.1)
include hE

/-- A homeomorphism that is linear on the simplices at a vertex is so on their faces. -/
theorem apply_eq_markPoint {x : P.Space} {v : ℕ} (hv : v ∈ E)
    (hx : insert v (P.support x.1) ∈ P.faces) : (h x).1 = markPoint κ (P.support x.1) x.1 := by
  have hc : IsClosed {r : I | (h (segmentTo hx r)).1 =
      markPoint κ P.vertexFinset (segmentTo hx r).1} := by
    refine isClosed_eq (continuous_subtype_val.comp (h.continuous.comp (continuous_segmentTo hx)))
      (continuous_pi fun p => continuous_finsetSum _ fun u _ => ?_)
    exact (continuous_apply u).comp (continuous_subtype_val.comp (continuous_segmentTo hx))
  have h1 : (1 : I) ∈ closure (Set.Iio 1) := by
    rw [closure_Iio' ⟨0, zero_lt_one⟩]
    exact Set.self_mem_Iic
  have h2 := closure_minimal (fun r (hr : r < 1) => ?_) hc h1
  · have h3 : segmentTo hx 1 = x := Subtype.ext (by simp [segmentTo, ray])
    rw [Set.mem_ofPred_eq, h3] at h2
    rw [h2, markPoint_support_eq_markPoint]
  · have hr' : (r : ℝ) < 1 := hr
    refine (hE _ ⟨v, hv, ?_⟩).trans (markPoint_support_eq_markPoint κ _)
    have := mul_nonneg r.2.1 (x.2.1 v)
    simp only [segmentTo, ray, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    linarith

/-- The simplices of the closed stars go to simplices. -/
theorem support_apply_eq_image {x : P.Space} {v : ℕ} (hv : v ∈ E)
    (hx : insert v (P.support x.1) ∈ P.faces) :
    Q.support (h x).1 = (P.support x.1).image κ := by
  ext u
  rw [← ne_zero_iff_mem_support, apply_eq_markPoint hE hv hx, markPoint, mem_image, Ne,
    sum_eq_zero_iff_of_nonneg fun a _ => x.2.1 a]
  refine ⟨fun h => ?_, fun ⟨a, ha, hau⟩ h =>
    (mem_support.1 ha).2 (h a (mem_filter.2 ⟨ha, hau⟩))⟩
  by_contra h'
  exact h fun a ha => absurd ⟨a, mem_filter.1 ha⟩ h'

/-- The vertices of the closed stars go to vertices. -/
theorem apply_vertex_eq {v a : ℕ} (hv : v ∈ E) (ha : {v, a} ∈ P.faces) {x : P.Space}
    (hx : x.1 = Pi.single a 1) : (h x).1 = Pi.single (κ a) 1 := by
  have haP : a ∈ P.vertices := mem_vertices_of_mem ha (by simp)
  have hs : P.support x.1 = {a} := by rw [hx, support_single haP]
  rw [apply_eq_markPoint hE hv (by rw [hs]; exact ha), hs, hx, ← sum_smul_single, sum_singleton,
    Pi.single_eq_same, one_smul]

/-- The vertices of the closed stars go to different vertices. -/
theorem injOn_star : Set.InjOn κ {a | ∃ v ∈ E, {v, a} ∈ P.faces} := by
  rintro a ⟨v, hv, ha⟩ b ⟨w, hw, hb⟩ hab
  have haP : a ∈ P.vertices := mem_vertices_of_mem ha (by simp)
  have hbP : b ∈ P.vertices := mem_vertices_of_mem hb (by simp)
  have h1 := apply_vertex_eq hE hv ha (x := ⟨_, single_mem_points haP⟩) rfl
  have h2 := apply_vertex_eq hE hw hb (x := ⟨_, single_mem_points hbP⟩) rfl
  exact single_injective (congrArg Subtype.val
    (h.injective (Subtype.ext (h1.trans (hab ▸ h2.symm)))))

theorem apply_apply_of_ne {x : P.Space} {v : ℕ} (hv : v ∈ E) (hx : x.1 v ≠ 0) :
    (h x).1 (κ v) = x.1 v := by
  have hv' := (ne_zero_iff_mem_support x v).1 hx
  rw [hE x ⟨v, hv, hx⟩, markPoint]
  refine sum_eq_single_of_mem v (mem_filter.2 ⟨hv', rfl⟩) fun a ha hav => ?_
  have hf : ∀ a ∈ P.support x.1, {v, a} ∈ P.faces := fun a ha => P.isSome_of_subset x.2.2.2.1
    (insert_subset hv' (singleton_subset_iff.2 ha)) (insert_nonempty _ _)
  exact absurd (injOn_star hE ⟨v, hv, hf a (mem_filter.1 ha).1⟩ ⟨v, hv, hf v hv'⟩
    (mem_filter.1 ha).2) hav

/-- The coordinate at one of the vertices is that of the image at its image, so open stars go onto
open stars. -/
theorem apply_apply_eq (hEP : E ⊆ P.vertices) (x : P.Space) {v : ℕ} (hv : v ∈ E) :
    (h x).1 (κ v) = x.1 v := by
  by_contra hne
  have hx : x.1 v = 0 := by_contra fun hx => hne (apply_apply_of_ne hE hv hx)
  rw [hx] at hne
  have hs := (ne_zero_iff_mem_support (h x) (κ v)).1 hne
  have hy : insert (κ v) (Q.support (h x).1) ∈ Q.faces := by
    rw [insert_eq_of_mem hs]
    exact (h x).2.2.2.1
  -- the coordinate at `v` on the segment from the image of `v`
  let γ := segmentTo hy
  have hγ : ∀ r, 0 < (γ r).1 (κ v) := fun r => by
    have h1 : (γ r).1 (κ v) = (1 - r) + r * (h x).1 (κ v) := by simp [γ, segmentTo, ray]
    have h2 : 0 < (h x).1 (κ v) := ((h x).2.1 _).lt_of_ne' hne
    rcases r.2.2.lt_or_eq with hr | hr
    · exact h1 ▸ add_pos_of_pos_of_nonneg (sub_pos.2 hr) (mul_nonneg r.2.1 h2.le)
    · rwa [h1, hr, sub_self, zero_add, one_mul]
  let φ : I → ℝ := fun r => (h.symm (γ r)).1 v / (γ r).1 (κ v)
  have hφ : Continuous φ := by
    have hc := continuous_segmentTo hy
    exact ((continuous_apply v).comp (continuous_subtype_val.comp
      (h.symm.continuous.comp hc))).div ((continuous_apply (κ v)).comp
        (continuous_subtype_val.comp hc)) fun r => (hγ r).ne'
  have hφ01 : ∀ r, φ r = 0 ∨ φ r = 1 := fun r => by
    by_cases hr : (h.symm (γ r)).1 v = 0
    · exact Or.inl (by simp only [φ, hr, zero_div])
    · have := apply_apply_of_ne hE hv hr
      rw [h.apply_symm_apply] at this
      exact Or.inr (by simp only [φ, ← this, div_self (hγ r).ne'])
  have h0 : φ 0 = 1 := by
    have h1 : γ 0 = h ⟨_, single_mem_points (hEP hv)⟩ := Subtype.ext (by
      rw [apply_vertex_eq hE hv (a := v) (by rw [pair_eq_singleton]; exact hEP hv) rfl]
      simp [γ, segmentTo, ray])
    refine (hφ01 0).resolve_left fun h0 => (div_ne_zero ?_ (hγ 0).ne') h0
    rw [h1, h.symm_apply_apply]
    simp
  have h1 : φ 1 = 0 := by
    have h2 : γ 1 = h x := Subtype.ext (by simp [γ, segmentTo, ray])
    simp only [φ, h2, h.symm_apply_apply, hx, zero_div]
  obtain ⟨r, hr⟩ := intermediate_value_univ 1 0 hφ (show (1 / 2 : ℝ) ∈ _ by
    rw [h0, h1]; constructor <;> norm_num)
  rcases hφ01 r with h | h <;> norm_num [h] at hr

/-- The inverse is linear on the simplices at the images of the vertices. -/
theorem exists_symm_apply_eq_markPoint (hEP : E ⊆ P.vertices) :
    ∃ κ' : ℕ → ℕ, (∀ v ∈ E, κ' (κ v) = v) ∧
      ∀ y : Q.Space, (∃ v ∈ E, y.1 (κ v) ≠ 0) →
        (h.symm y).1 = markPoint κ' (Q.support y.1) y.1 := by
  classical
  have hinv := (injOn_star hE).leftInvOn_invFunOn
  refine ⟨_, fun v hv => hinv ⟨v, hv, by rw [pair_eq_singleton]; exact hEP hv⟩, fun y hy => ?_⟩
  obtain ⟨v, hv, hy⟩ := hy
  obtain ⟨x, rfl⟩ := h.surjective y
  rw [apply_apply_eq hE hEP x hv, ne_zero_iff_mem_support] at hy
  have hf : insert v (P.support x.1) ∈ P.faces := by rw [insert_eq_of_mem hy]; exact x.2.2.2.1
  rw [h.symm_apply_apply, support_apply_eq_image hE hv hf, apply_eq_markPoint hE hv hf,
    markPoint_markPoint fun a ha _ => mem_image_of_mem κ ha, ← sum_smul_single]
  refine ((evalAt_single x).symm.trans (evalAt_eq_sum P _ x (filter_subset _ _) subset_rfl)).trans
    (sum_congr rfl fun a ha => ?_)
  rw [Function.comp_apply, hinv ⟨v, hv, P.isSome_of_subset x.2.2.2.1
    (insert_subset hy (singleton_subset_iff.2 ha)) (insert_nonempty _ _)⟩]

end StratifiedComplex

open StratifiedComplex

namespace DefectBordism

variable {n : ℕ} {D : DefectData.{u} n} {M N : DefectObj D} {W W' : DefectBordism M N}

/-- The vertices of the ends are vertices of the bordism. -/
theorem endVertices_subset (W : DefectBordism M N) : W.endVertices ⊆ W.complex.vertices := by
  rintro _ (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
  · change ({W.inMap v} : Finset ℕ) ∈ W.complex.faces
    rw [← image_singleton, mem_faces, W.label_in _ hv]
    exact hv
  · change ({W.outMap v} : Finset ℕ) ∈ W.complex.faces
    rw [← image_singleton, mem_faces, W.label_out _ hv]
    exact hv

/-- The inverse of a homeomorphism that is linear near the ends is so, too. -/
theorem IsIdNearEnds.symm {g : W.complex.Space ≃ₜ W'.complex.Space} (hg : IsIdNearEnds W W' g) :
    IsIdNearEnds W' W g.symm := by
  obtain ⟨κ, hi, ho, hE⟩ := hg
  obtain ⟨κ', hκ', hE'⟩ := exists_symm_apply_eq_markPoint hE W.endVertices_subset
  refine ⟨κ', fun v hv => ?_, fun v hv => ?_, fun y hy => hE' y ?_⟩
  · rw [← hi v hv, hκ' _ (Or.inl ⟨v, hv, rfl⟩)]
  · rw [← ho v hv, hκ' _ (Or.inr ⟨v, hv, rfl⟩)]
  · obtain ⟨_, ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩, hy⟩ := hy
    · exact ⟨_, Or.inl ⟨v, hv, rfl⟩, by rwa [hi v hv]⟩
    · exact ⟨_, Or.inr ⟨v, hv, rfl⟩, by rwa [ho v hv]⟩

end DefectBordism

end DefectTQFT

end
