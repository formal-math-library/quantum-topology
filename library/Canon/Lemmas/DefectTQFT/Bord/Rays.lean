/-
Rays at a vertex and the standard realisation of a complex.
-/
import Canon.Lemmas.DefectTQFT.Bord.Cone
import Canon.Lemmas.DefectTQFT.Bord.MapLaws
import Canon.Lemmas.DefectTQFT.Gray.Engine.Chart
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.LinearAlgebra.Pi

/-!
# Rays at a vertex

* `DefectTQFT.StratifiedComplex.realisation`: a complex as a simplicial complex in `ℕ → ℝ`, each
  vertex at its unit vector.
* `DefectTQFT.StratifiedComplex.ray`: the point at height `r` of the ray from a vertex towards a
  point.
* `DefectTQFT.StratifiedComplex.frameDet_ray`: the determinant of an apex followed by points on
  rays to a tuple of the base.
-/

open Set Finset

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P : StratifiedComplex L c}

/-- The hull of the unit vectors of a set of vertices. -/
theorem mem_convexHull_single [DecidableEq (ℕ → ℝ)] {s : Finset ℕ} {x : ℕ → ℝ} :
    x ∈ convexHull ℝ ((s.image fun k => (Pi.single k 1 : ℕ → ℝ)) : Set (ℕ → ℝ)) ↔
      (∀ k, 0 ≤ x k) ∧ (∀ k ∉ s, x k = 0) ∧ ∑ k ∈ s, x k = 1 := by
  classical
  constructor
  · intro hx
    have hsub : convexHull ℝ ((s.image fun k => (Pi.single k 1 : ℕ → ℝ)) : Set (ℕ → ℝ)) ⊆
        {x | (∀ k, 0 ≤ x k) ∧ (∀ k ∉ s, x k = 0) ∧ ∑ k ∈ s, x k = 1} := by
      refine convexHull_min (fun y hy => ?_) ?_
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
        exact ⟨fun j => by by_cases h : j = k <;> simp [h],
          fun j hj => Pi.single_eq_of_ne (fun h => hj (by rw [h]; exact hk)) _,
          by simp [Finset.sum_pi_single', hk]⟩
      · rintro y ⟨hy0, hy1, hy2⟩ z ⟨hz0, hz1, hz2⟩ a b ha hb hab
        exact ⟨fun k => add_nonneg (mul_nonneg ha (hy0 k)) (mul_nonneg hb (hz0 k)),
          fun k hk => by simp [hy1 k hk, hz1 k hk],
          by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hy2, hz2, hab]⟩
    exact hsub hx
  · rintro ⟨h0, h1, h2⟩
    have hx : x = ∑ k ∈ s, x k • (Pi.single k 1 : ℕ → ℝ) := funext fun j => by
      by_cases hj : j ∈ s <;> simp [Finset.sum_apply, Pi.single_apply, hj, h1]
    rw [hx]
    exact (convex_convexHull ℝ _).sum_mem (fun k _ => h0 k) h2 fun k hk =>
      subset_convexHull ℝ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hk))

theorem single_injective : Function.Injective fun k => (Pi.single k 1 : ℕ → ℝ) := fun a b h => by
  by_contra hab
  simpa [hab] using congrFun h a

open Classical in
/-- The complex in `ℕ → ℝ`, each vertex at its unit vector. -/
def realisation (P : StratifiedComplex L c) : Geometry.SimplicialComplex ℝ (ℕ → ℝ) :=
  .ofErase (insert ∅ ((fun s => s.image fun k => (Pi.single k 1 : ℕ → ℝ)) '' P.faces))
    (by
      rintro σ (rfl | ⟨s, -, rfl⟩)
      · have : IsEmpty ((∅ : Finset (ℕ → ℝ)) : Type) := ⟨fun x => Finset.notMem_empty _ x.2⟩
        exact affineIndependent_of_subsingleton ℝ _
      · have h := (Pi.linearIndependent_single_one ℕ ℝ).linearIndepOn_id.mono
          (t := Set.range fun k => (Pi.single k 1 : ℕ → ℝ)) subset_rfl
        refine ((h.mono fun x hx => ?_).linearIndependent).affineIndependent
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
        exact ⟨k, rfl⟩)
    (by
      intro σ τ hτσ hσ
      rcases τ.eq_empty_or_nonempty with rfl | hτ
      · exact Set.mem_insert _ _
      rcases hσ with rfl | ⟨s, hs, rfl⟩
      · exact absurd (subset_empty.1 hτσ) hτ.ne_empty
      obtain ⟨t, hts, rfl⟩ := Finset.subset_image_iff.1 hτσ
      exact Or.inr ⟨t, P.isSome_of_subset hs hts (Finset.image_nonempty.1 hτ), rfl⟩)
    (by
      rintro σ (rfl | ⟨s, -, rfl⟩) τ (rfl | ⟨t, -, rfl⟩) x ⟨hxs, hxt⟩
      · simp at hxs
      · simp at hxs
      · simp at hxt
      rw [mem_convexHull_single] at hxs hxt
      rw [← Finset.coe_inter, ← Finset.image_inter _ _ single_injective, mem_convexHull_single]
      exact ⟨hxs.1, fun k hk => by
          by_cases hks : k ∈ s
          · exact hxt.2.1 k fun hkt => hk (Finset.mem_inter.2 ⟨hks, hkt⟩)
          · exact hxs.2.1 k hks,
        (Finset.sum_subset Finset.inter_subset_left fun k hk hk' => hxt.2.1 k fun hkt =>
          hk' (Finset.mem_inter.2 ⟨hk, hkt⟩)).trans hxs.2.2⟩)

open Classical in
/-- The simplices of the realisation. -/
theorem mem_faces_realisation {σ : Finset (ℕ → ℝ)} :
    σ ∈ P.realisation.faces ↔ ∃ s ∈ P.faces, s.image (fun k => (Pi.single k 1 : ℕ → ℝ)) = σ := by
  change σ ∈ (insert ∅ _ : Set (Finset (ℕ → ℝ))) \ {∅} ↔ _
  refine ⟨fun h => h.1.resolve_left h.2, fun h => ⟨Or.inr h, ?_⟩⟩
  obtain ⟨s, hs, rfl⟩ := h
  exact (nonempty_of_mem_faces hs).image _ |>.ne_empty

open Classical in
theorem finite_faces_realisation (P : StratifiedComplex L c) : P.realisation.faces.Finite :=
  (P.finite_faces.image _).subset fun _ hσ => mem_faces_realisation.1 hσ

open Classical in
/-- The realisation has the points of the complex. -/
theorem space_realisation (P : StratifiedComplex L c) : P.realisation.space = P.points := by
  ext x
  rw [Geometry.SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨σ, hσ, hx⟩
    obtain ⟨s, hs, rfl⟩ := mem_faces_realisation.1 hσ
    obtain ⟨h0, h1, h2⟩ := mem_convexHull_single.1 hx
    exact mem_points_of_mem_faces hs h0 h1 h2
  · intro hx
    refine ⟨_, mem_faces_realisation.2 ⟨_, hx.2.2.1, rfl⟩, mem_convexHull_single.2
      ⟨hx.1, fun k hk => eq_zero_of_support_subset ⟨x, hx⟩ subset_rfl hk,
        sum_eq_one P ⟨x, hx⟩ (Finset.filter_subset _ _) subset_rfl⟩⟩

/-- A point is the combination of the unit vectors at the vertices. -/
theorem evalAt_single (x : P.Space) :
    evalAt P (fun k => (Pi.single k 1 : ℕ → ℝ)) x = x.1 := funext fun j => by
  by_cases hj : j ∈ P.vertexFinset
  · simp [evalAt, Finset.sum_apply, Pi.single_apply, hj]
  · simp [evalAt, Finset.sum_apply, Pi.single_apply, hj, x.2.2.1 j hj]

/-- An affine map on the realisation is given by its values at unit vectors. -/
theorem continuous_affine_comp (a : (ℕ → ℝ) →ᵃ[ℝ] (ℕ → ℝ)) :
    Continuous fun x : P.Space => a x.1 := by
  have h : (fun x : P.Space => a x.1) =
      fun x => ∑ k ∈ P.vertexFinset, x.1 k • a.linear (Pi.single k 1) + a 0 := funext fun x => by
    conv_lhs => rw [← evalAt_single x, congrFun a.decomp _]
    simp [evalAt, map_sum, map_smul]
  rw [h]
  exact (continuous_finsetSum _ fun k _ =>
    ((continuous_apply k).comp continuous_subtype_val).smul continuous_const).add continuous_const

/-- The point at height `r` of the ray from the vertex `w` towards `z`. -/
def ray (w : ℕ) (r : ℝ) (z : ℕ → ℝ) : ℕ → ℝ := (1 - r) • Pi.single w 1 + r • z

theorem ray_self {w : ℕ} {z : ℕ → ℝ} (hz : z w = 0) (r : ℝ) : ray w r z w = 1 - r := by
  simp [ray, hz]

theorem ray_of_ne {w k : ℕ} (hk : k ≠ w) (r : ℝ) (z : ℕ → ℝ) : ray w r z k = r * z k := by
  simp [ray, hk]

theorem ray_zero (w : ℕ) (z : ℕ → ℝ) : ray w 0 z = Pi.single w 1 := by simp [ray]

theorem ray_comp (w : ℕ) (r s : ℝ) (z : ℕ → ℝ) :
    (1 - s) • Pi.single w 1 + s • ray w r z = ray w (s * r) z := by
  funext k
  simp [ray]
  ring

/-- An affine map takes a point of a ray to the same mean of the images. -/
theorem map_ray (a : (ℕ → ℝ) →ᵃ[ℝ] (ℕ → ℝ)) (w : ℕ) (r : ℝ) (z : ℕ → ℝ) :
    a (ray w r z) = (1 - r) • a (Pi.single w 1) + r • a z :=
  Convex.combo_affine_apply (sub_add_cancel 1 r)

/-- A point of a ray towards a mean is the mean of the points of the rays. -/
theorem ray_sum {ι : Type*} [Fintype ι] {a : ι → ℝ} (ha : ∑ i, a i = 1) {w : ℕ} {r : ℝ}
    (x : ι → ℕ → ℝ) : ray w r (∑ i, a i • x i) = ∑ i, a i • ray w r (x i) := by
  simp only [ray, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul, ← Finset.sum_smul,
    ← Finset.sum_mul, ha, one_mul, mul_comm r]

theorem apply_eq_zero_of_link {w : ℕ} (z : (P.link w).Space) : z.1 w = 0 :=
  eq_zero_of_support_subset z subset_rfl (mem_faces_link.1 z.2.2.2.1).1

theorem ray_mem_points {w : ℕ} (z : (P.link w).Space) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    ray w r z.1 ∈ P.points := by
  classical
  obtain ⟨hw, -, hf⟩ := mem_faces_link.1 z.2.2.2.1
  refine mem_points_of_mem_faces hf (fun k => ?_) (fun k hk => ?_) ?_
  · by_cases hk : k = w
    · rw [hk, ray_self (apply_eq_zero_of_link z)]; linarith
    · rw [ray_of_ne hk]; exact mul_nonneg h0 (z.2.1 k)
  · obtain ⟨hkw, hkz⟩ := not_or.1 (mt Finset.mem_insert.2 hk)
    rw [ray_of_ne hkw, eq_zero_of_support_subset z subset_rfl hkz, mul_zero]
  · rw [Finset.sum_insert hw, ray_self (apply_eq_zero_of_link z),
      Finset.sum_congr rfl fun k hk => ray_of_ne (ne_of_mem_of_not_mem hk hw) r z.1,
      ← Finset.mul_sum,
      sum_eq_one _ z (s := (P.link w).support z.1) (Finset.filter_subset _ _) subset_rfl]
    ring

theorem support_ray {w : ℕ} (z : (P.link w).Space) {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    P.support (ray w r z.1) = insert w ((P.link w).support z.1) := by
  classical
  ext k
  rw [← ne_zero_iff_mem_support (⟨_, ray_mem_points z h0.le h1.le⟩ : P.Space), Finset.mem_insert,
    ← ne_zero_iff_mem_support]
  change ray w r z.1 k ≠ 0 ↔ _
  by_cases hk : k = w
  · simp [hk, ray_self (apply_eq_zero_of_link z), sub_ne_zero.2 h1.ne']
  · simp [hk, ray_of_ne hk, h0.ne']

/-- The stratum of a point inside a ray is that of its direction. -/
theorem labelAt_ray {w : ℕ} (z : (P.link w).Space) {r : ℝ} (h0 : 0 < r) (h1 : r < 1)
    (y : P.Space) (hy : y.1 = ray w r z.1) : P.labelAt y = (P.link w).labelAt z := by
  rw [labelAt, labelAt, label_link_of_mem z.2.2.2.1, hy, support_ray z h0 h1]

/-- A point of the open star of a vertex, other than the vertex, lies inside a ray. -/
theorem exists_eq_ray {w : ℕ} (x : P.Space) (hw : 0 < x.1 w) (hne : x.1 ≠ Pi.single w 1) :
    ∃ (z : (P.link w).Space) (r : ℝ), 0 < r ∧ r < 1 ∧ r = 1 - x.1 w ∧ x.1 = ray w r z.1 := by
  classical
  have hws : w ∈ P.support x.1 := (ne_zero_iff_mem_support x w).1 hw.ne'
  have hsum : ∑ k ∈ P.support x.1, x.1 k = 1 :=
    sum_eq_one P x (Finset.filter_subset _ _) subset_rfl
  rw [← Finset.add_sum_erase _ _ hws] at hsum
  have hle : 0 ≤ ∑ k ∈ (P.support x.1).erase w, x.1 k := Finset.sum_nonneg fun k _ => x.2.1 k
  have hlt : x.1 w < 1 := by
    refine lt_of_le_of_ne (by linarith) fun h => hne (funext fun k => ?_)
    rcases eq_or_ne k w with rfl | hk
    · simpa using h
    rw [Pi.single_eq_of_ne hk]
    by_contra hk0
    exact hk0 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => x.2.1 j).1 (by linarith) k
      (Finset.mem_erase.2 ⟨hk, (ne_zero_iff_mem_support x k).1 hk0⟩))
  have hr : (0 : ℝ) < 1 - x.1 w := by linarith
  let z : ℕ → ℝ := fun k => if k = w then 0 else x.1 k / (1 - x.1 w)
  have hz : z ∈ (P.link w).points := by
    refine mem_points_of_mem_faces (s := (P.support x.1).erase w) (mem_faces_link.2
      ⟨Finset.notMem_erase w _, ?_, ?_⟩) (fun k => ?_) (fun k hk => ?_) ?_
    · by_contra h
      rw [Finset.not_nonempty_iff_eq_empty.1 h, Finset.sum_empty, add_zero] at hsum
      exact hlt.ne hsum
    · rw [Finset.insert_erase hws]
      exact x.2.2.2.1
    · simp only [z]
      split_ifs
      exacts [le_rfl, div_nonneg (x.2.1 k) hr.le]
    · simp only [z]
      split_ifs with h
      · rfl
      · rw [eq_zero_of_support_subset x subset_rfl fun hk' => hk (Finset.mem_erase.2 ⟨h, hk'⟩),
          zero_div]
    · rw [Finset.sum_congr rfl fun k hk => if_neg (Finset.mem_erase.1 hk).1, ← Finset.sum_div,
        div_eq_one_iff_eq hr.ne']
      linarith
  refine ⟨⟨z, hz⟩, 1 - x.1 w, hr, by linarith, rfl, funext fun k => ?_⟩
  rcases eq_or_ne k w with rfl | hk
  · rw [ray_self (by simp [z])]; ring
  · rw [ray_of_ne hk]
    simp only [z, if_neg hk]
    field_simp

/-- Points on the rays from one vertex with the same data are the same. -/
theorem eq_of_ray_eq {w : ℕ} {z z' : (P.link w).Space} {r r' : ℝ} (hr : r ≠ 0)
    (h : ray w r z.1 = ray w r' z'.1) : r = r' ∧ z = z' := by
  have h1 := congrFun h w
  rw [ray_self (apply_eq_zero_of_link z), ray_self (apply_eq_zero_of_link z')] at h1
  obtain rfl : r = r' := by linarith
  refine ⟨rfl, Subtype.ext (funext fun k => ?_)⟩
  rcases eq_or_ne k w with rfl | hk
  · rw [apply_eq_zero_of_link, apply_eq_zero_of_link]
  · have h2 := congrFun h k
    rw [ray_of_ne hk, ray_of_ne hk] at h2
    exact mul_left_cancel₀ hr h2

/-- The determinant of an apex followed by points on rays towards a tuple of the base. -/
theorem frameDet_ray {k : ℕ} {s : Finset ℕ} (hs : s.card = k) {v : ℕ} (hv : v ∉ s)
    (hs' : (insert v s).card = k + 1) (r : Fin k → ℝ) (x : Fin k → ℕ → ℝ) :
    frameDet (insert v s) hs' (Fin.cons (Pi.single v 1) fun i => ray v (r i) (x i)) =
      (((shuffleSign s {v} : ℤˣ) : ℤ) : ℝ) * (-1) ^ k * (∏ i, r i) * frameDet s hs x := by
  classical
  have hexp := frameDet_expand (a := v) hs' (Finset.mem_insert_self v s)
    (show ((insert v s).erase v).card = k by rw [Finset.erase_insert hv, hs])
    (Fin.cons (Pi.single v 1) fun i => ray v (r i) (x i))
  rw [hexp]
  have he : (insert v s).erase v = s := Finset.erase_insert hv
  have key : ∀ (t : Finset ℕ) (ht : t.card = k), t = s →
      ∀ p : Fin (k + 1) → ℕ → ℝ, p 0 = Pi.single v 1 → (∀ i, p i.succ = ray v (r i) (x i)) →
      ∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) * p i v * frameDet t ht (fun j => p (i.succAbove j)) =
        (∏ i, r i) * frameDet s hs x := by
    rintro t ht rfl p h0 hsucc
    rw [Fin.sum_univ_succ, Finset.sum_eq_zero fun i _ => ?_, add_zero, h0]
    · simp only [Fin.val_zero, pow_zero, one_mul, Pi.single_eq_same, Fin.succAbove_zero, hsucc,
        frameDet]
      rw [← Matrix.det_diagonal, ← Matrix.det_mul]
      congr 1
      ext i j
      rw [Matrix.diagonal_mul]
      simp only [Matrix.of_apply]
      exact ray_of_ne (ne_of_mem_of_not_mem (Finset.orderEmbOfFin_mem t ht j) hv) _ _
    · have hrow : frameDet t ht (fun j => p (i.succ.succAbove j)) = 0 := by
        obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (Fin.succ_ne_zero i).symm
        refine Matrix.det_eq_zero_of_row_eq_zero j fun l => ?_
        simp only [Matrix.of_apply, hj, h0]
        exact Pi.single_eq_of_ne (ne_of_mem_of_not_mem (Finset.orderEmbOfFin_mem t ht l) hv) _
      rw [hrow, mul_zero]
  rw [key _ _ he _ (Fin.cons_zero _ _) fun i => Fin.cons_succ _ _ i, he]
  ring

end DefectTQFT.StratifiedComplex

end
