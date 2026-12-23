/-
A plane for the neighbourhood of a point of the boundary of the cube.
-/
import Canon.DefectTQFT.Gray.Picture
import Canon.Lemmas.DefectTQFT.Gray.Realise.AngularOrder
import Mathlib.Topology.Order.Lattice

/-!
# The boundary of the cube near one of its points

The normals of the faces at a point `p` of the boundary of the cube add up to a vector. Projection
along it maps the boundary near `p` bijectively onto a neighbourhood of the origin of a plane, and
turns the determinant of two vectors followed by this sum into their cross product.

## Main definitions and results

* `DefectTQFT.cubeNormals`, `DefectTQFT.starPlane`
* `DefectTQFT.det_eq_planeCross`, `DefectTQFT.eq_of_starPlane_eq`,
  `DefectTQFT.eventually_exists_starPlane`
-/

open Set Filter Topology

noncomputable section

namespace DefectTQFT

/-- The sum of the outward normals of the faces of the unit cube at a point. -/
def cubeNormals (p : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  if p i = 1 then 1 else if p i = 0 then -1 else 0

theorem cubeNormals_cases (p : Fin 3 → ℝ) (i : Fin 3) :
    (p i = 1 ∧ cubeNormals p i = 1) ∨ (p i = 0 ∧ cubeNormals p i = -1) ∨
      (p i ≠ 1 ∧ p i ≠ 0 ∧ cubeNormals p i = 0) := by
  unfold cubeNormals
  split_ifs with h h'
  exacts [.inl ⟨h, rfl⟩, .inr (.inl ⟨h', rfl⟩), .inr (.inr ⟨h, h', rfl⟩)]

theorem exists_cubeNormals_ne_zero {p : Fin 3 → ℝ} (hp : p ∈ cubeBoundary) :
    ∃ i, cubeNormals p i ≠ 0 := by
  obtain ⟨i, hi⟩ := hp.2
  refine ⟨i, ?_⟩
  rcases cubeNormals_cases p i with ⟨-, h⟩ | ⟨-, h⟩ | ⟨h1, h0, -⟩
  · simp [h]
  · simp [h]
  · exact absurd hi (by tauto)

/-- The projection along the normals at `p`, onto the first coordinate and the one across it when
no face of the first coordinate passes through `p`. -/
def starPlane (p : Fin 3 → ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ × ℝ where
  toFun u :=
    if cubeNormals p 0 = 0 then (u 0, u 1 * cubeNormals p 2 - u 2 * cubeNormals p 1)
    else (u 1 - cubeNormals p 0 * cubeNormals p 1 * u 0,
      cubeNormals p 0 * u 2 - cubeNormals p 2 * u 0)
  map_add' u w := by
    split_ifs <;> ext <;> simp <;> ring
  map_smul' r u := by
    split_ifs <;> ext <;> simp <;> ring

theorem starPlane_apply {p : Fin 3 → ℝ} (h : cubeNormals p 0 = 0) (u : Fin 3 → ℝ) :
    starPlane p u = (u 0, u 1 * cubeNormals p 2 - u 2 * cubeNormals p 1) :=
  if_pos h

theorem starPlane_apply' {p : Fin 3 → ℝ} (h : cubeNormals p 0 ≠ 0) (u : Fin 3 → ℝ) :
    starPlane p u = (u 1 - cubeNormals p 0 * cubeNormals p 1 * u 0,
      cubeNormals p 0 * u 2 - cubeNormals p 2 * u 0) :=
  if_neg h

/-- Two vectors followed by the normals have the determinant of their projections. -/
theorem det_eq_planeCross (p u w : Fin 3 → ℝ) :
    (Matrix.of ![u, w, cubeNormals p]).det = planeCross (starPlane p u) (starPlane p w) := by
  by_cases h : cubeNormals p 0 = 0
  · simp [starPlane_apply h, planeCross, Matrix.det_fin_three, h]
    ring
  · have h1 : cubeNormals p 0 * cubeNormals p 0 = 1 := by
      rcases cubeNormals_cases p 0 with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, -, e⟩ <;> simp [e] at h ⊢
    simp [starPlane_apply' h, planeCross, Matrix.det_fin_three]
    linear_combination (-(cubeNormals p 1 * (u 2 * w 0 - u 0 * w 2))) * h1

/-- Only multiples of the normals project to zero. -/
theorem exists_eq_smul_of_starPlane_eq_zero {p : Fin 3 → ℝ} (hp : p ∈ cubeBoundary)
    {u : Fin 3 → ℝ} (hu : starPlane p u = 0) : ∃ t : ℝ, u = t • cubeNormals p := by
  by_cases h : cubeNormals p 0 = 0
  · rw [starPlane_apply h, Prod.mk_eq_zero] at hu
    obtain ⟨h0, h12⟩ := hu
    rcases cubeNormals_cases p 1 with ⟨-, e1⟩ | ⟨-, e1⟩ | ⟨-, -, e1⟩
    · refine ⟨u 1, funext fun i => ?_⟩
      rw [e1] at h12
      fin_cases i <;> simp [h, h0, e1]
      linarith
    · refine ⟨-u 1, funext fun i => ?_⟩
      rw [e1] at h12
      fin_cases i <;> simp [h, h0, e1]
      linarith
    · obtain ⟨i, hi⟩ := exists_cubeNormals_ne_zero hp
      rcases cubeNormals_cases p 2 with ⟨-, e2⟩ | ⟨-, e2⟩ | ⟨-, -, e2⟩
      · refine ⟨u 2, funext fun i => ?_⟩
        rw [e1, e2] at h12
        fin_cases i <;> simp [h, h0, e1, e2]
        linarith
      · refine ⟨-u 2, funext fun i => ?_⟩
        rw [e1, e2] at h12
        fin_cases i <;> simp [h, h0, e1, e2]
        linarith
      · fin_cases i <;> simp_all
  · rw [starPlane_apply' h, Prod.mk_eq_zero] at hu
    obtain ⟨h1, h2⟩ := hu
    rcases cubeNormals_cases p 0 with ⟨-, e0⟩ | ⟨-, e0⟩ | ⟨-, -, e0⟩
    · refine ⟨u 0, funext fun i => ?_⟩
      rw [e0] at h1 h2
      fin_cases i <;> simp [e0] <;> linarith
    · refine ⟨-u 0, funext fun i => ?_⟩
      rw [e0] at h1 h2
      fin_cases i <;> simp [e0] <;> linarith
    · exact absurd e0 h

/-- In the faces at `p` the projection is injective. -/
theorem eq_of_starPlane_eq {p q q' : Fin 3 → ℝ} (hp : p ∈ cubeBoundary)
    (hq : ∀ i, q i ∈ Icc (0 : ℝ) 1) (hq' : ∀ i, q' i ∈ Icc (0 : ℝ) 1)
    (hi : ∃ i, cubeNormals p i ≠ 0 ∧ q i = p i) (hj : ∃ j, cubeNormals p j ≠ 0 ∧ q' j = p j)
    (h : starPlane p (q - p) = starPlane p (q' - p)) : q = q' := by
  obtain ⟨t, ht⟩ := exists_eq_smul_of_starPlane_eq_zero hp (u := q' - q) (by
    rw [show q' - q = (q' - p) - (q - p) by abel, map_sub, h, sub_self])
  suffices t = 0 by
    rw [this, zero_smul, sub_eq_zero] at ht
    exact ht.symm
  obtain ⟨i, hi0, hqi⟩ := hi
  obtain ⟨j, hj0, hqj⟩ := hj
  have e1 := congrFun ht i
  have e2 := congrFun ht j
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at e1 e2
  have h1 := hq' i
  have h2 := hq j
  rcases cubeNormals_cases p i with ⟨a, b⟩ | ⟨a, b⟩ | ⟨-, -, b⟩ <;>
    rcases cubeNormals_cases p j with ⟨a', b'⟩ | ⟨a', b'⟩ | ⟨-, -, b'⟩ <;>
    first
      | exact absurd b hi0
      | exact absurd b' hj0
      | (rw [b] at e1; rw [b'] at e2; rw [a] at hqi; rw [a'] at hqj; linarith
        [h1.1, h1.2, h2.1, h2.2])

/-- Near `p` the boundary covers a neighbourhood of the origin of the plane. -/
theorem eventually_exists_starPlane {p : Fin 3 → ℝ} (hp : p ∈ cubeBoundary) {W : Set (Fin 3 → ℝ)}
    (hW : W ∈ 𝓝 p) :
    ∀ᶠ u in 𝓝 (0 : ℝ × ℝ), ∃ q ∈ cubeBoundary, q ∈ W ∧ starPlane p (q - p) = u := by
  classical
  set d := cubeNormals p with hd
  set s := Finset.univ.filter fun i => d i ≠ 0
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := exists_cubeNormals_ne_zero hp
    exact ⟨i, by simpa [s] using hi⟩
  let lift : ℝ × ℝ → Fin 3 → ℝ := fun u =>
    if d 0 = 0 then ![u.1, u.2 * d 2 / (d 1 * d 1 + d 2 * d 2),
      -(u.2 * d 1) / (d 1 * d 1 + d 2 * d 2)]
    else ![0, u.1, d 0 * u.2]
  let t : ℝ × ℝ → ℝ := fun u => s.sup' hs fun i => d i * lift u i
  let F : ℝ × ℝ → Fin 3 → ℝ := fun u => p + (lift u - t u • d)
  have hlift : Continuous lift := by
    refine continuous_pi fun i => ?_
    by_cases h : d 0 = 0 <;> simp only [lift, h, if_true, if_false] <;> fin_cases i <;>
      simp <;> fun_prop
  have hF : Continuous F := by
    refine continuous_const.add (hlift.sub (Continuous.smul (f := t) ?_ continuous_const))
    exact Continuous.finset_sup'_apply hs fun i _ =>
      continuous_const.mul ((continuous_apply i).comp hlift)
  have hlift0 : lift 0 = 0 := by
    by_cases h : d 0 = 0 <;> simp [lift, h]
  have hF0 : F 0 = p := by
    simp [F, t, hlift0]
  have hproj : ∀ u, starPlane p (F u - p) = u := fun u => by
    have hd0 : starPlane p d = 0 := by
      by_cases h : d 0 = 0
      · simp [starPlane_apply (p := p) h, hd]
        constructor <;> [exact h; ring]
      · have h1 : d 0 * d 0 = 1 := by
          rcases cubeNormals_cases p 0 with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, -, e⟩ <;> simp [hd, e] at h ⊢
        rw [starPlane_apply' (p := p) h, Prod.mk_eq_zero]
        constructor
        · linear_combination (-(d 1)) * h1
        · ring
    rw [show F u - p = lift u - t u • d by simp [F], map_sub, map_smul, hd0, smul_zero, sub_zero]
    by_cases h : d 0 = 0
    · have hne : d 1 * d 1 + d 2 * d 2 ≠ 0 := by
        intro h0
        obtain ⟨i, hi⟩ := exists_cubeNormals_ne_zero hp
        have h1 : d 1 = 0 := mul_self_eq_zero.1 (le_antisymm
          (by linarith [mul_self_nonneg (d 2)]) (mul_self_nonneg _))
        have h2 : d 2 = 0 := mul_self_eq_zero.1 (le_antisymm
          (by linarith [mul_self_nonneg (d 1)]) (mul_self_nonneg _))
        fin_cases i <;> simp_all
      rw [starPlane_apply (p := p) h]
      simp only [lift, h, if_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine Prod.ext rfl ?_
      simp only [← hd]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, div_eq_iff hne]
      ring
    · have h1 : d 0 * d 0 = 1 := by
        rcases cubeNormals_cases p 0 with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, -, e⟩ <;> simp [hd, e] at h ⊢
      rw [starPlane_apply' (p := p) h]
      simp only [lift, h, if_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine Prod.ext ?_ ?_ <;> simp [← hd]
      rw [← mul_assoc, h1, one_mul]
  have hnear : ∀ᶠ u in 𝓝 (0 : ℝ × ℝ), F u ∈ W ∧ ∀ i, |F u i - p i| < 1 ∧
      (d i = 0 → F u i ∈ Icc (0 : ℝ) 1) := by
    refine ((hF.tendsto' 0 p hF0).eventually hW).and (eventually_all.2 fun i => ?_)
    have hFi : Tendsto (fun u => F u i) (𝓝 0) (𝓝 (p i)) :=
      ((continuous_apply i).comp hF).tendsto' 0 (p i) (congrFun hF0 i)
    refine ((hFi.sub_const (p i)).abs.eventually_lt_const (by simp)).and ?_
    rcases cubeNormals_cases p i with ⟨-, e⟩ | ⟨-, e⟩ | ⟨h1, h0, -⟩
    · exact .of_forall fun u hu => absurd hu (by rw [hd, e]; norm_num)
    · exact .of_forall fun u hu => absurd hu (by rw [hd, e]; norm_num)
    · exact (hFi.eventually (Ioo_mem_nhds ((hp.1 i).1.lt_of_ne' h0) ((hp.1 i).2.lt_of_ne h1))).mono
        fun u hu _ => Ioo_subset_Icc_self hu
  filter_upwards [hnear] with u ⟨huW, hu⟩
  refine ⟨F u, ⟨fun i => ?_, ?_⟩, huW, hproj u⟩
  · obtain ⟨habs, hin⟩ := hu i
    rw [abs_lt] at habs
    have hle : d i ≠ 0 → d i * lift u i ≤ t u := fun h =>
      Finset.le_sup' (fun i => d i * lift u i) (by simpa [s] using h)
    have he : F u i = p i + (lift u i - t u * d i) := by simp [F]
    rcases cubeNormals_cases p i with ⟨a, b⟩ | ⟨a, b⟩ | ⟨-, -, b⟩
    · have := hle (by simp [hd, b])
      simp only [hd, b] at this he
      rw [he, a] at habs ⊢
      constructor <;> linarith
    · have := hle (by simp [hd, b])
      simp only [hd, b] at this he
      rw [he, a] at habs ⊢
      constructor <;> linarith
    · exact hin b
  · obtain ⟨i, hi, hti⟩ := Finset.exists_mem_eq_sup' hs fun i => d i * lift u i
    have hdi : d i ≠ 0 := by simpa [s] using hi
    have he : F u i = p i + (lift u i - d i * lift u i * d i) := by
      simp only [F, t, hti]; simp
    rcases cubeNormals_cases p i with ⟨a, b⟩ | ⟨a, b⟩ | ⟨-, -, b⟩
    · exact ⟨i, .inr (by rw [he, a, hd, b]; ring)⟩
    · exact ⟨i, .inl (by rw [he, a, hd, b]; ring)⟩
    · exact absurd b hdi

end DefectTQFT

end
