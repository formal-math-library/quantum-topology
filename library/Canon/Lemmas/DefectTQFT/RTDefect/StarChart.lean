/-
Plane charts around the vertices of triangulated surfaces.
-/
import Canon.Lemmas.FurtherNotions.RTDefect.SphereCycles
import Canon.Lemmas.Topology.InvarianceOfDomainPlane
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The star of a vertex in the plane

The open star of a vertex `v` of a triangulated sphere is carried into the plane by the map that is
linear on every triangle and carries the edges at `v` to rays from the origin at equal angles.

## Main definition and results

* `DefectTQFT.RTDefect.starMap C`: this map.
* `DefectTQFT.RTDefect.injOn_starMap`, `DefectTQFT.RTDefect.exists_closedBall_subset_starMap`: it is
  a chart at `v`.
-/

open Finset DefectTQFT.StratifiedComplex

noncomputable section

universe u

namespace DefectTQFT.RTDefect

variable {L : Fin 4 → Type u} {S : StratifiedComplex L 1} {v : ℕ} (C : CyclicOrder (S.link v))

/-- The roots of unity that the neighbours of `v` go to. -/
def starRoot (i : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * i / C.size)

theorem starRoot_mod (i : ℕ) : starRoot C (i % C.size) = starRoot C i := by
  have hn : (C.size : ℂ) ≠ 0 := Nat.cast_ne_zero.2 C.size_pos.ne'
  have h : (i : ℂ) = (i % C.size : ℕ) + C.size * (i / C.size : ℕ) := by
    exact_mod_cast (Nat.mod_add_div i C.size).symm
  rw [starRoot, starRoot, h, show 2 * (Real.pi : ℂ) * Complex.I * ((i % C.size : ℕ) +
    C.size * (i / C.size : ℕ)) / C.size = 2 * Real.pi * Complex.I * (i % C.size : ℕ) / C.size +
      (i / C.size : ℕ) * (2 * Real.pi * Complex.I) by field_simp, Complex.exp_add,
    Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- The map of the realisation to the plane that is linear on every triangle and carries the
neighbours of `v`, in their order, to the roots of unity, and all other vertices to `0`. -/
def starMap (x : S.Space) : ℂ :=
  ∑ i ∈ range C.size, (x.1 (C.vertex i) : ℂ) * starRoot C i

/-- It is continuous. -/
theorem continuous_starMap : Continuous (starMap C) :=
  continuous_finsetSum _ fun _ _ => (Complex.continuous_ofReal.comp
    ((continuous_apply _).comp continuous_subtype_val)).mul continuous_const

/-- It is linear on the triangles at `v`. -/
theorem starMap_eq {x : S.Space} {i : ℕ}
    (hx : S.support x.1 ⊆ {v, C.vertex i, C.vertex (i + 1)}) :
    starMap C x =
      x.1 (C.vertex i) * starRoot C i + x.1 (C.vertex (i + 1)) * starRoot C (i + 1) := by
  have hi := Nat.mod_lt i C.size_pos
  have hi' := Nat.mod_lt (i + 1) C.size_pos
  rw [starMap, ← Finset.sum_subset (s₁ := {i % C.size, (i + 1) % C.size}), sum_pair, starRoot_mod,
    starRoot_mod, C.periodic.map_mod_nat, C.periodic.map_mod_nat]
  · exact fun h => C.vertex_ne_succ i (C.vertex_eq_iff.2 h)
  · intro k hk
    rcases mem_insert.1 hk with rfl | hk
    · exact mem_range.2 hi
    · exact mem_range.2 (mem_singleton.1 hk ▸ hi')
  · intro k hk hk'
    rw [eq_zero_of_support_subset x hx, Complex.ofReal_zero, zero_mul]
    simp only [mem_insert, mem_singleton, not_or] at hk' ⊢
    refine ⟨(FurtherNotions.RTDefect.ne_vertex C k).symm, fun h => hk'.1 ?_, fun h => hk'.2 ?_⟩
    · rw [← C.vertex_eq_iff.1 h, Nat.mod_eq_of_lt (mem_range.1 hk)]
    · rw [← C.vertex_eq_iff.1 h, Nat.mod_eq_of_lt (mem_range.1 hk)]

/-- Edges at the vertex go to rays. -/
theorem starMap_edge {x : S.Space} {i : ℕ} (hx : S.support x.1 ⊆ {v, C.vertex i}) :
    starMap C x = x.1 (C.vertex i) * Complex.exp (2 * Real.pi * Complex.I * i / C.size) := by
  change _ = _ * starRoot C i
  rw [starMap_eq C (i := i) (hx.trans (insert_subset_insert _ (by simp))),
    eq_zero_of_support_subset x hx (v := C.vertex (i + 1)), Complex.ofReal_zero, zero_mul, add_zero]
  simpa using ⟨(FurtherNotions.RTDefect.ne_vertex C (i + 1)).symm, (C.vertex_ne_succ i).symm⟩

/-- The angle between neighbouring rays. -/
theorem angle_pos_lt : 0 < 2 * Real.pi / C.size ∧ 2 * Real.pi / C.size < Real.pi := by
  have h₃ : (3 : ℝ) ≤ C.size := by exact_mod_cast C.three_le
  have hp := Real.pi_pos
  refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

/-- A positive combination of neighbouring roots lies in the sector between them. -/
theorem exists_sector {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (i : ℕ) : ∃ ρ : ℝ, 0 < ρ ∧
    ∃ t ∈ Set.Ico (i : ℝ) (i + 1), (0 < b → (i : ℝ) < t) ∧
      a * starRoot C i + b * starRoot C (i + 1) =
        ρ * Complex.exp (2 * Real.pi * Complex.I * t / C.size) := by
  obtain ⟨hθ, hθπ⟩ := angle_pos_lt C
  have hn : (C.size : ℝ) ≠ 0 := Nat.cast_ne_zero.2 C.size_pos.ne'
  have hn' : (C.size : ℂ) ≠ 0 := Nat.cast_ne_zero.2 C.size_pos.ne'
  set θ : ℝ := 2 * Real.pi / C.size with hθ'
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ hθπ
  set w : ℂ := ⟨a + b * Real.cos θ, b * Real.sin θ⟩ with hw
  have hw0 : w ≠ 0 := fun h => by
    have h₁ := congrArg Complex.im h
    have h₂ := congrArg Complex.re h
    simp only [hw, Complex.zero_im, Complex.zero_re, mul_eq_zero, hs.ne', or_false] at h₁ h₂
    rw [h₁, zero_mul, add_zero] at h₂
    exact ha.ne' h₂
  have hφ0 : 0 ≤ w.arg := Complex.arg_nonneg_iff.2 (mul_nonneg hb hs.le)
  have hφθ : w.arg < θ := by
    by_contra! h
    have h₁ : 0 ≤ ‖w‖ * Real.sin (w.arg - θ) := mul_nonneg (norm_nonneg w)
      (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Complex.arg_le_pi w]))
    rw [Real.sin_sub, mul_sub, ← mul_assoc, ← mul_assoc, Complex.norm_mul_sin_arg,
      Complex.norm_mul_cos_arg] at h₁
    simp only [hw] at h₁
    nlinarith [mul_pos ha hs]
  have hexp (t : ℝ) : Complex.exp (2 * Real.pi * Complex.I * t / C.size) =
      Complex.exp ((t * θ : ℝ) * Complex.I) := by
    congr 1
    rw [hθ']
    push_cast
    ring
  have hroot (j : ℕ) : starRoot C j = Complex.exp ((j * θ : ℝ) * Complex.I) := by
    rw [starRoot, ← hexp]
    norm_cast
  have hw' : w = a + b * Complex.exp (θ * Complex.I) := by
    rw [Complex.exp_mul_I]
    apply Complex.ext <;> simp [hw, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  refine ⟨‖w‖, norm_pos_iff.2 hw0, i + w.arg / θ, ⟨?_, ?_⟩, fun hb => ?_, ?_⟩
  · exact le_add_of_nonneg_right (div_nonneg hφ0 hθ.le)
  · exact add_lt_add_right ((div_lt_one hθ).2 hφθ) _
  · refine lt_add_of_pos_right _ (div_pos (hφ0.lt_of_ne fun h => ?_) hθ)
    have := Complex.norm_mul_sin_arg w
    rw [← h, Real.sin_zero, mul_zero] at this
    exact (mul_pos hb hs).ne this
  · rw [hexp, add_mul, div_mul_cancel₀ _ hθ.ne', hroot, hroot, Complex.ofReal_add, add_mul,
      Complex.exp_add, mul_left_comm, Complex.norm_mul_exp_arg_mul_I, hw']
    push_cast
    rw [add_mul (i : ℂ), one_mul, add_mul, Complex.exp_add]
    ring

/-- The points near the vertex are the vertex itself and those of the sectors between neighbouring
edges, to which we count the first edge. -/
theorem exists_support_subset {x : S.Space} (hx : 0 < x.1 v) : S.support x.1 = {v} ∨
    ∃ i < C.size, S.support x.1 ⊆ {v, C.vertex i, C.vertex (i + 1)} ∧ 0 < x.1 (C.vertex i) := by
  have hv := (ne_zero_iff_mem_support x v).1 hx.ne'
  by_cases h : (S.support x.1).erase v = ∅
  · rw [erase_eq_empty_iff] at h
    exact .inl (h.resolve_left (ne_empty_of_mem hv))
  refine .inr ?_
  have hl : (S.support x.1).erase v ∈ (S.link v).faces := mem_faces_link.2
    ⟨notMem_erase _ _, nonempty_iff_ne_empty.2 h, by rw [insert_erase hv]; exact x.2.2.2.1⟩
  obtain ⟨i, hi, h⟩ := (C.isSome_label _).1 (mem_faces.1 hl)
  have hiv : C.vertex i ∈ (S.support x.1).erase v := by
    rcases h with h | h <;> simp [h]
  refine ⟨i, hi, fun u hu => ?_, (x.2.1 _).lt_of_ne
    ((ne_zero_iff_mem_support x _).2 (mem_of_mem_erase hiv)).symm⟩
  by_cases huv : u = v
  · simp [huv]
  · have := mem_erase.2 ⟨huv, hu⟩
    rcases h with h | h <;> rw [h] at this <;> simp at this <;> simp [this]

/-- Neighbouring roots are linearly independent over the real numbers. -/
theorem eq_of_starRoot {a b a' b' : ℝ} {i : ℕ} (h : a * starRoot C i + b * starRoot C (i + 1) =
    a' * starRoot C i + b' * starRoot C (i + 1)) : a = a' ∧ b = b' := by
  obtain ⟨hθ, hθπ⟩ := angle_pos_lt C
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ hθπ
  have h₁ : starRoot C (i + 1) = starRoot C i *
      Complex.exp ((2 * Real.pi / C.size : ℝ) * Complex.I) := by
    rw [starRoot, starRoot, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h₁, mul_left_comm, mul_left_comm (b' : ℂ), mul_comm (a : ℂ), mul_comm (a' : ℂ), ← mul_add,
    ← mul_add] at h
  replace h := mul_left_cancel₀ (Complex.exp_ne_zero _) h
  rw [Complex.exp_mul_I] at h
  have hi := congrArg Complex.im h
  have hr := congrArg Complex.re h
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.add_re,
    Complex.cos_ofReal_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
    Complex.I_im, Complex.I_re, Complex.mul_re, mul_one, mul_zero, zero_mul, add_zero, zero_add,
    sub_zero] at hi hr
  have hb := mul_right_cancel₀ hs.ne' hi
  rw [hb] at hr
  exact ⟨add_right_cancel hr, hb⟩

/-- It is injective on the open star of the vertex. -/
theorem injOn_starMap : Set.InjOn (starMap C) {x | 0 < x.1 v} := by
  have hn : (0 : ℝ) < C.size := by exact_mod_cast C.size_pos
  have h₀ {x : S.Space} (hx : S.support x.1 = {v}) : starMap C x = 0 := by
    rw [starMap_edge C (i := 0) (hx.le.trans (by simp)), eq_zero_of_support_subset x hx.le
      (by simpa using (FurtherNotions.RTDefect.ne_vertex C 0).symm), Complex.ofReal_zero, zero_mul]
  have h₁ {x : S.Space} {i : ℕ} (hx : S.support x.1 ⊆ {v, C.vertex i, C.vertex (i + 1)})
      (hi : 0 < x.1 (C.vertex i)) : ∃ ρ : ℝ, 0 < ρ ∧ ∃ t ∈ Set.Ico (i : ℝ) (i + 1),
        starMap C x = ρ * Complex.exp (2 * Real.pi * Complex.I * t / C.size) := by
    obtain ⟨ρ, hρ, t, ht, -, h⟩ := exists_sector C hi (x.2.1 (C.vertex (i + 1))) i
    exact ⟨ρ, hρ, t, ht, (starMap_eq C hx).trans h⟩
  have h₂ {x : S.Space} {i : ℕ} (hx : S.support x.1 ⊆ {v, C.vertex i, C.vertex (i + 1)})
      (hi : 0 < x.1 (C.vertex i)) : starMap C x ≠ 0 := by
    obtain ⟨ρ, hρ, t, -, h⟩ := h₁ hx hi
    rw [h]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hρ.ne') (Complex.exp_ne_zero _)
  have heq {x y : S.Space} {i : ℕ} (hx : S.support x.1 ⊆ {v, C.vertex i, C.vertex (i + 1)})
      (hy : S.support y.1 ⊆ {v, C.vertex i, C.vertex (i + 1)})
      (h : x.1 (C.vertex i) = y.1 (C.vertex i) ∧ x.1 (C.vertex (i + 1)) = y.1 (C.vertex (i + 1))) :
      x = y := by
    have hsum {x : S.Space} (hx : S.support x.1 ⊆ {v, C.vertex i, C.vertex (i + 1)}) :
        x.1 v + (x.1 (C.vertex i) + x.1 (C.vertex (i + 1))) = 1 := by
      rw [← sum_eq_one S x (subset_vertexFinset (C.triangle i).1) hx, sum_insert, sum_pair]
      · exact C.vertex_ne_succ i
      · simpa using ⟨FurtherNotions.RTDefect.ne_vertex C i, FurtherNotions.RTDefect.ne_vertex C (i + 1)⟩
    refine Subtype.ext (funext fun u => ?_)
    by_cases hu : u ∈ ({v, C.vertex i, C.vertex (i + 1)} : Finset ℕ)
    · simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · linarith [hsum hx, hsum hy, h.1, h.2]
      · exact h.1
      · exact h.2
    · rw [eq_zero_of_support_subset x hx hu, eq_zero_of_support_subset y hy hu]
  intro x hx y hy hxy
  rcases exists_support_subset C hx with hx' | ⟨i, hi, hx', hxi⟩ <;>
    rcases exists_support_subset C hy with hy' | ⟨j, hj, hy', hyj⟩
  · exact heq (i := 0) (hx'.le.trans (by simp)) (hy'.le.trans (by simp))
      (by rw [starMap_eq C (hx'.le.trans (by simp)), starMap_eq C (hy'.le.trans (by simp))] at hxy
          exact eq_of_starRoot C hxy)
  · exact (h₂ hy' hyj (hxy.symm.trans (h₀ hx'))).elim
  · exact (h₂ hx' hxi (hxy.trans (h₀ hy'))).elim
  obtain ⟨ρ, hρ, t, ht, e⟩ := h₁ hx' hxi
  obtain ⟨ρ', hρ', t', ht', e'⟩ := h₁ hy' hyj
  have hρρ : ρ = ρ' := by
    have hnorm (t : ℝ) : ‖Complex.exp (2 * Real.pi * Complex.I * t / C.size)‖ = 1 := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * t / C.size =
        (2 * Real.pi * t / C.size : ℝ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have h := congrArg norm (e.symm.trans (hxy.trans e'))
    rwa [norm_mul, norm_mul, hnorm, hnorm, mul_one, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hρ.le, Real.norm_of_nonneg hρ'.le] at h
  have htt : t = t' := by
    have h := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hρ'.ne')
      ((congrArg (fun r : ℝ => (r : ℂ) * _) hρρ).symm.trans (e.symm.trans (hxy.trans e')))
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    have hm' : t = t' + m * C.size := by
      have hn' : (C.size : ℂ) ≠ 0 := Nat.cast_ne_zero.2 C.size_pos.ne'
      have : (t : ℂ) = t' + m * C.size := mul_left_cancel₀ Complex.two_pi_I_ne_zero (by
        have := congrArg (· * (C.size : ℂ)) hm
        simp only [add_mul, div_mul_cancel₀ _ hn'] at this
        linear_combination this)
      exact_mod_cast this
    have hi' : (i : ℝ) + 1 ≤ C.size := by exact_mod_cast hi
    have hj' : (j : ℝ) + 1 ≤ C.size := by exact_mod_cast hj
    have hi₀ : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hj₀ : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have h₁ : (m : ℝ) < 1 := by
      by_contra! h
      nlinarith [ht.1, ht.2, ht'.1, ht'.2, mul_le_mul_of_nonneg_right h hn.le]
    have h₂ : (-1 : ℝ) < m := by
      by_contra! h
      nlinarith [ht.1, ht.2, ht'.1, ht'.2, mul_le_mul_of_nonneg_right h hn.le]
    obtain rfl : m = 0 := by
      have h₁' : m < 1 := by exact_mod_cast h₁
      have h₂' : -1 < m := by exact_mod_cast h₂
      omega
    simpa using hm'
  obtain rfl : i = j := by
    have h₁ : (i : ℝ) < j + 1 := by linarith [ht.1, ht'.2]
    have h₂ : (j : ℝ) < i + 1 := by linarith [ht'.1, ht.2]
    have h₁' : i < j + 1 := by exact_mod_cast h₁
    have h₂' : j < i + 1 := by exact_mod_cast h₂
    omega
  rw [starMap_eq C hx', starMap_eq C hy'] at hxy
  exact heq hx' hy' (eq_of_starRoot C hxy)

/-- The triangle with the edges to the neighbours `i` and `i + 1` goes to the sector between their
rays. -/
theorem starMap_triangle {x : S.Space} {i : ℕ}
    (hx : S.support x.1 = {v, C.vertex i, C.vertex (i + 1)}) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ t ∈ Set.Ioo (i : ℝ) (i + 1),
      starMap C x = ρ * Complex.exp (2 * Real.pi * Complex.I * t / C.size) := by
  have hpos {u : ℕ} (hu : u ∈ S.support x.1) : 0 < x.1 u :=
    (x.2.1 u).lt_of_ne ((ne_zero_iff_mem_support x u).2 hu).symm
  obtain ⟨ρ, hρ, t, ht, ht', h⟩ := exists_sector C (hpos (hx ▸ by simp : C.vertex i ∈ _))
    (x.2.1 (C.vertex (i + 1))) i
  exact ⟨ρ, hρ, t, ⟨ht' (hpos (hx ▸ by simp)), ht.2⟩, (starMap_eq C hx.le).trans h⟩

/-- **The star chart**: in a surface the image of the open star is a neighbourhood of the origin. -/
theorem exists_closedBall_subset_starMap {x₀ : S.Space} (hx₀ : S.support x₀.1 = {v})
    (hj : ∃ j : ℂ → S.Space, Topology.IsOpenEmbedding j ∧ x₀ ∈ Set.range j) :
    ∃ r > 0, ∀ z ∈ Metric.closedBall (0 : ℂ) r, ∃ x : S.Space, 0 < x.1 v ∧ starMap C x = z := by
  obtain ⟨j, hj, z₀, rfl⟩ := hj
  have hU : IsOpen {z : ℂ | 0 < (j z).1 v} := isOpen_lt continuous_const
    (((continuous_apply v).comp continuous_subtype_val).comp hj.continuous)
  have ho := Complex.isOpen_image_of_continuousOn_of_injOn hU
    ((continuous_starMap C).comp hj.continuous).continuousOn
    fun z hz w hw h => hj.injective (injOn_starMap C hz hw h)
  have h₀ : starMap C (j z₀) = 0 := by
    rw [starMap_edge C (i := 0) (hx₀.le.trans (by simp)), eq_zero_of_support_subset _ hx₀.le
      (by simpa using (FurtherNotions.RTDefect.ne_vertex C 0).symm), Complex.ofReal_zero, zero_mul]
  obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (ho.mem_nhds ⟨z₀,
    ((j z₀).2.1 v).lt_of_ne ((ne_zero_iff_mem_support _ v).2
      (hx₀ ▸ mem_singleton_self v)).symm, h₀⟩)
  refine ⟨r, hr, fun z hz => ?_⟩
  obtain ⟨w, hw, hwz⟩ := h hz
  exact ⟨j w, hw, hwz⟩

end DefectTQFT.RTDefect
