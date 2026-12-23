import Canon.Lemmas.DerivedGeometry.AnimatedDG.RelativeClassTwo
import Canon.Lemmas.DerivedGeometry.DG.FormDegree
import Canon.Lemmas.DerivedGeometry.LinearColimit.WhitneyForms

/-!
# The two-forms of pairs of vertices

The product `dtₐ dt_b` of the differentials of two barycentric coordinates is closed, alternates
in the pair, sums to zero over one of the vertices and pulls back to the sum over the lifts of
the pair.  Over a field of characteristic zero the one of the last two vertices of the triangle is
not the alternating sum of the faces of a closed two-form on the tetrahedron, so a functional
sends it to one and all those sums to zero: the integral over the triangle, up to a factor.

* `DerivedGeometry.PolynomialForm.pairForm`
* `DerivedGeometry.PolynomialForm.exists_faces_functional`
-/

universe u

open CategoryTheory Simplicial Opposite Finset TensorProduct

noncomputable section

namespace DerivedGeometry.PolynomialForm

section pairs

variable (k : Type u) [CommRing k] {m n : ℕ}

/-- The form of a pair of vertices. -/
def pairForm (a b : Fin (m + 1)) : PolynomialForm k m :=
  functionD (vertexCoordinate a) * functionD (vertexCoordinate b)

/-- It has exterior degree two. -/
theorem pairForm_mem (a b : Fin (m + 1)) : pairForm k a b ∈ deg k m (-2) := by
  exact deg_mul_mem (functionD_mem (k := k) (vertexCoordinate a))
    (functionD_mem (k := k) (vertexCoordinate b))

/-- It is closed. -/
theorem d_pairForm (a b : Fin (m + 1)) : d (pairForm k a b) = 0 := by
  rw [pairForm, d_mul, LinearMap.comp_apply, LinearMap.comp_apply, d_d, d_d, zero_mul, mul_zero,
    add_zero]

/-- It alternates. -/
theorem pairForm_swap (a b : Fin (m + 1)) : pairForm k a b = -pairForm k b a :=
  functionD_mul_swap _ _

/-- It vanishes on a repeated vertex. -/
theorem pairForm_self (a : Fin (m + 1)) : pairForm k a a = 0 :=
  functionD_mul_self _

/-- Its sum over one vertex is zero. -/
theorem sum_pairForm (b : Fin (m + 1)) : ∑ a, pairForm k a b = 0 := by
  simp only [pairForm]
  rw [← Finset.sum_mul, ← map_sum, sum_vertexCoordinate, functionD_apply, gradient_one, map_zero,
    zero_mul]

/-- It pulls back to the sum over the lifts. -/
theorem pullback_pairForm (θ : Fin (n + 1) → Fin (m + 1)) (a b : Fin (m + 1)) :
    pullback θ (pairForm k a b) = ∑ a' ∈ univ.filter (fun i => θ i = a),
      ∑ b' ∈ univ.filter (fun i => θ i = b), pairForm k a' b' := by
  simp only [pairForm]
  rw [map_mul, pullback_functionD, pullback_functionD, coordinateMap_vertexCoordinate,
    coordinateMap_vertexCoordinate, map_sum, map_sum, Finset.sum_mul_sum]

end pairs

section functional

variable (k : Type u) [Field k] [Algebra ℚ k]

omit [Algebra ℚ k] in
/-- The form of the last two vertices of the triangle is half its class. -/
theorem pairForm_one_two :
    (2 : k) • pairForm k (1 : Fin 3) 2 = relativeClass k 2 := by
  rw [relativeClass_two, pairForm]
  have h : ∀ i : Fin 2, functionD (vertexCoordinate (k := k) i.succ) = dt i := fun i => by
    rw [vertexCoordinate_succ]
    exact (dt_eq_d i).symm
  rw [← h 0, ← h 1]
  rfl

omit [Algebra ℚ k] in
/-- Two-forms on the interval vanish. -/
theorem eq_zero_of_mem_deg_one {x : PolynomialForm k 1} (hx : x ∈ deg k 1 (-2)) : x = 0 := by
  obtain rfl | ⟨i, hi, hx⟩ := mem_deg_iff.1 hx
  · rfl
  · rw [form_eq_bot (by omega)] at hx
    exact (Submodule.mem_bot k).1 hx

omit [Algebra ℚ k] in
/-- A pullback through the interval kills two-forms. -/
theorem pullback_eq_zero_of_factor {l l' : ℕ} (g : Fin 2 → Fin (l + 1))
    (h : Fin (l' + 1) → Fin 2) {x : PolynomialForm k l} (hx : x ∈ deg k l (-2)) :
    pullback (g ∘ h) x = 0 := by
  rw [pullback_comp, AlgHom.comp_apply,
    eq_zero_of_mem_deg_one k (pullback_mem_deg g hx), map_zero]

/-- **No closed two-form on the tetrahedron has the pair as the alternating sum of its faces.** -/
theorem sum_faces_ne_pairForm {w : PolynomialForm k 3} (hw : w ∈ deg k 3 (-2)) (hdw : d w = 0) :
    pullback (Fin.succAbove (0 : Fin 4)) w - pullback (Fin.succAbove (1 : Fin 4)) w +
        pullback (Fin.succAbove (2 : Fin 4)) w - pullback (Fin.succAbove (3 : Fin 4)) w ≠
      pairForm k (1 : Fin 3) 2 := by
  intro he
  let f (j : Fin 4) : PolynomialForm k 3 →ₐ[k] PolynomialForm k 2 := pullback j.succAbove
  let s (i : Fin 3) : PolynomialForm k 2 →ₐ[k] PolynomialForm k 3 := pullback i.predAbove
  have hfs : ∀ (j : Fin 4) (i : Fin 3) (x : PolynomialForm k 2),
      f j (s i x) = pullback (i.predAbove ∘ j.succAbove) x := fun j i x => by
    rw [pullback_comp]
    rfl
  have hid : ∀ (j : Fin 4) (i : Fin 3), i.predAbove ∘ j.succAbove = id →
      ∀ x, f j (s i x) = x := fun j i h x => by
    rw [hfs, h, pullback_id]
    rfl
  have hzero : ∀ (j : Fin 4) (i : Fin 3) (g : Fin 2 → Fin 3) (h : Fin 3 → Fin 2),
      i.predAbove ∘ j.succAbove = g ∘ h → ∀ x ∈ deg k 2 (-2), f j (s i x) = 0 :=
    fun j i g h e x hx => by
      rw [hfs, e]
      exact pullback_eq_zero_of_factor k g h hx
  let a₃ := f 3 w
  let a₂ := f 2 w - a₃
  let a₁ := f 1 w - a₂
  have m₃ : a₃ ∈ deg k 2 (-2) := pullback_mem_deg _ hw
  have m₂ : a₂ ∈ deg k 2 (-2) := sub_mem (pullback_mem_deg _ hw) m₃
  have m₁ : a₁ ∈ deg k 2 (-2) := sub_mem (pullback_mem_deg _ hw) m₂
  let w' := w - s 2 a₃ - s 1 a₂ - s 0 a₁
  have f₀ : f 0 w' = pairForm k (1 : Fin 3) 2 := by
    simp only [w', map_sub]
    rw [hzero 0 2 ![1, 2] ![0, 1, 1] (by decide) _ m₃,
      hzero 0 1 ![1, 2] ![0, 0, 1] (by decide) _ m₂, hid 0 0 (by decide) _]
    simp only [a₁, a₂, a₃, f, sub_zero]
    rw [← he]
    abel
  have f₁ : f 1 w' = 0 := by
    simp only [w', map_sub]
    rw [hzero 1 2 ![0, 2] ![0, 1, 1] (by decide) _ m₃, hid 1 1 (by decide) _,
      hid 1 0 (by decide) _, sub_zero]
    simp only [a₁]
    abel
  have f₂ : f 2 w' = 0 := by
    simp only [w', map_sub]
    rw [hid 2 2 (by decide) _, hid 2 1 (by decide) _,
      hzero 2 0 ![0, 2] ![0, 0, 1] (by decide) _ m₁, sub_zero]
    simp only [a₂]
    abel
  have f₃ : f 3 w' = 0 := by
    simp only [w', map_sub]
    rw [hid 3 2 (by decide) _, hzero 3 1 ![0, 1] ![0, 1, 1] (by decide) _ m₂,
      hzero 3 0 ![0, 1] ![0, 0, 1] (by decide) _ m₁, sub_zero, sub_zero, sub_self]
  have hdw' : d w' = 0 := by
    have hd' : ∀ x ∈ deg k 2 (-2), d x = 0 := fun x hx => by
      have h := d_mem_deg hx
      obtain h | ⟨i, hi, h⟩ := mem_deg_iff.1 h
      · exact h
      · rw [form_eq_bot (by omega)] at h
        exact (Submodule.mem_bot k).1 h
    simp only [w', map_sub, s, ← pullback_d, hdw, hd' _ m₁, hd' _ m₂, hd' _ m₃, map_zero,
      sub_zero]
  let y := relativeLift k 2 - (2 : k) • w'
  have hy : HasNoFaces (A := formsTensor k k) ((1 : k) ⊗ₜ[k] y) := by
    intro (j : Fin 4)
    refine (LinearMap.lTensor_tmul k (pullback j.succAbove).toLinearMap 1 y).trans ?_
    have hj : pullback j.succAbove y = 0 := by
      rw [map_sub, map_smul]
      change pullback j.succAbove (relativeLift k 2) - (2 : k) • f j w' = 0
      by_cases h : j = 0
      · subst h
        rw [pullback_zero_relativeLift, f₀, pairForm_one_two, sub_self]
      · have h' : f j w' = 0 := by
          fin_cases j
          exacts [absurd rfl h, f₁, f₂, f₃]
        rw [pullback_relativeLift_of_ne k h, h', smul_zero, sub_zero]
    exact (congrArg ((1 : k) ⊗ₜ[k] ·) hj).trans (TensorProduct.tmul_zero _ _)
  obtain ⟨b, hb⟩ := exists_primitive_of_class (p := LinearMap.id) (dS := (0 : k →ₗ[k] k))
    (a := 1) (fun _ => rfl) (fun _ => by simp) (fun _ => rfl) rfl hy (by
      simp only [tensorD, LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.zero_apply,
        TensorProduct.zero_tmul, LinearMap.id_apply, zero_add]
      rw [map_sub, LinearMap.map_smul, hdw', smul_zero, sub_zero, d_relativeLift])
  exact one_ne_zero hb

/-- **A functional killing the alternating sums of faces that is one at the pair.** -/
theorem exists_faces_functional :
    ∃ l : PolynomialForm k 2 →ₗ[k] k, l (pairForm k (1 : Fin 3) 2) = 1 ∧
      ∀ w ∈ deg k 3 (-2), d w = 0 →
        l (pullback (Fin.succAbove (0 : Fin 4)) w) - l (pullback (Fin.succAbove (1 : Fin 4)) w) +
          l (pullback (Fin.succAbove (2 : Fin 4)) w) -
          l (pullback (Fin.succAbove (3 : Fin 4)) w) = 0 := by
  let g (j : Fin 4) : PolynomialForm k 3 →ₗ[k] PolynomialForm k 2 :=
    (pullback j.succAbove).toLinearMap
  let S : Submodule k (PolynomialForm k 2) :=
    (deg k 3 (-2) ⊓ LinearMap.ker d).map (g 0 - g 1 + g 2 - g 3)
  have hnot : pairForm k (1 : Fin 3) 2 ∉ S := by
    rintro ⟨w, ⟨hw, hdw⟩, he⟩
    exact sum_faces_ne_pairForm k hw (LinearMap.mem_ker.1 hdw) he
  obtain ⟨l, hl, hS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  refine ⟨(l (pairForm k (1 : Fin 3) 2))⁻¹ • l, by simp [hl], fun w hw hdw => ?_⟩
  have h : l ((g 0 - g 1 + g 2 - g 3) w) = 0 := by
    have : (g 0 - g 1 + g 2 - g 3) w ∈ S := ⟨w, ⟨hw, LinearMap.mem_ker.2 hdw⟩, rfl⟩
    simpa [hS] using Submodule.mem_map_of_mem (f := l) this
  simp only [g, LinearMap.sub_apply, LinearMap.add_apply, AlgHom.toLinearMap_apply, map_sub,
    map_add] at h
  simp only [LinearMap.smul_apply, smul_eq_mul]
  rw [← mul_sub, ← mul_add, ← mul_sub, h, mul_zero]

end functional

end DerivedGeometry.PolynomialForm

end
