/-
The decorated circles around the lines of labelled complexes of dimension three.
-/
import Canon.Lemmas.DefectTQFT.Bord.TopIso
import Canon.Lemmas.DefectTQFT.Gray.Realise.AdjacencyReading
import Canon.Lemmas.DefectTQFT.Gray.Realise.VertexModels
import Canon.Lemmas.FurtherTheory.PointDefects.Raise
import Canon.Lemmas.FurtherNotions.DefectData.SphereSpace
import Canon.Lemmas.FurtherNotions.DefectData.UnderlyingIso
import Mathlib.Analysis.Complex.Circle

/-!
# Circles around lines

The link of a point of a line in a labelled complex of dimension three is a decorated circle.  Two
such circles carry angles that piecewise linear maps between them keep or reverse.

## Main results

* `DefectTQFT.StratifiedComplex.isDefectSphere_link_line`: the link of a point of a line.
* `DefectTQFT.StratifiedComplex.exists_label_eq`: a circle without walls has one label.
* `DefectTQFT.StratifiedComplex.exists_angles`: angles on two circles.
-/

open Set Topology

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

open FurtherNotions.DefectData

section Line

variable {D : DefectData.{u} 3}

/-- The link of a point of a line is a decorated circle. -/
theorem isDefectSphere_link_line {X : StratifiedComplex D.Label 1} {b : ℕ}
    (h : IsModelledAt D.adjacency X b) {y : D.Label 1}
    (hb : X.label {b} = some ⟨1, y⟩) : IsDefectSphere D.adjacency (i := 1) (X.link b) := by
  obtain ⟨x, o, hx, -, h⟩ := h
  obtain rfl : x = ⟨1, y⟩ := Option.some_inj.1 (hx.symm.trans hb)
  obtain ⟨h1, -⟩ | ⟨i, z, ε, S, hxy, hS, -, -, -, ⟨e⟩⟩ := h
  · exact absurd (show (1 : Fin 4) = Fin.last 3 from h1) (by decide)
  obtain rfl : i = 1 := Fin.castSucc_injective _ (congrArg Sigma.fst hxy).symm
  obtain rfl : z = y := (eq_of_heq (Sigma.mk.inj hxy).2).symm
  obtain ⟨S', hS', hm⟩ := D.exists_isDefectSphere 1 z ε
  have hm' : IsDefectSphere D.adjacency (i := 1) (joinSphere 2 ⟨1, z⟩ (-1) S) := by
    obtain ⟨f, -⟩ := exists_iso_map S (f := (2 * · + 1)) fun a _ b _ h => by simpa using h
    exact joinSphere_line_eq_map z S ▸ isDefectSphere_of_equivalent
      (equivalence_equivalent.trans (class_mk_eq_mk_iff.1 (hS'.trans hS.symm)) ⟨f⟩) hm
  refine isDefectSphere_of_equivalent ⟨e.symm⟩ ?_
  rcases Int.units_eq_one_or o with rfl | rfl
  · exact neg_neg (1 : ℤˣ) ▸ reverse_joinSphere 2 (⟨1, z⟩ : Σ i, D.Label i) (-1) S ▸ hm'.reverse
  · exact hm'

/-- A decorated circle without walls lies in one region. -/
theorem exists_label_eq {S : StratifiedComplex D.Label 2}
    (hS : IsDefectSphere D.adjacency (i := 1) S)
    (hw : ∀ s z, S.label s = some z → (z.1 : ℕ) ≠ 2) :
    ∃ z, ∀ s ∈ S.faces, S.label s = some z := by
  obtain ⟨A⟩ := exists_adjacencyReading D
  obtain ⟨C⟩ := exists_cyclicOrder hS A.adjacency_surface
  have h (i : ℕ) : ∃ z, S.label {C.vertex (i + 1)} = some z ∧
      S.label {C.vertex i, C.vertex (i + 1)} = some z ∧
      S.label {C.vertex (i + 1), C.vertex (i + 2)} = some z := by
    obtain ⟨u, hu⟩ | ⟨y, hy, -⟩ := C.label_cases hS.1 A.adjacency_surface i
    · exact ⟨_, hu⟩
    · exact absurd rfl (hw _ _ hy)
  obtain ⟨z, -, hz, -⟩ := h 0
  have hz' (i : ℕ) : S.label {C.vertex i, C.vertex (i + 1)} = some z := by
    induction i with
    | zero => exact hz
    | succ i ih =>
      obtain ⟨z', -, h1, h2⟩ := h i
      exact h2.trans (h1.symm.trans ih)
  refine ⟨z, fun s hs => ?_⟩
  obtain ⟨i, -, rfl | rfl⟩ := (C.isSome_label s).1 hs
  · obtain ⟨z', h1, h2, -⟩ := h (i + (C.size - 1))
    have hi : i + (C.size - 1) + 1 = i + C.size := by
      have := C.size_pos
      omega
    rw [hi, C.periodic] at h1
    exact h1.trans (h2.symm.trans (hz' _))
  · exact hz' i

end Line

/-- The boundary of a triangle. -/
abbrev triangle : StratifiedComplex (bulkLabels.{u} 3) 2 :=
  joinSphere 2 ⟨Fin.last 3, ⟨⟨⟩, rfl⟩⟩ 1 (empty (bulkLabels.{u} 3) 4)

theorem mem_points_triangle {x : ℕ → ℝ} : x ∈ triangle.{u}.points ↔
    (∀ k, 0 ≤ x k) ∧ (∀ k, k ≠ 0 → k ≠ 2 → k ≠ 4 → x k = 0) ∧ x 0 + x 2 + x 4 = 1 ∧
      (x 0 = 0 ∨ x 2 = 0 ∨ x 4 = 0) := by
  have hf (s : Finset ℕ) : s ∈ triangle.{u}.faces ↔
      ∃ t : Finset ℕ, t.Nonempty ∧ t ⊂ Finset.range 3 ∧ s = t.image (2 * ·) :=
    mem_faces_joinSphere (L := bulkLabels.{u} 3) (by norm_num)
  constructor
  · intro h
    obtain ⟨t, -, ht, hs⟩ := (hf _).1 h.2.2.1
    have h0 : ∀ v ∉ t.image (2 * ·), x v = 0 := fun v hv =>
      eq_zero_of_support_subset (⟨x, h⟩ : triangle.{u}.Space) hs.subset hv
    have ht' : t.image (2 * ·) ⊆ {0, 2, 4} := fun k hk => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk
      have := Finset.mem_range.1 (ht.1 hj)
      interval_cases j <;> simp
    refine ⟨h.1, fun k h0' h2 h4 => h0 k fun hk => ?_, ?_, ?_⟩
    · simpa [h0', h2, h4] using ht' hk
    · have hsum := sum_eq_one triangle.{u} ⟨x, h⟩ (s := triangle.support x)
        (Finset.filter_subset _ _) subset_rfl
      rw [← hsum, hs, Finset.sum_subset ht' fun v _ => h0 v]
      simp [add_assoc]
    · obtain ⟨k, hk, hkt⟩ := Finset.exists_of_ssubset ht
      have h1 := h0 (2 * k) (by simpa using hkt)
      have := Finset.mem_range.1 hk
      interval_cases k <;> simp_all
  · rintro ⟨h0, h1, h2, h3⟩
    have key (t : Finset ℕ) (ht : t.Nonempty ∧ t ⊂ Finset.range 3)
        (h : ∀ k ∈ Finset.range 3 \ t, x (2 * k) = 0) : x ∈ triangle.{u}.points := by
      have hz : ∀ v ∉ t.image (2 * ·), x v = 0 := fun v hv => by
        by_contra hne
        have hv' : v = 0 ∨ v = 2 ∨ v = 4 := by
          by_contra hn
          push Not at hn
          exact hne (h1 v hn.1 hn.2.1 hn.2.2)
        refine hne ?_
        obtain ⟨k, hk, rfl⟩ : ∃ k < 3, 2 * k = v := by
          rcases hv' with rfl | rfl | rfl
          exacts [⟨0, by norm_num, rfl⟩, ⟨1, by norm_num, rfl⟩, ⟨2, by norm_num, rfl⟩]
        exact h k (Finset.mem_sdiff.2 ⟨Finset.mem_range.2 hk, by simpa using hv⟩)
      refine mem_points_of_mem_faces ((hf _).2 ⟨t, ht.1, ht.2, rfl⟩) h0 hz ?_
      have ht' : t.image (2 * ·) ⊆ {0, 2, 4} := fun k hk => by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk
        have := Finset.mem_range.1 (ht.2.1 hj)
        interval_cases j <;> simp
      rw [Finset.sum_subset ht' fun v _ => hz v, ← h2]
      simp [add_assoc]
    rcases h3 with h3 | h3 | h3
    · exact key {1, 2} (by decide) fun k hk => by
        obtain rfl : k = 0 := by revert k; decide
        exact h3
    · exact key {0, 2} (by decide) fun k hk => by
        obtain rfl : k = 1 := by revert k; decide
        exact h3
    · exact key {0, 1} (by decide) fun k hk => by
        obtain rfl : k = 2 := by revert k; decide
        exact h3

/-- The point `x` of the triangle, seen from its centre. -/
def triangleVec (x : ℕ → ℝ) : ℂ := ⟨2 * x 4 - x 0 - x 2, x 0 - x 2⟩

theorem eq_of_smul_triangleVec {x y : triangle.{u}.Space} {r r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r')
    (h : r • triangleVec x.1 = r' • triangleVec y.1) : r = r' ∧ (r = 0 ∨ x = y) := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  obtain ⟨hx0, hx1, hx2, hx3⟩ := mem_points_triangle.1 hx
  obtain ⟨hy0, hy1, hy2, hy3⟩ := mem_points_triangle.1 hy
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [triangleVec, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero] at h1 h2
  have key : r * x 0 - r' * y 0 = 0 := by
    have p (k : ℕ) := mul_nonneg hr (hx0 k)
    have q (k : ℕ) := mul_nonneg hr' (hy0 k)
    have p0 := p 0
    have p2 := p 2
    have p4 := p 4
    have q0 := q 0
    have q2 := q 2
    have q4 := q 4
    refine le_antisymm ?_ ?_
    · rcases hx3 with e | e | e <;>
        linarith [show r * x _ = 0 from (congrArg (r * ·) e).trans (mul_zero r)]
    · rcases hy3 with e | e | e <;>
        linarith [show r' * y _ = 0 from (congrArg (r' * ·) e).trans (mul_zero r')]
  have h3 : r * x 2 = r' * y 2 := by nlinarith
  have h4 : r * x 4 = r' * y 4 := by nlinarith
  have h5 : r = r' := by
    have : r * (x 0 + x 2 + x 4) = r' * (y 0 + y 2 + y 4) := by linarith
    rwa [hx2, hy2, mul_one, mul_one] at this
  subst h5
  refine ⟨rfl, or_iff_not_imp_left.2 fun h0 => Subtype.ext (funext fun k => ?_)⟩
  by_cases k0 : k = 0
  · subst k0
    exact mul_left_cancel₀ h0 (by linarith)
  by_cases k2 : k = 2
  · subst k2
    exact mul_left_cancel₀ h0 h3
  by_cases k4 : k = 4
  · subst k4
    exact mul_left_cancel₀ h0 h4
  · exact (hx1 k k0 k2 k4).trans (hy1 k k0 k2 k4).symm

theorem exists_smul_triangleVec {z : ℂ} (hz : z ≠ 0) :
    ∃ (x : triangle.{u}.Space) (r : ℝ), 0 < r ∧ r • triangleVec x.1 = z := by
  -- the coordinates of sum zero, and the least of them
  let l (k : ℕ) : ℝ := if k = 0 then (z.im - z.re / 3) / 2 else
    if k = 2 then (-z.im - z.re / 3) / 2 else if k = 4 then z.re / 3 else 0
  let m := min (l 0) (min (l 2) (l 4))
  let y (k : ℕ) : ℝ := if k = 0 ∨ k = 2 ∨ k = 4 then l k - m else 0
  let r := y 0 + y 2 + y 4
  have h0 : ∀ k, 0 ≤ y k := fun k => by
    simp only [y]
    split_ifs with h
    · rcases h with rfl | rfl | rfl
      · exact sub_nonneg.2 (min_le_left _ _)
      · exact sub_nonneg.2 ((min_le_right _ _).trans (min_le_left _ _))
      · exact sub_nonneg.2 ((min_le_right _ _).trans (min_le_right _ _))
    · exact le_rfl
  have e0 : y 0 = (z.im - z.re / 3) / 2 - m := by simp [y, l]
  have e2 : y 2 = (-z.im - z.re / 3) / 2 - m := by simp [y, l]
  have e4 : y 4 = z.re / 3 - m := by simp [y, l]
  have hr : 0 < r := by
    by_contra hn
    have h1 := h0 0
    have h2 := h0 2
    have h4 := h0 4
    refine hz (Complex.ext ?_ ?_) <;> simp only [Complex.zero_re, Complex.zero_im] <;> linarith
  have hmin : y 0 = 0 ∨ y 2 = 0 ∨ y 4 = 0 := by
    have h : m = l 0 ∨ m = l 2 ∨ m = l 4 :=
      (min_choice (l 0) (min (l 2) (l 4))).imp_right fun h => by
        simpa only [m, h] using min_choice (l 2) (l 4)
    exact h.imp (fun h => by simp [y, ← h])
      (.imp (fun h => by simp [y, ← h]) fun h => by simp [y, ← h])
  have hx : r⁻¹ • y ∈ triangle.{u}.points := by
    refine mem_points_triangle.2 ⟨fun k => mul_nonneg (inv_nonneg.2 hr.le) (h0 k),
      fun k k0 k2 k4 => ?_, ?_, ?_⟩
    · simp [y, k0, k2, k4]
    · simp only [Pi.smul_apply, smul_eq_mul, ← mul_add]
      exact inv_mul_cancel₀ hr.ne'
    · exact hmin.imp (by simp +contextual) (.imp (by simp +contextual) (by simp +contextual))
  refine ⟨⟨_, hx⟩, r, hr, ?_⟩
  have hm : ∀ k, r * (r⁻¹ • y) k = y k := fun k => by
    rw [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hr.ne']
  refine Complex.ext ?_ ?_
  · simp only [triangleVec, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    linear_combination 2 * hm 4 - hm 0 - hm 2 + 2 * e4 - e0 - e2
  · simp only [triangleVec, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    linear_combination hm 0 - hm 2 + e0 - e2

/-- The triangle is seen from its centre as a circle, and has a reflection. -/
theorem exists_direction :
    ∃ (β : triangle.{u}.Space → ℂ) (σ : triangle.{u}.Space ≃ₜ triangle.{u}.Space),
      Continuous β ∧ Function.Injective β ∧ range β = Metric.sphere 0 1 ∧
      (∀ x, PL.IsAffineSelectionAt Subtype.val (Subtype.val ∘ σ) x) ∧
      ∀ x, β (σ x) = (starRingEnd ℂ) (β x) := by
  have hne (x : triangle.{u}.Space) : triangleVec x.1 ≠ 0 := fun h => by
    have := (eq_of_smul_triangleVec (x := x) (y := x) zero_le_one zero_le_two
      (by rw [h, smul_zero, smul_zero])).1
    norm_num at this
  have hc : Continuous fun x : triangle.{u}.Space => triangleVec x.1 := by
    have (k : ℕ) : Continuous fun x : triangle.{u}.Space => x.1 k :=
      (continuous_apply k).comp continuous_subtype_val
    exact Complex.equivRealProdCLM.symm.continuous.comp
      ((((this 4).const_mul 2).sub (this 0)).sub (this 2) |>.prodMk ((this 0).sub (this 2)))
  have hσ (x : triangle.{u}.Space) : x.1 ∘ Equiv.swap 0 2 ∈ triangle.{u}.points := by
    obtain ⟨h0, h1, h2, h3⟩ := mem_points_triangle.1 x.2
    refine mem_points_triangle.2 ⟨fun k => h0 _, fun k k0 k2 k4 => ?_, ?_, ?_⟩
    · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne k0 k2]
      exact h1 k k0 k2 k4
    · simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (show (4 : ℕ) ≠ 0 by decide) (show (4 : ℕ) ≠ 2 by decide)]
      linarith
    · simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (show (4 : ℕ) ≠ 0 by decide) (show (4 : ℕ) ≠ 2 by decide)]
      tauto
  have hinv (x : ℕ → ℝ) : (x ∘ Equiv.swap 0 2) ∘ Equiv.swap 0 2 = x :=
    funext fun k => congrArg x (Equiv.swap_apply_self 0 2 k)
  have hσc : Continuous fun x : triangle.{u}.Space => (⟨_, hσ x⟩ : triangle.{u}.Space) :=
    Continuous.subtype_mk (f := fun x : triangle.{u}.Space => x.1 ∘ Equiv.swap 0 2)
      (continuous_pi fun k => (continuous_apply (Equiv.swap 0 2 k)).comp continuous_subtype_val) _
  have hvec (x : ℕ → ℝ) : triangleVec (x ∘ Equiv.swap 0 2) = (starRingEnd ℂ) (triangleVec x) := by
    refine Complex.ext ?_ ?_ <;>
      simp only [triangleVec, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (show (4 : ℕ) ≠ 0 by decide) (show (4 : ℕ) ≠ 2 by decide),
        Complex.conj_re, Complex.conj_im] <;> ring
  refine ⟨fun x => ‖triangleVec x.1‖⁻¹ • triangleVec x.1,
    ⟨⟨fun x => ⟨_, hσ x⟩, fun x => ⟨_, hσ x⟩, fun x => Subtype.ext (hinv _),
      fun x => Subtype.ext (hinv _)⟩, hσc, hσc⟩,
    (hc.norm.inv₀ fun x => norm_ne_zero_iff.2 (hne x)).smul hc, fun x y h => ?_, ?_,
    fun x => PL.isAffineSelectionAt_of_eventually_eq_affine
      (LinearMap.funLeft ℝ ℝ (Equiv.swap 0 2)).toAffineMap (.of_forall fun _ => rfl), fun x => ?_⟩
  · exact (eq_of_smul_triangleVec (inv_nonneg.2 (norm_nonneg _)) (inv_nonneg.2 (norm_nonneg _))
      h).2.resolve_left (inv_ne_zero (norm_ne_zero_iff.2 (hne x)))
  · refine subset_antisymm ?_ fun z hz => ?_
    · rintro _ ⟨x, rfl⟩
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne x))]
    · obtain ⟨x, r, hr, rfl⟩ := exists_smul_triangleVec (z := z)
        (norm_ne_zero_iff.1 (by rw [mem_sphere_zero_iff_norm.1 hz]; exact one_ne_zero))
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg hr.le] at hz
      exact ⟨x, congrArg (· • triangleVec x.1) (inv_eq_of_mul_eq_one_left hz)⟩
  · change ‖triangleVec (x.1 ∘ Equiv.swap 0 2)‖⁻¹ • triangleVec (x.1 ∘ Equiv.swap 0 2) =
      (starRingEnd ℂ) (‖triangleVec x.1‖⁻¹ • triangleVec x.1)
    rw [hvec, Complex.norm_conj, Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal]

variable {D : DefectData.{u} 3}

/-- A decorated circle is piecewise linearly a triangle. -/
theorem exists_homeomorph_triangle {S : StratifiedComplex D.Label 2}
    (hS : IsDefectSphere D.adjacency (i := 1) S) : ∃ τ : S.Space ≃ₜ triangle.{u}.Space,
      (∀ x, PL.IsAffineSelectionAt Subtype.val (Subtype.val ∘ τ) x) ∧
      ∀ x, PL.IsAffineSelectionAt Subtype.val (Subtype.val ∘ τ.symm) x := by
  obtain ⟨-, o, ⟨e⟩⟩ := hS
  have h : triangle.{u}.faces = (joinSphere 2 ⟨Fin.last 3, ⟨⟨⟩, rfl⟩⟩ o
      (empty (bulkLabels.{u} 3) 4)).faces := by
    ext s
    exact (mem_faces_joinSphere (L := bulkLabels.{u} 3) (by norm_num)).trans
      (mem_faces_joinSphere (L := bulkLabels.{u} 3) (by norm_num)).symm
  let k := Homeomorph.setCongr (points_underlying S).symm
  let l := Homeomorph.setCongr (FurtherTheory.PointDefects.points_eq_of_faces h)
  refine ⟨k.trans (e.toHomeomorph.trans l.symm), fun x => ?_, fun x => ?_⟩
  · obtain ⟨U, hU, A, hA⟩ := e.isPL (k x)
    exact ⟨_, k.continuous.continuousAt hU, A, fun y hy => hA _ hy⟩
  · obtain ⟨U, hU, A, hA⟩ := e.isPL_symm (l x)
    exact ⟨_, l.continuous.continuousAt hU, A, fun y hy => hA _ hy⟩

/-- **Angles on two decorated circles**: one piecewise linear map between the circles keeps the
angle, another one reverses it. -/
theorem exists_angles {S S' : StratifiedComplex D.Label 2}
    (hS : IsDefectSphere D.adjacency (i := 1) S) (hS' : IsDefectSphere D.adjacency (i := 1) S') :
    ∃ (α : S.Space → ℂ) (α' : S'.Space → ℂ),
      (Continuous α ∧ Function.Injective α ∧ range α = Metric.sphere 0 1) ∧
      (Continuous α' ∧ Function.Injective α' ∧ range α' = Metric.sphere 0 1) ∧
      ∀ κ : ℂ ≃ₗᵢ[ℝ] ℂ, κ = .refl ℝ ℂ ∨ κ = Complex.conjLIE →
        ∃ (ψ : S.Space → S'.Space) (A : Finset ((ℕ → ℝ) →ᵃ[ℝ] (ℕ → ℝ))),
          (∀ z, ∃ f ∈ A, (ψ z).1 = f z.1) ∧ ∀ z, α' (ψ z) = κ (α z) := by
  classical
  obtain ⟨β, σ, hβ, hi, hr, hσ, hβσ⟩ := exists_direction.{u}
  obtain ⟨τ, hτ, -⟩ := exists_homeomorph_triangle hS
  obtain ⟨τ', -, hτ'⟩ := exists_homeomorph_triangle hS'
  refine ⟨β ∘ τ, β ∘ τ', ⟨hβ.comp τ.continuous, hi.comp τ.injective, ?_⟩,
    ⟨hβ.comp τ'.continuous, hi.comp τ'.injective, ?_⟩, fun κ hκ => ?_⟩
  · rw [range_comp, τ.surjective.range_eq, image_univ, hr]
  · rw [range_comp, τ'.surjective.range_eq, image_univ, hr]
  obtain ⟨ρ, hρ, hβρ⟩ : ∃ ρ : triangle.{u}.Space ≃ₜ triangle.{u}.Space,
      (∀ x, PL.IsAffineSelectionAt Subtype.val (Subtype.val ∘ ρ) x) ∧ ∀ x, β (ρ x) = κ (β x) := by
    rcases hκ with rfl | rfl
    · exact ⟨.refl _, fun x => PL.isAffineSelectionAt_of_eventually_eq_affine (.id ℝ _)
        (.of_forall fun _ => rfl), fun x => rfl⟩
    · exact ⟨σ, hσ, hβσ⟩
  have h (x) : PL.IsAffineSelectionAt Subtype.val (Subtype.val ∘ (τ'.symm ∘ ρ ∘ τ)) x :=
    PL.IsAffineSelectionAt.comp (f' := ρ ∘ τ) (hτ' (ρ (τ x)))
      ((hρ (τ x)).comp (hτ x) τ.continuous.continuousAt)
      (ρ.continuous.comp τ.continuous).continuousAt
  choose U hU A hA using h
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover U hU
  refine ⟨τ'.symm ∘ ρ ∘ τ, t.biUnion A, fun z => ?_, fun z => ?_⟩
  · obtain ⟨x, hx, hz⟩ := mem_iUnion₂.1 (ht.superset (mem_univ z))
    obtain ⟨f, hf, e⟩ := hA x z hz
    exact ⟨f, Finset.mem_biUnion.2 ⟨x, hx, hf⟩, e⟩
  · simp [hβρ]

end DefectTQFT.StratifiedComplex
