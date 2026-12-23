/-
The signs of the Z-paths of a handle slide of dimension three.
-/
import Canon.Lemmas.ComplementaryLemmas.ZPath.OddSlide.Equations

/-!
# The signs of a handle slide of dimension three

Normal frames where the descending manifold of the saddle `(0, 0, 0)` meets the ascending manifold
of the saddle `(1, 0, 0)`, and the sign of their intersection.

## Main results

* `ComplementaryLemmas.ZPath.OddSlide.coorientation`: the normal frames.
* `ComplementaryLemmas.ZPath.OddSlide.sign_coorientation`: the sign is `1`.
-/

open Set Filter Bundle Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.ZPath.OddSlide

section Tangent

variable {x : ℝ}

theorem mem_descending (hx : x ∈ Ioo 0 1) :
    (⟨0, ![x, 0, 0]⟩ : Tot) ∈ descendingManifold ξ (locus 0 0) :=
  mem_descendingManifold_zero.2 (by simpa using ⟨hx.1.le, hx.2⟩)

theorem mem_ascending (hx : x ∈ Ioo 0 1) :
    (⟨0, ![x, 0, 0]⟩ : Tot) ∈ ascendingManifold ξ (locus 1 0) :=
  mem_ascendingManifold_one.2 (by simpa using ⟨hx.1, hx.2.le⟩)

theorem eventually_region (hx : x ∈ Ioo 0 1) : ∀ᶠ y in 𝓝 ((0 : ℝ), ![x, 0, 0]),
    0 < 1 - y.2 0 ^ 2 * y.2 1 ^ 2 ∧ y.2 0 ∈ Ioo 0 1 ∧
      y.1 ∈ Icc HandleSlide.α.lo HandleSlide.α.hi := by
  have h1 : Continuous fun y : ℝ × (Fin 3 → ℝ) ↦ 1 - y.2 0 ^ 2 * y.2 1 ^ 2 := by fun_prop
  have h2 : Continuous fun y : ℝ × (Fin 3 → ℝ) ↦ y.2 0 := by fun_prop
  exact (h1.continuousAt.eventually (lt_mem_nhds (by simp))).and
    ((h2.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hx)).and
      (continuous_fst.continuousAt.eventually_mem
        (Icc_mem_nhds (by norm_num [HandleSlide.α]) (by norm_num [HandleSlide.α]))))

theorem span_eqD (hx : x ∈ Ioo 0 1) {k : ℕ} (hk : k = 3 - ind ![0, 0, 0]) :
    Submodule.span ℝ (tangentConeAt ℝ (pullbackChart HandleSlide.α.toFun 0 ⁻¹'
      descendingManifold ξ (locus 0 0) ∩ Icc HandleSlide.α.lo HandleSlide.α.hi ×ˢ univ)
        (0, ![x, 0, 0])) =
      (ContinuousLinearMap.pi fun j : Fin k ↦ eqD ![0, 0, 0] (0, ![x, 0, 0]) j).ker := by
  have hz := descending_spec (by simp [crit]) (z := (0, ![x, 0, 0])) (mem_descending hx) hk
  refine span_tangentConeAt_eq_ker (hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
    (Filter.Eventually.of_forall (hasFDerivAt_funD ![0, 0, 0] k))
      (continuous_eqD ![0, 0, 0] k).continuousAt) hz.2.ne' ((eventually_region hx).mono fun y hy ↦
    ⟨fun h ↦ (descending_spec (by simp [crit]) (z := y) h.1 hk).1.trans hz.1.symm, fun h ↦ ?_⟩)
  replace h := h.trans hz.1
  obtain rfl : k = 2 := by simpa [ind] using hk
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [funD, gD] at h0 h1
  exact ⟨mem_descendingManifold_zero.2 ⟨hy.1, ⟨hy.2.1.1.le, hy.2.1.2⟩, by
    change _ = y.1 * _ * _ * _
    linear_combination h0, h1⟩, hy.2.2, trivial⟩

theorem span_eqA (hx : x ∈ Ioo 0 1) {k : ℕ} (hk : k = ind ![1, 0, 0]) :
    Submodule.span ℝ (tangentConeAt ℝ (pullbackChart HandleSlide.α.toFun 0 ⁻¹'
      ascendingManifold ξ (locus 1 0) ∩ Icc HandleSlide.α.lo HandleSlide.α.hi ×ˢ univ)
        (0, ![x, 0, 0])) =
      (ContinuousLinearMap.pi fun j : Fin k ↦ eqA ![1, 0, 0] (0, ![x, 0, 0]) j).ker := by
  obtain ⟨hz, v, hv⟩ :=
    ascending_spec (by simp [crit]) (z := (0, ![x, 0, 0])) (mem_ascending hx) hk
  refine span_tangentConeAt_eq_ker (hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
    (Filter.Eventually.of_forall (hasFDerivAt_funA ![1, 0, 0] k))
      (continuous_eqA ![1, 0, 0] k).continuousAt) hv.ne' ((eventually_region hx).mono fun y hy ↦
    ⟨fun h ↦ (ascending_spec (by simp [crit]) (z := y) h.1 hk).1.trans hz.symm, fun h ↦ ?_⟩)
  replace h := h.trans hz
  obtain rfl : k = 1 := by simpa [ind] using hk
  have h0 := congrFun h 0
  simp [funA, gA] at h0
  exact ⟨mem_ascendingManifold_one.2 ⟨hy.1, ⟨hy.2.1.1, hy.2.1.2.le⟩, by
    change _ = -(y.1 * _ * _) * _
    linear_combination -h0⟩, hy.2.2, trivial⟩

end Tangent

/-- Normal vectors of the descending manifold of `(0, 0, 0)` at the point `(x, 0, 0)` over `0`. -/
def frameD (x : ℝ) : ℕ → ℝ × (Fin 3 → ℝ)
  | 0 => (-1, ![0, (1 - x) * (1 + 2 * x) / (6 * x), 0])
  | _ => (0, ![0, 0, 1])

/-- A normal vector of the ascending manifold of `(1, 0, 0)` at the point `(x, 0, 0)` over `0`. -/
def frameA (x : ℝ) (_ : ℕ) : ℝ × (Fin 3 → ℝ) := (-1, ![0, -(x * (3 - 2 * x) / (6 * (1 - x))), 0])

theorem neg_ξ (x : ℝ) : -ξ (⟨0, ![x, 0, 0]⟩ : Tot) = ![x - x ^ 2, 0, 0] :=
  funext (forall_three.2 ⟨by simp [ξ], by simp [ξ, wdot], by simp [ξ]⟩)

theorem iiPoint_spec {t : ℝ} {w : Fin 3 → ℝ} {p q : Set Tot} {i : ℕ}
    (h : IsIIPoint f ξ HandleSlide.α t w p q i) {k l : ℕ} (hk : k = 3 - ind (pt p))
    (hl : l = ind (pt q)) :
    let L := ContinuousLinearMap.pi fun j : Fin k ↦ eqD (pt p) (t, w) j
    let M := ContinuousLinearMap.pi fun j : Fin l ↦ eqA (pt q) (t, w) j
    let n := ((0 : ℝ), -ξ (pullbackChart HandleSlide.α.toFun t (t, w)))
    Submodule.span ℝ (tangentConeAt ℝ (pullbackChart HandleSlide.α.toFun t ⁻¹'
      descendingManifold ξ p ∩ Icc HandleSlide.α.lo HandleSlide.α.hi ×ˢ univ) (t, w)) = L.ker ∧
    Submodule.span ℝ (tangentConeAt ℝ (pullbackChart HandleSlide.α.toFun t ⁻¹'
      ascendingManifold ξ q ∩ Icc HandleSlide.α.lo HandleSlide.α.hi ×ˢ univ) (t, w)) = M.ker ∧
    0 < detForm L (fun j ↦ frameD (w 0) j) ∧ 0 < detForm M (fun j ↦ frameA (w 0) j) ∧
    (∀ j : Fin k, M (frameD (w 0) j) = 0) ∧ (∀ j : Fin l, L (frameA (w 0) j) = 0) ∧
    k + l + 1 = Module.finrank ℝ (ℝ × (Fin 3 → ℝ)) ∧ n ≠ 0 ∧ L n = 0 ∧ M n = 0 := by
  obtain ⟨rfl, hx, hw, rfl, rfl, rfl⟩ := isIIPoint h
  generalize w 0 = x at *
  subst hw
  rw [show pt (locus 0 0) = ![0, 0, 0] from pt_eq _] at hk ⊢
  rw [show pt (locus 1 0) = ![1, 0, 0] from pt_eq _] at hl ⊢
  refine ⟨span_eqD hx hk, span_eqA hx hl, ?_⟩
  obtain rfl : k = 2 := by simpa [ind] using hk
  obtain rfl : l = 1 := by simpa [ind] using hl
  have hx0 := hx.1
  have hx1 := sub_pos.2 hx.2
  have hx3 : 0 < 3 - 2 * x := by linarith
  have hn : -ξ (pullbackChart HandleSlide.α.toFun 0 (0, ![x, 0, 0])) = ![x - x ^ 2, 0, 0] := neg_ξ x
  simp only [hn]
  refine ⟨?_, ?_, fun j ↦ funext fun _ ↦ ?_, fun _ ↦ funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩),
    by simp, fun h ↦ ?_, funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩), funext fun _ ↦ ?_⟩
  · rw [detForm_apply, Matrix.det_fin_two]
    simp [eqD, gD', cov_apply, frameD]
    have h1 : 0 < x * (3 - 2 * x) := by positivity
    have h2 : 0 < 6 * (1 - x) * ((1 - x) * (1 + 2 * x) / (6 * x)) := by positivity
    linarith
  · rw [detForm_apply, Matrix.det_fin_one]
    simp [eqA, gA', cov_apply, frameA]
    have h1 : 0 < (1 - x) * (1 + 2 * x) := by positivity
    have h2 : 0 < 6 * x * (x * (3 - 2 * x) / (6 * (1 - x))) := by positivity
    linarith
  · revert j
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simp [eqA, gA', cov_apply, frameD]
      field_simp
      ring
    · simp [eqA, gA', cov_apply, frameD]
  · simp [eqD, gD', cov_apply, frameA]
    field_simp
    ring
  · simp [eqD, cov_apply, frameA]
  · have := congrFun (congrArg Prod.snd h) 0
    simp at this
    nlinarith
  · simp [eqD, gD', cov_apply]
  · simp [eqD, cov_apply]
  · simp [eqA, gA', cov_apply]

/-- The coordinates `(t, x, w, v)`. -/
def coords : ℝ × (Fin 3 → ℝ) →L[ℝ] Fin 4 → ℝ :=
  ContinuousLinearMap.pi ![cov 1 0 0 0, cov 0 1 0 0, cov 0 0 1 0, cov 0 0 0 1]

theorem coords_apply (v : ℝ × (Fin 3 → ℝ)) : coords v = ![v.1, v.2 0, v.2 1, v.2 2] := by
  funext i
  fin_cases i <;> simp [coords, cov_apply]

/-- The determinant of three vectors. -/
def det3 (a b c : Fin 3 → ℝ) : ℝ := a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) +
  a 2 * (b 0 * c 1 - b 1 * c 0)

/-- The determinant of a frame in terms of the vectors of the fibre in it. -/
theorem detForm_coords (v : Fin 4 → ℝ × (Fin 3 → ℝ)) :
    detForm coords v = (v 0).1 * det3 (v 1).2 (v 2).2 (v 3).2 -
      (v 1).1 * det3 (v 0).2 (v 2).2 (v 3).2 + (v 2).1 * det3 (v 0).2 (v 1).2 (v 3).2 -
      (v 3).1 * det3 (v 0).2 (v 1).2 (v 2).2 := by
  have h (i : Fin 4) {a b c : Fin 4} (ha : i.succAbove 0 = a) (hb : i.succAbove 1 = b)
      (hc : i.succAbove 2 = c) : Matrix.det ((Matrix.of fun j ↦ coords (v j)).submatrix i.succAbove
        Fin.succ) = det3 (v a).2 (v b).2 (v c).2 := by
    subst ha hb hc
    rw [Matrix.det_fin_three]
    simp [coords_apply, det3]
    ring
  rw [detForm_apply, Matrix.det_succ_column_zero, Fin.sum_univ_four,
    h 0 (a := 1) (b := 2) (c := 3) rfl rfl rfl, h 1 (a := 0) (b := 2) (c := 3) rfl rfl rfl,
    h 2 (a := 0) (b := 1) (c := 3) rfl rfl rfl, h 3 (a := 0) (b := 1) (c := 2) rfl rfl rfl]
  simp [coords_apply]
  ring

theorem detForm_coords_ne_zero : detForm coords ≠ 0 := fun h ↦ by
  have := detForm_coords ![(1, 0), (0, ![1, 0, 0]), (0, ![0, 1, 0]), (0, ![0, 0, 1])]
  rw [h] at this
  simp [det3] at this

theorem finrank_eq : 4 = Module.finrank ℝ (ℝ × (Fin 3 → ℝ)) := by simp

/-- The orientation `dt ∧ dx ∧ dw ∧ dv`. -/
def or4 : Orientation ℝ (ℝ × (Fin 3 → ℝ)) (Fin (Module.finrank ℝ (ℝ × (Fin 3 → ℝ)))) :=
  orient coords finrank_eq detForm_coords_ne_zero

/-- Normal frames of the two manifolds at a point `(0, x, 0, 0)`. -/
def coorientation {t : ℝ} {w : Fin 3 → ℝ} {p q : Set Tot} {i : ℕ}
    (h : IsIIPoint f ξ HandleSlide.α t w p q i) : IICoorientation ξ HandleSlide.α t w p q
      (detForm (ContinuousLinearMap.pi fun j : Fin (3 - ind (pt p)) ↦ eqD (pt p) (t, w) j))
      (detForm (ContinuousLinearMap.pi fun j : Fin (ind (pt q)) ↦ eqA (pt q) (t, w) j)) :=
  have e := iiPoint_spec h rfl rfl
  iiCoorientation (fun j ↦ frameD (w 0) j) (fun j ↦ frameA (w 0) j) h.2.2.2.2.2.1 e.1 e.2.1
    e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2.1 e.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.1
    e.2.2.2.2.2.2.2.2.1 e.2.2.2.2.2.2.2.2.2

theorem append_eq {V : Type*} {k l : ℕ} (hk : k = 2) (hl : l = 1) (n : V) (u v : ℕ → V)
    (e : 4 = 1 + (k + l)) :
    Fin.append (fun _ : Fin 1 ↦ n) (Fin.append (fun j : Fin k ↦ u j) fun j : Fin l ↦ v j) ∘
      Fin.cast e = ![n, u 0, u 1, v 0] := by
  subst hk hl
  funext i
  fin_cases i <;> rfl

theorem sign_coorientation {t : ℝ} {w : Fin 3 → ℝ} {p q : Set Tot} {i : ℕ}
    (h : IsIIPoint f ξ HandleSlide.α t w p q i) : (coorientation h).sign or4 = 1 := by
  obtain ⟨ht, hx, hw, hp, hq, -⟩ := isIIPoint h
  have hk : 3 - ind (pt p) = 2 := by
    rw [hp, show pt (locus 0 0) = ![0, 0, 0] from pt_eq _]
    simp [ind]
  have hl : ind (pt q) = 1 := by
    rw [hq, show pt (locus 1 0) = ![1, 0, 0] from pt_eq _]
    simp [ind]
  have hn : -ξ (pullbackChart HandleSlide.α.toFun t (t, w)) = ![w 0 - w 0 ^ 2, 0, 0] := by
    rw [ht, hw]
    exact neg_ξ (w 0)
  have hx0 := hx.1
  have hx1 := sub_pos.2 hx.2
  have hx3 : 0 < 3 - 2 * w 0 := by linarith
  have e : detForm coords ![((0 : ℝ), ![w 0 - w 0 ^ 2, 0, 0]), frameD (w 0) 0, frameD (w 0) 1,
      frameA (w 0) 0] = w 0 * (1 - w 0) * ((1 - w 0) * (1 + 2 * w 0) / (6 * w 0) +
        w 0 * (3 - 2 * w 0) / (6 * (1 - w 0))) := by
    rw [detForm_coords]
    simp [det3, frameD, frameA]
    ring
  rw [IICoorientation.sign, or4, sign_orient]
  refine (congrArg (fun x : SignType ↦ (x : ℤ)) ?_).trans SignType.coe_one
  rw [sign_eq_one_iff]
  refine lt_of_lt_of_eq ?_ (congrArg (detForm coords)
    (append_eq hk hl _ (frameD (w 0)) (frameA (w 0)) (by rw [hk, hl]))).symm
  rw [hn, e]
  positivity

end ComplementaryLemmas.ZPath.OddSlide
