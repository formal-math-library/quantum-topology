/-
Rounding the corners of a polygonal link: a smooth link along the polygons whose shadow has the
same double points.
-/
import Canon.Lemmas.Diagram.PolygonLoop
import Canon.Lemmas.Knot.MollifyAffine
import Canon.Lemmas.Knot.Mollify

/-!
# Rounding the corners of a polygonal link

Let the vertical projection of a polygonal link be regular: the shadows of two points coincide only
inside two edges with crossing shadows.  Mollifying the paths around the polygons by a bump with
small support gives a smooth link that runs along the polygons away from the vertices, whose
shadow is immersed, and whose shadow has no double point near a vertex: a rounding
(`Diagram.IsRounding`).

* `Diagram.mollify_polygonLoop_eq`: the mollified path is on the polygon away from the vertices.
* `Diagram.norm_mollify_polygonLoop_sub_le`: it stays close to the polygon.
* `Diagram.exists_isRounding`: a polygonal link with regular projection has roundings of
  arbitrarily small size, as near to the polygons as wanted.
-/

open Set

open scoped Manifold ContDiff InnerProductSpace

namespace Diagram

variable {n : ℕ}

/-- The vertical projection does not increase the norm. -/
theorem norm_vertProj_le (x : EuclideanSpace ℝ (Fin 3)) : ‖vertProj x‖ ≤ ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  simp only [vertProj, Fin.sum_univ_three, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  simp
  positivity

/-- The vertical projection of a difference. -/
theorem vertProj_sub (x y : EuclideanSpace ℝ (Fin 3)) :
    vertProj x - vertProj y = vertProj (x - y) := by
  rw [← vertProjL_apply, ← vertProjL_apply, ← vertProjL_apply, map_sub]

/-- Between two times at most one unit apart, in either order, the path around a closed polygon
moves by at most the elapsed time multiplied by the length of the longest edge. -/
theorem norm_polygonRun_sub_le_abs (w : Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) {Λ : ℝ}
    (hΛ : ∀ i, ‖w (i + 1) - w i‖ ≤ Λ) {s t : ℝ} (h : |t - s| ≤ 1) :
    ‖polygonRun w t - polygonRun w s‖ ≤ Λ * |t - s| := by
  rcases le_total s t with hst | hst
  · rw [abs_of_nonneg (sub_nonneg.2 hst)] at h ⊢
    exact norm_polygonRun_sub_le w hΛ hst (by linarith)
  · rw [abs_of_nonpos (sub_nonpos.2 hst)] at h ⊢
    rw [norm_sub_rev]
    have := norm_polygonRun_sub_le w hΛ hst (by linarith)
    linarith

section Mollify

variable (φ : ContDiffBump (0 : ℝ)) (w : Fin (n + 1) → EuclideanSpace ℝ (Fin 3))

/-- Away from the vertices the mollified path around a closed polygon is on the polygon: if the
support of the bump is shorter than the time `r`, the mollified path has the value of the path at
every time that is not within `r` of a vertex. -/
theorem mollify_polygonLoop_eq {r : ℝ} (hφ : φ.rOut * ((n : ℝ) + 1) / (2 * Real.pi) ≤ r) {t : ℝ}
    (ht : Int.fract t ∈ Icc r (1 - r)) :
    Knot.mollify φ (polygonLoop w) (polygonAngle n t) = polygonLoop w (polygonAngle n t) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hπ : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  set c : ℝ := ((n : ℝ) + 1) / (2 * Real.pi) with hc
  have hcpos : 0 < c := div_pos hn hπ
  have hkey : ∀ y : ℝ, y * ((n : ℝ) + 1) / (2 * Real.pi) = y * c := fun y => by
    rw [hc]
    ring
  have hφ' : φ.rOut * c ≤ r := by
    rw [← hkey]
    exact hφ
  have ht0 : polygonAngle n t * c = t := by
    rw [← hkey]
    exact polygonAngle_mul_div' n t
  have hfl := Int.floor_add_fract t
  refine Knot.mollify_eq_of_affine φ
    (u := c • (w (polygonEdgeAt n t + 1) - w (polygonEdgeAt n t))) (fun y hy => ?_)
  have hy' : |y * c - t| ≤ r := by
    have : y * c - t = (y - polygonAngle n t) * c := by
      rw [sub_mul, ht0]
    rw [this, abs_mul, abs_of_pos hcpos]
    exact (mul_le_mul_of_nonneg_right hy hcpos.le).trans hφ'
  obtain ⟨h1, h2⟩ := abs_le.1 hy'
  rw [polygonLoop_polygonAngle]
  unfold polygonLoop
  rw [hkey, polygonRun_of_floor_le w t (by linarith [ht.1]) (by linarith [ht.2]),
    polygonRun_of_floor_le w t (Int.floor_le t) (Int.lt_floor_add_one t).le]
  simp only [AffineMap.lineMap_apply_module']
  have e : y * c - ⌊t⌋ = (t - ⌊t⌋) + (y - polygonAngle n t) * c := by
    rw [sub_mul, ht0]
    ring
  rw [e]
  module

/-- The mollified path around a closed polygon stays close to the polygon: if the support of the
bump is shorter than the time `r ≤ 1`, the distance is at most `r` times the length of the longest
edge. -/
theorem norm_mollify_polygonLoop_sub_le {Λ r : ℝ} (hΛ : ∀ i, ‖w (i + 1) - w i‖ ≤ Λ)
    (hΛ0 : 0 ≤ Λ) (hr : r ≤ 1) (hφ : φ.rOut * ((n : ℝ) + 1) / (2 * Real.pi) ≤ r) (x : ℝ) :
    ‖Knot.mollify φ (polygonLoop w) x - polygonLoop w x‖ ≤ Λ * r := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hπ : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  set c : ℝ := ((n : ℝ) + 1) / (2 * Real.pi) with hc
  have hcpos : 0 < c := div_pos hn hπ
  have hkey : ∀ y : ℝ, y * ((n : ℝ) + 1) / (2 * Real.pi) = y * c := fun y => by
    rw [hc]
    ring
  have hφ' : φ.rOut * c ≤ r := by
    rw [← hkey]
    exact hφ
  refine Knot.norm_mollify_sub_le φ (continuous_polygonLoop w) (fun y hy => ?_)
  have hy' : |y * c - x * c| ≤ r := by
    rw [← sub_mul, abs_mul, abs_of_pos hcpos]
    exact (mul_le_mul_of_nonneg_right hy.le hcpos.le).trans hφ'
  unfold polygonLoop
  rw [hkey, hkey]
  exact (norm_polygonRun_sub_le_abs w hΛ (hy'.trans hr)).trans
    (mul_le_mul_of_nonneg_left hy' hΛ0)

end Mollify

section Rounding

variable {k : ℕ} {m : Fin k → ℕ} {v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)}

/-- **Rounding the corners.**  Let the vertical projection of a polygonal link be regular: the
shadows of two points coincide only inside two edges with crossing shadows.  Then the link has
roundings of arbitrarily small size, as near to the paths around the polygons as wanted: the
mollifications of these paths by a bump with small support. -/
theorem exists_isRounding (hv : InjOn (polygonPoint v) (univ ×ˢ Ico (0 : ℝ) 1))
    (hreg : ∀ p ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1,
      ∀ q ∈ (univ : Set (Σ j : Fin k, Fin (m j + 1))) ×ˢ Ico (0 : ℝ) 1, p ≠ q →
      polygonShadow (polygonPoint v p) = polygonShadow (polygonPoint v q) →
        0 < p.2 ∧ polygonTurn v p.1 q.1 ≠ 0)
    {r₀ ρ ε : ℝ} (hr₀ : 0 < r₀) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ r, 0 < r ∧ r ≤ r₀ ∧
      ∃ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k,
        IsRounding v L r ∧ Knot.IsNear (fun j => polygonLoop (v j)) ρ ε L := by
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  set p : Fin k → ℝ → EuclideanSpace ℝ (Fin 3) := fun j => polygonLoop (v j) with hp
  have hc : ∀ j, Continuous (p j) := fun j => continuous_polygonLoop (v j)
  have hper : ∀ j, Function.Periodic (p j) (2 * Real.pi) := fun j => polygonLoop_periodic (v j)
  have hinj : ∀ i j s t, p i s = p j t → i = j ∧ ∃ z : ℤ, s - t = z * (2 * Real.pi) :=
    polygonLoop_injective hv
  obtain ⟨δ', hδ', hloc⟩ := exists_locDir_polygonLoop hv
  obtain ⟨c, hc0, hfar⟩ := Knot.exists_farSep (K := Unit) (fun _ => p)
    (fun i => (hc i).comp continuous_snd) (fun _ => hper) (fun _ => hinj) (half_pos hδ')
  have hρ₁ : 0 < min ρ (δ' / 4) := lt_min hρ (by linarith)
  have hε₁ : 0 < min ε (c / 3) := lt_min hε (by linarith)
  have hεc : min ε (c / 3) < c / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hδρ : δ' / 2 + 2 * min ρ (δ' / 4) ≤ δ' := by
    have := min_le_right ρ (δ' / 4)
    linarith
  obtain ⟨η, hη, Hη⟩ := Knot.exists_forall_norm_mollify_sub_le hc hper hε₁
  -- a bound for the numbers of edges, and one for their lengths
  obtain ⟨N, hN0, hN⟩ : ∃ N : ℝ, 0 < N ∧ ∀ j, (m j : ℝ) + 1 ≤ N := by
    refine ⟨((∑ j, (m j + 1) : ℕ) : ℝ) + 1, by positivity, fun j => ?_⟩
    have h1 : m j + 1 ≤ ∑ j, (m j + 1) :=
      Finset.single_le_sum (f := fun j => m j + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have h2 : ((m j + 1 : ℕ) : ℝ) ≤ ((∑ j, (m j + 1) : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2 ⊢
    linarith
  obtain ⟨Λ, hΛ0, hΛ⟩ : ∃ Λ : ℝ, 0 < Λ ∧ ∀ j i, ‖v j (i + 1) - v j i‖ ≤ Λ := by
    refine ⟨1 + ∑ j, ∑ i, ‖v j (i + 1) - v j i‖, by positivity, fun j i => ?_⟩
    have h1 : ‖v j (i + 1) - v j i‖ ≤ ∑ i, ‖v j (i + 1) - v j i‖ :=
      Finset.single_le_sum (f := fun i => ‖v j (i + 1) - v j i‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ i)
    have h2 : ∑ i, ‖v j (i + 1) - v j i‖ ≤ ∑ j, ∑ i, ‖v j (i + 1) - v j i‖ :=
      Finset.single_le_sum (f := fun j => ∑ i, ‖v j (i + 1) - v j i‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    linarith
  obtain ⟨c₀, hc₀, hsep⟩ := exists_pos_forall_vertProj_polygonLoop_sub_lt hreg
  -- the size of the rounding
  set r : ℝ := min (min r₀ (1 / 16))
    (min (c₀ / (8 * Λ)) (min (η * N / (2 * Real.pi)) (min ρ (δ' / 4) * N / (4 * Real.pi))))
    with hr
  have hr_pos : 0 < r := by
    rw [hr]
    refine lt_min (lt_min hr₀ (by norm_num)) (lt_min (by positivity) (lt_min (by positivity) ?_))
    exact div_pos (mul_pos hρ₁ hN0) (by positivity)
  have hr_le₀ : r ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hr16 : r ≤ 1 / 16 := (min_le_left _ _).trans (min_le_right _ _)
  have hrc : 8 * (Λ * r) ≤ c₀ := by
    have h1 : r ≤ c₀ / (8 * Λ) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hrη : 2 * Real.pi * r / N ≤ η := by
    have h1 : r ≤ η * N / (2 * Real.pi) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    rw [div_le_iff₀ hN0]
    linarith
  have hrρ : 2 * Real.pi * r / N < min ρ (δ' / 4) := by
    have h1 : r ≤ min ρ (δ' / 4) * N / (4 * Real.pi) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    rw [div_lt_iff₀ hN0]
    nlinarith
  have hout : 0 < 2 * Real.pi * r / N := by positivity
  let φ : ContDiffBump (0 : ℝ) :=
    ⟨2 * Real.pi * r / N / 2, 2 * Real.pi * r / N, half_pos hout, half_lt_self hout⟩
  have hφj : ∀ j, φ.rOut * ((m j : ℝ) + 1) / (2 * Real.pi) ≤ r := by
    intro j
    show 2 * Real.pi * r / N * ((m j : ℝ) + 1) / (2 * Real.pi) ≤ r
    have e : 2 * Real.pi * r / N * ((m j : ℝ) + 1) / (2 * Real.pi) = r * (((m j : ℝ) + 1) / N) := by
      field_simp
    rw [e]
    have : ((m j : ℝ) + 1) / N ≤ 1 := (div_le_one hN0).2 (hN j)
    nlinarith
  have hφh : ∀ j, φ.rOut < polygonAngle (m j) (1 / 2) := by
    intro j
    have hm : (0 : ℝ) < (m j : ℝ) + 1 := by positivity
    have h1 := hφj j
    rw [div_le_iff₀ (by positivity)] at h1
    unfold polygonAngle
    rw [lt_div_iff₀ hm]
    nlinarith
  have hn : Knot.IsNear p (min ρ (δ' / 4)) (min ε (c / 3)) (fun i => Knot.mollify φ (p i)) :=
    Knot.isNear_mollify φ hc hrρ (Hη φ hrη)
  obtain ⟨M, hM⟩ := Knot.Link.exists_of_isNear (half_pos hδ') hδρ (hfar ()) hloc hεc
    (fun i => Knot.contDiff_mollify φ (hc i)) (fun i => Knot.periodic_mollify φ (hper i)) hn
  have hM' : (M : Fin k → ℝ → EuclideanSpace ℝ (Fin 3)) = fun i => Knot.mollify φ (p i) :=
    funext fun i => funext (hM i)
  have hΛr : ∀ j x, ‖Knot.mollify φ (p j) x - p j x‖ ≤ Λ * r := fun j x =>
    norm_mollify_polygonLoop_sub_le φ (v j) (hΛ j) hΛ0.le (by linarith) (hφj j) x
  refine ⟨r, hr_pos, hr_le₀, M, ⟨hr_pos, by linarith, fun j t ht => ?_, fun j θ => ?_,
    fun i j s t h hns => ?_⟩, ?_⟩
  · rw [hM]
    exact mollify_polygonLoop_eq φ (v j) (hφj j) ht
  · rw [hM']
    exact vertProj_deriv_mollify_polygonLoop_ne_zero hv hreg φ (hφh j) θ
  · by_contra hcon
    -- a vertex within the time `2 * r` of `s`
    obtain ⟨z, hz⟩ : ∃ z : ℤ, |s - z| ≤ 2 * r := by
      have hfl := Int.floor_add_fract s
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at hcon
      rcases hcon with h1 | h1
      · refine ⟨⌊s⌋, ?_⟩
        rw [abs_of_nonneg (by linarith [Int.fract_nonneg s])]
        linarith
      · refine ⟨⌊s⌋ + 1, ?_⟩
        push_cast
        rw [abs_of_nonpos (by linarith [Int.fract_lt_one s])]
        linarith
    have h1 : ‖M i (polygonAngle (m i) s) - p i (polygonAngle (m i) z)‖ ≤ 3 * (Λ * r) := by
      have e1 : ‖p i (polygonAngle (m i) s) - p i (polygonAngle (m i) z)‖ ≤ Λ * (2 * r) := by
        show ‖polygonLoop (v i) (polygonAngle (m i) s) -
          polygonLoop (v i) (polygonAngle (m i) z)‖ ≤ Λ * (2 * r)
        rw [polygonLoop_polygonAngle, polygonLoop_polygonAngle]
        exact (norm_polygonRun_sub_le_abs (v i) (hΛ i) (by linarith)).trans
          (mul_le_mul_of_nonneg_left hz hΛ0.le)
      calc ‖M i (polygonAngle (m i) s) - p i (polygonAngle (m i) z)‖
          ≤ ‖M i (polygonAngle (m i) s) - p i (polygonAngle (m i) s)‖ +
            ‖p i (polygonAngle (m i) s) - p i (polygonAngle (m i) z)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ Λ * r + Λ * (2 * r) := add_le_add (by rw [hM]; exact hΛr i _) e1
        _ = 3 * (Λ * r) := by ring
    have h2 : ‖p j (polygonAngle (m j) t) - M j (polygonAngle (m j) t)‖ ≤ Λ * r := by
      rw [norm_sub_rev, hM]
      exact hΛr j _
    have h3 : ‖vertProj (p j (polygonAngle (m j) t)) - vertProj (p i (polygonAngle (m i) z))‖
        < c₀ := by
      have e : vertProj (p j (polygonAngle (m j) t)) - vertProj (p i (polygonAngle (m i) z)) =
          vertProj (p j (polygonAngle (m j) t) - M j (polygonAngle (m j) t)) +
            vertProj (M i (polygonAngle (m i) s) - p i (polygonAngle (m i) z)) := by
        rw [← vertProj_sub, ← vertProj_sub, h]
        abel
      rw [e]
      calc ‖vertProj (p j (polygonAngle (m j) t) - M j (polygonAngle (m j) t)) +
            vertProj (M i (polygonAngle (m i) s) - p i (polygonAngle (m i) z))‖
          ≤ ‖vertProj (p j (polygonAngle (m j) t) - M j (polygonAngle (m j) t))‖ +
            ‖vertProj (M i (polygonAngle (m i) s) - p i (polygonAngle (m i) z))‖ :=
            norm_add_le _ _
        _ ≤ Λ * r + 3 * (Λ * r) :=
            add_le_add ((norm_vertProj_le _).trans h2) ((norm_vertProj_le _).trans h1)
        _ < c₀ := by nlinarith [mul_pos hΛ0 hr_pos]
    obtain ⟨hji, w, hw⟩ := hsep i z j t h3
    subst hji
    have hper' : M j (polygonAngle (m j) (t - w * ((m j : ℝ) + 1))) =
        M j (polygonAngle (m j) t) := by
      have e : polygonAngle (m j) t =
          polygonAngle (m j) (t - w * ((m j : ℝ) + 1)) + w * (2 * Real.pi) := by
        rw [← polygonAngle_add_int_mul]
        congr 1
        ring
      rw [e]
      exact ((M.periodic j).int_mul w _).symm
    have hst := eq_of_vertProj_mollify_polygonLoop_eq hv hreg φ (hφh j) z
      (s := s) (t := t - w * ((m j : ℝ) + 1)) (by linarith)
      (by
        have e : t - w * ((m j : ℝ) + 1) - z = t - z - w * ((m j : ℝ) + 1) := by ring
        rw [e]
        exact hw.le)
      (by rw [← hM, ← hM, hper']; exact h)
    apply hns
    rw [sameParam_polygonAngle_iff, polygonPosition_eq_iff]
    exact ⟨rfl, -w, by rw [hst]; push_cast; ring⟩
  · rw [hM']
    exact hn.mono (min_le_left _ _) (min_le_left _ _)

end Rounding

end Diagram
