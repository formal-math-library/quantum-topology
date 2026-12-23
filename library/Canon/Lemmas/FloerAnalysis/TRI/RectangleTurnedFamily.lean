/-
Families over rectangles in turned coordinates.
-/
import Canon.Lemmas.FloerAnalysis.ISO.DualDifferential
import Canon.Lemmas.FloerAnalysis.TRI.RectangleFamily
import Canon.Lemmas.FloerAnalysis.TRI.RectangleTurnModel

/-!
# Turned families over rectangles

In the turned coordinates a family over rectangles is near each vertex again a path, but read in
a coordinate moved by a translation of the half plane that fixes the vertex, at all four vertices:
no choice of one translation gives back the coordinates of `IsRectangleFamily`.  With translations
at all four vertices the families are closed under the turn; the paths are renamed cyclically and
the two whose tori change their order at the ends of the strip are reversed (Ozsváth and Szabó,
§8.4.3).

## Main definitions

* `FloerAnalysis.movedAbscissa`: the coordinates moved at all four vertices.
* `FloerAnalysis.IsMovedRectangleFamily`: families with these coordinates.
* `FloerAnalysis.turnedPaths`, `FloerAnalysis.turnedShifts`: the paths and translations turned.

## Main results

* `FloerAnalysis.exists_radius_turn`: the turn near the vertices.
* `FloerAnalysis.IsRectangleFamily.moved`: families over rectangles are such families.
* `FloerAnalysis.IsMovedRectangleFamily.turned`: so are their turns.
* `FloerAnalysis.isNearlySymmetricPathFor_turnedPaths`: the turned paths are nearly symmetric.
-/

open Complex Set Metric HeegaardFloer
open scoped Real Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

open StripDisc (halfPlanePoint_ne_zero)

/-! ### The coordinates -/

/-- The coordinates at the four vertices of the rectangle of height `h`, moved by `σ k h`. -/
def movedAbscissa (σ : Fin 4 → ℝ → ℝ) (h : ℝ) : Fin 4 → ℂ → ℝ :=
  ![fun z => vertexCoordinate (σ 0 h) z, fun z => vertexCoordinate (σ 1 h) (I * z),
    fun z => vertexCoordinate (σ 2 h) (I * stripShift (-h) z),
    fun z => 1 - vertexCoordinate (σ 3 h) (-z)]

/-- The paths at the vertices of the turned rectangle. -/
def turnedPaths {α : Type*} (P : Fin 4 → ℝ → α) : Fin 4 → ℝ → α :=
  ![P 1, P 2, fun s => P 3 (1 - s), fun s => P 0 (1 - s)]

/-- The translations at the vertices of the turned rectangle. -/
def turnedShifts (σ : Fin 4 → ℝ → ℝ) : Fin 4 → ℝ → ℝ :=
  ![fun k => Real.exp (-(π * k)) * (σ 1 (dualHeight k) - 1) / 2,
    fun k => (Real.exp (-(π * k)) * σ 2 (dualHeight k) - 1) / (1 - Real.exp (-(π * k))),
    fun k => 2 * σ 3 (dualHeight k) - 1,
    fun k => (1 + σ 0 (dualHeight k)) / Real.exp (-(π * k))]

/-- The point of the half plane of the opposite point. -/
theorem halfPlanePoint_neg {z : ℂ} (h₁ : z ≠ -I) (h₂ : z ≠ I) :
    halfPlanePoint (-z) = -1 / halfPlanePoint z := by
  have hd := one_sub_I_mul_ne_zero h₁
  have hd' := one_sub_I_mul_ne_zero (z := -z) fun e => h₂ (neg_inj.1 e)
  rw [eq_div_iff (halfPlanePoint_ne_zero h₂ h₁), halfPlanePoint, halfPlanePoint,
    div_mul_div_comm, div_eq_iff (mul_ne_zero hd' hd)]
  linear_combination ((1 - I * z) * (1 + I * z)) * I_mul_I

/-- Away from the ends the strip coordinate is read backwards at the opposite point. -/
theorem one_sub_vertexCoordinate_neg {z : ℂ} (hz : ‖z‖ ≤ 1) (h₁ : z ≠ -I) (h₂ : z ≠ I) :
    1 - vertexCoordinate 0 (-z) = stripCoordinate z := by
  have hne := halfPlanePoint_ne_zero h₂ h₁
  have him := im_halfPlanePoint_nonneg hz
  rw [← vertexCoordinate_zero, vertexCoordinate, vertexCoordinate, ofReal_zero, add_zero, add_zero,
    halfPlanePoint_neg h₁ h₂, eq_div_iff Real.pi_ne_zero, sub_mul,
    div_mul_cancel₀ _ Real.pi_ne_zero, one_mul]
  generalize halfPlanePoint z = w at hne him
  rcases eq_or_ne (arg w) π with hπ | hπ
  · obtain ⟨hre, him0⟩ := arg_eq_pi_iff.1 hπ
    rw [hπ, show w = (w.re : ℂ) from Complex.ext rfl (by simpa using him0),
      show (-1 : ℂ) / (w.re : ℂ) = ((-1 / w.re : ℝ) : ℂ) by push_cast; exact rfl,
      arg_ofReal_of_nonneg (div_nonneg_of_nonpos (by norm_num) hre.le), sub_zero]
  · rcases him.lt_or_eq with hpos | h0
    · rw [show (-1 : ℂ) / w = -w⁻¹ by ring,
        arg_neg_eq_arg_add_pi_of_im_neg (by
          rw [inv_im]; exact div_neg_of_neg_of_pos (neg_neg_of_pos hpos) (normSq_pos.2 hne)),
        arg_inv, if_neg hπ]
      ring
    · have hre : 0 < w.re := by
        rcases lt_trichotomy w.re 0 with hr | hr | hr
        · exact absurd (arg_eq_pi_iff.2 ⟨hr, h0.symm⟩) hπ
        · exact absurd (Complex.ext hr h0.symm) hne
        · exact hr
      rw [show w = (w.re : ℂ) from Complex.ext rfl (by simpa using h0.symm),
        show (-1 : ℂ) / (w.re : ℂ) = ((-1 / w.re : ℝ) : ℂ) by push_cast; exact rfl,
        arg_ofReal_of_neg (div_neg_of_neg_of_pos (by norm_num) hre),
        arg_ofReal_of_nonneg hre.le, sub_self]

/-- The coordinates of a family over rectangles are moved ones with three translations zero. -/
theorem movedAbscissa_eq_rectangleAbscissa (δ : ℝ → ℝ) {h : ℝ} {z : ℂ}
    (hz : (h, z) ∈ rectangleDomain) (k : Fin 4) :
    movedAbscissa ![fun _ => 0, fun _ => 0, δ, fun _ => 0] h k z = rectangleAbscissa δ h k z := by
  obtain ⟨-, hn, hv⟩ := hz
  simp only [rectangleCorners, mem_insert_iff, mem_singleton_iff, not_or] at hv
  fin_cases k <;> simp [movedAbscissa, rectangleAbscissa, vertexCoordinate_zero]
  rw [← vertexCoordinate_zero]
  exact one_sub_vertexCoordinate_neg (mem_closedBall_zero_iff.1 hn) hv.1 hv.2.2.2

/-! ### The turn of the coordinates -/

variable (σ : Fin 4 → ℝ → ℝ)

/-- Values of the half plane at real multiples have one coordinate. -/
theorem vertexCoordinate_congr {δ δ' c : ℝ} (hc : 0 < c) {w w' : ℂ}
    (h : halfPlanePoint w' + δ' = (c : ℂ) * (halfPlanePoint w + δ)) :
    vertexCoordinate δ' w' = vertexCoordinate δ w := by
  rw [vertexCoordinate, vertexCoordinate, h, arg_real_mul _ hc]

/-- **Each coordinate of the old rectangle at the turned point is one of the turned rectangle.** -/
theorem turnedPaths_movedAbscissa {α : Type*} (P : Fin 4 → ℝ → α) {k : ℝ} {z : ℂ}
    (hp : (k, z) ∈ rectangleDomain) (j : Fin 4) :
    turnedPaths P j (movedAbscissa (turnedShifts σ) k j z) =
      P (j + 1) (movedAbscissa σ (dualHeight k) (j + 1) (rectangleTurn k z)) := by
  have hq := rectangleTurn_mem_domain hp
  obtain ⟨hk, hz, hv⟩ := hp
  obtain ⟨hh, hw, hv'⟩ := hq
  rw [mem_closedBall_zero_iff] at hz hw
  simp only [rectangleCorners, coe_heightPoint_zero, mem_insert_iff, mem_singleton_iff,
    not_or] at hv hv'
  change 0 < k at hk
  change ‖z‖ ≤ 1 at hz
  change ‖rectangleTurn k z‖ ≤ 1 at hw
  obtain ⟨g1, g2⟩ := halfPlanePoint_rectangleTurn k hz hv.1 hv.2.2.2
  set a := Real.exp (-(π * k)) with ha
  have ha0 : 0 < a := Real.exp_pos _
  have ha1 : 0 < 1 - a := sub_pos.2 (exp_neg_pi_mul_lt_one hk)
  have hac : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha0.ne'
  have ha1c : (1 : ℂ) - a ≠ 0 := by exact_mod_cast ha1.ne'
  have hζ : halfPlanePoint z ≠ 0 := halfPlanePoint_ne_zero hv.2.2.2 hv.1
  -- moved translates of points off the middle vertices
  have hmid : ∀ (c : ℝ) (w : ℂ), ‖w‖ ≤ 1 → w ≠ -I → w ≠ (heightPoint c : ℂ) →
      halfPlanePoint (I * stripShift (-c) w) =
        (1 + (Real.exp (π * c) : ℂ) * halfPlanePoint w) /
          (1 - (Real.exp (π * c) : ℂ) * halfPlanePoint w) ∧
        1 - (Real.exp (π * c) : ℂ) * halfPlanePoint w ≠ 0 := fun c w hw h1 h2 => by
    have hback : ∀ v, stripShift (-c) w = v → w = stripShift c v := fun v e => by
      have h := stripShift_neg_stripShift (-c) hw
      rw [neg_neg, e] at h
      exact h.symm
    have e1 : stripShift (-c) w ≠ -I := fun e => h1 (by rw [hback _ e, stripShift_neg_I])
    have e2 : stripShift (-c) w ≠ -1 := fun e =>
      h2 (by rw [heightPoint_eq_stripShift]; exact hback _ e)
    have e3 : halfPlanePoint (stripShift (-c) w) = (Real.exp (π * c) : ℂ) * halfPlanePoint w := by
      rw [halfPlanePoint_stripShift _ hw, mul_neg, neg_neg]
    obtain ⟨-, i2⟩ := halfPlanePoint_I_mul e1 e2
    rw [← e3]
    refine ⟨i2, fun e => e2 (eq_of_halfPlanePoint_eq e1
      (fun e' => by simpa using congrArg Complex.im e') ?_)⟩
    rw [← sub_eq_zero.1 e, halfPlanePoint, eq_div_iff (one_sub_I_mul_ne_zero fun e' => by
      simpa using congrArg Complex.im e')]
    linear_combination I_mul_I
  fin_cases j
  · show P 1 _ = P 1 _
    congr 1
    obtain ⟨-, i2⟩ := halfPlanePoint_I_mul g1 hv'.2.1
    refine (vertexCoordinate_congr (c := 2 / a) (by positivity) ?_).symm
    rw [i2, g2]
    simp only [turnedShifts, Fin.isValue, Matrix.cons_val_zero, ← ha]
    push_cast
    rw [sub_sub_cancel]
    field_simp
    ring
  · show P 2 _ = P 2 _
    congr 1
    obtain ⟨i1, i0⟩ := hmid _ _ hw g1 hv'.2.2.1
    obtain ⟨-, i2⟩ := halfPlanePoint_I_mul hv.1 hv.2.1
    refine (vertexCoordinate_congr (c := (1 - a) / a) (div_pos ha1 ha0) ?_).symm
    rw [i1, i2]
    have he : (Real.exp (π * dualHeight k) : ℂ) = 1 / (1 - a) := by
      rw [show Real.exp (π * dualHeight k) = (Real.exp (-(π * dualHeight k)))⁻¹ by
        rw [Real.exp_neg, inv_inv], exp_neg_dualHeight hk, ← ha]
      push_cast
      rw [one_div]
    have h1 : 1 - halfPlanePoint z ≠ 0 := by
      obtain ⟨-, h⟩ := hmid 0 z hz hv.1 (by rw [coe_heightPoint_zero]; exact hv.2.1)
      simpa using h
    rw [he, g2] at i0 ⊢
    have hd1 : (a : ℂ) * (1 - halfPlanePoint z) ≠ 0 := mul_ne_zero hac h1
    have eX : (1 + 1 / (1 - (a : ℂ)) * (1 - a / halfPlanePoint z)) /
        (1 - 1 / (1 - (a : ℂ)) * (1 - a / halfPlanePoint z)) =
          ((2 - a) * halfPlanePoint z - a) / (a * (1 - halfPlanePoint z)) := by
      rw [div_eq_div_iff i0 hd1]
      field_simp
      ring
    rw [eX]
    simp only [turnedShifts, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, ← ha]
    push_cast
    field_simp
    ring
  · show P 3 (1 - _) = P 3 (1 - _)
    congr 2
    obtain ⟨i1, i0⟩ := hmid _ _ hz hv.1 hv.2.2.1
    refine (vertexCoordinate_congr (c := 1 / 2) (by norm_num) ?_).symm
    rw [halfPlanePoint_neg g1 hv'.2.2.2, i1, g2]
    have he : (Real.exp (π * k) : ℂ) = 1 / a := by
      rw [ha, Real.exp_neg, ofReal_inv, one_div, inv_inv]
    have hr : halfPlanePoint z - a ≠ 0 := fun e => by
      rw [he, sub_eq_zero.1 e, one_div_mul_cancel hac, sub_self] at i0
      exact i0 rfl
    rw [he] at i0 ⊢
    have hra : (a : ℂ) - halfPlanePoint z ≠ 0 := fun e => hr (by linear_combination -e)
    have eW : (1 + 1 / (a : ℂ) * halfPlanePoint z) / (1 - 1 / (a : ℂ) * halfPlanePoint z) =
        (a + halfPlanePoint z) / (a - halfPlanePoint z) := by
      rw [div_eq_div_iff i0 hra]
      field_simp
    rw [eW, one_sub_div hζ, div_div_eq_mul_div]
    simp only [turnedShifts, Fin.isValue, Matrix.cons_val]
    push_cast
    field_simp
    ring
  · show P 0 (1 - (1 - _)) = P 0 _
    rw [sub_sub_cancel]
    congr 1
    refine (vertexCoordinate_congr (c := a) ha0 ?_).symm
    rw [halfPlanePoint_neg hv.1 hv.2.2.2, g2]
    simp only [turnedShifts, Fin.isValue, Matrix.cons_val, ← ha]
    push_cast
    field_simp
    ring

/-- The turn carries each vertex to the next. -/
theorem rectangleTurn_rectangleCorner {k : ℝ} (hk : 0 < k) (j : Fin 4) :
    rectangleTurn k (rectangleCorner k j) = rectangleCorner (dualHeight k) (j + 1) := by
  obtain ⟨t1, t2, t3, t4⟩ := rectangleTurn_vertices hk
  fin_cases j <;> simpa [rectangleCorner]

/-- Near the vertices of a compact interval of heights the turn is near those of the dual ones. -/
theorem exists_radius_turn {l u : ℝ} (hl : 0 < l) : ∃ A B : ℝ, 0 < A ∧ ∀ ε > 0, ∃ η > 0,
    ∀ k ∈ Icc l u, ∀ (j : Fin 4) (z : ℂ), (k, z) ∈ rectangleDomain →
      ‖z - rectangleCorner k j‖ < η → dualHeight k ∈ Icc A B ∧
        ‖rectangleTurn k z - rectangleCorner (dualHeight k) (j + 1)‖ < ε := by
  set K := Icc l u
  have hpos : K ⊆ Ioi 0 := fun k hk => hl.trans_le hk.1
  obtain ⟨A, B, hA, hK⟩ : ∃ A B, 0 < A ∧ dualHeight '' K ⊆ Icc A B := by
    rcases K.eq_empty_or_nonempty with he | hne
    · exact ⟨1, 1, one_pos, by rw [he, image_empty]; exact empty_subset _⟩
    have hc : IsCompact (dualHeight '' K) :=
      isCompact_Icc.image_of_continuousOn (contDiffOn_dualHeight.continuousOn.mono hpos)
    obtain ⟨A, hAm, hA⟩ := hc.exists_isLeast (hne.image _)
    obtain ⟨B, -, hB⟩ := hc.exists_isGreatest (hne.image _)
    obtain ⟨k, hk, rfl⟩ := hAm
    exact ⟨_, B, dualHeight_pos (hpos hk), fun x hx => ⟨hA hx, hB hx⟩⟩
  have hcont : ∀ j, ContinuousOn
      (fun p : ℝ × ℂ => rectangleTurn p.1 p.2 - rectangleCorner (dualHeight p.1) (j + 1))
      (K ×ˢ closedBall 0 1) := fun j =>
    (contDiffOn_rectangleTurn.continuousOn.mono (prod_mono (subset_univ _) subset_rfl)).sub
      ((contDiff_rectangleCorner (j + 1)).continuous.comp_continuousOn
        (contDiffOn_dualHeight.continuousOn.comp continuousOn_fst fun p hp => hpos hp.1))
  refine ⟨A, B, hA, fun ε hε => ?_⟩
  choose η hη hnear using fun j => exists_radius_of_eq isCompact_Icc (hcont j)
    (v := fun k => rectangleCorner k j) (fun k _ => norm_rectangleCorner_le k j) (c := 0)
    (fun k hk => by simp [rectangleTurn_rectangleCorner (hpos hk)]) hε
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_min_image Finset.univ η ⟨0, Finset.mem_univ _⟩
  refine ⟨η j₀, hη j₀, fun k hk j z hz hd => ⟨hK ⟨k, hk, rfl⟩, ?_⟩⟩
  simpa only [sub_zero] using hnear j k hk z (mem_closedBall_zero_iff.1 hz.2.1)
    (hd.trans_le (hj₀ j (Finset.mem_univ _)))

/-! ### The families -/

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- Families of nearly symmetric structures over the rectangles of all heights that are near
each vertex the path there in the moved coordinate. -/
structure IsMovedRectangleFamily (V : Set (SymmetricProductSpace S d))
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
    (P : Fin 4 → ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (σ : Fin 4 → ℝ → ℝ) (J : ℝ × ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) : Prop where
  /-- It is smooth in the height and the point. -/
  smooth : ContMDiffOn (𝓘(ℝ, ℝ × ℂ).prod 𝓘(ℝ, Fin d → ℂ).tangent) 𝓘(ℝ, Fin d → ℂ).tangent ∞
    (fun a : (ℝ × ℂ) × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
      (⟨a.2.1, J a.1 a.2.1 a.2.2⟩ :
        TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))) (rectangleDomain ×ˢ univ)
  /-- Its values are nearly symmetric. -/
  nearlySymmetric : ∀ p ∈ rectangleDomain,
    IsNearlySymmetricPathFor SymmetricProductSpace.mk V g fun _ => J p
  /-- The translations depend smoothly on the height. -/
  shift_smooth : ∀ k, ContDiffOn ℝ ∞ (σ k) (Ioi 0)
  /-- Near each vertex it is the path of the vertex, uniformly on compact intervals of heights. -/
  corners : ∀ a b : ℝ, 0 < a → ∃ ε > 0, ∀ h ∈ Icc a b, ∀ (k : Fin 4) (z : ℂ),
    (h, z) ∈ rectangleDomain → ‖z - rectangleCorner h k‖ < ε →
      J (h, z) = P k (movedAbscissa σ h k z)

variable {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {P : Fin 4 → ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {J : ℝ × ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- The paths of the turned rectangle are nearly symmetric when those of the rectangle are. -/
theorem isNearlySymmetricPathFor_turnedPaths
    (hP : ∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (P k)) (k : Fin 4) :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (turnedPaths P k) := by
  have hrev : ∀ j, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g fun s => P j (1 - s) :=
    fun j =>
    have hmem : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 :=
      fun s hs => ⟨sub_nonneg.2 hs.2, sub_le_self _ hs.1⟩
    ⟨Duality.isAlmostComplexPath_reversePath _ (hP j).1,
      fun s hs => (hP j).2.1 _ (hmem s hs), fun s hs => (hP j).2.2 _ (hmem s hs)⟩
  fin_cases k
  exacts [hP 1, hP 2, hrev 3, hrev 0]

/-- A family over rectangles has the moved coordinates with three translations zero. -/
theorem IsRectangleFamily.moved {δ : ℝ → ℝ} (hJ : IsRectangleFamily V g P δ J) :
    IsMovedRectangleFamily V g P ![fun _ => 0, fun _ => 0, δ, fun _ => 0] J where
  smooth := hJ.smooth
  nearlySymmetric := hJ.nearlySymmetric
  shift_smooth k := by
    fin_cases k
    exacts [contDiffOn_const, contDiffOn_const, hJ.shift_smooth, contDiffOn_const]
  corners a b ha := by
    obtain ⟨ε, hε, hc⟩ := hJ.corners a b ha
    exact ⟨ε, hε, fun h hh k z hz hd => by
      rw [movedAbscissa_eq_rectangleAbscissa δ hz]; exact hc h hh k z hz hd⟩

/-- Turned translations are smooth. -/
theorem contDiffOn_turnedShifts {σ : Fin 4 → ℝ → ℝ}
    (hσ : ∀ k, ContDiffOn ℝ ∞ (σ k) (Ioi 0)) (k : Fin 4) :
    ContDiffOn ℝ ∞ (turnedShifts σ k) (Ioi 0) := by
  have he : ContDiffOn ℝ ∞ (fun k : ℝ => Real.exp (-(π * k))) (Ioi 0) :=
    ((contDiff_const.mul contDiff_id).neg.exp).contDiffOn
  have hd : ∀ j, ContDiffOn ℝ ∞ (fun k => σ j (dualHeight k)) (Ioi 0) := fun j =>
    (hσ j).comp contDiffOn_dualHeight fun _ hk => dualHeight_pos hk
  fin_cases k
  · exact (he.mul ((hd 1).sub contDiffOn_const)).div_const _
  · exact ((he.mul (hd 2)).sub contDiffOn_const).div (contDiffOn_const.sub he) fun k hk =>
      (sub_pos.2 (exp_neg_pi_mul_lt_one hk)).ne'
  · exact (contDiffOn_const.mul (hd 3)).sub contDiffOn_const
  · exact (contDiffOn_const.add (hd 0)).div he fun k _ => (Real.exp_pos _).ne'

/-- **The turned family is a family with moved coordinates**, the paths renamed. -/
theorem IsMovedRectangleFamily.turned {σ : Fin 4 → ℝ → ℝ}
    (hJ : IsMovedRectangleFamily V g P σ J) :
    IsMovedRectangleFamily V g (turnedPaths P) (turnedShifts σ) (turnedFamily J) where
  smooth := contMDiffOn_turnedFamily
    (Φ := fun p (a : TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) =>
      (⟨a.1, J p a.1 a.2⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))) hJ.smooth
  nearlySymmetric p hp := hJ.nearlySymmetric _ (rectangleTurn_mem_domain (k := p.1) (z := p.2) hp)
  shift_smooth := contDiffOn_turnedShifts hJ.shift_smooth
  corners l u hl := by
    obtain ⟨A, B, hA, hη⟩ := exists_radius_turn (u := u) hl
    obtain ⟨ε, hε, hc⟩ := hJ.corners A B hA
    obtain ⟨η, hη0, hnear⟩ := hη ε hε
    refine ⟨η, hη0, fun k hk j z hz hd => ?_⟩
    rw [turnedPaths_movedAbscissa σ P hz]
    obtain ⟨h1, h2⟩ := hnear k hk j z hz hd
    exact hc _ h1 _ _ (rectangleTurn_mem_domain hz) h2

end FloerAnalysis
