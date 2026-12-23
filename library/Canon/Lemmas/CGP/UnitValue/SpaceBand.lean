/-
Straight bands on the first axis of space.
-/
import Canon.Lemmas.CGP.Pants.Cobordism
import Canon.Lemmas.CGP.UnitValue.Shrink

/-!
# Straight bands on the first axis

The ribbons of the unit balls and of the pants lie on the first axis of space, run towards
negative first coordinates and are framed in the plane of the first two coordinates.  Maps of
space which keep the axis and, up to positive factors, its first two directions carry such bands
onto such bands.

## Main definitions and results

* `CGP.UnitValue.axisBand`: the band over a set of first coordinates.
* `CGP.UnitValue.spaceLift`, `CGP.UnitValue.moveVectors`: decorated points read in space and
  moved by a map of space; `CGP.UnitValue.image_spaceLift_map`: how they compose.
* `CGP.UnitValue.image_axisBand`: the image of a band.
* `CGP.UnitValue.image_spaceLift_ballBand`, `CGP.UnitValue.image_spaceLift_pantsBand`: the bands
  of a model of the unit ball and of the pants.
* `CGP.UnitValue.IsProfile.image_shrinkAxis_diff`: the part of the axis covered by the shrinking
  of the open pieces.
-/

open scoped Manifold ContDiff Topology
open QuantumGroup.UnrolledSl2 RibbonGraphB CategoryTheory MonoidalCategory Set

noncomputable section

namespace CGP.UnitValue

variable {r : ℕ}

/-- A point, two vectors and a colour of space, moved by a map of space and its derivative. -/
def moveVectors (G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × WeightModuleB r) :
    (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × WeightModuleB r :=
  (G z.1, fderiv ℝ G z.1 z.2.1, fderiv ℝ G z.1 z.2.2.1, z.2.2.2)

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
  [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y]

/-- A decorated point of a manifold, read in space. -/
def spaceLift (ι : X → ℝ × ℝ × ℝ)
    (z : Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r) :
    (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × WeightModuleB r :=
  (ι z.1, mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ι z.1 z.2.1,
    mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ι z.1 z.2.2.1, z.2.2.2)

/-- A decorated point is determined by what it is in space, for an injective immersion. -/
theorem injective_spaceLift {ι : X → ℝ × ℝ × ℝ} (hι : Function.Injective ι)
    (hd : ∀ x, Function.Injective (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ι x)) :
    Function.Injective (spaceLift (r := r) ι) := by
  rintro ⟨x, u, v, c⟩ ⟨y, u', v', c'⟩ h
  obtain rfl : x = y := hι (congrArg Prod.fst h)
  have e2 : u = u' := hd x (congrArg (fun z => z.2.1) h)
  have e3 : v = v' := hd x (congrArg (fun z => z.2.2.1) h)
  have e4 : c = c' := congrArg (fun z => z.2.2.2) h
  rw [e2, e3, e4]

/-- A map `j` which is `G` in space carries what a figure is in space by `G`. -/
theorem image_spaceLift_map {ι : X → ℝ × ℝ × ℝ} {ι' : Y → ℝ × ℝ × ℝ}
    (hι : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ ι)
    (hι' : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ ι') {G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hG : Differentiable ℝ G) {j : X → Y} (hj : ∀ x, ι' (j x) = G (ι x))
    (T : ManifoldFigure r X)
    (hT : ∀ z ∈ T.1, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j z.1) :
    spaceLift ι' '' (T.map j).1 = moveVectors G '' (spaceLift ι '' T.1) := by
  rw [ManifoldFigure.map, image_image, image_image]
  refine image_congr fun z hz => ?_
  have h1 := mfderiv_comp z.1 (g := ι') (f := j) (hι'.mdifferentiableAt (by simp)) (hT z hz)
  have h2 : mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (G ∘ ι) z.1 = _ :=
    mfderiv_comp z.1 (g := G) (f := ι) (hG _).mdifferentiableAt
      (hι.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h2
  rw [show ι' ∘ j = G ∘ ι from funext hj] at h1
  have h : ∀ v, mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ι' (j z.1)
      (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j z.1 v) =
        fderiv ℝ G (ι z.1) (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ι z.1 v) :=
    fun v => (DFunLike.congr_fun h1 v).symm.trans (DFunLike.congr_fun h2 v)
  exact Prod.ext (hj z.1) (Prod.ext (h _) (Prod.ext (h _) rfl))


variable (r) in
/-- The band on the first axis over the first coordinates in `I`, coloured by `V_0`, running
towards negative first coordinates and framed towards negative second coordinates. -/
def axisBand (I : Set ℝ) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × WeightModuleB r) :=
  {z | ∃ x ∈ I, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
    z = (((x, 0, 0) : ℝ × ℝ × ℝ), ((-a, 0, 0) : ℝ × ℝ × ℝ), ((c, -b, 0) : ℝ × ℝ × ℝ),
      typicalModule r 0)}

/-- The band over a union is the union of the bands. -/
theorem axisBand_union (I J : Set ℝ) : axisBand r (I ∪ J) = axisBand r I ∪ axisBand r J := by
  ext z
  constructor
  · rintro ⟨x, hI | hJ, h⟩
    exacts [Or.inl ⟨x, hI, h⟩, Or.inr ⟨x, hJ, h⟩]
  · rintro (⟨x, hI, h⟩ | ⟨x, hJ, h⟩)
    exacts [⟨x, Or.inl hI, h⟩, ⟨x, Or.inr hJ, h⟩]

/-- The segment of radius `1` as the image of the unit segment. -/
theorem image_one_sub_two_mul_Ioo :
    (fun s : ℝ => 1 - 2 * s) '' Ioo 0 1 = Ioo (-1) 1 := by
  ext x
  constructor
  · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    exact ⟨(1 - x) / 2, ⟨by linarith, by linarith⟩, by ring⟩

/-- A straight decreasing ribbon of the first axis is the band of its image. -/
theorem planarRibbon_eq_axisBand {f : ℝ → ℝ} {k : ℝ} (hk : k < 0)
    (hf : ∀ s, HasDerivAt f k s) (I : Set ℝ) :
    {z | ∃ s ∈ I, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
      z = (((f s, 0, 0) : ℝ × ℝ × ℝ), a • deriv (fun s => ((f s, 0, 0) : ℝ × ℝ × ℝ)) s,
        b • ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) + c • deriv (fun s => ((f s, 0, 0) : ℝ × ℝ × ℝ)) s,
        typicalModule r 0)} = axisBand r (f '' I) := by
  have hd : ∀ s, deriv (fun s => ((f s, 0, 0) : ℝ × ℝ × ℝ)) s = (k, 0, 0) := fun s =>
    ((hf s).prodMk (hasDerivAt_const s _)).deriv
  ext z
  constructor
  · rintro ⟨s, hs, a, ha, b, hb, c, rfl⟩
    refine ⟨f s, mem_image_of_mem f hs, -(a * k), by nlinarith, b, hb, c * k, ?_⟩
    simp [hd]
  · rintro ⟨_, ⟨s, hs, rfl⟩, a, ha, b, hb, c, rfl⟩
    refine ⟨s, hs, -a / k, div_pos_of_neg_of_neg (by linarith) hk, b, hb, c / k, ?_⟩
    simp [hd, div_mul_cancel₀ _ hk.ne]

/-- A map which keeps the axis and, up to positive factors, its first two directions carries a
band onto the band of the image. -/
theorem image_axisBand {G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {g : ℝ → ℝ}
    (hg : ∀ x, G (x, 0, 0) = (g x, 0, 0))
    (h₁ : ∀ x, ∃ k > (0 : ℝ), fderiv ℝ G (x, 0, 0) (1, 0, 0) = k • ((1 : ℝ), 0, 0))
    (h₂ : ∀ x, ∃ k > (0 : ℝ), fderiv ℝ G (x, 0, 0) (0, 1, 0) = k • ((0 : ℝ), (1 : ℝ), (0 : ℝ)))
    (I : Set ℝ) : moveVectors G '' axisBand r I = axisBand r (g '' I) := by
  have he : ∀ u v : ℝ, ((u, v, 0) : ℝ × ℝ × ℝ) =
      u • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) := fun u v => by simp
  have hl : ∀ x u v k k', fderiv ℝ G (x, 0, 0) (1, 0, 0) = k • ((1 : ℝ), 0, 0) →
      fderiv ℝ G (x, 0, 0) (0, 1, 0) = k' • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) →
      fderiv ℝ G (x, 0, 0) (u, v, 0) = (u * k, v * k', 0) := fun x u v k k' hk hk' => by
    refine (congrArg (fderiv ℝ G (x, 0, 0)) (he u v)).trans ?_
    rw [map_add, map_smul, map_smul, hk, hk']
    simp
  ext z
  constructor
  · rintro ⟨_, ⟨x, hx, a, ha, b, hb, c, rfl⟩, rfl⟩
    obtain ⟨k, hk, hk₁⟩ := h₁ x
    obtain ⟨k', hk', hk₂⟩ := h₂ x
    refine ⟨g x, mem_image_of_mem g hx, a * k, mul_pos ha hk, b * k', mul_pos hb hk', c * k, ?_⟩
    simp only [moveVectors, hg, hl x _ _ k k' hk₁ hk₂, neg_mul, zero_mul]
  · rintro ⟨_, ⟨x, hx, rfl⟩, a, ha, b, hb, c, rfl⟩
    obtain ⟨k, hk, hk₁⟩ := h₁ x
    obtain ⟨k', hk', hk₂⟩ := h₂ x
    refine ⟨_, ⟨x, hx, a / k, div_pos ha hk, b / k', div_pos hb hk', c / k, rfl⟩, ?_⟩
    simp only [moveVectors, hg, hl x _ _ k k' hk₁ hk₂, neg_mul, zero_mul,
      div_mul_cancel₀ _ hk.ne', div_mul_cancel₀ _ hk'.ne']

variable [NeZero r]

/-- The band of a model of the unit ball. -/
theorem image_spaceLift_ballBand (B : UnitBall.Model) :
    spaceLift B.ι '' (B.graph r).figure.1 = axisBand r (Ioo (-1) 1) := by
  refine (congrArg Prod.fst (B.image_figure_graph (r := r))).trans ?_
  rw [planarRibbon_eq_axisBand (f := fun s : ℝ => 1 - 2 * s) (k := -2) (by norm_num)
    fun s => by simpa using ((hasDerivAt_id s).const_mul (2 : ℝ)).const_sub 1]
  exact congrArg (axisBand r) image_one_sub_two_mul_Ioo

/-- The bands of a model of the pants. -/
theorem image_spaceLift_pantsBand (P : Pants.Model) :
    spaceLift P.ι '' (P.graph r).figure.1 =
      axisBand r (Ioo (-4) (-3) ∪ Ioo (-1) 1 ∪ Ioo 3 4) := by
  refine (congrArg Prod.fst (P.image_figure_graph (r := r))).trans ?_
  rw [planarRibbon_eq_axisBand (f := fun s : ℝ => -3 - s) (k := -1) (by norm_num)
      fun s => by simpa using (hasDerivAt_id s).const_sub (-3 : ℝ),
    planarRibbon_eq_axisBand (f := fun s : ℝ => 1 - 2 * s) (k := -2) (by norm_num)
      fun s => by simpa using ((hasDerivAt_id s).const_mul (2 : ℝ)).const_sub 1,
    planarRibbon_eq_axisBand (f := fun s : ℝ => 4 - s) (k := -1) (by norm_num)
      fun s => by simpa using (hasDerivAt_id s).const_sub (4 : ℝ),
    ← axisBand_union, ← axisBand_union, image_one_sub_two_mul_Ioo, image_const_sub_Ioo,
    image_const_sub_Ioo]
  norm_num

/-! ### The shrinking on the axis -/

/-- The shrinking read on the first axis. -/
def shrinkAxis (ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (shrink ψ (x, 0, 0)).1

variable {ψ : ℝ → ℝ}

/-- The shrinking is a positive multiple. -/
theorem IsProfile.exists_shrink_eq_smul (h : IsProfile ψ) (p : ℝ × ℝ × ℝ) :
    ∃ c > (0 : ℝ), shrink ψ p = c • p := by
  rw [shrink]
  split_ifs with h3
  · exact ⟨_, by norm_num, rfl⟩
  · refine ⟨_, div_pos ?_ (by linarith), rfl⟩
    have := h.strictMono (show (0 : ℝ) < radius p by linarith)
    rwa [h.eq_low 0 (by norm_num), zero_div] at this

/-- The shrinking keeps the axis. -/
theorem IsProfile.shrink_axis_eq (h : IsProfile ψ) (x : ℝ) :
    shrink ψ (x, 0, 0) = (shrinkAxis ψ x, 0, 0) := by
  rw [shrinkAxis, h.shrink_axis]

/-- Near the centre the shrinking divides the coordinate by `16`. -/
theorem IsProfile.shrinkAxis_of_abs_le (h : IsProfile ψ) {x : ℝ} (hx : |x| ≤ 33 / 10) :
    shrinkAxis ψ x = x / 16 := by
  have hr : radius (x, 0, 0) = |x| := by simp [radius, Real.sqrt_sq_eq_abs]
  rw [shrinkAxis, h.shrink_of_le (hr.trans_le hx)]
  simp
  ring

/-- The shrinking is injective on the axis. -/
theorem IsProfile.injective_shrinkAxis (h : IsProfile ψ) : Function.Injective (shrinkAxis ψ) :=
  fun x y e => congrArg Prod.fst (h.injective_shrink
    ((h.shrink_axis_eq x).trans ((by rw [e] : _ = ((shrinkAxis ψ y, 0, 0) : ℝ × ℝ × ℝ)).trans
      (h.shrink_axis_eq y).symm)))

/-- The shrinking carries the open segment of radius `4` onto that of radius `1`. -/
theorem IsProfile.image_shrinkAxis_Ioo (h : IsProfile ψ) :
    shrinkAxis ψ '' Ioo (-4) 4 = Ioo (-1) 1 := by
  have hr : ∀ x : ℝ, radius (x, 0, 0) = |x| := fun x => by simp [radius, Real.sqrt_sq_eq_abs]
  have habs : ∀ x, |shrinkAxis ψ x| = ψ |x| := fun x => by
    have e := h.radius_shrink (x, 0, 0)
    rwa [h.shrink_axis_eq, hr, hr] at e
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine abs_lt.1 ?_
    rw [habs, ← h.map_four]
    exact h.strictMono (abs_lt.2 hx)
  · intro hy
    obtain ⟨p, -, hp⟩ := h.image_shrink.ge
      (show ((y, 0, 0) : ℝ × ℝ × ℝ) ∈ {p | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1} by
        simp only [mem_ofPred_eq]
        nlinarith [hy.1, hy.2])
    obtain ⟨c, hc, he⟩ := h.exists_shrink_eq_smul p
    have e := hp.symm.trans he
    have e1 : p.2.1 = 0 := (mul_eq_zero.1 (congrArg (fun q => q.2.1) e).symm).resolve_left hc.ne'
    have e2 : p.2.2 = 0 := (mul_eq_zero.1 (congrArg (fun q => q.2.2) e).symm).resolve_left hc.ne'
    have hp' : shrinkAxis ψ p.1 = y := by
      rw [shrinkAxis, show ((p.1, 0, 0) : ℝ × ℝ × ℝ) = p from
        Prod.ext rfl (Prod.ext e1.symm e2.symm), hp]
    refine ⟨p.1, abs_lt.1 (h.strictMono.lt_iff_lt.1 ?_), hp'⟩
    rw [← habs, hp', h.map_four]
    exact abs_lt.2 hy

/-- The open pieces of the axis in the two balls and in the pants are carried onto the segment of
radius `1` without the four seam points. -/
theorem IsProfile.image_shrinkAxis_diff (h : IsProfile ψ) :
    shrinkAxis ψ '' (((fun x => x + -2) '' Ioo (-1) 1 ∪ (fun x => x + 2) '' Ioo (-1) 1) ∪
      (Ioo (-4) (-3) ∪ Ioo (-1) 1 ∪ Ioo 3 4)) =
      Ioo (-1) 1 \ {-3 / 16, -1 / 16, 1 / 16, 3 / 16} := by
  have e : ((fun x : ℝ => x + -2) '' Ioo (-1) 1 ∪ (fun x => x + 2) '' Ioo (-1) 1) ∪
      (Ioo (-4) (-3) ∪ Ioo (-1) 1 ∪ Ioo 3 4) = Ioo (-4) 4 \ {-3, -1, 1, 3} := by
    rw [image_add_const_Ioo, image_add_const_Ioo]
    ext x
    simp only [mem_union, mem_Ioo, mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or]
    constructor
    · rintro ((⟨_, _⟩ | ⟨_, _⟩) | ((⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _⟩)) <;>
        exact ⟨⟨by linarith, by linarith⟩, by intro; linarith, by intro; linarith,
          by intro; linarith, by intro; linarith⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩
      rcases lt_or_gt_of_ne h3 with h3 | h3
      · exact Or.inr (Or.inl (Or.inl ⟨h1, h3⟩))
      rcases lt_or_gt_of_ne h4 with h4 | h4
      · exact Or.inl (Or.inl ⟨by linarith, by linarith⟩)
      rcases lt_or_gt_of_ne h5 with h5 | h5
      · exact Or.inr (Or.inl (Or.inr ⟨h4, h5⟩))
      rcases lt_or_gt_of_ne h6 with h6 | h6
      · exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
      · exact Or.inr (Or.inr ⟨h6, h2⟩)
  rw [e, image_sdiff h.injective_shrinkAxis, h.image_shrinkAxis_Ioo, image_insert_eq,
    image_insert_eq, image_insert_eq, image_singleton]
  rw [h.shrinkAxis_of_abs_le (by norm_num), h.shrinkAxis_of_abs_le (by norm_num),
    h.shrinkAxis_of_abs_le (by norm_num), h.shrinkAxis_of_abs_le (by norm_num)]

end CGP.UnitValue
