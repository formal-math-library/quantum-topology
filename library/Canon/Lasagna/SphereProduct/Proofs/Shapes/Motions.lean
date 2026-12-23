/-
Links made of parallels of a tube, joined by parallels that move in the disc.
-/
import Canon.Lasagna.SphereProduct.Proofs.Shapes.CurveFamilies
import Canon.Lasagna.SphereProduct.Proofs.Shapes.Graphs

/-!
# Motions of parallels

Let places move in the disc of a tube along paths that never meet over one component.  Along a
schedule, a smooth function of the radius that is constant near both spheres, they sweep annuli
between the links made of the parallels at the two ends.  The map of such a diagram depends only
on the values of the schedule at the ends and not on the radius of the inner ball, the maps
compose, and a motion that stands still acts by the identity.  So the two directions of a motion
are inverse to each other.

## Main definitions and results

* `Lasagna.Shape.IsSchedule r φ x y`, `Lasagna.Shape.IsMotion cmp dir P`.
* `Lasagna.Shape.motionShape`: the annuli of a motion along a schedule.
* `Lasagna.Theory.exists_motionEquiv`: the isomorphism of the homologies of the two links.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function Filter

noncomputable section

namespace Lasagna

universe v w

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {m : ℕ} {σ : Type} {cmp : σ → Fin m} {dir : σ → ℝ} {P : σ → ℝ → ℂ}

namespace Shape

/-- A schedule of a motion over the radii above `r`: it is `x` near `r` and below and `y` near `1`
and above, and stays in the unit interval. -/
structure IsSchedule (r : ℝ) (φ : ℝ → ℝ) (x y : ℝ) : Prop where
  /-- It is smooth. -/
  contDiff : ContDiff ℝ ∞ φ
  /-- Its values are times. -/
  mem : ∀ ρ, φ ρ ∈ Icc (0 : ℝ) 1
  /-- It is constant near the two spheres. -/
  exists_margin : ∃ δ > 0, (∀ ρ ≤ r + δ, φ ρ = x) ∧ ∀ ρ, 1 - δ ≤ ρ → φ ρ = y

/-- The values at the ends. -/
theorem IsSchedule.ends {r : ℝ} {φ : ℝ → ℝ} {x y : ℝ} (h : IsSchedule r φ x y) :
    φ r = x ∧ φ 1 = y := by
  obtain ⟨δ, hδ, h0, h1⟩ := h.exists_margin
  exact ⟨h0 r (by linarith), h1 1 (by linarith)⟩

/-- A constant schedule. -/
theorem isSchedule_const {r x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : IsSchedule r (fun _ => x) x x :=
  ⟨contDiff_const, fun _ => hx, 1, one_pos, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Schedules between any two times exist, and may take no other times. -/
theorem exists_isSchedule {r x y : ℝ} (hr : r < 1) (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) :
    ∃ φ, IsSchedule r φ x y ∧ ∀ ρ, φ ρ ∈ uIcc x y := by
  set δ : ℝ := (1 - r) / 3 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hu : ∀ ρ, x + Real.smoothTransition ((ρ - r - δ) / δ) * (y - x) ∈ uIcc x y := fun ρ => by
    have h0 := Real.smoothTransition.nonneg ((ρ - r - δ) / δ)
    have h1 := Real.smoothTransition.le_one ((ρ - r - δ) / δ)
    rcases le_total x y with h | h
    · rw [uIcc_of_le h]; constructor <;> nlinarith
    · rw [uIcc_of_ge h]; constructor <;> nlinarith
  refine ⟨fun ρ => x + Real.smoothTransition ((ρ - r - δ) / δ) * (y - x), ⟨?_,
    fun ρ => uIcc_subset_Icc hx hy (hu ρ), δ, hδ0, fun ρ hρ => ?_, fun ρ hρ => ?_⟩, hu⟩
  · exact contDiff_const.add ((Real.smoothTransition.contDiff.comp
      (((contDiff_id.sub contDiff_const).sub contDiff_const).div_const δ)).mul contDiff_const)
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ0.le)]
    ring
  · rw [Real.smoothTransition.one_of_one_le ((one_le_div hδ0).2 (by linarith))]
    ring

/-- A schedule continued by another, scaled into its inner ball. -/
theorem IsSchedule.glue {r₁ r₂ x y z : ℝ} {φ₁ φ₂ : ℝ → ℝ} (hr₁ : r₁ ∈ Ioo (0 : ℝ) 1)
    (hr₂ : r₂ ∈ Ioo (0 : ℝ) 1) (h₁ : IsSchedule r₁ φ₁ x y) (h₂ : IsSchedule r₂ φ₂ y z) :
    ∃ φ, IsSchedule (r₁ * r₂) φ x z ∧ (∀ ρ ≤ r₂, φ ρ = φ₁ (ρ / r₂)) ∧ ∀ ρ, r₂ ≤ ρ → φ ρ = φ₂ ρ := by
  obtain ⟨δ₁, hδ₁, a₁, b₁⟩ := h₁.exists_margin
  obtain ⟨δ₂, hδ₂, a₂, b₂⟩ := h₂.exists_margin
  have hlow : ∀ ρ ≤ r₂, φ₁ (ρ / r₂) + φ₂ ρ - y = φ₁ (ρ / r₂) := fun ρ hρ => by
    rw [a₂ ρ (by linarith)]; ring
  have hhigh : ∀ ρ, r₂ ≤ ρ → φ₁ (ρ / r₂) + φ₂ ρ - y = φ₂ ρ := fun ρ hρ => by
    rw [b₁ _ (le_trans (by linarith) ((one_le_div hr₂.1).2 hρ))]; ring
  refine ⟨fun ρ => φ₁ (ρ / r₂) + φ₂ ρ - y, ⟨?_, fun ρ => ?_, ?_⟩, hlow, hhigh⟩
  · exact ((h₁.contDiff.comp (contDiff_id.div_const r₂)).add h₂.contDiff).sub contDiff_const
  · rcases le_total ρ r₂ with h | h
    · rw [hlow ρ h]; exact h₁.mem _
    · rw [hhigh ρ h]; exact h₂.mem _
  · refine ⟨min (min δ₂ (r₂ * δ₁)) (min (r₂ - r₁ * r₂) (1 - r₂)), ?_, fun ρ hρ => ?_,
      fun ρ hρ => ?_⟩
    · exact lt_min (lt_min hδ₂ (mul_pos hr₂.1 hδ₁))
        (lt_min (by nlinarith [hr₁.2, hr₂.1]) (by linarith [hr₂.2]))
    · have h' : ρ ≤ r₂ := by
        linarith [min_le_right (min δ₂ (r₂ * δ₁)) (min (r₂ - r₁ * r₂) (1 - r₂)),
          min_le_left (r₂ - r₁ * r₂) (1 - r₂)]
      rw [hlow ρ h', a₁]
      rw [div_le_iff₀ hr₂.1]
      nlinarith [min_le_left (min δ₂ (r₂ * δ₁)) (min (r₂ - r₁ * r₂) (1 - r₂)),
        min_le_right δ₂ (r₂ * δ₁)]
    · have h' : r₂ ≤ ρ := by
        linarith [min_le_right (min δ₂ (r₂ * δ₁)) (min (r₂ - r₁ * r₂) (1 - r₂)),
          min_le_right (r₂ - r₁ * r₂) (1 - r₂)]
      rw [hhigh ρ h', b₂]
      linarith [min_le_left (min δ₂ (r₂ * δ₁)) (min (r₂ - r₁ * r₂) (1 - r₂)),
        min_le_left δ₂ (r₂ * δ₁)]

/-- **A motion of parallels**: smooth paths in the disc which, over one component, never meet at
the times of the unit interval. -/
structure IsMotion (cmp : σ → Fin m) (dir : σ → ℝ) (P : σ → ℝ → ℂ) : Prop where
  /-- The paths are smooth. -/
  contDiff : ∀ a, ContDiff ℝ ∞ (P a)
  /-- The directions are `1` or `-1`. -/
  dir_sq : ∀ a, dir a * dir a = 1
  /-- The paths do not meet. -/
  injective : ∀ a b, ∀ s ∈ Icc (0 : ℝ) 1, cmp a = cmp b → P a s = P b s → a = b

/-- The radius along a strand, which runs upwards exactly for the direction `1`. -/
def motionRadius (r d u : ℝ) : ℝ := (1 + r) / 2 + d * (1 - r) * (u - 1 / 2)

/-- The curve of a moving parallel. -/
def motionCurve (P : σ → ℝ → ℂ) (dir : σ → ℝ) (r : ℝ) (φ : ℝ → ℝ) (a : σ) (u : ℝ) : ℝ × ℂ :=
  (motionRadius r (dir a) u, P a (φ (motionRadius r (dir a) u)))

/-- The annuli of a motion along a schedule. -/
def motionShape (cmp : σ → Fin m) (dir : σ → ℝ) (P : σ → ℝ → ℂ) (r : ℝ) (φ : ℝ → ℝ) : Shape m :=
  ofCurves cmp (motionCurve P dir r φ)

/-- The derivative of the radius. -/
theorem hasDerivAt_motionRadius (r d u : ℝ) :
    HasDerivAt (motionRadius r d) (d * (1 - r)) u := by
  have h := (((hasDerivAt_id u).sub_const (1 / 2 : ℝ)).const_mul (d * (1 - r))).const_add
    ((1 + r) / 2)
  rwa [mul_one] at h

/-- The radii of the parameters of the unit interval. -/
theorem motionRadius_mem {r d u : ℝ} (hr : r ≤ 1) (hd : d * d = 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    motionRadius r d u ∈ Icc r 1 := by
  rcases mul_self_eq_one_iff.1 hd with rfl | rfl <;> simp only [motionRadius] <;>
    constructor <;> nlinarith [hu.1, hu.2]

/-- The radius at the two ends. -/
theorem motionRadius_ends (r : ℝ) : motionRadius r 1 0 = r ∧ motionRadius r 1 1 = 1 ∧
    motionRadius r (-1) 0 = 1 ∧ motionRadius r (-1) 1 = r := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold motionRadius <;> ring

/-- The velocity of a moving parallel. -/
theorem deriv_motionCurve (h : IsMotion cmp dir P) {r : ℝ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (a : σ) (u : ℝ) : deriv (motionCurve P dir r φ a) u =
      (dir a * (1 - r)) • ((1 : ℝ), deriv (P a ∘ φ) (motionRadius r (dir a) u)) := by
  have hw : Differentiable ℝ (P a ∘ φ) := ((h.contDiff a).comp hφ).differentiable (by simp)
  have h1 := hasDerivAt_motionRadius r (dir a) u
  refine (h1.prodMk ((hw _).hasDerivAt.scomp u h1)).deriv.trans ?_
  simp [Prod.smul_mk]

/-- **The annuli of a motion are graphs** over the radius. -/
theorem motionShape_eq (h : IsMotion cmp dir P) {r : ℝ} (hr : r < 1) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) :
    motionShape cmp dir P r φ = ⋃ a, graph (cmp a) (P a ∘ φ) (dir a) (Icc r 1) := by
  have key : ∀ a, arc (cmp a) (motionCurve P dir r φ a) (Icc 0 1) =
      graph (cmp a) (P a ∘ φ) (dir a) (Icc r 1) := fun a => by
    have hw : Differentiable ℝ (P a ∘ φ) := ((h.contDiff a).comp hφ).differentiable (by simp)
    have hH : Differentiable ℝ (motionRadius r (dir a)) := fun u =>
      (hasDerivAt_motionRadius r (dir a) u).differentiableAt
    rw [arc_eq_graph (cmp a) (M := motionCurve P dir r φ a) (H := motionRadius r (dir a))
      (w := P a ∘ φ) (σ := dir a)
      (hH.prodMk (hw.comp hH)) hH hw zero_lt_one (fun u _ => rfl)
      (mul_self_eq_one_iff.1 (h.dir_sq a)) fun u _ => by
        rw [(hasDerivAt_motionRadius r (dir a) u).deriv, ← mul_assoc, h.dir_sq]
        linarith]
    congr 1
    obtain ⟨p0, p1, n0, n1⟩ := motionRadius_ends r
    rcases mul_self_eq_one_iff.1 (h.dir_sq a) with e | e <;> rw [e]
    · rw [p0, p1, uIcc_of_le hr.le]
    · rw [n0, n1, uIcc_of_ge hr.le]
  ext q
  simp only [motionShape, ofCurves, mem_iUnion, ← key, arc, mem_ofPred_eq]

/-- A scaled graph. -/
theorem scale_graph {c : ℝ} (hc : 0 < c) (i : Fin m) (w : ℝ → ℂ) (σ' : ℝ) (J : Set ℝ)
    (hw : Differentiable ℝ w) :
    scale c (graph i w σ' J) = graph i (fun ρ => w (ρ / c)) σ' ((fun ρ => c * ρ) '' J) := by
  have hd : ∀ ρ, deriv (fun x => w (x / c)) (c * ρ) = c⁻¹ • deriv w ρ := fun ρ => by
    have h : HasDerivAt (fun x : ℝ => x / c) c⁻¹ (c * ρ) := by
      simpa using (hasDerivAt_id (c * ρ)).div_const c
    exact (((mul_div_cancel_left₀ ρ hc.ne').symm ▸ (hw ρ).hasDerivAt :
      HasDerivAt w (deriv w ρ) (c * ρ / c)).scomp (c * ρ) h).deriv
  ext q
  constructor
  · rintro ⟨_, ⟨ρ, hρ, s, hs, rfl⟩, rfl⟩
    refine ⟨c * ρ, ⟨ρ, hρ, rfl⟩, s * c, mul_pos hs hc, ?_⟩
    simp only [hd, mul_div_cancel_left₀ ρ hc.ne']
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
    · simp only [Prod.smul_fst, smul_eq_mul, mul_one]; ring
    · simp only [Prod.smul_snd, smul_smul]
      congr 1
      field_simp
  · rintro ⟨_, ⟨ρ, hρ, rfl⟩, s, hs, rfl⟩
    refine ⟨_, ⟨ρ, hρ, s / c, div_pos hs hc, rfl⟩, ?_⟩
    simp only [hd, mul_div_cancel_left₀ ρ hc.ne']
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
    · simp only [Prod.smul_fst, smul_eq_mul, mul_one]
      field_simp
    · simp only [Prod.smul_snd, smul_smul]
      congr 1
      field_simp

/-- A motion along a glued schedule is the union of the two parts. -/
theorem motionShape_glue (h : IsMotion cmp dir P) {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Ioo (0 : ℝ) 1)
    (hr₂ : r₂ ∈ Ioo (0 : ℝ) 1) {φ φ₁ φ₂ : ℝ → ℝ} {x y z : ℝ}
    (h₁ : IsSchedule r₁ φ₁ x y) (h₂ : IsSchedule r₂ φ₂ y z) (hφ : ContDiff ℝ ∞ φ)
    (hlow : ∀ ρ ≤ r₂, φ ρ = φ₁ (ρ / r₂)) (hhigh : ∀ ρ, r₂ ≤ ρ → φ ρ = φ₂ ρ) :
    motionShape cmp dir P (r₁ * r₂) φ =
      motionShape cmp dir P r₂ φ₂ ∪ scale r₂ (motionShape cmp dir P r₁ φ₁) := by
  have hr : r₁ * r₂ < 1 := by nlinarith [hr₁.1, hr₁.2, hr₂.1, hr₂.2]
  have hd : ∀ {ψ : ℝ → ℝ}, ContDiff ℝ ∞ ψ → ∀ a, Differentiable ℝ (P a ∘ ψ) := fun hψ a =>
    ((h.contDiff a).comp hψ).differentiable (by simp)
  -- on either side the graphs have equal points and velocities
  have side : ∀ (a : σ) (w : ℝ → ℂ) (J : Set ℝ), UniqueDiffOn ℝ J → Differentiable ℝ w →
      EqOn (P a ∘ φ) w J → graph (cmp a) (P a ∘ φ) (dir a) J = graph (cmp a) w (dir a) J := by
    intro a w J hJ hw he
    have e : ∀ ρ ∈ J, deriv (P a ∘ φ) ρ = deriv w ρ := fun ρ hρ =>
      (hJ ρ hρ).eq_deriv _ ((hd hφ a ρ).hasDerivAt.hasDerivWithinAt)
        ((hw ρ).hasDerivAt.hasDerivWithinAt.congr (fun ρ' hρ' => he hρ') (he hρ))
    ext q
    constructor <;> rintro ⟨ρ, hρ, s, hs, rfl⟩ <;> refine ⟨ρ, hρ, s, hs, ?_⟩
    · rw [he hρ, e ρ hρ]
    · rw [he hρ, e ρ hρ]
  rw [motionShape_eq h hr hφ, motionShape_eq h hr₂.2 h₂.contDiff,
    motionShape_eq h hr₁.2 h₁.contDiff]
  simp only [scale, image_iUnion]
  rw [← iUnion_union_distrib]
  refine iUnion_congr fun a => ?_
  have h12 : r₁ * r₂ < r₂ := by nlinarith [hr₁.2, hr₂.1]
  rw [← Icc_union_Icc_eq_Icc h12.le hr₂.2.le, graph_union, union_comm]
  refine congrArg₂ (· ∪ ·) ?_ ?_
  · exact side a _ _ (uniqueDiffOn_Icc hr₂.2) (hd h₂.contDiff a) fun ρ hρ =>
      congrArg (P a) (hhigh ρ hρ.1)
  · refine (side a (fun ρ => (P a ∘ φ₁) (ρ / r₂)) _ (uniqueDiffOn_Icc h12)
      ((hd h₁.contDiff a).comp (differentiable_id.div_const r₂)) fun ρ hρ =>
        congrArg (P a) (hlow ρ hρ.2)).trans ?_
    refine Eq.trans ?_ (scale_graph hr₂.1 (cmp a) (P a ∘ φ₁) (dir a) (Icc r₁ 1)
      (hd h₁.contDiff a)).symm
    rw [image_mul_left_Icc' hr₂.1, mul_one, mul_comm r₂ r₁]

variable {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {T : Knot.Tube L} {K K' : SphereLink}

/-- **Motions have diagrams.** -/
theorem exists_motionDiagram [Fintype σ] (h : IsMotion cmp dir P) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) {φ : ℝ → ℝ} {x y : ℝ} (hφ : IsSchedule r φ x y)
    (hK : IsPlaced T K cmp (fun a => P a x) dir) (hK' : IsPlaced T K' cmp (fun a => P a y) dir) :
    ∃ D : Diagram (fun _ : Unit => K) K', (∀ q, (D.ball ()).toFun q = r • q) ∧
      D.surface.HasShape T (motionShape cmp dir P r φ) := by
  obtain ⟨hr0, hr1⟩ := hφ.ends
  obtain ⟨p0, p1, n0, n1⟩ := motionRadius_ends r
  have hdir : ∀ a u, 0 < dir a * (deriv (motionCurve P dir r φ a) u).1 := fun a u => by
    rw [deriv_motionCurve h hφ.contDiff]
    simp only [Prod.smul_fst, smul_eq_mul, mul_one, ← mul_assoc, h.dir_sq]
    linarith [hr.2]
  refine exists_diagram_of_placed hK hK' hr (fun a => ?_) (fun a u hu => ?_) (fun a u hu => ?_)
    (fun a u _ h0 => ?_) (fun a b u hu v hv hc e => ?_) (fun a u hu => ?_) (fun a => ?_)
    fun a => ?_
  · have hm : ContDiff ℝ ∞ (motionRadius r (dir a)) :=
      contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))
    exact hm.prodMk ((h.contDiff a).comp (hφ.contDiff.comp hm))
  · exact motionRadius_mem hr.2.le (h.dir_sq a) hu
  · rcases mul_self_eq_one_iff.1 (h.dir_sq a) with e | e <;>
      simp only [motionCurve, motionRadius, e] <;> constructor <;>
      nlinarith [hu.1, hu.2, hr.2]
  · have h' := hdir a u
    rw [h0, mul_zero] at h'
    exact absurd h' (lt_irrefl _)
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    simp only [motionCurve] at e1 e2
    rw [e1] at e2
    obtain rfl := h.injective a b _ (hφ.mem _) hc e2
    refine ⟨rfl, ?_⟩
    simp only [motionRadius, add_right_inj] at e1
    have hne : dir a * (1 - r) ≠ 0 := mul_ne_zero
      (fun e0 => by simpa [e0] using h.dir_sq a) (by linarith [hr.2])
    linarith [mul_left_cancel₀ hne e1]
  · have hd := hdir a u
    rcases mul_self_eq_one_iff.1 (h.dir_sq a) with e | e <;> rcases hu with rfl | rfl
    · exact .inl ⟨a, rfl, by simp only [motionCurve, e, p0, hr0], hd⟩
    · exact .inr ⟨a, rfl, by simp only [motionCurve, e, p1, hr1], hd⟩
    · exact .inr ⟨a, rfl, by simp only [motionCurve, e, n0, hr1], hd⟩
    · exact .inl ⟨a, rfl, by simp only [motionCurve, e, n1, hr0], hd⟩
  · rcases mul_self_eq_one_iff.1 (h.dir_sq a) with e | e
    · exact ⟨a, 0, .inl rfl, rfl, by simp only [motionCurve, e, p0, hr0]⟩
    · exact ⟨a, 1, .inr rfl, rfl, by simp only [motionCurve, e, n1, hr0]⟩
  · rcases mul_self_eq_one_iff.1 (h.dir_sq a) with e | e
    · exact ⟨a, 1, .inr rfl, rfl, by simp only [motionCurve, e, p1, hr1]⟩
    · exact ⟨a, 0, .inl rfl, rfl, by simp only [motionCurve, e, n0, hr1]⟩

/-- A motion that stands still is radial. -/
theorem isRadial_of_motionShape (h : IsMotion cmp dir P) {r x : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hK : IsPlaced T K cmp (fun a => P a x) dir) {D : Diagram (fun _ : Unit => K) K}
    (hb : ∀ q, (D.ball ()).toFun q = r • q)
    (hD : D.surface.HasShape T (motionShape cmp dir P r fun _ => x)) : D.IsRadial := by
  have key : ∀ (i : Fin m) (z : ℂ) (ρ t : ℝ), shellVector T i (ρ, z) t (0, 0, Complex.I) =
      radialField ρ (T.parallelField z Complex.I i t) := fun i z ρ t => by
    rw [BraidShell.radialField_parallelField, shellVector]
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    show fderiv ℝ (shellMap T i) _ _ = _
    rw [fderiv_shellMap, zero_smul, zero_add]
  have hs := motionShape_eq h hr.2 (contDiff_const (c := x))
  refine ⟨r, hr.1, hr.2, fun p _ => hb p, ?_, ?_⟩
  · rw [hD.carrier_eq, hs]
    ext q
    constructor
    · rintro ⟨i, p, v, hp, t, rfl⟩
      simp only [mem_iUnion] at hp
      obtain ⟨a, ρ, hρ, s, -, e⟩ := hp
      cases e
      exact ⟨T (cmp a) (t, P a x), by rw [hK.carrier_eq]; exact ⟨a, t, rfl⟩, ρ, hρ, rfl⟩
    · rintro ⟨p, hp, ρ, hρ, rfl⟩
      rw [hK.carrier_eq] at hp
      obtain ⟨a, t, rfl⟩ := hp
      exact ⟨_, _, _, mem_iUnion.2 ⟨a, ρ, hρ, 1, one_pos, rfl⟩, t, rfl⟩
  · rw [hD.normal_eq, hs, hK.framing_eq]
    ext q
    constructor
    · rintro ⟨i, p, v, hp, t, rfl⟩
      simp only [mem_iUnion] at hp
      obtain ⟨a, ρ, hρ, s, -, e⟩ := hp
      cases e
      exact ⟨_, ⟨a, t, rfl⟩, ρ, hρ, key _ _ _ _⟩
    · rintro ⟨_, ⟨a, t, rfl⟩, ρ, hρ, rfl⟩
      exact ⟨_, _, _, mem_iUnion.2 ⟨a, ρ, hρ, 1, one_pos, rfl⟩, t, (key _ _ _ _).symm⟩

end Shape

open Shape

variable {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {T : Knot.Tube L} {K K' K'' : SphereLink}
  {R : Type w} [CommRing R] {N : ℕ}

/-- **The map of a motion depends on the ends of its schedule only.** -/
theorem Theory.totalMap_eq_of_schedules (A : Theory.{v} R N) [Fintype σ]
    (h : IsMotion cmp dir P) {r x y : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {φ ψ : ℝ → ℝ}
    (hφ : IsSchedule r φ x y) (hψ : IsSchedule r ψ x y)
    (hK : IsPlaced T K cmp (fun a => P a x) dir) (hK' : IsPlaced T K' cmp (fun a => P a y) dir)
    (D D' : Diagram (fun _ : Unit => K) K') (hb : ∀ q, (D.ball ()).toFun q = r • q)
    (hb' : ∀ q, (D'.ball ()).toFun q = r • q)
    (hD : D.surface.HasShape T (motionShape cmp dir P r φ))
    (hD' : D'.surface.HasShape T (motionShape cmp dir P r ψ)) :
    A.totalMap D' = A.totalMap D := by
  obtain ⟨δ, hδ, a₁, b₁⟩ := hφ.exists_margin
  obtain ⟨δ', hδ', a₂, b₂⟩ := hψ.exists_margin
  set η : ℝ := min (min δ δ' / (1 - r)) (1 / 4) with hη
  have hr' : 0 < 1 - r := by linarith [hr.2]
  have hη0 : 0 < η := lt_min (div_pos (lt_min hδ hδ') hr') (by norm_num)
  have hη1 : η * (1 - r) ≤ min δ δ' := by
    have := min_le_left (min δ δ' / (1 - r)) (1 / 4)
    rwa [← hη, le_div_iff₀ hr'] at this
  let Φ : ℝ → ℝ → ℝ := fun s ρ => (1 - s) * φ ρ + s * ψ ρ
  have hΦ : ∀ s ∈ Icc (0 : ℝ) 1, IsSchedule r (Φ s) x y := fun s hs =>
    ⟨(contDiff_const.mul hφ.contDiff).add (contDiff_const.mul hψ.contDiff),
      fun ρ => (convex_Icc (0 : ℝ) 1) (hφ.mem ρ) (hψ.mem ρ) (by linarith [hs.2]) hs.1 (by ring),
      min δ δ', lt_min hδ hδ',
      fun ρ hρ => by
        simp only [Φ]
        rw [a₁ ρ (le_trans hρ (by linarith [min_le_left δ δ'])),
          a₂ ρ (le_trans hρ (by linarith [min_le_right δ δ']))]
        ring,
      fun ρ hρ => by
        simp only [Φ]
        rw [b₁ ρ (le_trans (by linarith [min_le_left δ δ']) hρ),
          b₂ ρ (le_trans (by linarith [min_le_right δ δ']) hρ)]
        ring⟩
  refine A.totalMap_eq_of_curveFamily (η := η) (c := fun a s => motionCurve P dir r (Φ s) a) hr
    ⟨fun a => ?_, fun a s _ u hu => motionRadius_mem hr.2.le (h.dir_sq a) hu,
      fun a s _ u hu => ?_, fun a s hs u _ h0 => ?_, fun s hs a b u _ v _ hc e => ?_,
      fun a u hu hu' s s' => ?_⟩
    (fun s hs => exists_motionDiagram h hr (hΦ s hs) hK hK') D D' hb hb' ?_ ?_
  · have hm : ContDiff ℝ ∞ fun q : ℝ × ℝ => motionRadius r (dir a) q.2 :=
      contDiff_const.add (contDiff_const.mul (contDiff_snd.sub contDiff_const))
    exact hm.prodMk ((h.contDiff a).comp (((contDiff_const.sub contDiff_fst).mul
      (hφ.contDiff.comp hm)).add (contDiff_fst.mul (hψ.contDiff.comp hm))))
  · rcases mul_self_eq_one_iff.1 (h.dir_sq a) with e | e <;>
      simp only [motionCurve, motionRadius, e] <;> constructor <;>
      nlinarith [hu.1, hu.2, hr.2]
  · rw [deriv_motionCurve h (hΦ s hs).contDiff] at h0
    simp only [Prod.smul_fst, smul_eq_mul, mul_one] at h0
    exact absurd h0 (mul_ne_zero (fun e0 => by simpa [e0] using h.dir_sq a) hr'.ne')
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
    simp only [motionCurve] at e1 e2
    rw [e1] at e2
    obtain rfl := h.injective a b _ ((hΦ s hs).mem _) hc e2
    simp only [motionRadius, add_right_inj] at e1
    exact ⟨rfl, by linarith [mul_left_cancel₀ (mul_ne_zero
      (fun e0 => by simpa [e0] using h.dir_sq a) hr'.ne') e1]⟩
  · set ρ := motionRadius r (dir a) u with hρ
    have hside : (φ ρ = x ∧ ψ ρ = x) ∨ (φ ρ = y ∧ ψ ρ = y) := by
      have hout : u < η ∨ 1 - η < u := by
        rcases not_and_or.1 hu' with h' | h' <;> rw [not_le] at h'
        exacts [.inl h', .inr h']
      have h1 := min_le_left δ δ'
      have h2 := min_le_right δ δ'
      rcases mul_self_eq_one_iff.1 (h.dir_sq a) with e | e <;> rw [e] at hρ <;>
        simp only [motionRadius] at hρ <;> rcases hout with h' | h'
      · exact .inl ⟨a₁ ρ (by nlinarith), a₂ ρ (by nlinarith)⟩
      · exact .inr ⟨b₁ ρ (by nlinarith), b₂ ρ (by nlinarith)⟩
      · exact .inr ⟨b₁ ρ (by nlinarith), b₂ ρ (by nlinarith)⟩
      · exact .inl ⟨a₁ ρ (by nlinarith), a₂ ρ (by nlinarith)⟩
    show motionCurve P dir r (Φ s) a u = motionCurve P dir r (Φ s') a u
    simp only [motionCurve, Φ, ← hρ]
    rcases hside with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e'] <;> ring_nf
  · simpa [Φ, motionShape] using hD
  · simpa [Φ, motionShape] using hD'

variable (cmp dir P) in
/-- A linear map is **the map of a motion** if all its diagrams, over all radii, have it. -/
def Theory.IsMotionMap (A : Theory.{v} R N) (T : Knot.Tube L) (x y : ℝ)
    (e : (⨁ d, A.space K d) →ₗ[R] ⨁ d, A.space K' d) : Prop :=
  ∀ r ∈ Ioo (0 : ℝ) 1, ∀ φ, IsSchedule r φ x y → ∀ D : Diagram (fun _ : Unit => K) K',
    (∀ q, (D.ball ()).toFun q = r • q) →
    D.surface.HasShape T (motionShape cmp dir P r φ) → A.totalMap D = e

/-- **Maps of motions compose**, whatever the radii. -/
theorem Theory.totalMap_comp_motion (A : Theory.{v} R N) [Fintype σ] (h : IsMotion cmp dir P)
    {r₁ r₂ x y z : ℝ} (hr₁ : r₁ ∈ Ioo (0 : ℝ) 1) (hr₂ : r₂ ∈ Ioo (0 : ℝ) 1) {φ₁ φ₂ φ : ℝ → ℝ}
    (h₁ : IsSchedule r₁ φ₁ x y) (h₂ : IsSchedule r₂ φ₂ y z) (hφ : IsSchedule (r₁ * r₂) φ x z)
    (hK : IsPlaced T K cmp (fun a => P a x) dir) (hK'' : IsPlaced T K'' cmp (fun a => P a z) dir)
    (D₁ : Diagram (fun _ : Unit => K) K') (D₂ : Diagram (fun _ : Unit => K') K'')
    (D : Diagram (fun _ : Unit => K) K'') (hb₁ : ∀ q, (D₁.ball ()).toFun q = r₁ • q)
    (hb₂ : ∀ q, (D₂.ball ()).toFun q = r₂ • q) (hb : ∀ q, (D.ball ()).toFun q = (r₁ * r₂) • q)
    (hS₁ : D₁.surface.HasShape T (motionShape cmp dir P r₁ φ₁))
    (hS₂ : D₂.surface.HasShape T (motionShape cmp dir P r₂ φ₂))
    (hS : D.surface.HasShape T (motionShape cmp dir P (r₁ * r₂) φ)) :
    A.totalMap D = A.totalMap D₂ ∘ₗ A.totalMap D₁ := by
  have hr : r₁ * r₂ ∈ Ioo (0 : ℝ) 1 :=
    ⟨mul_pos hr₁.1 hr₂.1, by nlinarith [hr₁.1, hr₁.2, hr₂.1, hr₂.2]⟩
  obtain ⟨g, hg, hlow, hhigh⟩ := IsSchedule.glue hr₁ hr₂ h₁ h₂
  obtain ⟨G, hGb, hGS⟩ := exists_motionDiagram h hr hg hK hK''
  rw [A.totalMap_eq_of_schedules h hr hg hφ hK hK'' G D hGb hb hGS hS]
  exact A.totalMap_comp D₁ D₂ G hb₁ hb₂ hGb hS₁ hS₂ hGS
    (motionShape_glue h hr₁ hr₂ h₁ h₂ hg.contDiff hlow hhigh)

/-- **Standing parallels give the identity.** -/
theorem Theory.isMotionMap_id (A : Theory.{v} R N) [Fintype σ] (h : IsMotion cmp dir P) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hK : IsPlaced T K cmp (fun a => P a x) dir) :
    A.IsMotionMap (K := K) (K' := K) cmp dir P T x x LinearMap.id := by
  intro r hr φ hφ D hb hS
  obtain ⟨E, hE, hES⟩ := exists_motionDiagram h hr (isSchedule_const hx) hK hK
  rw [A.totalMap_eq_of_schedules h hr (isSchedule_const hx) hφ hK hK E D hE hb hES hS]
  exact A.totalMap_of_isRadial E (isRadial_of_motionShape h hr hK hE hES)

/-- **Every motion has a map**, the same for all radii. -/
theorem Theory.exists_isMotionMap (A : Theory.{v} R N) [Fintype σ] (h : IsMotion cmp dir P)
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hK : IsPlaced T K cmp (fun a => P a x) dir) (hK' : IsPlaced T K' cmp (fun a => P a y) dir) :
    ∃ e, A.IsMotionMap (K := K) (K' := K') cmp dir P T x y e := by
  have h2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨ψ, hψ, -⟩ := exists_isSchedule h2.2 hx hy
  obtain ⟨E, hE, hES⟩ := exists_motionDiagram h h2 hψ hK hK'
  refine ⟨A.totalMap E, fun r hr φ hφ D hb hS => ?_⟩
  have hm : ∀ {a b : ℝ}, a ∈ Ioo (0 : ℝ) 1 → b ∈ Ioo (0 : ℝ) 1 → a * b ∈ Ioo (0 : ℝ) 1 :=
    fun ha hb => ⟨mul_pos ha.1 hb.1, by nlinarith [ha.1, ha.2, hb.1, hb.2]⟩
  obtain ⟨g, hg, -⟩ := exists_isSchedule (hm h2 hr).2 hx hy
  obtain ⟨G, hGb, hGS⟩ := exists_motionDiagram h (hm h2 hr) hg hK hK'
  have hid := A.isMotionMap_id h hx hK
  obtain ⟨I₁, hI₁, hI₁S⟩ := exists_motionDiagram h h2 (isSchedule_const hx) hK hK
  obtain ⟨I₂, hI₂, hI₂S⟩ := exists_motionDiagram h hr (isSchedule_const hx) hK hK
  have e1 := A.totalMap_comp_motion h h2 hr (isSchedule_const hx) hφ hg hK hK' I₁ D G hI₁ hb hGb
    hI₁S hS hGS
  have e2 := A.totalMap_comp_motion h hr h2 (isSchedule_const hx) hψ (mul_comm (1 / 2 : ℝ) r ▸ hg)
    hK hK' I₂ E G hI₂ hE (fun q => by rw [hGb, mul_comm]) hI₂S hES (mul_comm (1 / 2 : ℝ) r ▸ hGS)
  rw [hid _ h2 _ (isSchedule_const hx) I₁ hI₁ hI₁S, LinearMap.comp_id] at e1
  rw [hid _ hr _ (isSchedule_const hx) I₂ hI₂ hI₂S, LinearMap.comp_id] at e2
  exact e1.symm.trans e2

/-- Maps of motions compose. -/
theorem Theory.IsMotionMap.comp {A : Theory.{v} R N} [Fintype σ] (h : IsMotion cmp dir P)
    {x y z : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1)
    (hK : IsPlaced T K cmp (fun a => P a x) dir) (hK' : IsPlaced T K' cmp (fun a => P a y) dir)
    (hK'' : IsPlaced T K'' cmp (fun a => P a z) dir)
    {e₁ : (⨁ d, A.space K d) →ₗ[R] ⨁ d, A.space K' d}
    {e₂ : (⨁ d, A.space K' d) →ₗ[R] ⨁ d, A.space K'' d}
    {e : (⨁ d, A.space K d) →ₗ[R] ⨁ d, A.space K'' d}
    (he₁ : A.IsMotionMap cmp dir P T x y e₁) (he₂ : A.IsMotionMap cmp dir P T y z e₂)
    (he : A.IsMotionMap cmp dir P T x z e) : e₂ ∘ₗ e₁ = e := by
  have h2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have h4 : (1 / 2 : ℝ) * (1 / 2) ∈ Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨φ₁, h₁, -⟩ := exists_isSchedule h2.2 hx hy
  obtain ⟨φ₂, h₂', -⟩ := exists_isSchedule h2.2 hy hz
  obtain ⟨g, hg, -⟩ := exists_isSchedule h4.2 hx hz
  obtain ⟨D₁, hb₁, hS₁⟩ := exists_motionDiagram h h2 h₁ hK hK'
  obtain ⟨D₂, hb₂, hS₂⟩ := exists_motionDiagram h h2 h₂' hK' hK''
  obtain ⟨G, hGb, hGS⟩ := exists_motionDiagram h h4 hg hK hK''
  rw [← he _ h4 _ hg G hGb hGS, ← he₁ _ h2 _ h₁ D₁ hb₁ hS₁, ← he₂ _ h2 _ h₂' D₂ hb₂ hS₂,
    A.totalMap_comp_motion h h2 h2 h₁ h₂' hg hK hK'' D₁ D₂ G hb₁ hb₂ hGb hS₁ hS₂ hGS]

/-- **Motions are isomorphisms**: the maps of the two directions are inverse. -/
theorem Theory.exists_motionEquiv (A : Theory.{v} R N) [Fintype σ] (h : IsMotion cmp dir P)
    (hK : IsPlaced T K cmp (fun a => P a 0) dir) (hK' : IsPlaced T K' cmp (fun a => P a 1) dir) :
    ∃ e : (⨁ d, A.space K d) ≃ₗ[R] ⨁ d, A.space K' d,
      A.IsMotionMap cmp dir P T 0 1 e.toLinearMap ∧
        A.IsMotionMap cmp dir P T 1 0 e.symm.toLinearMap := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  obtain ⟨f, hf⟩ := A.exists_isMotionMap h h0 h1 hK hK'
  obtain ⟨g, hg⟩ := A.exists_isMotionMap h h1 h0 hK' hK
  have e1 := Theory.IsMotionMap.comp h h0 h1 h0 hK hK' hK hf hg (A.isMotionMap_id h h0 hK)
  have e2 := Theory.IsMotionMap.comp h h1 h0 h1 hK' hK hK' hg hf (A.isMotionMap_id h h1 hK')
  exact ⟨LinearEquiv.ofLinearMap f g e2 e1, hf, hg⟩

end Lasagna

end
