/-
Discs with marked boundary points and branes on the Riemann sphere.
-/
import Canon.Geometry.Manifold.RiemannSurface.Moduli
import Canon.Lemmas.RiemannSurface.SphereCharts
import Canon.Lemmas.RiemannSurface.SphereGenus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Discs with marked points on the Riemann sphere

The closed unit disc is what is left of the Riemann sphere when the hole `|1 / z| < 1` about `∞` is
taken out.  With marked points on its boundary circle and branes between them it is a bordered
surface with open boundaries.

## Main definitions

* `ComplementaryLemmas.DiscSurface.coords`: the sphere with its hole.
* `ComplementaryLemmas.DiscSurface.markedDisc`: the disc with open marked points and branes.
* `ComplementaryLemmas.DiscSurface.twoInputs`, `ComplementaryLemmas.DiscSurface.oneInput`: the discs with two
  incoming open boundaries or one, and one outgoing one.

## Main results

* `ComplementaryLemmas.DiscSurface.surface_eq`, `ComplementaryLemmas.DiscSurface.interior_surface`: the disc.
* `ComplementaryLemmas.DiscSurface.mdifferentiableOn_map`, `ComplementaryLemmas.DiscSurface.continuousOn_map`,
  `ComplementaryLemmas.DiscSurface.injOn_map`: maps of the plane as maps of the sphere.
-/

open Set Topology OnePoint
open scoped Manifold ContDiff
open Canon.Models.RiemannSphereOnePoint

noncomputable section

namespace ComplementaryLemmas.DiscSurface

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- The Riemann sphere with the hole `|1 / z| < 1` about `∞`. -/
def coords : BoundaryCoordinates (OnePoint ℂ) 1 where
  point _ := ∞
  coord _ := chartInfty
  coord_mem _ := IsManifold.subset_maximalAtlas chartInfty_mem_atlas
  point_mem _ := by simp [chartInfty_source]
  coord_point _ := by simp [chartInfty_apply]
  closedBall_subset _ := by simp [chartInfty_target]
  pairwise_disjoint i j h := absurd (Subsingleton.elim i j) h

/-- What is left of the sphere is the closed unit disc. -/
theorem surface_eq : coords.surface = (↑) '' Metric.closedBall (0 : ℂ) 1 := by
  ext x
  constructor
  · intro hx
    induction x using OnePoint.rec with
    | infty =>
      exact absurd ⟨0, by simp, by change chartInfty.symm _ = _; rw [chartInfty_symm_apply]; simp⟩
        (hx 0)
    | coe z =>
      refine ⟨z, ?_, rfl⟩
      rw [mem_closedBall_zero_iff]
      by_contra! hz
      have hz0 : z ≠ 0 := norm_pos_iff.1 (one_pos.trans hz)
      refine hx 0 ⟨z⁻¹, by simpa using inv_lt_one_of_one_lt₀ hz, ?_⟩
      change chartInfty.symm _ = _
      rw [chartInfty_symm_apply, sphereInv_coe_of_ne (inv_ne_zero hz0), inv_inv]
  · rintro ⟨z, hz, rfl⟩ i ⟨w, hw, h⟩
    change chartInfty.symm _ = _ at h
    rw [chartInfty_symm_apply] at h
    have hw0 : w ≠ 0 := by rintro rfl; simp at h
    rw [sphereInv_coe_of_ne hw0, OnePoint.coe_eq_coe] at h
    rw [mem_closedBall_zero_iff, ← h, norm_inv] at hz
    rw [mem_ball_zero_iff] at hw
    exact absurd (one_lt_inv₀ (norm_pos_iff.2 hw0) |>.2 hw) hz.not_gt

/-- The interior of the surface is the open unit disc. -/
theorem interior_surface : interior coords.surface = (↑) '' Metric.ball (0 : ℂ) 1 := by
  rw [surface_eq, ← interior_closedBall (0 : ℂ) one_ne_zero]
  refine Subset.antisymm (fun x hx => ?_)
    (OnePoint.isOpenEmbedding_coe.isOpenMap.image_interior_subset _)
  obtain ⟨z, -, rfl⟩ := interior_subset hx
  refine ⟨z, ?_, rfl⟩
  have h : z ∈ ((↑) : ℂ → OnePoint ℂ) ⁻¹' interior ((↑) '' Metric.closedBall (0 : ℂ) 1) := hx
  rwa [OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_interior_eq_interior_preimage
    OnePoint.continuous_coe, preimage_image_eq _ OnePoint.coe_injective] at h

/-- The point of the boundary circle at `ζ` is `ζ`. -/
theorem boundaryParam_eq (i : Fin 1) (ζ : Circle) :
    coords.boundaryParam i ζ = ((ζ : ℂ) : OnePoint ℂ) := by
  rw [BoundaryCoordinates.boundaryParam]
  change chartInfty.symm _ = _
  rw [chartInfty_symm_apply, sphereInv_coe_of_ne (inv_ne_zero (Circle.coe_ne_zero ζ)), inv_inv]

/-- A map of the plane that is holomorphic on an open set is so as a map of the sphere. -/
theorem mdifferentiableOn_map {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (OnePoint.map f) ((↑) '' U) := by
  rintro _ ⟨z, hz, rfl⟩
  have hd := (hf z hz).differentiableAt (hU.mem_nhds hz)
  refine MDifferentiableAt.mdifferentiableWithinAt ?_
  rw [mdifferentiableAt_iff]
  constructor
  · rw [OnePoint.continuousAt_coe]
    exact OnePoint.continuous_coe.continuousAt.comp hd.continuousAt
  · have h : (fun w : ℂ => chartZero (OnePoint.map f (chartZero.symm w))) = f := by
      ext w
      rw [chartZero_symm_apply, OnePoint.map_some, chartZero_coe]
    have h' : DifferentiableAt ℂ (fun w : ℂ => chartZero (OnePoint.map f (chartZero.symm w)))
        (chartZero (z : OnePoint ℂ)) := by
      rwa [h, chartZero_coe]
    exact h'.differentiableWithinAt

/-- A map of the plane that is continuous on a set is so as a map of the sphere. -/
theorem continuousOn_map {f : ℂ → ℂ} {K : Set ℂ} (hf : ContinuousOn f K) :
    ContinuousOn (OnePoint.map f) ((↑) '' K) := by
  rintro _ ⟨z, hz, rfl⟩
  rw [ContinuousWithinAt, ← OnePoint.isOpenEmbedding_coe.isEmbedding.map_nhdsWithin_eq,
    Filter.tendsto_map'_iff]
  exact OnePoint.continuous_coe.continuousAt.comp_continuousWithinAt (hf z hz)

/-- A map of the plane that is injective on a set is so as a map of the sphere. -/
theorem injOn_map {f : ℂ → ℂ} {K : Set ℂ} (hf : InjOn f K) :
    InjOn (OnePoint.map f) ((↑) '' K) := by
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h
  rw [OnePoint.map_some, OnePoint.map_some, OnePoint.coe_eq_coe] at h
  rw [hf hz hw h]

/-- The image of a set of the plane under a map of the plane, seen in the sphere. -/
theorem image_map (f : ℂ → ℂ) (K : Set ℂ) :
    OnePoint.map f '' ((↑) '' K) = (↑) '' (f '' K) := by
  rw [image_image, image_image]
  rfl

/-- Near the point `-1` of the circle the angles are near `π` or near `-π`. -/
theorem eventually_lt_abs_arg {δ : ℝ} (hδ : δ < Real.pi) :
    ∀ᶠ η in 𝓝 (Circle.exp Real.pi), δ < |Complex.arg (η : Circle)| := by
  have hK : IsClosed (Circle.exp '' Icc (-δ) δ) :=
    (isCompact_Icc.image Circle.exp.continuous).isClosed
  have hmem : Circle.exp Real.pi ∉ Circle.exp '' Icc (-δ) δ := by
    rintro ⟨u, hu, h⟩
    have h1 : Complex.arg (Circle.exp u) = Complex.arg (Circle.exp Real.pi) := by rw [h]
    rw [Circle.arg_exp (by linarith [hu.1]) (by linarith [hu.2]),
      Circle.arg_exp (by linarith [Real.pi_pos]) le_rfl] at h1
    linarith [hu.2]
  filter_upwards [hK.isOpen_compl.mem_nhds hmem] with η hη
  by_contra! h
  exact hη ⟨Complex.arg η, abs_le.1 h, Circle.exp_arg η⟩

variable {Λ : Type*} {α β : OpenClosedBoundary Λ}

/-- The special points of a disc without nodes are its marked points. -/
theorem exists_of_special {a b : ℕ} (θ : Fin a ⊕ Fin b → ℝ) (s : Fin a ⊕ Fin b ⊕ Fin 0 × Bool) :
    ∃ o, s = Sum.elim Sum.inl (Sum.inr ∘ Sum.inl) o ∧
      BorderedNodalSurface.specialPoints (fun i => ((0 : Fin 1), Circle.exp (θ (.inl i))))
        (fun i => ((0 : Fin 1), Circle.exp (θ (.inr i)))) Fin.elim0 s =
          (0, Circle.exp (θ o)) := by
  rcases s with i | i | ⟨k, -⟩
  · exact ⟨.inl i, rfl, rfl⟩
  · exact ⟨.inr i, rfl, rfl⟩
  · exact k.elim0

/-- Angles between `-π` and `π` are determined by their points on the circle. -/
theorem exp_injOn {t u : ℝ} (ht : t ∈ Ioc (-Real.pi) Real.pi) (hu : u ∈ Ioc (-Real.pi) Real.pi)
    (h : Circle.exp t = Circle.exp u) : t = u := by
  rw [← Circle.arg_exp ht.1 ht.2, h, Circle.arg_exp hu.1 hu.2]

/-- Shortly before and after a marked point the brane is the one prescribed by the angle. -/
theorem eventually_label {l : ℝ → Λ} {t : ℝ} (ht : t ∈ Ioo (-Real.pi) Real.pi) {p q : Λ}
    (h : ∀ᶠ u in 𝓝[>] (0 : ℝ), l (t - u) = p ∧ l (t + u) = q) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), l (Complex.arg (Circle.exp t * Circle.exp (-u) : Circle)) = p ∧
      l (Complex.arg (Circle.exp t * Circle.exp u : Circle)) = q := by
  have h1 : ∀ᶠ u in 𝓝[>] (0 : ℝ), u < t + Real.pi :=
    nhdsWithin_le_nhds (eventually_lt_nhds (by linarith [ht.1]))
  have h2 : ∀ᶠ u in 𝓝[>] (0 : ℝ), u < Real.pi - t :=
    nhdsWithin_le_nhds (eventually_lt_nhds (by linarith [ht.2]))
  filter_upwards [h, h1, h2, self_mem_nhdsWithin] with u hu hu1 hu2 (hu0 : 0 < u)
  rw [← Circle.exp_add, ← Circle.exp_add, ← sub_eq_add_neg,
    Circle.arg_exp (by linarith) (by linarith [ht.2]),
    Circle.arg_exp (by linarith [ht.1]) (by linarith)]
  exact hu

/-- The closed disc with open marked points at the angles `θ`, none of them at `π`, and the brane
`l u` at the boundary point of angle `u` between `-π` and `π`. -/
def markedDisc (hα : α.numClosed = 0) (hβ : β.numClosed = 0)
    (θ : Fin α.numOpen ⊕ Fin β.numOpen → ℝ) (l : ℝ → Λ)
    (hθ : ∀ o, θ o ∈ Ioo (-Real.pi) Real.pi) (hinj : Function.Injective θ)
    (hl : ∀ t ∈ Ioo (-Real.pi) Real.pi, t ∉ range θ → ∀ᶠ u in 𝓝 t, l u = l t)
    (hπ : ∃ δ < Real.pi, ∀ u, δ < |u| → l u = l Real.pi)
    (hin : ∀ o, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      l (θ (.inl o) - t) = α.src o ∧ l (θ (.inl o) + t) = α.tgt o)
    (hout : ∀ o, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      l (θ (.inr o) - t) = β.tgt o ∧ l (θ (.inr o) + t) = β.src o) :
    BorderedNodalSurface α β where
  numClosed_in_eq_zero := hα
  carrier := OnePoint ℂ
  holes := 1
  coords := coords
  nodes := 0
  node := Fin.elim0
  closedOut := ⟨fun c => (Fin.cast hβ c).elim0, fun c => (Fin.cast hβ c).elim0⟩
  closedMark c := (Fin.cast hβ c).elim0
  openIn o := (0, Circle.exp (θ (.inl o)))
  openOut o := (0, Circle.exp (θ (.inr o)))
  label p := l (Complex.arg p.2)
  injective_special s t h := by
    obtain ⟨o, rfl, ho⟩ := exists_of_special θ s
    obtain ⟨o', rfl, ho'⟩ := exists_of_special θ t
    rw [hinj (exp_injOn (Ioo_subset_Ioc_self (hθ o)) (Ioo_subset_Ioc_self (hθ o'))
      (congrArg Prod.snd (ho.symm.trans (h.trans ho'))))]
  special_not_closed _ := fun ⟨c, _⟩ => (Fin.cast hβ c).elim0
  label_locallyConstant i ζ _ hζ := by
    rcases eq_or_ne (Complex.arg ζ) Real.pi with h | h
    · obtain ⟨δ, hδ, hδl⟩ := hπ
      rw [← Circle.exp_arg ζ, h]
      filter_upwards [eventually_lt_abs_arg hδ] with η hη
      rw [hδl _ hη, Circle.arg_exp (by linarith [Real.pi_pos]) le_rfl]
    · have hmem : Complex.arg ζ ∈ Ioo (-Real.pi) Real.pi :=
        ⟨Complex.neg_pi_lt_arg _, (Complex.arg_le_pi _).lt_of_ne h⟩
      have hs : Complex.arg ζ ∉ range θ := by
        rintro ⟨o, ho⟩
        have hζo : Circle.exp (θ o) = ζ := by rw [ho, Circle.exp_arg]
        rcases o with o | o
        · exact hζ ⟨.inl o, Prod.ext (Subsingleton.elim _ _) hζo⟩
        · exact hζ ⟨.inr (.inl o), Prod.ext (Subsingleton.elim _ _) hζo⟩
      have hc : ContinuousAt (fun η : Circle => Complex.arg η) ζ :=
        (Complex.continuousAt_arg (Complex.mem_slitPlane_iff_arg.2 ⟨h, Circle.coe_ne_zero ζ⟩)).comp
          continuous_subtype_val.continuousAt
      exact hc.eventually (hl _ hmem hs)
  label_openIn o := eventually_label (hθ _) (hin o)
  label_openOut o := eventually_label (hθ _) (hout o)
  label_node k := k.elim0
  free_boundary x := ⟨0, Circle.exp Real.pi, fun ⟨c, _⟩ => (Fin.cast hβ c).elim0, by
      rintro ⟨s, hs⟩
      obtain ⟨o, rfl, ho⟩ := exists_of_special θ s
      have := exp_injOn (Ioo_subset_Ioc_self (hθ o)) ⟨by linarith [Real.pi_pos], le_rfl⟩
        (congrArg Prod.snd (ho.symm.trans hs))
      exact (hθ o).2.ne this,
    .rel _ _ (.inl (by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact mem_univ _))⟩
  stable _ _ _ := fun ⟨_, ⟨k, _⟩, _⟩ => k.1.elim0

/-! ### Discs with labelled boundary -/

/-- The brane at the boundary point of angle `u`: `a` between the angles `t₁` and `t₂`, `b`
between `t₂` and `t₃`, and `c` elsewhere. -/
def brane (a b c : Λ) (t₁ t₂ t₃ u : ℝ) : Λ :=
  if u ≤ t₁ then c else if u ≤ t₂ then a else if u ≤ t₃ then b else c

/-- The brane is locally constant off the three angles. -/
theorem eventually_brane_eq (a b c : Λ) {t₁ t₂ t₃ t : ℝ} (h₁ : t ≠ t₁) (h₂ : t ≠ t₂)
    (h₃ : t ≠ t₃) : ∀ᶠ u in 𝓝 t, brane a b c t₁ t₂ t₃ u = brane a b c t₁ t₂ t₃ t := by
  have key : ∀ {s : ℝ}, t ≠ s → ∀ᶠ u in 𝓝 t, (u ≤ s ↔ t ≤ s) := fun {s} h => by
    rcases h.lt_or_gt with h | h
    · filter_upwards [eventually_lt_nhds h] with u hu using iff_of_true hu.le h.le
    · filter_upwards [eventually_gt_nhds h] with u hu using iff_of_false hu.not_ge h.not_ge
  filter_upwards [key h₁, key h₂, key h₃] with u hu₁ hu₂ hu₃
  simp only [brane, hu₁, hu₂, hu₃]

/-- Shortly before an angle the brane is the one at that angle. -/
theorem eventually_brane_sub (a b c : Λ) (t₁ t₂ t₃ t : ℝ) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), brane a b c t₁ t₂ t₃ (t - u) = brane a b c t₁ t₂ t₃ t := by
  have key : ∀ s : ℝ, ∀ᶠ u in 𝓝[>] (0 : ℝ), (t - u ≤ s ↔ t ≤ s) := fun s => by
    rcases le_or_gt t s with h | h
    · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u) using iff_of_true (by linarith) h
    · filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds (sub_pos.2 h))] with u hu
      exact iff_of_false (by linarith) h.not_ge
  filter_upwards [key t₁, key t₂, key t₃] with u hu₁ hu₂ hu₃
  simp only [brane, hu₁, hu₂, hu₃]

/-- The brane shortly after an angle. -/
theorem eventually_brane_add (a b c : Λ) (t₁ t₂ t₃ t : ℝ) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), brane a b c t₁ t₂ t₃ (t + u) =
      if t < t₁ then c else if t < t₂ then a else if t < t₃ then b else c := by
  have key : ∀ s : ℝ, ∀ᶠ u in 𝓝[>] (0 : ℝ), (t + u ≤ s ↔ t < s) := fun s => by
    rcases lt_or_ge t s with h | h
    · filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds (sub_pos.2 h))] with u hu
      exact iff_of_true (by linarith) h
    · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      exact iff_of_false (by linarith) h.not_gt
  filter_upwards [key t₁, key t₂, key t₃] with u hu₁ hu₂ hu₃
  simp only [brane, hu₁, hu₂, hu₃]

/-- Near the angles `-π` and `π` the brane does not change. -/
theorem exists_brane_eq (a b c : Λ) {t₁ t₂ t₃ : ℝ} (h₁ : -Real.pi < t₁) (h₁₂ : t₁ ≤ t₂)
    (h₂₃ : t₂ ≤ t₃) (h₃ : t₃ < Real.pi) :
    ∃ δ < Real.pi, ∀ u, δ < |u| → brane a b c t₁ t₂ t₃ u = brane a b c t₁ t₂ t₃ Real.pi := by
  have hπ : brane a b c t₁ t₂ t₃ Real.pi = c := by
    simp [brane, ((h₁₂.trans h₂₃).trans_lt h₃).not_ge, (h₂₃.trans_lt h₃).not_ge, h₃.not_ge]
  refine ⟨max (-t₁) t₃, max_lt (by linarith) h₃, fun u hu => ?_⟩
  obtain ⟨hu₁, hu₃⟩ := max_lt_iff.1 hu
  rw [hπ]
  rcases le_or_gt 0 u with h | h
  · rw [abs_of_nonneg h] at hu₃
    simp [brane, ((h₁₂.trans h₂₃).trans_lt hu₃).not_ge, (h₂₃.trans_lt hu₃).not_ge, hu₃.not_ge]
  · rw [abs_of_neg h] at hu₁
    simp [brane, (neg_lt_neg_iff.1 hu₁).le]

/-- The object with two open boundaries, from the brane `a` to `b` and from `b` to `c`. -/
abbrev pair (a b c : Λ) : OpenClosedBoundary Λ := ⟨0, 2, ![a, b], ![b, c]⟩

/-- The object with one open boundary, from the brane `a` to `c`. -/
abbrev single (a c : Λ) : OpenClosedBoundary Λ := ⟨0, 1, fun _ => a, fun _ => c⟩

/-- The disc with two incoming open boundaries and one outgoing one, beginning at the angles `t₂`,
`t₃` and `t₁`. -/
def twoInputs (a b c : Λ) {t₁ t₂ t₃ : ℝ} (h₁ : -Real.pi < t₁) (h₁₂ : t₁ < t₂) (h₂₃ : t₂ < t₃)
    (h₃ : t₃ < Real.pi) : BorderedNodalSurface (pair a b c) (single a c) :=
  markedDisc (α := pair a b c) (β := single a c) rfl rfl
    (Sum.elim ![t₂, t₃] fun _ => t₁) (brane a b c t₁ t₂ t₃)
    (Sum.forall.2 ⟨Fin.forall_fin_two.2 ⟨⟨h₁.trans h₁₂, h₂₃.trans h₃⟩,
      ⟨h₁.trans (h₁₂.trans h₂₃), h₃⟩⟩, fun _ => ⟨h₁, h₁₂.trans (h₂₃.trans h₃)⟩⟩)
    (Function.Injective.sumElim (by
        refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun _ => rfl, fun h => ?_⟩,
          Fin.forall_fin_two.2 ⟨fun h => ?_, fun _ => rfl⟩⟩
        · exact absurd h h₂₃.ne
        · exact absurd h h₂₃.ne')
      (fun i j _ => Subsingleton.elim (α := Fin 1) i j)
      (Fin.forall_fin_two.2 ⟨fun _ => h₁₂.ne', fun _ => (h₁₂.trans h₂₃).ne'⟩))
    (fun t _ ht => eventually_brane_eq a b c (fun h => ht ⟨.inr (0 : Fin 1), h.symm⟩)
      (fun h => ht ⟨.inl (0 : Fin 2), h.symm⟩) fun h => ht ⟨.inl (1 : Fin 2), h.symm⟩)
    (exists_brane_eq a b c h₁ h₁₂.le h₂₃.le h₃)
    (Fin.forall_fin_two.2 ⟨by
        filter_upwards [eventually_brane_sub a b c t₁ t₂ t₃ t₂,
          eventually_brane_add a b c t₁ t₂ t₃ t₂] with t h h'
        exact ⟨h.trans ((if_neg h₁₂.not_ge).trans (if_pos le_rfl)),
          h'.trans ((if_neg h₁₂.not_gt).trans ((if_neg (lt_irrefl _)).trans (if_pos h₂₃)))⟩, by
        filter_upwards [eventually_brane_sub a b c t₁ t₂ t₃ t₃,
          eventually_brane_add a b c t₁ t₂ t₃ t₃] with t h h'
        exact ⟨h.trans ((if_neg (h₁₂.trans h₂₃).not_ge).trans
            ((if_neg h₂₃.not_ge).trans (if_pos le_rfl))),
          h'.trans ((if_neg (h₁₂.trans h₂₃).not_gt).trans
            ((if_neg h₂₃.not_gt).trans (if_neg (lt_irrefl _))))⟩⟩)
    (fun _ => by
      filter_upwards [eventually_brane_sub a b c t₁ t₂ t₃ t₁,
        eventually_brane_add a b c t₁ t₂ t₃ t₁] with t h h'
      exact ⟨h.trans (if_pos le_rfl), h'.trans ((if_neg (lt_irrefl _)).trans (if_pos h₁₂))⟩)

/-- The disc with one incoming open boundary, beginning at the angle `t₂`, and one outgoing one,
beginning at the angle `t₁`. -/
def oneInput (a c : Λ) {t₁ t₂ : ℝ} (h₁ : -Real.pi < t₁) (h₁₂ : t₁ < t₂) (h₂ : t₂ < Real.pi) :
    BorderedNodalSurface (single a c) (single a c) :=
  markedDisc (α := single a c) (β := single a c) rfl rfl
    (Sum.elim (fun _ => t₂) fun _ => t₁) (brane a c c t₁ t₂ t₂)
    (Sum.forall.2 ⟨fun _ => ⟨h₁.trans h₁₂, h₂⟩, fun _ => ⟨h₁, h₁₂.trans h₂⟩⟩)
    (Function.Injective.sumElim (fun i j _ => Subsingleton.elim (α := Fin 1) i j)
      (fun i j _ => Subsingleton.elim (α := Fin 1) i j) fun _ _ => h₁₂.ne')
    (fun t _ ht => eventually_brane_eq a c c (fun h => ht ⟨.inr (0 : Fin 1), h.symm⟩)
      (fun h => ht ⟨.inl (0 : Fin 1), h.symm⟩) fun h => ht ⟨.inl (0 : Fin 1), h.symm⟩)
    (exists_brane_eq a c c h₁ h₁₂.le le_rfl h₂)
    (fun _ => by
      filter_upwards [eventually_brane_sub a c c t₁ t₂ t₂ t₂,
        eventually_brane_add a c c t₁ t₂ t₂ t₂] with t h h'
      exact ⟨h.trans ((if_neg h₁₂.not_ge).trans (if_pos le_rfl)),
        h'.trans ((if_neg h₁₂.not_gt).trans ((if_neg (lt_irrefl _)).trans (if_neg (lt_irrefl _))))⟩)
    (fun _ => by
      filter_upwards [eventually_brane_sub a c c t₁ t₂ t₂ t₁,
        eventually_brane_add a c c t₁ t₂ t₂ t₁] with t h h'
      exact ⟨h.trans (if_pos le_rfl), h'.trans ((if_neg (lt_irrefl _)).trans (if_pos h₁₂))⟩)

end ComplementaryLemmas.DiscSurface
