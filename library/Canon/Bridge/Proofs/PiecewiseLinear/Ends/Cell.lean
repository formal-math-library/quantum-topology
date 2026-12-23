/-
Piecewise-linear cells: charts, cones and extension of boundary maps.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Body
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Inverse
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Basic

/-!
# Piecewise-linear cells

A cell has a piecewise-affine chart onto the cube.  A cone over a sphere is a cell, and a bijection
of the boundaries of two cells extends to the cells, an interior point going to a given one.

## Main results

* `Canon.Ends.IsPLCell.exists_chart`: the chart.
* `Canon.Ends.isPLCell_coneOver`: the cone over a sphere.
* `Canon.Ends.IsPLCell.exists_extend`, `Canon.Ends.IsPLCell.exists_extend_cone`: extensions.
-/

open Set Topology

namespace Canon.Ends

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {n : ℕ} {B R : Set E} {B' R' : Set F}

/-- The cube seen from an interior point is a body with the sphere as boundary. -/
theorem isBody_plBall {p : Fin (n + 1) → ℝ} (hp : p ∈ plBall (n + 1)) (hp' : p ∉ plSphere n) :
    IsBody p (cubeFunctionals p) ∧ body (cubeFunctionals p) = plBall (n + 1) ∧
      bodyBoundary (cubeFunctionals p) = plSphere n :=
  isBody_cube fun i ↦ lt_of_le_of_ne (hp i) fun h ↦ hp' ⟨hp, i, h⟩

/-- The origin is an interior point of the cube. -/
theorem zero_mem_plBall_sdiff (n : ℕ) : (0 : Fin (n + 1) → ℝ) ∈ plBall (n + 1) \ plSphere n :=
  ⟨fun i ↦ by simp, fun ⟨_, i, h⟩ ↦ by simp at h⟩

/-- A piecewise-affine map of the cube sphere onto the base of a cone makes the cone a cell. -/
theorem isPLCell_coneOver {ψ : (Fin (n + 1) → ℝ) → F}
    (hψ : IsPiecewiseAffineBijOn ψ (plSphere n) B') (a : F)
    (huniq : ∀ y ∈ B', ∀ z ∈ B', ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1,
      a + s • (y - a) = a + t • (z - a) → y = z ∧ s = t) :
    IsPLCell n (coneOver a B') B' := by
  obtain ⟨h0, h0'⟩ := zero_mem_plBall_sdiff n
  obtain ⟨hb, hbody, hbd⟩ := isBody_plBall h0 h0'
  rw [← hbd] at hψ
  obtain ⟨g, hg, hgφ, -⟩ := hb.exists_extend hψ a huniq
  rw [hbody] at hg
  exact ⟨g, hg, by rw [← hbd, hgφ.image_eq, hψ.bijOn.image_eq]⟩

namespace IsPLCell

/-- The boundary of a cell lies in it. -/
theorem subset (h : IsPLCell n B R) : R ⊆ B := by
  obtain ⟨j, hj, rfl⟩ := h
  rw [← hj.bijOn.image_eq]
  exact image_mono (plSphere_subset_plBall n)

/-- A cell is compact. -/
theorem isCompact (h : IsPLCell n B R) : IsCompact B := by
  obtain ⟨j, hj, -⟩ := h
  rw [← hj.bijOn.image_eq]
  exact (isCompact_plBall _).image_of_continuousOn hj.isPiecewiseAffineOn.1

/-- The boundary of a cell is compact. -/
theorem isCompact_boundary (h : IsPLCell n B R) : IsCompact R := by
  obtain ⟨j, hj, rfl⟩ := h
  exact (isCompact_plSphere n).image_of_continuousOn
    (hj.isPiecewiseAffineOn.1.mono (plSphere_subset_plBall n))

/-- A piecewise-affine bijection carries a cell to a cell. -/
theorem image (h : IsPLCell n B R) {f : E → F} (hf : IsPiecewiseAffineBijOn f B B') :
    IsPLCell n B' (f '' R) := by
  obtain ⟨j, hj, rfl⟩ := h
  exact ⟨f ∘ j, hf.comp hj, image_comp f j _⟩

variable [FiniteDimensional ℝ E]

/-- A cell has a piecewise-affine parametrisation by the cube with a piecewise-affine inverse. -/
theorem exists_chart (h : IsPLCell n B R) :
    ∃ (j : (Fin (n + 1) → ℝ) → E) (p : E → Fin (n + 1) → ℝ),
      IsPiecewiseAffineBijOn j (plBall (n + 1)) B ∧ IsPiecewiseAffineBijOn p B (plBall (n + 1)) ∧
      InvOn p j (plBall (n + 1)) B ∧ IsPiecewiseAffineBijOn j (plSphere n) R ∧
      IsPiecewiseAffineBijOn p R (plSphere n) := by
  obtain ⟨j, hj, rfl⟩ := h
  obtain ⟨p, hp, hpj⟩ := exists_symm (ι := Unit) (C := fun _ ↦ plBall (n + 1))
    (fun _ ↦ convex_plBall _) (fun _ ↦ isCompact_plBall _) (iUnion_const _).symm hj
  have hjs : IsPiecewiseAffineBijOn j (plSphere n) (j '' plSphere n) :=
    ⟨hj.isPiecewiseAffineOn.mono (plSphere_subset_plBall n),
      (hj.bijOn.injOn.mono (plSphere_subset_plBall n)).bijOn_image⟩
  refine ⟨j, p, hj, hp, hpj, hjs,
    hp.isPiecewiseAffineOn.mono (hj.bijOn.mapsTo.image_subset.trans' ?_), ?_⟩
  · exact image_mono (plSphere_subset_plBall n)
  · have := hjs.bijOn.symm (g := p) ⟨?_, hpj.1.mono (plSphere_subset_plBall n)⟩
    · exact this
    · rintro _ ⟨u, hu, rfl⟩
      rw [hpj.1 (plSphere_subset_plBall n hu)]

/-- A bijection of the boundary of a cell with the base of a cone extends to the cell, a given
interior point going to the apex. -/
theorem exists_extend_cone (h : IsPLCell n B R) {φ : E → F}
    (hφ : IsPiecewiseAffineBijOn φ R R') {x₀ : E} (hx₀ : x₀ ∈ B) (hx₀' : x₀ ∉ R) (a : F)
    (huniq : ∀ y ∈ R', ∀ z ∈ R', ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1,
      a + s • (y - a) = a + t • (z - a) → y = z ∧ s = t) :
    ∃ g, IsPiecewiseAffineBijOn g B (coneOver a R') ∧ EqOn g φ R ∧ g x₀ = a := by
  have hRB := h.subset
  obtain ⟨j, p, hj, hp, hpj, hjs, hps⟩ := h.exists_chart
  have hout : p x₀ ∉ plSphere n := fun h ↦ hx₀' <| by
    rw [← hpj.2 hx₀]
    exact hjs.bijOn.mapsTo h
  obtain ⟨hb, hbody, hbd⟩ := isBody_plBall (hp.bijOn.mapsTo hx₀) hout
  obtain ⟨g, hg, hgφ, hgc⟩ := hb.exists_extend (φ := φ ∘ j) (hbd.symm ▸ hφ.comp hjs) a huniq
  rw [hbody] at hg
  refine ⟨g ∘ p, hg.comp hp, fun x hx ↦ ?_, hgc⟩
  rw [Function.comp_apply, hgφ (hbd.symm ▸ hps.bijOn.mapsTo hx), Function.comp_apply,
    hpj.2 (hRB hx)]

variable [FiniteDimensional ℝ F]

/-- A bijection of the boundaries of two cells extends to the cells, a given interior point going
to a given interior point. -/
theorem exists_extend (h : IsPLCell n B R) (h' : IsPLCell n B' R') {φ : E → F}
    (hφ : IsPiecewiseAffineBijOn φ R R') {x₀ : E} (hx₀ : x₀ ∈ B) (hx₀' : x₀ ∉ R) {y₀ : F}
    (hy₀ : y₀ ∈ B') (hy₀' : y₀ ∉ R') :
    ∃ g, IsPiecewiseAffineBijOn g B B' ∧ EqOn g φ R ∧ g x₀ = y₀ := by
  obtain ⟨j, p, hj, hp, hpj, hjs, hps⟩ := h'.exists_chart
  have hout : p y₀ ∉ plSphere n := fun h ↦ hy₀' <| by
    rw [← hpj.2 hy₀]
    exact hjs.bijOn.mapsTo h
  obtain ⟨hb, hbody, hbd⟩ := isBody_plBall (hp.bijOn.mapsTo hy₀) hout
  obtain ⟨g, hg, hgφ, hgc⟩ := h.exists_extend_cone (hps.comp hφ) hx₀ hx₀' (p y₀)
    fun y hy z hz s hs t ht ↦ hb.ray_eq (hbd.symm ▸ hy) (hbd.symm ▸ hz) hs ht
  rw [← hbd, hb.coneOver_boundary, hbody] at hg
  refine ⟨j ∘ g, hj.comp hg, fun x hx ↦ ?_, ?_⟩
  · rw [Function.comp_apply, hgφ hx, Function.comp_apply,
      hpj.2 (h'.subset (hφ.bijOn.mapsTo hx))]
  · rw [Function.comp_apply, hgc, hpj.2 hy₀]

end IsPLCell

end Canon.Ends
