/-
Tests for compact oriented surfaces in a manifold.
-/
import Canon.FoamCategories.Ball.OrientedSurface
import Canon.Lasagna.Filling
import Canon.Lemmas.Lasagna.EmptyFilling
import Canon.Lemmas.Lasagna.FlatDisc
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.PositiveFrame

/-!
# Tests for oriented surfaces

* The flat disc of `ℝ⁴` is a surface: its points, its circle and its positive bases.
* Points and boundary are compact, the boundary lies on the surface, every point carries a
  positive basis, and such a basis is positive in one order only.
* The orientation is continuous: on a connected surface in a plane all bases turn the same way.
* Neither the whole space nor a single point is a surface.
* A framed surface gives a surface with the same points, boundary and bases; the surface may be
  empty.
-/

noncomputable section

namespace FoamCat.OrientedSurface.Sanity

open scoped Manifold ContDiff
open Set Module Metric Lasagna.FlatDisc
open Kirby.UnknotZeroTrace hiding disc

/-- Four-space. -/
abbrev R4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The flat disc, with its circle and its positive bases. -/
def flatDisc : OrientedSurface (𝓡 4) R4 where
  carrier := range disc
  boundary := disc '' (𝓡∂ 2).boundary Disc
  frames := discFrames
  exists_parametrization' := ⟨Disc, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, Disc.orientation, disc, contMDiff_disc, disc_injective,
    mfderiv_disc_injective, rfl, rfl, frames_eq.symm⟩

/-- The disc of the plane `x₂ = x₃ = 0` with the circle as boundary is a surface. -/
theorem exists_flatDisc : ∃ S : OrientedSurface (𝓡 4) R4,
    S.carrier = plane '' closedBall 0 1 ∧ S.boundary = plane '' sphere 0 1 ∧
      S.frames = discFrames := by
  refine ⟨flatDisc, ?_, ?_, rfl⟩
  · ext x
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨s.val, mem_closedBall_zero_iff.2 (Disc.norm_val_le s), rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨Disc.mk v (mem_closedBall_zero_iff.1 hv), congrArg plane (Disc.val_mk _ _)⟩
  · ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s.val, mem_sphere_zero_iff_norm.2 ((Disc.norm_val_eq_one_iff s).2 hs), rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨Disc.mk v (mem_sphere_zero_iff_norm.1 hv).le, (Disc.norm_val_eq_one_iff _).1
        (by rw [Disc.val_mk]; exact mem_sphere_zero_iff_norm.1 hv),
        congrArg plane (Disc.val_mk _ _)⟩

/-- A surface is compact. -/
theorem isCompact_carrier : ∀ S : OrientedSurface (𝓡 4) R4, IsCompact S.carrier := fun S => by
  obtain ⟨S', _, _, _, _, _, oS, ι, hs, -, -, hc, -, -⟩ := S.exists_parametrization'
  exact hc ▸ isCompact_range hs.continuous

/-- The boundary is compact. -/
theorem isCompact_boundary : ∀ S : OrientedSurface (𝓡 4) R4, IsCompact S.boundary := fun S => by
  obtain ⟨S', _, _, _, _, _, oS, ι, hs, -, -, -, hb, -⟩ := S.exists_parametrization'
  exact hb ▸ (((𝓡∂ 2).isClosed_boundary (M := S') (n := ∞) (by simp)).isCompact.image
    hs.continuous)

/-- The boundary lies on the surface. -/
theorem boundary_subset_carrier :
    ∀ S : OrientedSurface (𝓡 4) R4, S.boundary ⊆ S.carrier := fun S => by
  obtain ⟨S', _, _, _, _, _, oS, ι, -, -, -, hc, hb, -⟩ := S.exists_parametrization'
  rw [hb, hc]
  exact image_subset_range _ _

/-- A positive basis is based at one point of the surface and has no zero vector. -/
theorem frames_basePoint : ∀ S : OrientedSurface (𝓡 4) R4, ∀ p ∈ S.frames,
    p.1.proj = p.2.proj ∧ p.1.proj ∈ S.carrier ∧ p.1.2 ≠ 0 ∧ p.2.2 ≠ 0 := fun S => by
  obtain ⟨S', _, _, _, _, _, oS, ι, -, -, hd, hc, -, hF⟩ := S.exists_parametrization'
  rw [hF, hc]
  rintro p ⟨s, b, -, rfl⟩
  exact ⟨rfl, ⟨s, rfl⟩, fun h => b.ne_zero 0 (hd s (h.trans (map_zero _).symm)),
    fun h => b.ne_zero 1 (hd s (h.trans (map_zero _).symm))⟩

/-- Every point of the surface has a positive basis. -/
theorem exists_frame_at : ∀ S : OrientedSurface (𝓡 4) R4, ∀ x ∈ S.carrier,
    ∃ p ∈ S.frames, p.1.proj = x := fun S => by
  obtain ⟨S', _, _, _, _, _, oS, ι, -, -, -, hc, -, hF⟩ := S.exists_parametrization'
  rw [hF, hc]
  rintro _ ⟨s, rfl⟩
  set σ := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))
  set o := _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s) σ (oS.toFun s)
  let b₀ : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  exact ⟨_, ⟨s, b₀.adjustToOrientation o, b₀.orientation_adjustToOrientation o, rfl⟩, rfl⟩

/-- A positive basis is not positive in the other order. -/
theorem swap_notMem_frames :
    ∀ S : OrientedSurface (𝓡 4) R4, ∀ p ∈ S.frames, p.swap ∉ S.frames := fun S => by
  obtain ⟨S', _, _, _, _, _, oS, ι, -, hinj, hd, -, -, hF⟩ := S.exists_parametrization'
  rw [hF]
  rintro p ⟨s, b, hb, rfl⟩ ⟨t, c, hc, e⟩
  simp only [Prod.swap_prod_mk, Prod.mk.injEq] at e
  obtain ⟨e0, e1⟩ := e
  obtain rfl : s = t := hinj (congrArg Bundle.TotalSpace.proj e0)
  have h0 : b 1 = c 0 := hd s (eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp e0).2)
  have h1 : b 0 = c 1 := hd s (eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp e1).2)
  have hpos : 0 < b.det c := (b.orientation_eq_iff_det_pos c).1 (hb.trans hc.symm)
  rw [Basis.det_apply, Matrix.det_fin_two] at hpos
  simp only [Basis.toMatrix_apply, ← h0, ← h1, Basis.repr_self] at hpos
  norm_num at hpos

/-- The whole space is no surface. -/
theorem carrier_ne_univ : ∀ S : OrientedSurface (𝓡 4) R4, S.carrier ≠ univ := fun S h =>
  noncompact_univ R4 (h ▸ isCompact_carrier S)

/-- A single point is no surface. -/
theorem carrier_ne_singleton : ∀ (S : OrientedSurface (𝓡 4) R4) (x : R4),
    S.carrier ≠ {x} := fun S x h => by
  obtain ⟨S', _, _, _, _, _, oS, ι, -, -, hd, hc, -, -⟩ := S.exists_parametrization'
  rw [hc] at h
  obtain ⟨s, -⟩ : x ∈ range ι := h ▸ mem_singleton x
  have hι : ι = fun _ => x := funext fun t => h.le (mem_range_self t)
  have h0 := hd s
  rw [hι, mfderiv_const] at h0
  have e : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) = 0 := h0 rfl
  simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) e

/-- A framed surface of a lasagna filling has an underlying surface. -/
theorem exists_ofFramed : ∀ T : Lasagna.Surface (𝓡 4) R4, ∃ S : OrientedSurface (𝓡 4) R4,
    S.carrier = T.carrier ∧ S.boundary = T.boundary ∧ S.frames = T.frames := fun T => by
  obtain ⟨S', _, _, _, _, _, oS, ι, ν, hs, hi, hd, -, -, -, hc, hb, hF, -⟩ :=
    T.exists_parametrization'
  exact ⟨⟨T.carrier, T.boundary, T.frames,
    ⟨S', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, oS, ι, hs, hi,
      hd, hc, hb, hF⟩⟩, rfl, rfl, rfl⟩

/-- The surface without points. -/
theorem exists_empty : ∃ S : OrientedSurface (𝓡 4) R4,
    S.carrier = ∅ ∧ S.boundary = ∅ ∧ S.frames = ∅ := by
  obtain ⟨S, h⟩ := exists_ofFramed Lasagna.Surface.empty
  exact ⟨S, h⟩

end FoamCat.OrientedSurface.Sanity

namespace Supplements.OrientedSurface

open scoped Manifold ContDiff
open FoamCat Set Module
open FoamCat.OrientedSurface.Sanity (R4)

/-- The orientation is continuous: on a connected surface in the plane `x₂ = x₃ = 0` the positive
bases are all positive or all negative in the plane. -/
theorem frames_of_isPreconnected : ∀ S : OrientedSurface (𝓡 4) R4, IsPreconnected S.carrier →
    (∀ x ∈ S.carrier, x 2 = 0 ∧ x 3 = 0) →
    (∀ x u v : R4, (⟨x, u⟩, ⟨x, v⟩) ∈ S.frames → 0 < u 0 * v 1 - u 1 * v 0) ∨
      ∀ x u v : R4, (⟨x, u⟩, ⟨x, v⟩) ∈ S.frames → u 0 * v 1 - u 1 * v 0 < 0 := by
  intro S hc hp
  obtain ⟨S', _, _, _, _, _, oS, ι, hs, hinj, hd, hcar, -, hF⟩ := S.exists_parametrization'
  let q : R4 →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.proj (0 : Fin 4)).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
      (EuclideanSpace.proj (1 : Fin 4)).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  have hq : ∀ x, q x 0 = x 0 ∧ q x 1 = x 1 := fun x => by simp [q]
  have hι : ∀ s, MDifferentiableAt (𝓡∂ 2) (𝓡 4) ι s := fun s => (hs.mdifferentiable (by simp)) s
  have hzero : ∀ l : R4 →L[ℝ] ℝ, (∀ s, l (ι s) = 0) →
      ∀ s v, l (mfderiv (𝓡∂ 2) (𝓡 4) ι s v) = 0 := by
    intro l hl s v
    have h := (l.hasFDerivAt.hasMFDerivAt (x := ι s)).comp s (hι s).hasMFDerivAt
    have h0 : l ∘ ι = fun _ => 0 := funext hl
    rw [h0] at h
    have h1 := h.mfderiv.symm.trans mfderiv_const
    exact congrArg (fun φ => φ v) h1
  have hdf : ∀ s, HasMFDerivAt (𝓡∂ 2) (𝓡 2) (q ∘ ι) s (q.comp (mfderiv (𝓡∂ 2) (𝓡 4) ι s)) :=
    fun s => (q.hasFDerivAt.hasMFDerivAt (x := ι s)).comp s (hι s).hasMFDerivAt
  have hbij : ∀ s, Function.Bijective (mfderiv (𝓡∂ 2) (𝓡 2) (q ∘ ι) s) := fun s => by
    have hi : Function.Injective (mfderiv (𝓡∂ 2) (𝓡 2) (q ∘ ι) s) := by
      rw [(hdf s).mfderiv]
      refine (injective_iff_map_eq_zero _).2 fun v hv => hd s ?_
      have h2 := hzero (EuclideanSpace.proj 2) (fun s => (hp _ (hcar ▸ mem_range_self s)).1) s v
      have h3 := hzero (EuclideanSpace.proj 3) (fun s => (hp _ (hcar ▸ mem_range_self s)).2) s v
      have hv' : q (mfderiv (𝓡∂ 2) (𝓡 4) ι s v) = 0 := hv
      have h0 := (hq (mfderiv (𝓡∂ 2) (𝓡 4) ι s v)).1
      have h1 := (hq (mfderiv (𝓡∂ 2) (𝓡 4) ι s v)).2
      rw [hv'] at h0 h1
      rw [map_zero]
      refine PiLp.ext (p := 2) (α := fun _ : Fin 4 => ℝ) fun i => ?_
      fin_cases i
      exacts [h0.symm, h1.symm, h2, h3]
    let D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (mfderiv (𝓡∂ 2) (𝓡 2) (q ∘ ι) s).toLinearMap
    exact ⟨hi, (LinearMap.injective_iff_surjective (f := D)).1 hi⟩
  have hconn : IsPreconnected (univ : Set S') := by
    rw [← (hs.continuous.isClosedEmbedding hinj).isInducing.isPreconnected_image, image_univ,
      ← hcar]
    exact hc
  let c : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have h2 : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  let o := Manifold.Orientation.ofModel (𝓡 2) (c.reindex (finCongr h2.symm)).orientation
  have hdet : ∀ w : Fin 2 → EuclideanSpace ℝ (Fin 2),
      c.det w = w 0 0 * w 1 1 - w 0 1 * w 1 0 := by
    intro w
    rw [Basis.det_apply, Matrix.det_fin_two]
    simp [c, Basis.toMatrix_apply]
    ring
  have hmem : ∀ x u v : R4, (⟨x, u⟩, ⟨x, v⟩) ∈ S.frames → ∃ s,
      (oS.PreservesAt o (q ∘ ι) s ↔ 0 < u 0 * v 1 - u 1 * v 0) ∧ u 0 * v 1 - u 1 * v 0 ≠ 0 := by
    intro x u v huv
    rw [hF] at huv
    obtain ⟨s, b₀, hb, e⟩ := huv
    obtain ⟨e0, e1⟩ := Prod.mk.inj e
    obtain ⟨rfl, hu⟩ := (Bundle.TotalSpace.mk.injEq _ _ _ _).mp e0
    have hu : u = mfderiv (𝓡∂ 2) (𝓡 4) ι s (b₀ 0) := eq_of_heq hu
    have hv : v = mfderiv (𝓡∂ 2) (𝓡 4) ι s (b₀ 1) :=
      eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp e1).2
    let b : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) := b₀
    have hb' : (b.reindex (finCongr h2.symm)).orientation = oS.toFun s := by
      rw [Basis.orientation_reindex]
      have hb₁ : b.orientation = _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2))
        (finCongr h2) (oS.toFun s) := hb
      rw [hb₁]
      exact (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2))
        (finCongr h2)).symm_apply_apply _
    have hcrit := Manifold.Orientation.preservesAt_ofModel_iff_det_pos (f := q ∘ ι) h2 h2 b hb' c
    let D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (mfderiv (𝓡∂ 2) (𝓡 2) (q ∘ ι) s).toLinearMap
    have hD0 : D (b 0) = q u := by
      rw [hu]
      exact congrArg (fun φ => φ (b₀ 0)) (hdf s).mfderiv
    have hD1 : D (b 1) = q v := by
      rw [hv]
      exact congrArg (fun φ => φ (b₀ 1)) (hdf s).mfderiv
    have hd' : c.det (fun i => D (b i)) = u 0 * v 1 - u 1 * v 0 := by
      rw [hdet, hD0, hD1, (hq u).1, (hq u).2, (hq v).1, (hq v).2]
    refine ⟨s, hd' ▸ hcrit, fun h0 => ?_⟩
    have hD : Function.Bijective D := hbij s
    rw [h0] at hd'
    have := (c.is_basis_iff_det (v := fun i => D (b i))).1
      ⟨b.linearIndependent.map' D (LinearMap.ker_eq_bot.2 hD.1), by
        rw [← Function.comp_def, Set.range_comp, ← LinearMap.map_span, b.span_eq,
          Submodule.map_top, LinearMap.range_eq_top.2 hD.2]⟩
    rw [hd'] at this
    exact not_isUnit_zero this
  by_cases h : ∃ s, oS.PreservesAt o (q ∘ ι) s
  · obtain ⟨s₀, h₀⟩ := h
    refine Or.inl fun x u v huv => ?_
    obtain ⟨s, hs', -⟩ := hmem x u v huv
    exact hs'.1 (h₀.of_isPreconnected hconn
      (fun s _ => ((q.contMDiff.comp hs).of_le (by simp)) s) (fun s _ => hbij s) (mem_univ _)
      (mem_univ _))
  · refine Or.inr fun x u v huv => ?_
    obtain ⟨s, hs', hne⟩ := hmem x u v huv
    exact lt_of_le_of_ne (not_lt.1 fun h' => h ⟨s, hs'.2 h'⟩) hne

end Supplements.OrientedSurface

end
