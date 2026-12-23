/-
Tests for balls, surfaces, lasagna diagrams and fillings.
-/
import Canon.Lasagna.Filling
import Canon.Lasagna.SkeinModule
import Canon.Lemmas.Lasagna.FlatDiscDiagram
import Canon.Lemmas.Lasagna.CapDiagram
import Canon.Lemmas.Lasagna.EmptyFilling
import Canon.Lemmas.Lasagna.HalfSpaceCap
import Canon.Models.LasagnaBall.Radial
import Canon.Models.LasagnaBall.Transfer
import Canon.Models.FurtherNotions.BareSkein
import Canon.Models.FurtherNotions.CoreCircle
import Canon.Models.RoundAnnulus
import Canon.Lemmas.Lasagna.UnitBall.BallCongr
import Canon.Lemmas.Lasagna.UnitBall.Radial
import Canon.Lemmas.Lasagna.UnitBall.Split
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.Manifold.PointsInto
import Canon.Lemmas.FurtherNotions.BoundaryTangent
import Canon.Lemmas.FurtherNotions.CrossingLink
import Canon.Lemmas.FurtherNotions.Lasagna.Reparametrisation
import Canon.Lemmas.Tangle.Higher.HalfSpaceFraming
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# Tests for lasagna fillings

* The flat unit disc with the field `e₂` is a surface, and a lasagna diagram without inner balls.
* Sign rule: the flat disc crosses the unit sphere along the great circle run anticlockwise only.
* A surface is compact and has no double point, one tangent plane at each point.
* A surface has one framing vector at a point, none of them zero, and no basis of it is positive
  in both orders.
* A cap of a 2-sphere over the round unknot is a filling of `ℝ⁴` with one ball.
* Sign rule at the boundary of the manifold, on the half-space, where a paraboloid is a filling
  with the anticlockwise circle of the boundary plane as boundary link.
* The boundary link is a framed link in the boundary: its framing is tangent to the boundary.
* The balls and the surface of a filling determine its input links, and the bare balls with the
  surface determine everything but the numbering and the parametrisations.
* Balls and a surface properly embedded outside them, the source's skein, which names no input
  links, are the same as the balls and the surface of a filling.
* Balls keep the orientation and lie in the interior; the balls of a filling are disjoint,
  its surface lies outside them and has its boundary in the links only.
* In the closed unit 4-ball fillings are the same as lasagna diagrams.
* The surface of a filling is properly embedded outside the balls.
* A skein has room for exactly the source's labels: the classes of its labellings are the image of
  the tensor product of the modules of its input links, and over all skeins they span.
* A filling with an input ball lives in a 4-dimensional manifold.
* A link with a filling is null-homologous in the manifold; the core circle in the boundary of
  `S¹ × B³` is not, and has no fillings.
* A map that carries balls, surface and links to others determines the diffeomorphisms of the
  spheres and the links of the image.  The inversion in the unit sphere does not carry the ball to
  itself, and a reflection does not as an oriented ball.
* A map that reverses the orientation of a surface at one of its points, or moves its framing
  there, does not carry the surface to itself.
* Inserting the empty diagram into a ball without surface deletes the ball.
* Inserting a diagram into one of several disjoint balls gives disjoint balls.
* Every link has an identity diagram, the product cylinder.
* The round annulus is a diagram with an inner ball: there the link of the inner sphere and that
  of the outer one both run anticlockwise, and the reversed inner link gives no diagram with the
  same surface.
* A diagram with surface is inserted into the ball of the round annulus, with orientation and
  framing.
* The orientation of a union is that of its parts.
-/

noncomputable section

namespace Lasagna

open scoped Manifold ContDiff
open Metric Module Knot.SphereTube FlatDisc
open Kirby.UnknotZeroTrace hiding disc

local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

section surface

variable (S : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4)))

/-- No framing vector is zero. -/
theorem surface_zero_notMem_normal :
    ∀ (S : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4))) (x : EuclideanSpace ℝ (Fin 4)),
      (⟨x, 0⟩ : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) ∉ S.normal := fun S x hx => by
  obtain ⟨S', _, _, _, _, _, oS, ι, ν, -, -, -, -, hp, hn, -, -, -, hN⟩ := S.exists_parametrization'
  rw [hN] at hx
  obtain ⟨s, hs⟩ := hx
  refine hn s 0 (hs.trans ?_)
  have e : ι s = x := (hp s).symm.trans (congrArg Bundle.TotalSpace.proj hs)
  subst e
  rw [map_zero]

/-- There is one framing vector at each point of a surface. -/
theorem surface_normal_injOn : ∀ S : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4)),
    Set.InjOn Bundle.TotalSpace.proj S.normal := fun S => by
  obtain ⟨S', _, _, _, _, _, oS, ι, ν, -, hinj, -, -, hp, -, -, -, -, hN⟩ :=
    S.exists_parametrization'
  rw [hN]
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ h
  rw [hp, hp] at h
  rw [hinj h]

/-- The framing is nowhere tangent: no vector of a positive basis is a framing vector. -/
theorem surface_frames_notMem_normal : ∀ S : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4)),
    ∀ p ∈ S.frames, p.1 ∉ S.normal := fun S => by
  obtain ⟨S', _, _, _, _, _, oS, ι, ν, -, hinj, -, -, hp, hn, -, -, hF, hN⟩ :=
    S.exists_parametrization'
  rw [hF, hN]
  rintro p ⟨s, b, -, rfl⟩ ⟨t, ht⟩
  obtain rfl : t = s := hinj ((hp t).symm.trans (congrArg Bundle.TotalSpace.proj ht))
  exact hn t (b 0) ht

/-- A positive basis is not positive in the other order. -/
theorem surface_swap_notMem_frames : ∀ S : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4)),
    ∀ p ∈ S.frames, p.swap ∉ S.frames := fun S => by
  obtain ⟨S', _, _, _, _, _, oS, ι, ν, -, hinj, hd, -, -, -, -, -, hF, -⟩ :=
    S.exists_parametrization'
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

/-- A surface is compact, so closed. -/
theorem surface_carrier_isCompact_isClosed : ∀ S : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4)),
    IsCompact S.carrier ∧ IsClosed S.carrier := fun S => by
  obtain ⟨S', _, _, _, _, _, oS, ι, ν, hc, -, -, -, -, -, hC, -, -, -⟩ := S.exists_parametrization'
  have h : IsCompact S.carrier := hC ▸ isCompact_range hc.continuous
  exact ⟨h, h.isClosed⟩

/-- A surface has no double point: all positive bases at one point span one plane. -/
theorem surface_frames_span_eq : ∀ S : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4)),
    ∀ p ∈ S.frames, ∀ q ∈ S.frames, p.1.proj = q.1.proj →
      Submodule.span ℝ {(show EuclideanSpace ℝ (Fin 4) from p.1.2), p.2.2} =
        Submodule.span ℝ {(show EuclideanSpace ℝ (Fin 4) from q.1.2), q.2.2} := fun S => by
  obtain ⟨S', _, _, _, _, _, oS, ι, ν, -, hinj, -, -, -, -, -, -, hF, -⟩ :=
    S.exists_parametrization'
  rw [hF]
  rintro p ⟨s, b, -, rfl⟩ q ⟨t, c, -, rfl⟩ h
  obtain rfl : s = t := hinj h
  have key : ∀ d : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s),
      Submodule.span ℝ {mfderiv (𝓡∂ 2) (𝓡 4) ι s (d 0), mfderiv (𝓡∂ 2) (𝓡 4) ι s (d 1)} =
        LinearMap.range (mfderiv (𝓡∂ 2) (𝓡 4) ι s).toLinearMap := fun d => by
    rw [LinearMap.range_eq_map, ← d.span_eq, Submodule.map_span, ← Set.range_comp]
    congr 1
    ext x
    simp [Fin.exists_fin_two, eq_comm]
  exact (key b).trans (key c).symm

end surface

/-- A surface with the bases of the flat disc crosses the unit sphere only along curves that run
anticlockwise. -/
theorem crosses_standard_pos : ∀ (S : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4))) (T : SphereLink),
    S.frames = discFrames → S.Crosses Ball.standard T → ∀ v ∈ T.tangents,
    0 < (v.proj : EuclideanSpace ℝ (Fin 4)) 0 *
        (show EuclideanSpace ℝ (Fin 4) from
          (tangentMap (𝓡 3) (𝓡 4) Ball.standard.sphereMap v).2) 1 -
      (v.proj : EuclideanSpace ℝ (Fin 4)) 1 *
        (show EuclideanSpace ℝ (Fin 4) from
          (tangentMap (𝓡 3) (𝓡 4) Ball.standard.sphereMap v).2) 0 := fun S T hS hT v hv => by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨a, ha, hm⟩ := hT.2.1 v hv
  rw [hS] at hm
  obtain ⟨x, u, w, hx, hd, e⟩ := hm
  simp only [Prod.mk.injEq] at e
  obtain ⟨e0, e1⟩ := e
  have hp : (v.proj : EuclideanSpace ℝ (Fin 4)) = plane x := congrArg Bundle.TotalSpace.proj e0
  have hau : a = plane u := by
    have h := eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp e0).2
    rw [show Ball.standard.toFun = id from rfl, mfderiv_id] at h
    exact h
  have horth : inner ℝ (v.proj : EuclideanSpace ℝ (Fin 4))
      (tangentMap (𝓡 3) (𝓡 4) Ball.standard.sphereMap v).2 = 0 := by
    have h := range_mvfderiv_subtypeVal (n := 3) v.proj
    have hmem : (tangentMap (𝓡 3) (𝓡 4) Ball.standard.sphereMap v).2 ∈
        (ℝ ∙ (v.proj : EuclideanSpace ℝ (Fin 4)))ᗮ := h ▸ ⟨v.2, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 hmem
  have he : (tangentMap (𝓡 3) (𝓡 4) Ball.standard.sphereMap v).2 = plane w :=
    eq_of_heq (Bundle.TotalSpace.ext_iff.1 e1).2
  have hn : ‖(v.proj : EuclideanSpace ℝ (Fin 4))‖ = 1 := mem_sphere_zero_iff_norm.1 v.proj.2
  rw [he, hp] at horth ⊢
  rw [hp, hau] at ha
  rw [hp, norm_plane, EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hn
  simp only [plane_apply, PiLp.inner_apply, Fin.sum_univ_four] at ha horth ⊢
  simp at ha horth ⊢
  simp [Fin.sum_univ_two] at hn
  by_contra hneg
  rw [not_lt] at hneg
  have key : (u 0 * x 0 + u 1 * x 1) * (x 0 * w 1 - x 1 * w 0) = u 0 * w 1 - u 1 * w 0 := by
    linear_combination (u 1 * x 0 - u 0 * x 1) * (by linarith [horth] :
      x 0 * w 0 + x 1 * w 1 = 0) + (u 0 * w 1 - u 1 * w 0) * hn
  nlinarith [key, hd, ha, hneg]

/-- **Example.**  The flat unit disc of the plane `x₂ = x₃ = 0`, with the orientation of the plane
and the constant field `e₂`, is a surface.  Its boundary is the unit circle. -/
theorem exists_surface_flatDisc :
    ∃ S : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4)),
      S.carrier = {x | x 0 ^ 2 + x 1 ^ 2 ≤ 1 ∧ x 2 = 0 ∧ x 3 = 0} ∧
      S.boundary = {x | x 0 ^ 2 + x 1 ^ 2 = 1 ∧ x 2 = 0 ∧ x 3 = 0} ∧
      S.normal = {v | v.proj ∈ S.carrier ∧ v.2 = EuclideanSpace.single (2 : Fin 4) (1 : ℝ)} ∧
      ∀ x ∈ S.carrier,
        ((⟨x, EuclideanSpace.single (0 : Fin 4) (1 : ℝ)⟩,
          ⟨x, EuclideanSpace.single (1 : Fin 4) (1 : ℝ)⟩) :
          TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ×
            TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) ∈ S.frames := by
  have hdisc : ∀ x : EuclideanSpace ℝ (Fin 4), x 2 = 0 ∧ x 3 = 0 → plane !₂[x 0, x 1] = x := by
    rintro x ⟨h2, h3⟩
    ext i
    fin_cases i <;> simp [plane_apply, h2, h3]
  have hnorm : ∀ u : EuclideanSpace ℝ (Fin 2), u 0 ^ 2 + u 1 ^ 2 = ‖u‖ ^ 2 := fun u => by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hle : ∀ u : EuclideanSpace ℝ (Fin 2), u 0 ^ 2 + u 1 ^ 2 ≤ 1 ↔ ‖u‖ ≤ 1 := fun u => by
    rw [hnorm, sq_le_one_iff₀ (norm_nonneg u)]
  have hcarrier : Set.range disc =
      {x : EuclideanSpace ℝ (Fin 4) | x 0 ^ 2 + x 1 ^ 2 ≤ 1 ∧ x 2 = 0 ∧ x 3 = 0} := by
    ext x
    constructor
    · rintro ⟨s, rfl⟩
      simpa [disc, plane_apply] using (hle s.val).2 s.norm_val_le
    · rintro ⟨h, hx⟩
      have h' : ‖(!₂[x 0, x 1] : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 := (hle _).1 (by simpa using h)
      exact ⟨Disc.mk _ h', (congrArg plane (Disc.val_mk _ h')).trans (hdisc x hx)⟩
  refine ⟨{
    carrier := Set.range disc
    boundary := disc '' (𝓡∂ 2).boundary Disc
    frames := discFrames
    normal := Set.range discField
    exists_parametrization' := ⟨Disc, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, Disc.orientation, disc, discField, contMDiff_disc, disc_injective,
      mfderiv_disc_injective, contMDiff_discField, fun _ => rfl, discField_ne, rfl, rfl,
      frames_eq.symm, rfl⟩ }, hcarrier, ?_, ?_, fun x hx => ?_⟩
  · ext x
    constructor
    · rintro ⟨s, hs, rfl⟩
      have h := hnorm s.val
      rw [(Disc.norm_val_eq_one_iff s).2 hs, one_pow] at h
      simpa [disc, plane_apply] using h
    · rintro ⟨h, hx⟩
      have h1 : ‖(!₂[x 0, x 1] : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
        (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1
          ((hnorm _).symm.trans (by simpa using h))
      exact ⟨Disc.mk _ h1.le, (Disc.norm_val_eq_one_iff _).1 (by rw [Disc.val_mk, h1]),
        (congrArg plane (Disc.val_mk _ h1.le)).trans (hdisc x hx)⟩
  · ext ⟨x, v⟩
    constructor
    · rintro ⟨s, hs⟩
      obtain rfl : disc s = x := congrArg Bundle.TotalSpace.proj hs
      exact ⟨⟨s, rfl⟩, (eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp hs).2).symm⟩
    · rintro ⟨⟨s, rfl⟩, rfl⟩
      exact ⟨s, rfl⟩
  · obtain ⟨s, rfl⟩ := hx
    refine ⟨s.val, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, s.norm_val_le, by simp, ?_⟩
    have e : ∀ i : Fin 2, plane (EuclideanSpace.single i 1) =
        EuclideanSpace.single (Fin.castLE (by omega) i : Fin 4) (1 : ℝ) := fun i => by
      ext j
      fin_cases i <;> fin_cases j <;> simp [plane_apply]
    rw [e 0, e 1]
    rfl

/-- **Example.**  The flat disc of the great circle, framed by `e₂`, is a lasagna diagram without
inner balls; its output link is the great circle, run anticlockwise and framed by `e₂`. -/
theorem exists_diagram_greatCircle :
    ∃ (T : SphereLink) (D : Diagram (Fin.elim0 : Fin 0 → SphereLink) T),
      T.carrier = greatCircle.carrier ∧ D.surface.frames = discFrames ∧
      D.surface.carrier = Set.range disc :=
  FlatDisc.exists_diagram

/-- The points of the output link lie on the surface. -/
theorem diagram_carrier_subset {ι : Type} [Finite ι] {L : ι → SphereLink} {T : SphereLink}
    (D : Diagram L T) : Ball.standard.sphereMap '' T.carrier ⊆ D.surface.carrier :=
  fun _ hx => (D.crosses_standard'.1.symm.subset hx).1

/-- **Non-example.**  A diagram whose output link has points has a surface with points. -/
theorem not_diagram_surface_eq_empty {ι : Type} [Finite ι] {L : ι → SphereLink} {T : SphereLink}
    (D : Diagram L T) (h : T.carrier.Nonempty) : D.surface ≠ Surface.empty := fun e => by
  obtain ⟨x, hx⟩ := h
  have hm := diagram_carrier_subset D ⟨x, hx, rfl⟩
  rw [e] at hm
  exact hm.elim

/-- The affine ball about `c` of radius `r` is the closed ball. -/
theorem affine_image (c : EuclideanSpace ℝ (Fin 4)) (r : ℝ) (hr : 0 < r) :
    (Ball.affine c r hr).image = closedBall c r := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_closedBall, dist_eq_norm]
    simp only [Ball.affine, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 hp)
  · intro hx
    refine ⟨r⁻¹ • (x - c), ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr,
        ← dist_eq_norm]
      exact inv_mul_le_one_of_le₀ (mem_closedBall.1 hx) hr.le
    · simp [Ball.affine, smul_smul, mul_inv_cancel₀ hr.ne']

/-- **Non-example.**  A reflection is no ball: balls keep the orientation. -/
theorem ball_toFun_ne_reflection :
    ∀ φ : Ball (Manifold.Orientation.euclidean 4),
      φ.toFun ≠ (fun p => (ℝ ∙ EuclideanSpace.single (0 : Fin 4) (1 : ℝ))ᗮ.reflection p) :=
  fun φ e => by
  obtain ⟨U, -, hU, -, -, hpres, -⟩ := φ.exists_open'
  obtain ⟨A, hA, hAo⟩ := hpres 0 (hU (mem_closedBall_self zero_le_one))
  set R := (ℝ ∙ EuclideanSpace.single (0 : Fin 4) (1 : ℝ))ᗮ.reflection with hR
  have hd : ∀ w : EuclideanSpace ℝ (Fin 4),
      mfderiv (𝓡 4) (𝓡 4) φ.toFun 0 w = R w := fun w => by
    rw [e, mfderiv_eq_fderiv]
    exact congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) => L w)
      (R.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)).fderiv
  let A' : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) := A
  have hdet : LinearMap.det (A' : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) = -1 :=
    by
    have : (A' : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
        (R.toLinearEquiv : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) :=
      LinearMap.ext fun w => (hA w).trans (hd w)
    rw [this, hR, Submodule.det_reflection, Submodule.orthogonal_orthogonal,
      finrank_span_singleton (by simp)]
    norm_num
  have hneg := (_root_.Orientation.map_eq_iff_det_pos _ A' (Fintype.card_fin _)).1
    ((_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 4))
      (finCongr A.finrank_eq)).injective (hAo.trans (by
        simp [Manifold.Orientation.euclidean, Manifold.Orientation.ofModel]
        rfl)))
  rw [hdet] at hneg
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] {o : Manifold.Orientation I W}

omit [T2Space W] in
/-- Balls lie in the interior. -/
theorem ball_image_subset_interior (φ : Ball o) : φ.image ⊆ I.interior W := by
  obtain ⟨U, -, hU, -, -, -, hint⟩ := φ.exists_open'
  rintro _ ⟨p, hp, rfl⟩
  exact hint p (hU hp)

/-- **The sources' dimension.**  A manifold in which some filling has an input ball is
4-dimensional. -/
theorem filling_finrank_eq_four {ι : Type} [Finite ι] [Nonempty ι] {L : ι → SphereLink}
    {bd : OrientedFramedLink I W} (F : Filling o bd L) : finrank ℝ E = 4 := by
  obtain ⟨U, -, hU, -, -, hp, -⟩ := (F.ball (Classical.arbitrary ι)).exists_open'
  obtain ⟨e, -, -⟩ := hp 0 (hU (mem_closedBall_self zero_le_one))
  exact e.finrank_eq.symm.trans finrank_euclideanSpace_fin

/-- The surface of a filling with empty boundary link avoids the boundary. -/
theorem filling_carrier_disjoint_boundary {ι : Type} [Finite ι] {L : ι → SphereLink}
    (F : Filling o (OrientedFramedLink.empty I W) L) :
    Disjoint F.surface.carrier (I.boundary W) := by
  rw [Set.disjoint_iff_inter_eq_empty, F.inter_boundary', OrientedFramedLink.carrier_empty]

/-- Sign rule on the boundary of `W`: where the positive bases of the surface turn negatively
from the inward normal to the angle in the plane `(x₁, x₂)`, the boundary link runs
anticlockwise, the outward normal being first. -/
theorem filling_boundary_pos : ∀ [T2Space (EuclideanHalfSpace 4)]
    (o : Manifold.Orientation (𝓡∂ 4) (EuclideanHalfSpace 4))
    (bd : OrientedFramedLink (𝓡∂ 4) (EuclideanHalfSpace 4))
    (F : Filling o bd (Fin.elim0 : Fin 0 → SphereLink)),
    (∀ p ∈ F.surface.frames, p.1.proj.1 0 = 0 →
      (show EuclideanSpace ℝ (Fin 4) from p.1.2) 0 *
          (p.1.proj.1 1 * (show EuclideanSpace ℝ (Fin 4) from p.2.2) 2 -
            p.1.proj.1 2 * (show EuclideanSpace ℝ (Fin 4) from p.2.2) 1) -
        (show EuclideanSpace ℝ (Fin 4) from p.2.2) 0 *
          (p.1.proj.1 1 * (show EuclideanSpace ℝ (Fin 4) from p.1.2) 2 -
            p.1.proj.1 2 * (show EuclideanSpace ℝ (Fin 4) from p.1.2) 1) < 0) →
    ∀ v ∈ bd.tangents, v.proj.1 0 = 0 → (show EuclideanSpace ℝ (Fin 4) from v.2) 0 = 0 →
      0 < v.proj.1 1 * (show EuclideanSpace ℝ (Fin 4) from v.2) 2 -
        v.proj.1 2 * (show EuclideanSpace ℝ (Fin 4) from v.2) 1 := by
  intro _ o bd F hf v hv hp hv0
  obtain ⟨a, ha, hm⟩ := F.crosses_boundary' v hv
  have hneg : a 0 < 0 := by
    obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 ha)
    have hmem : -a - EuclideanSpace.single (0 : Fin 4) (δ / 2) ∈ Metric.ball (-a) δ := by
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, PiLp.norm_single,
        Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ
    have h := HigherTangle.apply_zero_nonneg_of_mem_posTangentConeAt hp (hb hmem)
    simp at h
    linarith
  have h := hf _ hm hp
  simp only [hv0, zero_mul, sub_zero] at h
  by_contra hle
  rw [not_lt] at hle
  have := mul_nonneg_of_nonpos_of_nonpos hneg.le hle
  exact absurd h (not_lt.2 this)

/-- The framing of the boundary link stays in the boundary plane: no vector of it has a component
across the plane. -/
theorem filling_boundary_framing : ∀ [T2Space (EuclideanHalfSpace 4)]
    (o : Manifold.Orientation (𝓡∂ 4) (EuclideanHalfSpace 4))
    (bd : OrientedFramedLink (𝓡∂ 4) (EuclideanHalfSpace 4)),
    Filling o bd (Fin.elim0 : Fin 0 → SphereLink) →
    ∀ v ∈ bd.framing, v.proj.1 0 = 0 → (show EuclideanSpace ℝ (Fin 4) from v.2) 0 = 0 :=
  fun _ _ F v hv hp => (Manifold.mem_boundaryTangentSpace_iff
    (HalfSpaceCap.boundary_eq.symm.subset hp) v.2).1 (F.framing_boundary' hv).2

/-- The boundary link is a framed link in the boundary of `W`: the directions of the link and the
vectors of its framing belong to the part of the tangent bundle that is tangent to the boundary. -/
theorem filling_boundary_tangent {ι : Type} [Finite ι] {L : ι → SphereLink}
    {bd : OrientedFramedLink I W} (F : Filling o bd L) :
    bd.tangents ∪ bd.framing ⊆ (Manifold.tangentBundleWithBoundary I W).2 0 := by
  obtain ⟨n, K, ν, -, -, hν, -, hT, hF⟩ := bd.exists_parametrization'
  have hK : ∀ i t, K i t ∈ I.boundary W := fun i t => by
    have h : K i t ∈ bd.carrier := by
      rw [OrientedFramedLink.carrier, hT]
      exact ⟨_, ⟨i, t, 1, one_pos, rfl⟩, rfl⟩
    exact (F.inter_boundary'.symm.subset h).2
  rintro v (hv | hv)
  · rw [hT] at hv
    obtain ⟨i, t, a, -, rfl⟩ := hv
    have h := FurtherNotions.BoundaryTangent.mfderiv_mem_of_boundaryless (I := 𝓘(ℝ, ℝ)) (x := t)
      Filter.univ_mem (K.contMDiff i).contMDiffOn (fun s _ => hK i s) (1 : ℝ)
    exact ⟨hK i t, Submodule.smul_mem _ a h⟩
  · have h := (F.framing_boundary' hv).2
    rw [hF] at hv
    obtain ⟨i, t, rfl⟩ := hv
    refine ⟨?_, h⟩
    show (ν i t).proj ∈ _
    exact hν i t ▸ hK i t

/-- The input links are no further data: the balls and the surface determine them, with their
orientations and framings. -/
theorem filling_links_eq {ι : Type} [Finite ι] {L L' : ι → SphereLink}
    {bd : OrientedFramedLink I W} (F : Filling o bd L) (F' : Filling o bd L')
    (hb : F'.ball = F.ball) (hS : F'.surface = F.surface) : L' = L :=
  funext fun i => FurtherNotions.CrossingLink.eq_of_crosses (hb ▸ hS ▸ F'.crosses' i) (F.crosses' i)

/-- **Bare balls.**  The source's skein is a surface outside balls that have neither numbers nor
parametrisations.  Nothing is added by these: two fillings with the same surface and the same balls
are carried to one another by the identity of `W`, a bijection of the numbers and diffeomorphisms of
`S³` that take each input link to the corresponding one. -/
theorem exists_isCarriedTo_of_bareBalls_eq {ι ι' : Type} [Finite ι] [Finite ι']
    {L : ι → SphereLink} {L' : ι' → SphereLink} {bd : OrientedFramedLink I W}
    (F : Filling o bd L) (F' : Filling o bd L') (hS : F'.surface = F.surface)
    (hB : (Set.range fun j => (F'.ball j).image) = Set.range fun i => (F.ball i).image) :
    ∃ e g, IsCarriedTo id e g F.ball L F.surface F'.ball L' F'.surface :=
  FurtherNotions.LasagnaBalls.exists_isCarriedTo_id F F' hS hB

/-- **Bare skeins.**  The source names balls and a surface only, properly embedded outside the
interiors of the balls.  Balls and a surface are such a skein exactly when they are those of a
filling, and then the input links are unique: nothing is added to the skein, and none is left
out. -/
theorem isBareSkein_iff_existsUnique_filling {ι : Type} [Finite ι] (b : ι → Ball o)
    (S : Surface I W) (bd : OrientedFramedLink I W) :
    FurtherNotions.LasagnaBalls.IsBareSkein b S bd ↔
      ∃! L : ι → SphereLink, ∃ F : Filling o bd L, F.ball = b ∧ F.surface = S :=
  FurtherNotions.LasagnaBalls.isBareSkein_iff

/-- **Lasagna diagrams.**  In the closed unit 4-ball, with a link in its boundary, fillings are the
same as lasagna diagrams with this output link: the inclusion into `ℝ⁴` carries every filling to
such a diagram with the same input links, and every such diagram comes from a filling. -/
theorem filling_unitBall_diagram {W : Type} [TopologicalSpace W] [T2Space W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
    {o : Manifold.Orientation (𝓡∂ 4) W} {j : W → EuclideanSpace ℝ (Fin 4)} (hj : IsUnitBall o j)
    {bd : OrientedFramedLink (𝓡∂ 4) W}
    {K : OrientedFramedLink (𝓡 4) (EuclideanSpace ℝ (Fin 4))} {T : SphereLink}
    (hbd : bd.IsMappedTo j K)
    (hT : T.IsMappedTo (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (x : EuclideanSpace ℝ (Fin 4))) K)
    {ι : Type} [Finite ι] (L : ι → SphereLink) :
    (∀ F : Filling o bd L, ∃ D : Diagram L T, IsImageUnder j F.ball F.surface D.ball D.surface) ∧
      ∀ D : Diagram L T, ∃ F : Filling o bd L, IsImageUnder j F.ball F.surface D.ball D.surface :=
  ⟨hj.exists_diagram hbd hT, hj.exists_filling hbd hT⟩

section halfSpace

local instance : T2Space (EuclideanHalfSpace 4) := HalfSpaceCap.t2Space

open HalfSpaceCap in
/-- **Example.**  A paraboloid in the half-space, framed by `e₃`, is a filling whose boundary link
is the unit circle of the boundary plane, run anticlockwise as seen in the plane `(x₁, x₂)` over
which the paraboloid is positively oriented. -/
theorem exists_filling_boundary_link
    (o : Manifold.Orientation (𝓡∂ 4) (EuclideanHalfSpace 4)) :
    ∃ (bd : OrientedFramedLink (𝓡∂ 4) (EuclideanHalfSpace 4))
      (F : Filling o bd (Fin.elim0 : Fin 0 → SphereLink)),
      bd.carrier.Nonempty ∧
      (∀ v ∈ bd.tangents, 0 < v.proj.1 1 * (show EuclideanSpace ℝ (Fin 4) from v.2) 2 -
        v.proj.1 2 * (show EuclideanSpace ℝ (Fin 4) from v.2) 1) ∧
      ∀ p ∈ F.surface.frames,
        0 < (show EuclideanSpace ℝ (Fin 4) from p.1.2) 1 *
            (show EuclideanSpace ℝ (Fin 4) from p.2.2) 2 -
          (show EuclideanSpace ℝ (Fin 4) from p.1.2) 2 *
            (show EuclideanSpace ℝ (Fin 4) from p.2.2) 1 := by
  let S : Surface (𝓡∂ 4) (EuclideanHalfSpace 4) :=
    { carrier := Set.range cap
      boundary := cap '' (𝓡∂ 2).boundary Disc
      frames := _
      normal := Set.range fun s => (⟨cap s, up⟩ : TangentBundle (𝓡∂ 4) (EuclideanHalfSpace 4))
      exists_parametrization' := ⟨Disc, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, Disc.orientation, cap,
        fun s => ⟨cap s, up⟩, contMDiff_half contMDiff_coe_cap, cap_injective,
        mfderiv_cap_injective, contMDiff_field contMDiff_coe_cap, fun _ => rfl,
        up_ne_mfderiv_cap, rfl, rfl, rfl, rfl⟩ }
  let bd : OrientedFramedLink (𝓡∂ 4) (EuclideanHalfSpace 4) :=
    { tangents := {v | ∃ (i : Fin 1) (t : ℝ), ∃ a : ℝ, 0 < a ∧
        v = ⟨link i t, a • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 4) (link i) t (1 : ℝ)⟩}
      framing := {v | ∃ (_ : Fin 1) (t : ℝ), v = ⟨circle t, up⟩}
      exists_parametrization' := ⟨1, link, fun _ t => ⟨circle t, up⟩,
        fun _ => contMDiff_field contMDiff_coe_circle,
        fun _ t => by
          show (⟨circle (t + 2 * Real.pi), up⟩ :
            TangentBundle (𝓡∂ 4) (EuclideanHalfSpace 4)) = _
          rw [show circle (t + 2 * Real.pi) = circle t from Subtype.ext (by simp [circle])],
        fun _ _ => rfl,
        fun i t c h => by
          have h2 : up = c • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 4) circle t (1 : ℝ) :=
            eq_of_heq (Bundle.TotalSpace.ext_iff.1 h).2
          rw [mfderiv_circle] at h2
          have h3 : up = c • (-Real.sin t • EuclideanSpace.single (1 : Fin 4) (1 : ℝ) +
              Real.cos t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ) :
                EuclideanSpace ℝ (Fin 4)) := h2
          simpa [up] using congrArg (fun y : EuclideanSpace ℝ (Fin 4) => y 3) h3,
        rfl, rfl⟩ }
  have hbd : bd.carrier = Set.range circle := by
    ext x
    exact ⟨fun ⟨_, ⟨i, t, a, _, rfl⟩, e⟩ => ⟨t, e⟩,
      fun ⟨t, e⟩ => ⟨_, ⟨0, t, 1, one_pos, rfl⟩, e⟩⟩
  let F : Filling o bd (Fin.elim0 : Fin 0 → SphereLink) :=
    { ball := fun i => i.elim0
      surface := S
      disjoint' := fun i => i.elim0
      inter_image' := fun i => i.elim0
      crosses' := fun i => i.elim0
      inter_boundary' := by rw [boundary_eq, hbd]; exact cap_boundary.2
      crosses_boundary' := by
        rintro _ ⟨i, t, a, ha, rfl⟩
        have hn : ‖(!₂[Real.cos t, Real.sin t] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
          simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]
        obtain ⟨s, b, hb, hs, h0, h1⟩ := frames_mem
          (u := !₂[Real.cos t, Real.sin t]) (w := a • !₂[-Real.sin t, Real.cos t]) hn.le (by
            simp
            nlinarith [Real.cos_sq_add_sin_sq t])
        refine ⟨fderiv ℝ capFun !₂[Real.cos t, Real.sin t] !₂[Real.cos t, Real.sin t],
          mem_interior_cone ?_, s, b, hb, ?_⟩
        · rw [PiLp.neg_apply, (fderiv_capFun _ _).1]
          simp
          nlinarith [Real.cos_sq_add_sin_sq t]
        · have e : cap s = circle t := by
            refine Subtype.ext ?_
            show capFun s.val = _
            rw [hs]
            simp [capFun, circle, Real.cos_sq_add_sin_sq]
          refine Prod.ext (Bundle.TotalSpace.ext e.symm (heq_of_eq h0.symm))
            (Bundle.TotalSpace.ext e.symm (heq_of_eq ?_))
          refine Eq.trans ?_ h1.symm
          show a • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 4) circle t (1 : ℝ) = _
          rw [mfderiv_circle, map_smul]
          refine congrArg (fun y : EuclideanSpace ℝ (Fin 4) => a • y) ?_
          obtain ⟨d0, d1, d2, d3⟩ := fderiv_capFun !₂[Real.cos t, Real.sin t]
            !₂[-Real.sin t, Real.cos t]
          refine PiLp.ext fun i => ?_
          fin_cases i
          · refine Eq.trans ?_ d0.symm
            simp
            ring
          · exact Eq.trans (by simp) d1.symm
          · exact Eq.trans (by simp) d2.symm
          · exact Eq.trans (by simp) d3.symm
      framing_boundary' := by
        rintro _ ⟨i, t, rfl⟩
        obtain ⟨s, -, hs⟩ := cap_boundary.1.ge ⟨t, rfl⟩
        exact ⟨⟨s, congrArg (fun y => (⟨y, up⟩ : TangentBundle (𝓡∂ 4) (EuclideanHalfSpace 4))) hs⟩,
          (Manifold.mem_boundaryTangentSpace_iff (boundary_eq.symm.subset (by simp [circle])) up).2
            (by simp [up])⟩
      boundary_eq' := by
        rw [hbd, Set.iUnion_of_empty, Set.union_empty]
        exact cap_boundary.1 }
  refine ⟨bd, F, hbd ▸ Set.range_nonempty circle, ?_, ?_⟩
  · rintro _ ⟨i, t, a, ha, rfl⟩
    have e : a • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 4) circle t (1 : ℝ) =
        (a • (-Real.sin t • EuclideanSpace.single (1 : Fin 4) (1 : ℝ) +
          Real.cos t • EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) : EuclideanSpace ℝ (Fin 4)) := by
      rw [mfderiv_circle]
      rfl
    show 0 < (circle t).1 1 * (show EuclideanSpace ℝ (Fin 4) from
      a • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 4) circle t (1 : ℝ)) 2 - (circle t).1 2 *
        (show EuclideanSpace ℝ (Fin 4) from a • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 4) circle t (1 : ℝ)) 1
    rw [e]
    simp [circle]
    nlinarith [Real.cos_sq_add_sin_sq t]
  · rintro _ ⟨s, b, hb, rfl⟩
    have hd := frames_det s b hb
    obtain ⟨-, A1, A2, -⟩ := fderiv_capFun s.val
      (mvfderiv (𝓡∂ 2) (Disc.val : Disc → EuclideanSpace ℝ (Fin 2)) s (b 0))
    obtain ⟨-, B1, B2, -⟩ := fderiv_capFun s.val
      (mvfderiv (𝓡∂ 2) (Disc.val : Disc → EuclideanSpace ℝ (Fin 2)) s (b 1))
    show 0 < (show EuclideanSpace ℝ (Fin 4) from mfderiv (𝓡∂ 2) (𝓡∂ 4) cap s (b 0)) 1 *
        (show EuclideanSpace ℝ (Fin 4) from mfderiv (𝓡∂ 2) (𝓡∂ 4) cap s (b 1)) 2 -
      (show EuclideanSpace ℝ (Fin 4) from mfderiv (𝓡∂ 2) (𝓡∂ 4) cap s (b 0)) 2 *
        (show EuclideanSpace ℝ (Fin 4) from mfderiv (𝓡∂ 2) (𝓡∂ 4) cap s (b 1)) 1
    rw [mfderiv_cap, mfderiv_cap]
    simp only [A1, A2, B1, B2]
    exact hd

end halfSpace

/-- **Example.**  Two far apart balls of `ℝ⁴` without surface form a filling, and renaming
exchanges them. -/
theorem exists_filling_two_balls :
    ∃ F : Filling (Manifold.Orientation.euclidean 4)
        (OrientedFramedLink.empty (𝓡 4) (EuclideanSpace ℝ (Fin 4)))
        (fun _ : Fin 2 => SphereLink.empty),
      (F.ball 0).image = closedBall 0 1 ∧
      (F.reindex (Equiv.swap (0 : Fin 2) 1)).ball 1 = F.ball 0 := by
  let c : Fin 2 → EuclideanSpace ℝ (Fin 4) := ![0, EuclideanSpace.single 0 3]
  refine ⟨Filling.balls (fun i => Ball.affine (c i) 1 one_pos) fun i j hij => ?_,
    affine_image 0 1 one_pos, by simp [Filling.reindex]⟩
  change Disjoint (Ball.affine (c i) 1 one_pos).image (Ball.affine (c j) 1 one_pos).image
  rw [affine_image, affine_image]
  refine closedBall_disjoint_closedBall ?_
  fin_cases i <;> fin_cases j <;> simp [c, dist_eq_norm] at hij ⊢ <;> norm_num

/-- A diagram whose output link is empty is a filling of `ℝ⁴`. -/
theorem exists_filling_of_diagram_empty {ι : Type} [Finite ι] {L : ι → SphereLink}
    (D : Diagram L (OrientedFramedLink.empty (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :
    ∃ F : Filling (Manifold.Orientation.euclidean 4)
        (OrientedFramedLink.empty (𝓡 4) (EuclideanSpace ℝ (Fin 4))) L,
      F.ball = D.ball ∧ F.surface = D.surface :=
  ⟨{ ball := D.ball
     surface := D.surface
     disjoint' := D.disjoint'
     inter_image' := D.inter_image'
     crosses' := D.crosses'
     inter_boundary' := by
       rw [show (𝓡 4).boundary (EuclideanSpace ℝ (Fin 4)) = ∅ from
         ModelWithCorners.Boundaryless.boundary_eq_empty, Set.inter_empty,
         OrientedFramedLink.carrier_empty]
     crosses_boundary' := fun v hv => hv.elim
     framing_boundary' := Set.empty_subset _
     boundary_eq' := by
       rw [D.boundary_eq', OrientedFramedLink.carrier_empty, OrientedFramedLink.carrier_empty,
         Set.image_empty] }, rfl, rfl⟩

/-- **Example.**  A cap of a 2-sphere over the round unknot, with the ball that it stands on, is
a filling of `ℝ⁴` by a surface with boundary in one input link. -/
theorem exists_filling_cap :
    ∃ F : Filling (Manifold.Orientation.euclidean 4)
        (OrientedFramedLink.empty (𝓡 4) (EuclideanSpace ℝ (Fin 4))) (fun _ : Unit => roundUnknot),
      F.surface.carrier.Nonempty ∧ F.surface.boundary.Nonempty := by
  obtain ⟨E, -, hm⟩ := CapDiagram.exists_cap
  obtain ⟨F, hb, hS⟩ := exists_filling_of_diagram_empty E
  refine ⟨F, ⟨_, hS.symm ▸ hm⟩, ?_⟩
  rw [F.boundary_eq', OrientedFramedLink.carrier_empty, Set.empty_union]
  refine ⟨_, Set.mem_iUnion.2 ⟨(), Knot.SphereTube.greatCircle 0 0, ?_, rfl⟩⟩
  exact ⟨_, ⟨0, 1, one_pos, rfl⟩, rfl⟩

/-- **Non-example.**  No filling uses one ball twice. -/
theorem filling_ball_injective {ι : Type} [Finite ι] {L : ι → SphereLink}
    {bd : OrientedFramedLink I W} (F : Filling o bd L) : Function.Injective F.ball :=
  fun i j h => by
  by_contra hij
  have hd := F.disjoint' hij
  change Disjoint (F.ball i).image (F.ball j).image at hd
  rw [← h] at hd
  exact Set.disjoint_left.1 hd
    ⟨0, mem_closedBall_self zero_le_one, rfl⟩ ⟨0, mem_closedBall_self zero_le_one, rfl⟩

/-- The centres of two balls of a filling differ. -/
theorem filling_centres_ne : ∀ (bd : OrientedFramedLink (𝓡 4) (EuclideanSpace ℝ (Fin 4)))
    (L : Fin 2 → SphereLink) (F : Filling (Manifold.Orientation.euclidean 4) bd L),
    (F.ball 0).toFun 0 ≠ (F.ball 1).toFun 0 := fun bd L F h => by
  have hd : Disjoint (F.ball 0).image (F.ball 1).image := F.disjoint' (by decide)
  exact Set.disjoint_left.1 hd ⟨0, mem_closedBall_self zero_le_one, rfl⟩
    ⟨0, mem_closedBall_self zero_le_one, h.symm⟩

/-- The surface of a filling misses the centres of the balls: it lies outside them. -/
theorem filling_centre_notMem_carrier :
    ∀ (bd : OrientedFramedLink (𝓡 4) (EuclideanSpace ℝ (Fin 4))) (L : Unit → SphereLink)
    (F : Filling (Manifold.Orientation.euclidean 4) bd L),
    (F.ball ()).toFun 0 ∉ F.surface.carrier := fun bd L F hc => by
  obtain ⟨p, -, hp⟩ :=
    (F.inter_image' ()).subset ⟨hc, 0, mem_closedBall_self zero_le_one, rfl⟩
  obtain ⟨U, -, hU, -, hinj, -, -⟩ := (F.ball ()).exists_open'
  have hp0 : (p : EuclideanSpace ℝ (Fin 4)) = 0 :=
    hinj (hU (sphere_subset_closedBall p.2)) (hU (mem_closedBall_self zero_le_one)) hp
  have h1 := mem_sphere_zero_iff_norm.1 p.2
  rw [hp0, norm_zero] at h1
  exact zero_ne_one h1

/-- Without balls the boundary of the surface is the boundary link. -/
theorem filling_surface_boundary_eq : ∀ (bd : OrientedFramedLink (𝓡 4) (EuclideanSpace ℝ (Fin 4)))
    (F : Filling (Manifold.Orientation.euclidean 4) bd (Fin.elim0 : Fin 0 → SphereLink)),
    F.surface.boundary = bd.carrier := fun bd F => by
  rw [F.boundary_eq', Set.iUnion_of_empty, Set.union_empty]

/-- **Non-example.**  No diagram uses one ball twice. -/
theorem diagram_ball_injective : ∀ (L : Fin 2 → SphereLink) (T : SphereLink) (D : Diagram L T),
    D.ball 0 ≠ D.ball 1 := fun L T D h => by
  have hd : Disjoint (D.ball 0).image (D.ball 1).image := D.disjoint' (by decide)
  rw [← h] at hd
  exact Set.disjoint_left.1 hd
    ⟨0, mem_closedBall_self zero_le_one, rfl⟩ ⟨0, mem_closedBall_self zero_le_one, rfl⟩

/-- The boundary sphere of an inner ball does not touch the outer sphere. -/
theorem diagram_inner_sphere_ne : ∀ (L : Unit → SphereLink) (T : SphereLink) (D : Diagram L T)
    (p q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
    (D.ball ()).sphereMap p ≠ Ball.standard.sphereMap q := fun L T D p q h => by
  have hp := D.image_subset' () ⟨p, sphere_subset_closedBall p.2, rfl⟩
  change (D.ball ()).sphereMap p ∈ Metric.ball 0 1 at hp
  rw [h, mem_ball_zero_iff] at hp
  exact hp.ne (mem_sphere_zero_iff_norm.1 q.2)

/-- Inserting the empty diagram into a ball without surface leaves no ball and no surface. -/
theorem isInsertion_empty (φ : Ball o) (b : Fin 0 ⊕ Fin 0 → Ball o) :
    IsInsertion Diagram.empty (fun i : Option (Fin 0) => i.elim φ Fin.elim0) Surface.empty b
      Surface.empty :=
  ⟨fun j => j.elim0, fun j => j.elim0, by simp [Surface.empty, Diagram.empty],
    by simp [Surface.empty, Diagram.empty], by simp [Surface.empty, Diagram.empty]⟩

/-- Inserting the empty diagram does not delete a surface. -/
theorem isInsertion_empty_carrier (φ : Ball o) (b : Fin 0 ⊕ Fin 0 → Ball o) (S₂ S : Surface I W)
    (h : IsInsertion Diagram.empty (fun i : Option (Fin 0) => i.elim φ Fin.elim0) S₂ b S) :
    S.carrier = S₂.carrier ∧ S.normal = S₂.normal := by
  obtain ⟨-, -, h1, -, h3⟩ := h
  exact ⟨by simpa [Surface.empty, Diagram.empty] using h1,
    by simpa [Surface.empty, Diagram.empty] using h3⟩

/-- **Disjoint balls.**  Inserting a diagram into one of several disjoint balls gives disjoint
balls: the balls of the diagram go into the ball that is filled, and the others stay. -/
theorem isInsertion_pairwise_disjoint : ∀ (ι₁ ι₂ : Type) [Finite ι₁] (L : ι₁ → SphereLink)
    (K : SphereLink) (D : Diagram L K) (b₂ : Option ι₂ → Ball (Manifold.Orientation.euclidean 4))
    (b : ι₁ ⊕ ι₂ → Ball (Manifold.Orientation.euclidean 4))
    (S₂ S : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4))), IsInsertion D b₂ S₂ b S →
    (Pairwise fun i j => Disjoint (b₂ i).image (b₂ j).image) →
    Pairwise fun i j => Disjoint (b i).image (b j).image := by
  intro ι₁ ι₂ _ L K D b₂ b S₂ S h hb₂
  have hr : ∀ j, (b (.inr j)).image = (b₂ (some j)).image := fun j => Set.image_congr (h.2.1 j)
  have hl : ∀ j, (b (.inl j)).image = (b₂ none).toFun '' (D.ball j).image := fun j => by
    rw [Ball.image, Ball.image, Set.image_image]
    exact Set.image_congr (h.1 j)
  have hD : ∀ j, (D.ball j).image ⊆ closedBall 0 1 := fun j =>
    (D.image_subset' j).trans ball_subset_closedBall
  have hs : ∀ j, (b (.inl j)).image ⊆ (b₂ none).image := fun j =>
    (hl j).trans_subset (Set.image_mono (hD j))
  rintro (i | i) (j | j) hij
  · obtain ⟨U, -, hU, -, hinj, -, -⟩ := (b₂ none).exists_open'
    rw [hl, hl]
    exact Set.disjoint_image_image fun x hx y hy e => Set.disjoint_left.1
      (D.disjoint' fun e => hij (congrArg _ e)) hx (hinj (hU (hD i hx)) (hU (hD j hy)) e ▸ hy)
  · exact (hb₂ (by simp : none ≠ some j)).mono (hs i) (hr j).subset
  · exact (hb₂ (by simp : some i ≠ none)).mono (hr i).subset (hs j)
  · exact (hb₂ fun e => hij (congrArg _ (Option.some_injective _ e))).mono (hr i).subset
      (hr j).subset

/-- An insertion keeps both orientations: no positive basis of the surface outside the ball, and
no image of one of the inserted surface, is positive in the other order in the union. -/
theorem isInsertion_swap_notMem_frames : ∀ (ι₁ ι₂ : Type) [Finite ι₁] (L₁ : ι₁ → SphereLink)
    (K : SphereLink) (D : Diagram L₁ K)
    (b₂ : Option ι₂ → Ball (Manifold.Orientation.euclidean 4))
    (b : ι₁ ⊕ ι₂ → Ball (Manifold.Orientation.euclidean 4))
    (S₂ S : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4))), IsInsertion D b₂ S₂ b S →
    (∀ p ∈ S₂.frames, p.swap ∉ S.frames) ∧
      ∀ p ∈ D.surface.frames, (tangentMap (𝓡 4) (𝓡 4) (b₂ none).toFun p.2,
        tangentMap (𝓡 4) (𝓡 4) (b₂ none).toFun p.1) ∉ S.frames :=
  fun _ _ _ _ _ _ _ _ _ S h =>
    ⟨fun p hp => surface_swap_notMem_frames S p (h.2.2.2.1.symm.subset (Or.inl hp)),
      fun p hp => surface_swap_notMem_frames S _ (h.2.2.2.1.symm.subset (Or.inr ⟨p, hp, rfl⟩))⟩

/-- The identity carries balls and surface to themselves. -/
theorem isCarriedTo_id {ι : Type} (b : ι → Ball o) (L : ι → SphereLink) (S : Surface I W)
    (hp : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3)
      (Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞)) :
    IsCarriedTo id (Equiv.refl ι)
      (fun _ => Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞)
      b L S b L S := by
  refine ⟨Set.image_id _, ?_, ?_, fun i => Set.image_id _, fun i p => rfl, fun _ => hp,
    fun i => ?_⟩
  · rw [tangentMap_id, Prod.map_id, Set.image_id]
  · rw [tangentMap_id, Set.image_id]
  · change tangentMap (𝓡 3) (𝓡 3) id '' _ = _ ∧ tangentMap (𝓡 3) (𝓡 3) id '' _ = _
    rw [tangentMap_id, Set.image_id, Set.image_id]
    exact ⟨rfl, rfl⟩

/-- **Non-example.**  The inversion in the unit sphere fixes the sphere pointwise and turns the unit
ball inside out: it does not carry the ball to itself. -/
theorem not_isCarriedTo_inversion :
    ∀ (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (L L' : SphereLink) (S S' : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4))),
      ¬ IsCarriedTo (EuclideanGeometry.inversion 0 1) (Equiv.refl Unit) (fun _ => g)
        (fun _ => Ball.standard) (fun _ => L) S (fun _ => Ball.standard) (fun _ => L') S' :=
  fun g L L' S S' h => by
  let e : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 (1 / 2)
  have he : dist e 0 = 1 / 2 := by simp [e]
  obtain ⟨x, hx, hxe⟩ := (h.2.2.2.1 ()).subset
    ⟨e, ⟨e, mem_closedBall.2 (he.trans_le (by norm_num)), rfl⟩, rfl⟩
  have h2 := EuclideanGeometry.dist_inversion_center (0 : EuclideanSpace ℝ (Fin 4)) e 1
  rw [← hxe, he] at h2
  have h3 : dist x 0 ≤ 1 := mem_closedBall.1 hx
  change dist x 0 = _ at h2
  norm_num at h2
  rw [dist_zero_right] at h3
  linarith

/-- A map and the numbering of the balls determine how the parametrisations of the boundary spheres
differ. -/
theorem isCarriedTo_diffeomorph_unique :
    ∀ (f : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (g g' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (b b' : Ball (Manifold.Orientation.euclidean 4)) (L L' : SphereLink)
      (S S' : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4))),
      IsCarriedTo f (Equiv.refl Unit) (fun _ => g) (fun _ => b) (fun _ => L) S (fun _ => b')
        (fun _ => L') S' →
      IsCarriedTo f (Equiv.refl Unit) (fun _ => g') (fun _ => b) (fun _ => L) S (fun _ => b')
        (fun _ => L') S' → g = g' :=
  fun f g g' b b' L L' S S' h h' => by
  obtain ⟨U, -, hU, -, hinj, -, -⟩ := b'.exists_open'
  refine DFunLike.ext _ _ fun p => Subtype.ext ?_
  exact hinj (hU (sphere_subset_closedBall (g p).2)) (hU (sphere_subset_closedBall (g' p).2))
    ((h.2.2.2.2.1 () p).symm.trans (h'.2.2.2.2.1 () p))

/-- **Non-example.**  A reflection carries the unit ball to itself, but not as an oriented ball: the
diffeomorphism of the sphere would reverse the orientation. -/
theorem not_isCarriedTo_reflection :
    ∀ (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (L L' : SphereLink) (S S' : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4))),
      ¬ IsCarriedTo (ℝ ∙ EuclideanSpace.single (0 : Fin 4) (1 : ℝ))ᗮ.reflection (Equiv.refl Unit)
        (fun _ => g) (fun _ => Ball.standard) (fun _ => L) S (fun _ => Ball.standard)
        (fun _ => L') S' :=
  fun g L L' S S' h => by
  set R := (ℝ ∙ EuclideanSpace.single (0 : Fin 4) (1 : ℝ))ᗮ.reflection with hR
  have hg : (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → _) = Manifold.sphereEquiv R :=
    funext fun p => Subtype.ext (h.2.2.2.2.1 () p).symm
  have hp := h.2.2.2.2.2.1 ()
  dsimp only at hp
  rw [hg, Manifold.preserves_sphereEquiv_iff] at hp
  rw [hR] at hp
  erw [Submodule.det_reflection] at hp
  rw [Submodule.orthogonal_orthogonal, finrank_span_singleton (by simp)] at hp
  norm_num at hp

/-- **Non-example.**  A map that interchanges the two vectors of a positive basis of a tangent plane
of a surface, as a rotation of `ℝ⁴` does with `e₀` and `e₁` on the flat disc, does not carry the
surface to itself: it reverses the orientation. -/
theorem not_isCarriedTo_of_swap :
    ∀ (ι : Type) (f : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (g : ι → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (b : ι → Ball (Manifold.Orientation.euclidean 4)) (L : ι → SphereLink)
      (S : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4))), ∀ p ∈ S.frames,
      Prod.map (tangentMap (𝓡 4) (𝓡 4) f) (tangentMap (𝓡 4) (𝓡 4) f) p = p.swap →
      ¬ IsCarriedTo f (Equiv.refl ι) g b L S b L S :=
  fun _ _ _ _ _ S p hp e h =>
    surface_swap_notMem_frames S p hp (e ▸ h.2.1.subset ⟨p, hp, rfl⟩)

/-- **Non-example.**  A map that fixes a point of a surface and moves the framing vector there, as
the half turn of the plane `(x₂, x₃)` does with the flat disc, does not carry the surface to
itself. -/
theorem not_isCarriedTo_of_normal :
    ∀ (ι : Type) (f : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (g : ι → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (b : ι → Ball (Manifold.Orientation.euclidean 4)) (L : ι → SphereLink)
      (S : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4))), ∀ v ∈ S.normal, f v.proj = v.proj →
      tangentMap (𝓡 4) (𝓡 4) f v ≠ v → ¬ IsCarriedTo f (Equiv.refl ι) g b L S b L S :=
  fun _ _ _ _ _ S _ hv hp hn h =>
    hn (surface_normal_injOn S (h.2.2.1.subset ⟨_, hv, rfl⟩) hv hp)

/-- The link on the sphere of the image ball is the image of the link: it is determined by the
diffeomorphism of the sphere. -/
theorem isCarriedTo_link_unique :
    ∀ (f : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (b b' : Ball (Manifold.Orientation.euclidean 4)) (L L' L'' : SphereLink)
      (S S' : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4))),
      IsCarriedTo f (Equiv.refl Unit) (fun _ => g) (fun _ => b) (fun _ => L) S (fun _ => b')
        (fun _ => L') S' →
      IsCarriedTo f (Equiv.refl Unit) (fun _ => g) (fun _ => b) (fun _ => L) S (fun _ => b')
        (fun _ => L'') S' → L' = L'' :=
  fun _ _ _ _ _ _ _ _ _ h h' =>
    OrientedFramedLink.ext (((h.2.2.2.2.2.2 ()).1).symm.trans (h'.2.2.2.2.2.2 ()).1)
      (((h.2.2.2.2.2.2 ()).2).symm.trans (h'.2.2.2.2.2.2 ()).2)

/-- **Example.**  The identity diagram of any link `K`: one ball, of radius `1/2` about the origin,
and the product cylinder, which consists of the segments from `p / 2` to `p` for the points `p` of
`K`. -/
theorem exists_diagram_cylinder (K : SphereLink) :
    ∃ D : Diagram (fun _ : Unit => K) K,
      (∀ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (D.ball ()).toFun q = (1 / 2 : ℝ) • q) ∧
      D.surface.carrier =
        {x | ∃ p ∈ K.carrier, ∃ t ∈ Set.Icc (1 / 2 : ℝ) 1,
          x = t • (p : EuclideanSpace ℝ (Fin 4))} := by
  obtain ⟨D, ⟨r, -, -, hr, hc, -⟩, hb⟩ :=
    Diagram.exists_isRadial K (r := 1 / 2) (by norm_num) (by norm_num)
  have h : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4)) ∈ closedBall 0 1 := by simp
  obtain rfl : r = 1 / 2 := smul_left_injective ℝ
    (by simp : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4)) ≠ 0)
    ((hr _ h).symm.trans (hb _ h))
  exact ⟨D, hb, hc⟩

/-- **Example.**  The annulus `1/2 ≤ ‖x‖ ≤ 1` of the plane `x₂ = x₃ = 0` is a diagram with one
inner ball, from the round unknot to itself, oriented like the plane. -/
theorem exists_diagram_annulus :
    ∃ D : Diagram (fun _ : Unit => roundUnknot) roundUnknot,
      (∀ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (D.ball ()).toFun q = (1 / 2 : ℝ) • q) ∧
      D.surface.carrier.Nonempty ∧ D.surface.frames ⊆ discFrames ∧
      (∀ x ∈ D.surface.carrier, x 2 = 0 ∧ x 3 = 0 ∧ 1 / 2 ≤ ‖x‖) := by
  obtain ⟨D, -, hr, hc, hf, -⟩ :=
    RoundAnnulus.exists_diagram
  refine ⟨D, hr, ⟨_, hc.symm ▸ RoundAnnulus.cone_nonempty (by norm_num)⟩, hf, fun x hx => ?_⟩
  obtain ⟨y, h1, -, rfl⟩ := RoundAnnulus.exists_plane_of_mem_cone (by norm_num) (hc.subset hx)
  exact ⟨by simp [plane_apply], by simp [plane_apply], by rwa [norm_plane]⟩

/-- **Sign rule on an inner sphere.**  If the inner ball is centred and the surface is oriented
like the plane `(x₀, x₁)`, both the link of the inner sphere and that of the outer sphere run
anticlockwise: a product goes from a link to the same link. -/
theorem diagram_inner_crosses_pos :
    ∀ (L : Unit → SphereLink) (T : SphereLink) (D : Diagram L T),
      (∀ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (D.ball ()).toFun q = (1 / 2 : ℝ) • q) →
      D.surface.frames ⊆ discFrames → ∀ v ∈ (L ()).tangents,
      0 < (v.proj : EuclideanSpace ℝ (Fin 4)) 0 *
          (show EuclideanSpace ℝ (Fin 4) from
            (tangentMap (𝓡 3) (𝓡 4) Ball.standard.sphereMap v).2) 1 -
        (v.proj : EuclideanSpace ℝ (Fin 4)) 1 *
          (show EuclideanSpace ℝ (Fin 4) from
            (tangentMap (𝓡 3) (𝓡 4) Ball.standard.sphereMap v).2) 0 := fun L T D hr hf v hv => by
  change 0 < (v.proj : EuclideanSpace ℝ (Fin 4)) 0 * sphereVec v 1 -
    (v.proj : EuclideanSpace ℝ (Fin 4)) 1 * sphereVec v 0
  obtain ⟨a, ha, hm⟩ := (D.crosses' ()).2.1 v hv
  obtain ⟨x, u, w, -, hd, e⟩ := hf hm
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
  have hb : ∀ z : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)),
      z.proj ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 →
      tangentMap (𝓡 4) (𝓡 4) (D.ball ()).toFun z =
        ⟨(1 / 2 : ℝ) • z.proj, (1 / 2 : ℝ) • (show EuclideanSpace ℝ (Fin 4) from z.2)⟩ :=
    fun z hz => by
    refine (tangentMap_eq_of_eqOn_closedBall hr hz ((D.ball ()).mdifferentiableAt_toFun hz)
      (((differentiableAt_id).const_smul (1 / 2 : ℝ)).mdifferentiableAt)).trans ?_
    exact tangentMap_smul_apply _ z
  have hp : (v.proj : EuclideanSpace ℝ (Fin 4)) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    sphere_subset_closedBall v.proj.2
  have h1 : (⟨(1 / 2 : ℝ) • (v.proj : EuclideanSpace ℝ (Fin 4)), (1 / 2 : ℝ) • a⟩ :
      TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) = ⟨plane x, plane u⟩ :=
    (hb ⟨v.proj, a⟩ hp).symm.trans e1
  have h2 : (⟨(1 / 2 : ℝ) • (v.proj : EuclideanSpace ℝ (Fin 4)), (1 / 2 : ℝ) • sphereVec v⟩ :
      TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) = ⟨plane x, plane w⟩ := by
    refine (hb ⟨v.proj, sphereVec v⟩ hp).symm.trans (Eq.trans ?_ e2)
    exact (tangentMap_comp_at v ((D.ball ()).mdifferentiableAt_toFun hp)
      (((contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 4)) (n := 3) (m := ∞)).mdifferentiable
        (by simp)) v.proj)).symm
  have hperp := inner_sphereVec v
  have hcoord : ∀ (z : EuclideanSpace ℝ (Fin 4)) (y : EuclideanSpace ℝ (Fin 2)),
      (1 / 2 : ℝ) • z = plane y → z 0 = 2 * y 0 ∧ z 1 = 2 * y 1 ∧ z 2 = 0 ∧ z 3 = 0 :=
    fun z y h => by
    have := fun i => congrArg (fun q : EuclideanSpace ℝ (Fin 4) => q i) h
    have h0 := this 0; have h1 := this 1; have h2 := this 2; have h3 := this 3
    simp [plane_apply] at h0 h1 h2 h3
    exact ⟨by linarith, by linarith, h2, h3⟩
  obtain ⟨p0, p1, p2, p3⟩ := hcoord _ _ (congrArg Bundle.TotalSpace.proj h1)
  obtain ⟨a0, a1, a2, a3⟩ := hcoord _ _ (congrArg
    (fun q : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)) =>
      (show EuclideanSpace ℝ (Fin 4) from q.2)) h1)
  obtain ⟨s0, s1, s2, s3⟩ := hcoord _ _ (congrArg
    (fun q : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)) =>
      (show EuclideanSpace ℝ (Fin 4) from q.2)) h2)
  have hn := EuclideanSpace.real_norm_sq_eq (v.proj : EuclideanSpace ℝ (Fin 4))
  rw [norm_eq_of_mem_sphere, Fin.sum_univ_four, p2, p3] at hn
  simp [PiLp.inner_apply, Fin.sum_univ_four, p2, p3, a2, a3, s2, s3] at ha hperp
  rw [p0, p1, s0, s1]
  rw [p0, p1, a0, a1] at ha
  rw [p0, p1, s0, s1] at hperp
  rw [p0, p1] at hn
  have key : (x 0 * u 0 + x 1 * u 1) * (x 0 * w 1 - x 1 * w 0) -
      (x 0 * w 0 + x 1 * w 1) * (x 0 * u 1 - x 1 * u 0) =
      (x 0 ^ 2 + x 1 ^ 2) * (u 0 * w 1 - u 1 * w 0) := by ring
  have hx : x 0 ^ 2 + x 1 ^ 2 = 1 / 4 := by nlinarith
  have h0 : x 0 * w 0 + x 1 * w 1 = 0 := by linarith
  rw [h0, hx] at key
  by_contra hle
  nlinarith

/-- **Non-example.**  The reversed round unknot on the inner sphere gives no diagram with the
surface of the annulus. -/
theorem not_diagram_annulus_reversed :
    ∀ (L : SphereLink) (D : Diagram (fun _ : Unit => L) roundUnknot),
      (∀ v ∈ roundUnknot.tangents, (⟨v.proj, -v.2⟩ :
        TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∈ L.tangents) →
      (∀ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (D.ball ()).toFun q = (1 / 2 : ℝ) • q) →
      ¬ D.surface.frames ⊆ discFrames := fun L D hL hr hf => by
  have h := diagram_inner_crosses_pos _ _ D hr hf _ (hL _ ⟨0, 1, one_pos, rfl⟩)
  have e : sphereVec (⟨Knot.SphereTube.greatCircle 0 0,
      -((1 : ℝ) • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Knot.SphereTube.greatCircle 0) 0 (1 : ℝ))⟩ :
      TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
      plane ((-1 : ℝ) • RoundAnnulus.circle' 0) := by
    rw [← RoundAnnulus.sphereVec_tangent, neg_smul]
  change 0 < ((Knot.SphereTube.greatCircle 0 0 : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    EuclideanSpace ℝ (Fin 4)) 0 * sphereVec _ 1 -
    ((Knot.SphereTube.greatCircle 0 0 : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    EuclideanSpace ℝ (Fin 4)) 1 * sphereVec _ 0 at h
  rw [e] at h
  simp [coe_greatCircle_eq_plane, plane_apply, RoundAnnulus.circle'] at h
  linarith

/-- **Gluing.**  For each diagram which is the product of its output link with `[a, 1]` near the
boundary there is one scaled into the ball of the annulus of radius `1/2` over the round unknot:
an insertion with surface, which is larger than the annulus. -/
theorem exists_isInsertion_annulus :
    ∃ (D₁ : Diagram (fun _ : Unit => roundUnknot) roundUnknot)
      (D₂ D : Diagram (fun _ : Unit => roundUnknot) roundUnknot), D₂.IsRadial ∧
      IsInsertion D₁ (fun _ : Option (Fin 0) => D₂.ball ()) D₂.surface
        (fun _ : Unit ⊕ Fin 0 => D.ball ()) D.surface ∧
      ∃ x ∈ D.surface.carrier, x ∉ D₂.surface.carrier := by
  obtain ⟨D₂, h₂, b₂, c₂, -, n₂⟩ := RoundAnnulus.exists_diagram
  obtain ⟨c', f₂, -⟩ := h₂.surface_eq b₂
  obtain ⟨a, ha, -⟩ := h₂.exists_isStraight
  obtain ⟨g, D, D₁, -, -, hb, hc, hf, hn⟩ :=
    ha.exists_split (r := 1 / 2) (by norm_num) (by norm_num)
  have hT : ∀ z : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)), z.proj ∈ D₁.surface.carrier →
      tangentMap (𝓡 4) (𝓡 4) (D₂.ball ()).toFun z =
        tangentMap (𝓡 4) (𝓡 4) (fun x : EuclideanSpace ℝ (Fin 4) => (1 / 2 : ℝ) • x) z :=
    fun z hz => tangentMap_eq_of_eqOn_closedBall b₂ (D₁.carrier_subset' hz)
      ((D₂.ball ()).mdifferentiableAt_toFun (D₁.carrier_subset' hz))
      (((differentiableAt_id).const_smul (1 / 2 : ℝ)).mdifferentiableAt)
  refine ⟨D₁, D₂, D, h₂, ⟨fun _ q hq => ?_, fun j => j.elim0, ?_, ?_, ?_⟩, ?_⟩
  · rw [b₂ _ (ball_subset_closedBall (D₁.image_subset' () ⟨q, hq, rfl⟩))]
    exact hb () q hq
  · rw [hc, c₂, Set.image_congr fun x hx => b₂ x (D₁.carrier_subset' hx)]
  · have e : ∀ w ∈ D₁.surface.frames,
        Prod.map (tangentMap (𝓡 4) (𝓡 4) (D₂.ball ()).toFun)
          (tangentMap (𝓡 4) (𝓡 4) (D₂.ball ()).toFun) w =
        Prod.map (tangentMap (𝓡 4) (𝓡 4) fun x : EuclideanSpace ℝ (Fin 4) => (1 / 2 : ℝ) • x)
          (tangentMap (𝓡 4) (𝓡 4) fun x : EuclideanSpace ℝ (Fin 4) => (1 / 2 : ℝ) • x) w :=
      fun w hw => Prod.ext (hT w.1 (D₁.surface.proj_mem_carrier_of_mem_frames hw).1)
        (hT w.2 (D₁.surface.proj_mem_carrier_of_mem_frames hw).2)
    rw [hf, f₂, Set.image_congr e]
  · rw [hn, n₂, Set.image_congr fun w hw => hT w (D₁.surface.proj_mem_carrier_of_mem_normal hw)]
  · let p := Knot.SphereTube.greatCircle 0 0
    have hp : p ∈ roundUnknot.carrier := ⟨_, ⟨0, 1, one_pos, rfl⟩, rfl⟩
    have hm : (D.ball ()).sphereMap p ∈ D.surface.carrier :=
      ((D.inter_image' ()).symm.subset ⟨p, hp, rfl⟩).1
    refine ⟨_, hm, fun hmem => ?_⟩
    obtain ⟨y, hy, -, e⟩ :=
      RoundAnnulus.exists_plane_of_mem_cone (by norm_num) (c₂.subset hmem)
    have hn1 : ‖(D.ball ()).sphereMap p‖ < 1 / 2 := by
      have h1 := mem_ball_zero_iff.1
        (D₁.image_subset' () ⟨p, sphere_subset_closedBall p.2, rfl⟩)
      show ‖(D.ball ()).toFun p‖ < 1 / 2
      rw [hb () p (sphere_subset_closedBall p.2), norm_smul]
      norm_num
      linarith
    rw [e, norm_plane] at hn1
    linarith

/-- **Proper embedding.**  The points of the surface of a filling on the boundary of the manifold
or in one of the balls are exactly the boundary points of the surface. -/
theorem filling_properlyEmbedded {ι : Type} [Finite ι] {L : ι → SphereLink}
    {bd : OrientedFramedLink I W} (F : Filling o bd L) :
    F.surface.carrier ∩ (I.boundary W ∪ ⋃ i, (F.ball i).image) = F.surface.boundary := by
  rw [Set.inter_union_distrib_left, Set.inter_iUnion, F.inter_boundary', F.boundary_eq',
    Set.iUnion_congr F.inter_image']

/-- **A link with a filling is null-homologous.**  The components of the boundary link of a filling,
each run once in its direction, add up to zero in the first homology of the manifold. -/
theorem filling_sum_components_eq_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type}
    [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W]
    {o : Manifold.Orientation I W} {ι : Type} [Finite ι] {L : ι → SphereLink}
    {bd : OrientedFramedLink I W} (F : Filling o bd L) (n : ℕ) (K : Knot.Link I W n)
    (hK : bd.tangents = {v | ∃ i t, ∃ a : ℝ, 0 < a ∧
      v = ⟨K i t, a • mfderiv 𝓘(ℝ, ℝ) I (K i) t (1 : ℝ)⟩})
    (c : Fin n → C(Circle, W)) (hc : ∀ i t, c i (Circle.exp t) = K i t) :
    ∑ i, AlgebraicTopology.cycleClass ℤ (AlgebraicTopology.singularChainComplexB ℤ W) 1
      ((AlgebraicTopology.singularChainLinearEquivFinsupp ℤ W 1).symm
        (AlgebraicTopology.loopChain (c i))) = 0 :=
  F.sum_components_eq_zero hK (c := fun i => ⟨fun z => ⟨c i z, by
    obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = z := ⟨_, Circle.exp_arg z⟩
    exact ⟨_, hK.symm.subset ⟨i, t, 1, one_pos, rfl⟩, (hc i t).symm⟩⟩, by fun_prop⟩) hc

/-- **No filling.**  In `S¹ × B³` the circle over a point of the boundary sphere, framed along the
sphere, is a framed link of the boundary.  It is not null-homologous, so it has no filling,
whatever the number of balls and their links. -/
theorem exists_link_isEmpty_filling :
    ∃ bd : OrientedFramedLink ((𝓡 1).prod (𝓡∂ 3)) (Circle × Manifold.ClosedBall 3),
      (∃ p, bd.carrier = {x | x.2 = p}) ∧
      bd.tangents ∪ bd.framing ⊆ (Manifold.tangentBundleWithBoundary _ _).2 0 ∧
      ∀ (o : Manifold.Orientation ((𝓡 1).prod (𝓡∂ 3)) (Circle × Manifold.ClosedBall 3)) (n : ℕ)
        (L : Fin n → SphereLink), IsEmpty (Filling o bd L) :=
  ⟨FurtherNotions.CoreCircle.core, ⟨_, FurtherNotions.CoreCircle.carrier_core⟩,
    FurtherNotions.CoreCircle.core_subset, fun o _ L => FurtherNotions.CoreCircle.isEmpty_filling o L⟩

open scoped TensorProduct in
/-- **A skein and an element of `Z(Σ)`.**  For every skein and all bidegrees, attaching labels to
its balls is one linear map on the tensor product of the modules of the input links, and these
maps, taken over all skeins, reach the whole skein lasagna module. -/
theorem exists_labelMap_spanning {R : Type} [CommRing R] {N : ℕ} (A : Theory.{0} R N)
    {bd : OrientedFramedLink I W} :
    ∃ z : ∀ (n : ℕ) (L : Fin n → SphereLink), Filling o bd L → ∀ d : Fin n → ℤ × ℤ,
        (⨂[R] i, A.space (L i) (d i)) →ₗ[R] SkeinModule A o bd,
      (∀ n L F d v, z n L F d (PiTensorProduct.tprod R v) = SkeinModule.mk ⟨n, L, F, d, v⟩) ∧
      ⨆ (n) (L) (F) (d), LinearMap.range (z n L F d) = ⊤ := by
  have key : ∀ (n : ℕ) (L : Fin n → SphereLink) (F : Filling o bd L) (d : Fin n → ℤ × ℤ)
      [DecidableEq (Fin n)] (v : ∀ i, A.space (L i) (d i)) (i : Fin n) (a b : R)
      (x y : A.space (L i) (d i)),
      SkeinModule.mk (⟨n, L, F, d, Function.update v i (a • x + b • y)⟩ :
          LabelledFilling A o bd) =
        a • SkeinModule.mk (⟨n, L, F, d, Function.update v i x⟩ : LabelledFilling A o bd) +
          b • SkeinModule.mk (⟨n, L, F, d, Function.update v i y⟩ : LabelledFilling A o bd) := by
    intro n L F d _ v i a b x y
    refine (Submodule.Quotient.eq _).2 (Submodule.subset_span (Or.inl (Or.inl ?_)))
    refine ⟨n, L, F, d, v, i, a, b, x, y, ?_⟩
    simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
    congr!
  refine ⟨fun n L F d => PiTensorProduct.lift
    { toFun := fun v => SkeinModule.mk ⟨n, L, F, d, v⟩
      map_update_add' := fun {_} v i x y => by simpa using key n L F d v i 1 1 x y
      map_update_smul' := fun {_} v i c x => by simpa using key n L F d v i c 0 x x },
    fun n L F d v => PiTensorProduct.lift.tprod v, eq_top_iff.2 fun x _ => ?_⟩
  obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ x
  induction f using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add f g hf hg => rw [map_add]; exact add_mem (hf trivial) (hg trivial)
  | single G r =>
    rw [show Finsupp.single G r = r • Finsupp.single G (1 : R) by simp, map_smul]
    refine Submodule.smul_mem _ r (Submodule.mem_iSup_of_mem G.numBalls
      (Submodule.mem_iSup_of_mem G.link (Submodule.mem_iSup_of_mem G.filling
        (Submodule.mem_iSup_of_mem G.labelDegree ⟨PiTensorProduct.tprod R G.label, ?_⟩))))
    exact PiTensorProduct.lift.tprod _

end Lasagna

end
