/-
A rotation of the sphere carries every link to an isotopic link.
-/
import Canon.Lemmas.Knot.SpherePlaneRotation
import Canon.Lemmas.Topology.ConeExtension

/-!
# Rotations of the sphere and links

* `Checks.SphereRotation.isotopic_rotate_of_det_eq_one`: a link of the unit sphere of a Euclidean
  space is isotopic to its image under every linear isometry of determinant `1`.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Metric Module

noncomputable section

namespace Checks.SphereRotation

open Knot Knot.Link

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

/-- The composite of two reflections in hyperplanes carries every link of the unit sphere to an
isotopic link: the first hyperplane can be turned into the second. -/
theorem isotopic_rotate_reflection_mul_reflection {u v : E} (hu : u ≠ 0) (hv : v ≠ 0) {m : ℕ}
    (L : Link (𝓡 n) (sphere (0 : E) 1) m) :
    (L.rotate ((ℝ ∙ u)ᗮ.reflection * (ℝ ∙ v)ᗮ.reflection)).IsotopicB L := by
  by_cases h : ∃ t : ℝ, (1 - t) • v + t • u = 0
  · obtain ⟨t, ht⟩ := h
    have ht0 : t ≠ 0 := by
      rintro rfl
      rw [sub_zero, one_smul, zero_smul, add_zero] at ht
      exact hv ht
    have ht1 : 1 - t ≠ 0 := fun h1 => by
      rw [h1, zero_smul, zero_add] at ht
      exact hu ((smul_eq_zero.1 ht).resolve_left ht0)
    have hspan : (ℝ ∙ u) = ℝ ∙ v := by
      rw [← Submodule.span_singleton_smul_eq (IsUnit.mk0 _ ht1) v,
        ← Submodule.span_singleton_smul_eq (IsUnit.mk0 _ ht0) u, eq_neg_of_add_eq_zero_left ht,
        ← Set.neg_singleton, Submodule.span_neg]
    have key : ∀ (K K' : Submodule ℝ E) [K.HasOrthogonalProjection]
        [K'.HasOrthogonalProjection], K = K' → K.reflection = K'.reflection := by
      intro K K' _ _ hK
      subst hK
      rfl
    rw [key (ℝ ∙ u)ᗮ (ℝ ∙ v)ᗮ (by rw [hspan]), Submodule.reflection_mul_reflection]
    exact (rotate_refl L).symm ▸ IsotopicB.refl L
  · have hw : ∀ t : ℝ, (1 - t) • v + t • u ≠ 0 := fun t ht => h ⟨t, ht⟩
    let R : ℝ → E ≃ₗᵢ[ℝ] E := fun t =>
      (ℝ ∙ ((1 - t) • v + t • u))ᗮ.reflection * (ℝ ∙ v)ᗮ.reflection
    have hR0 : R 0 = LinearIsometryEquiv.refl ℝ E := by
      change (ℝ ∙ ((1 - (0 : ℝ)) • v + (0 : ℝ) • u))ᗮ.reflection * (ℝ ∙ v)ᗮ.reflection = _
      rw [sub_zero, one_smul, zero_smul, add_zero, Submodule.reflection_mul_reflection]
      rfl
    have hR1 : R 1 = (ℝ ∙ u)ᗮ.reflection * (ℝ ∙ v)ᗮ.reflection := by
      change (ℝ ∙ ((1 - (1 : ℝ)) • v + (1 : ℝ) • u))ᗮ.reflection * (ℝ ∙ v)ᗮ.reflection = _
      rw [sub_self, zero_smul, one_smul, zero_add]
    have hRs : ContDiff ℝ ∞ fun q : ℝ × E => R q.1 q.2 := by
      have hw' : ContDiff ℝ ∞ fun p : ℝ × E => (1 - p.1) • v + p.1 • u := by fun_prop
      have hy : ContDiff ℝ ∞ fun p : ℝ × E => (ℝ ∙ v)ᗮ.reflection p.2 :=
        (ℝ ∙ v)ᗮ.reflection.contDiff.comp contDiff_snd
      have key : (fun p : ℝ × E => R p.1 p.2) = fun p : ℝ × E => (ℝ ∙ v)ᗮ.reflection p.2 -
          (2 * (inner ℝ ((1 - p.1) • v + p.1 • u) ((ℝ ∙ v)ᗮ.reflection p.2) /
            ‖(1 - p.1) • v + p.1 • u‖ ^ 2)) • ((1 - p.1) • v + p.1 • u) := by
        funext p
        exact LinearIsometryEquiv.reflection_orthogonal_span_singleton_apply _ _
      rw [key]
      exact hy.sub (((contDiff_const.mul ((hw'.inner ℝ hy).div (hw'.norm_sq ℝ)
        fun p => pow_ne_zero 2 (norm_ne_zero_iff.mpr (hw p.1))))).smul hw')
    rw [← hR1]
    exact (isotopic_rotate_of_path L hR0 hRs).symm

/-- A product of reflections in hyperplanes has determinant `1` and carries every link to an
isotopic link, or it has determinant `-1` and does so after one more reflection. -/
theorem isotopic_rotate_prod_reflection_or (l : List E) :
    (LinearMap.det ((l.map fun v => (ℝ ∙ v)ᗮ.reflection).prod.toLinearEquiv : E →ₗ[ℝ] E) = 1 ∧
      ∀ (m : ℕ) (L : Link (𝓡 n) (sphere (0 : E) 1) m),
        (L.rotate (l.map fun v => (ℝ ∙ v)ᗮ.reflection).prod).IsotopicB L) ∨
    (LinearMap.det ((l.map fun v => (ℝ ∙ v)ᗮ.reflection).prod.toLinearEquiv : E →ₗ[ℝ] E) = -1 ∧
      ∃ v : E, v ≠ 0 ∧ ∀ (m : ℕ) (L : Link (𝓡 n) (sphere (0 : E) 1) m),
        (L.rotate ((ℝ ∙ v)ᗮ.reflection *
          (l.map fun v => (ℝ ∙ v)ᗮ.reflection).prod)).IsotopicB L) := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  have hmul : ∀ A B : E ≃ₗᵢ[ℝ] E, LinearMap.det ((A * B).toLinearEquiv : E →ₗ[ℝ] E) =
      LinearMap.det (A.toLinearEquiv : E →ₗ[ℝ] E) *
        LinearMap.det (B.toLinearEquiv : E →ₗ[ℝ] E) := fun A B => by
    rw [← LinearMap.det_comp]
    rfl
  have hrot : ∀ (A B : E ≃ₗᵢ[ℝ] E) (m : ℕ) (L : Link (𝓡 n) (sphere (0 : E) 1) m),
      L.rotate (A * B) = (L.rotate B).rotate A := fun A B m L => (rotate_rotate L B A).symm
  induction l with
  | nil =>
    refine Or.inl ⟨?_, fun m L => ?_⟩
    · exact LinearMap.det_id
    · exact (rotate_refl L).symm ▸ IsotopicB.refl L
  | cons u l ih =>
    rw [List.map_cons, List.prod_cons]
    by_cases hu : u = 0
    · rw [hu, LinearIsometryEquiv.reflection_orthogonal_span_singleton_zero, one_mul]
      exact ih
    have hdu : LinearMap.det ((ℝ ∙ u)ᗮ.reflection.toLinearEquiv : E →ₗ[ℝ] E) = -1 :=
      SphereDegree.det_reflection_orthogonal_singleton hu
    rcases ih with ⟨hd, h⟩ | ⟨hd, v, hv, h⟩
    · refine Or.inr ⟨by rw [hmul, hd, hdu, mul_one], u, hu, fun m L => ?_⟩
      rw [← mul_assoc, Submodule.reflection_mul_reflection, one_mul]
      exact h m L
    · refine Or.inl ⟨by rw [hmul, hd, hdu]; norm_num, fun m L => ?_⟩
      have e : (ℝ ∙ u)ᗮ.reflection * (l.map fun v => (ℝ ∙ v)ᗮ.reflection).prod =
          ((ℝ ∙ u)ᗮ.reflection * (ℝ ∙ v)ᗮ.reflection) *
            ((ℝ ∙ v)ᗮ.reflection * (l.map fun v => (ℝ ∙ v)ᗮ.reflection).prod) := by
        rw [mul_assoc, ← mul_assoc (ℝ ∙ v)ᗮ.reflection, Submodule.reflection_mul_reflection,
          one_mul]
      rw [e, hrot]
      exact (isotopic_rotate_reflection_mul_reflection hu hv _).trans (h m L)

/-- **A rotation carries every link to an isotopic link.**  A link of the unit sphere is isotopic
to its image under a linear isometry of determinant `1`. -/
theorem isotopic_rotate_of_det_eq_one {m : ℕ} (L : Link (𝓡 n) (sphere (0 : E) 1) m)
    (A : E ≃ₗᵢ[ℝ] E) (hA : LinearMap.det (A.toLinearEquiv : E →ₗ[ℝ] E) = 1) :
    (L.rotate A).IsotopicB L := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  obtain ⟨l, -, rfl⟩ := A.reflections_generate_dim
  rcases isotopic_rotate_prod_reflection_or (n := n) l with ⟨-, h⟩ | ⟨hd, -⟩
  · exact h m L
  · rw [hA] at hd
    norm_num at hd

end Checks.SphereRotation
