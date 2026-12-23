/-
Tests for morphisms of marked surfaces.
-/
import Canon.Bordism.MarkedMorphism
import Canon.Lemmas.Bordism.MarkedDiffeo
import Canon.Lemmas.Manifold.TorusFullTwist
import Mathlib.Algebra.Module.Torsion.Field

/-!
# Tests for morphisms of marked surfaces

* The examples of the source: the rotation `(x, y) ↦ (x + 1/2, y)` of the marked torus, which
  carries the marked point to another point, and the Dehn twist `(x, y) ↦ (x + y, y)` with the
  integer `0`.
* What fails: the reflection `(x, y) ↦ (x, -y)` carries the marking onto the marking and
  reverses the orientation; the point reflection `(x, y) ↦ (-x, -y)` preserves the orientation
  and the marked point and reverses the ray; the identity between tori marked at different
  points; surfaces with different numbers of marked points have no morphism.
* Isotopy classes: isotopy is an equivalence relation, and two diffeomorphisms have the same
  class exactly when they are isotopic; isotopic diffeomorphisms agree on the marked points and
  on cohomology; the Dehn twist is not isotopic to the identity; on the torus without marked
  points the translations are isotopic to the identity, and on the torus with the two marked
  points `(1/2, 0)` and `(0, 0)` the translation which exchanges them is not; the full turn about
  a marked point is not, although the isotopies that turn the ray join it to the identity.
* No condition relates the Lagrangian subgroups.
* A morphism is a pair: the isotopy class and the integer are both part of it.
* Without marked points the diffeomorphisms of marked surfaces are the orientation-preserving
  diffeomorphisms; forgetting the rays maps isotopy classes to the mapping class group of the
  surface with its marked points.
-/

namespace BordismB.MarkedMorphismSanity

open scoped Manifold ContDiff
open Set AlgebraicTopology Manifold.FlatTorus BordismB.MarkedSurface

variable {S₁ S₂ S₃ : MarkedSurface}
  {L L' : Submodule ℤ (singularCohomologyB ℤ (Manifold.FlatTorus 2) ℤ 1)}

section Examples

/-- **The first example of the source**: the rotation `(x, y) ↦ (x + 1/2, y)` of the torus
`ℝ² / ℤ²` is a diffeomorphism of marked surfaces from the torus marked at the origin with the
ray of `∂/∂x` to the torus marked at the point `(1/2, 0)` with the ray of `∂/∂x`, whatever the
Lagrangian subgroups are. -/
theorem isMarkedDiffeo_rotation (hL : flatTorus.IsCupLagrangian L)
    (hL' : flatTorus.IsCupLagrangian L') :
    (∀ a b : ℝ, addDiffeo (proj (pt (1 / 2) 0)) (proj (pt a b)) = proj (pt (1 / 2 + a) b)) ∧
      Morphism.IsMarkedDiffeo (markedTorus {proj 0} single_zero_one_ne_zero hL)
        (markedTorus {proj (pt (1 / 2) 0)} single_zero_one_ne_zero hL')
        (addDiffeo (proj (pt (1 / 2) 0))) := by
  refine ⟨fun a b => ?_, ?_⟩
  · rw [addDiffeo_apply, ← proj_add]
    congr 1
    ext i
    fin_cases i <;> simp [pt]
  · refine (Morphism.isMarkedDiffeo_markedTorus_iff _ _ _ _ _ hL hL').2
      ⟨preserves_addDiffeo _, ?_, fun p _ => ?_⟩
    · rw [Finset.coe_singleton, Set.image_singleton, Finset.coe_singleton, addDiffeo_apply,
        proj_zero, add_zero]
    · rw [mfderiv_addDiffeo]
      exact SameRay.refl _

/-- Every translation of the torus is a diffeomorphism of marked surfaces from the torus marked
at a point `q` to the torus marked at the translated point, with the same ray. -/
theorem isMarkedDiffeo_addDiffeo (a q : Manifold.FlatTorus 2) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ≠ 0) (hL : flatTorus.IsCupLagrangian L)
    (hL' : flatTorus.IsCupLagrangian L') :
    Morphism.IsMarkedDiffeo (markedTorus {q} hv hL) (markedTorus {a + q} hv hL')
      (addDiffeo a) := by
  refine (Morphism.isMarkedDiffeo_markedTorus_iff _ _ _ _ _ hL hL').2
    ⟨preserves_addDiffeo _, ?_, fun p _ => ?_⟩
  · rw [Finset.coe_singleton, Set.image_singleton, Finset.coe_singleton, addDiffeo_apply]
  · rw [mfderiv_addDiffeo]
    exact SameRay.refl _

/-- **The second example of the source**: the Dehn twist `(x, y) ↦ (x + y, y)` of the torus is
a diffeomorphism of marked surfaces from the torus marked at the origin with the ray of `∂/∂x`
to itself: it fixes the origin and its differential fixes `∂/∂x`. -/
theorem isMarkedDiffeo_dehnTwist (hL : flatTorus.IsCupLagrangian L)
    (hL' : flatTorus.IsCupLagrangian L') :
    Morphism.IsMarkedDiffeo (markedTorus {proj 0} single_zero_one_ne_zero hL)
      (markedTorus {proj 0} single_zero_one_ne_zero hL') dehnTwist := by
  refine (Morphism.isMarkedDiffeo_markedTorus_iff _ _ _ _ _ hL hL').2
    ⟨preserves_dehnTwist, ?_, fun p _ => ?_⟩
  · rw [Finset.coe_singleton, Set.image_singleton, dehnTwist_proj_zero]
  · rw [mfderiv_dehnTwist_single]
    exact SameRay.refl _

/-- The morphism `(T_a, 0)` of the source: the class of the Dehn twist with the integer `0` is
a morphism from the marked torus to itself. -/
theorem exists_morphism_dehnTwist (hL : flatTorus.IsCupLagrangian L) :
    ∃ m : Morphism (markedTorus {proj 0} single_zero_one_ne_zero hL)
        (markedTorus {proj 0} single_zero_one_ne_zero hL),
      m.isotopyClass = Quot.mk _ ⟨dehnTwist, isMarkedDiffeo_dehnTwist hL hL⟩ ∧ m.weight = 0 :=
  ⟨⟨Quot.mk _ ⟨dehnTwist, isMarkedDiffeo_dehnTwist hL hL⟩, 0⟩, rfl, rfl⟩

/-- The identity of a marked surface is a diffeomorphism of marked surfaces, so every marked
surface has a morphism to itself with any given integer. -/
theorem exists_morphism_refl (S : MarkedSurface) (s : ℤ) :
    Morphism.IsMarkedDiffeo S S (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) ∧
      ∃ m : Morphism S S, m.weight = s :=
  ⟨Morphism.isMarkedDiffeo_refl S,
    ⟨Quot.mk _ ⟨Diffeomorph.refl (𝓡 2) S.surface.carrier ∞, Morphism.isMarkedDiffeo_refl S⟩, s⟩,
    rfl⟩

end Examples

section NonExamples

/-- The reflection `(x, y) ↦ (x, -y)` of the torus fixes the origin and its differential fixes
`∂/∂x`: it carries the marking of the torus marked at the origin with the ray of `∂/∂x` onto
itself. -/
theorem reflection_marking :
    reflection (proj 0) = proj 0 ∧
      mfderiv (𝓡 2) (𝓡 2) reflection (proj 0) (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) =
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) :=
  ⟨reflection_proj_zero, mfderiv_reflection_single _⟩

/-- **Orientation is preserved**: the reflection `(x, y) ↦ (x, -y)`, which carries the marking
onto the marking, is not a diffeomorphism of marked surfaces of the marked torus, because it
reverses the orientation. -/
theorem not_isMarkedDiffeo_reflection (hL : flatTorus.IsCupLagrangian L)
    (hL' : flatTorus.IsCupLagrangian L') :
    ¬ Morphism.IsMarkedDiffeo (markedTorus {proj 0} single_zero_one_ne_zero hL)
      (markedTorus {proj 0} single_zero_one_ne_zero hL') reflection :=
  fun h => not_preserves_reflection h.1

/-- **Rays, not lines**: the point reflection `(x, y) ↦ (-x, -y)` of the torus preserves the
orientation and fixes the origin, but it is not a diffeomorphism of marked surfaces from the
torus marked at the origin with the ray of `v` to itself; it is one to the torus marked at the
origin with the opposite ray. -/
theorem isMarkedDiffeo_pointReflection {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0)
    (hL : flatTorus.IsCupLagrangian L) (hL' : flatTorus.IsCupLagrangian L') :
    ¬ Morphism.IsMarkedDiffeo (markedTorus {proj 0} hv hL) (markedTorus {proj 0} hv hL')
        pointReflection ∧
      Morphism.IsMarkedDiffeo (markedTorus {proj 0} hv hL)
        (markedTorus {proj 0} (neg_ne_zero.2 hv) hL') pointReflection := by
  constructor
  · intro h
    have h1 := ((Morphism.isMarkedDiffeo_markedTorus_iff _ _ _ _ _ hL hL').1 h).2.2 (proj 0)
      (Finset.mem_singleton_self _)
    rw [mfderiv_pointReflection_apply] at h1
    have h2 : SameRay ℝ v (-v) := h1.symm
    exact hv (eq_zero_of_sameRay_self_neg h2)
  · refine (Morphism.isMarkedDiffeo_markedTorus_iff _ _ _ _ _ hL hL').2
      ⟨preserves_matrixDiffeo _, ?_, fun p _ => ?_⟩
    · rw [Finset.coe_singleton, Set.image_singleton, pointReflection_proj_zero]
    · rw [mfderiv_pointReflection_apply]
      exact SameRay.refl _

/-- **The marked points are carried onto the marked points**: the identity of the torus is a
diffeomorphism of marked surfaces from the torus marked at `q` with the ray of `v` to the torus
marked at `q'` with the ray of `w` exactly when `q = q'` and `v` is a positive multiple of
`w`. -/
theorem isMarkedDiffeo_refl_markedTorus_iff (q q' : Manifold.FlatTorus 2)
    {v w : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) (hw : w ≠ 0)
    (hL : flatTorus.IsCupLagrangian L) (hL' : flatTorus.IsCupLagrangian L') :
    Morphism.IsMarkedDiffeo (markedTorus {q} hv hL) (markedTorus {q'} hw hL')
        (Diffeomorph.refl (𝓡 2) (Manifold.FlatTorus 2) ∞) ↔ q = q' ∧ SameRay ℝ v w := by
  rw [Morphism.isMarkedDiffeo_markedTorus_iff]
  constructor
  · rintro ⟨-, h2, h3⟩
    have h4 := h3 q (Finset.mem_singleton_self _)
    have h5 : mfderiv (𝓡 2) (𝓡 2) (Diffeomorph.refl (𝓡 2) (Manifold.FlatTorus 2) ∞) q v = v := by
      change mfderiv (𝓡 2) (𝓡 2) id q v = v
      rw [mfderiv_id]
      rfl
    rw [h5] at h4
    rw [Finset.coe_singleton, Set.image_singleton, Finset.coe_singleton,
      Set.singleton_eq_singleton_iff] at h2
    exact ⟨h2, h4⟩
  · rintro ⟨rfl, h⟩
    refine ⟨(Manifold.FlatTorus.orientation 2).preserves_diffeomorph_refl, ?_, fun p _ => ?_⟩
    · rw [Finset.coe_singleton, Set.image_singleton]
      rfl
    · have h5 : mfderiv (𝓡 2) (𝓡 2) (Diffeomorph.refl (𝓡 2) (Manifold.FlatTorus 2) ∞) p v = v := by
        change mfderiv (𝓡 2) (𝓡 2) id p v = v
        rw [mfderiv_id]
        rfl
      rw [h5]
      exact h

/-- A diffeomorphism of marked surfaces is a bijection between the sets of marked points: there
is no morphism between marked surfaces with different numbers of marked points. -/
theorem isEmpty_morphism_of_card_ne (h : S₁.points.card ≠ S₂.points.card) :
    IsEmpty (Morphism S₁ S₂) := by
  classical
  refine ⟨fun m => ?_⟩
  obtain ⟨c, -⟩ := m
  induction c using Quot.ind with
  | mk f =>
    refine h ?_
    have h1 : (S₁.points.image f.1 : Finset S₂.surface.carrier) = S₂.points := by
      apply Finset.coe_injective
      rw [Finset.coe_image]
      exact f.2.2.1
    have h2 : Function.Injective (f.1 : S₁.surface.carrier → S₂.surface.carrier) :=
      f.1.toEquiv.injective
    rw [← h1, Finset.card_image_of_injective _ h2]

end NonExamples

section Isotopy

/-- Isotopy is an equivalence relation on the diffeomorphisms of marked surfaces from `S₁` to
`S₂`. -/
theorem equivalence_isotopic : Equivalence (Morphism.Isotopic (S₁ := S₁) (S₂ := S₂)) :=
  Morphism.isotopic_equivalence

/-- **Isotopy classes**: two diffeomorphisms of marked surfaces have the same class exactly when
they are isotopic. -/
theorem mk_eq_mk_iff_isotopic (f g : Morphism.MarkedDiffeo S₁ S₂) :
    Quot.mk Morphism.Isotopic f = Quot.mk Morphism.Isotopic g ↔ Morphism.Isotopic f g :=
  Morphism.mk_eq_mk_iff

/-- **Every stage of an isotopy carries the marking onto the marking**: isotopic diffeomorphisms
of marked surfaces agree on the marked points. -/
theorem apply_eq_of_isotopic {f g : Morphism.MarkedDiffeo S₁ S₂} (h : Morphism.Isotopic f g)
    {x : S₁.surface.carrier} (hx : x ∈ S₁.points) : f.1 x = g.1 x :=
  h.apply_eq hx

/-- Isotopic diffeomorphisms of marked surfaces induce the same map on integral cohomology. -/
theorem map_eq_of_isotopic {f g : Morphism.MarkedDiffeo S₁ S₂} (h : Morphism.Isotopic f g)
    (n : ℕ) :
    singularCohomologyB.map ℤ ℤ n
        (⟨f.1, f.1.continuous⟩ : C(S₁.surface.carrier, S₂.surface.carrier)) =
      singularCohomologyB.map ℤ ℤ n ⟨g.1, g.1.continuous⟩ :=
  singularCohomologyB.map_eq_of_homotopic ℤ ℤ n h.homotopic

/-- **The classes are not trivial**: on the torus marked at any points, the Dehn twist is not
isotopic to the identity, since it acts on the first cohomology by `dx ↦ dx + dy`. -/
theorem not_isotopic_dehnTwist_refl (P : Finset (Manifold.FlatTorus 2))
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) (hL : flatTorus.IsCupLagrangian L)
    (h : Morphism.IsMarkedDiffeo (markedTorus P hv hL) (markedTorus P hv hL) dehnTwist) :
    ¬ Morphism.Isotopic (⟨dehnTwist, h⟩ : Morphism.MarkedDiffeo (markedTorus P hv hL)
        (markedTorus P hv hL))
      ⟨Diffeomorph.refl (𝓡 2) (Manifold.FlatTorus 2) ∞, Morphism.isMarkedDiffeo_refl _⟩ := by
  intro hi
  have h1 := DFunLike.congr_fun (map_eq_of_isotopic hi 1) (windingClassOne ℤ)
  have h2 : singularCohomologyB.map ℤ ℤ 1
      (⟨Diffeomorph.refl (𝓡 2) (Manifold.FlatTorus 2) ∞,
        (Diffeomorph.refl (𝓡 2) (Manifold.FlatTorus 2) ∞).continuous⟩ :
        C(Manifold.FlatTorus 2, Manifold.FlatTorus 2)) (windingClassOne ℤ) = windingClassOne ℤ :=
    DFunLike.congr_fun (singularCohomologyB.map_id ℤ ℤ 1) _
  have h3 : windingClassOne ℤ + windingClassTwo ℤ = windingClassOne ℤ :=
    ((map_dehnTwist_windingClassOne ℤ).symm.trans h1).trans h2
  exact windingClassTwo_ne_zero ℤ (add_eq_left.1 h3)

/-- **A non-trivial isotopy**: on the torus without marked points every translation is a
diffeomorphism of marked surfaces, and it is isotopic to the identity. -/
theorem isotopic_addDiffeo_refl (a : Manifold.FlatTorus 2) {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ≠ 0) (hL : flatTorus.IsCupLagrangian L) :
    ∃ h : Morphism.IsMarkedDiffeo (markedTorus ∅ hv hL) (markedTorus ∅ hv hL) (addDiffeo a),
      Morphism.Isotopic (⟨addDiffeo a, h⟩ : Morphism.MarkedDiffeo (markedTorus ∅ hv hL)
          (markedTorus ∅ hv hL))
        ⟨Diffeomorph.refl (𝓡 2) (Manifold.FlatTorus 2) ∞, Morphism.isMarkedDiffeo_refl _⟩ := by
  have key : ∀ b : Manifold.FlatTorus 2,
      Morphism.IsMarkedDiffeo (markedTorus ∅ hv hL) (markedTorus ∅ hv hL) (addDiffeo b) :=
    fun b => (Morphism.isMarkedDiffeo_markedTorus_iff _ _ _ _ _ hL hL).2
      ⟨preserves_addDiffeo b, by rw [Finset.coe_empty, Set.image_empty],
        fun p hp => absurd hp (Finset.notMem_empty p)⟩
  obtain ⟨y, rfl⟩ := proj_surjective a
  obtain ⟨F, hF, hs, h0, h1⟩ := exists_family_addDiffeo y
  refine ⟨key _, fun t => ⟨F t, ?_⟩, hs, Subtype.ext h0, Subtype.ext h1⟩
  obtain ⟨b, hb⟩ := hF t
  rw [hb]
  exact key b

/-- **The marking matters for isotopies**: on the torus marked at the points `(1/2, 0)` and
`(0, 0)`, with the same ray at both, the translation by `(1/2, 0)` is a diffeomorphism of marked
surfaces, which exchanges the two marked points.  It is joined to the identity by a smooth
family of translations, but it is not isotopic to the identity: the stages of an isotopy carry
the marking onto the marking. -/
theorem not_isotopic_addDiffeo_half {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0)
    (hL : flatTorus.IsCupLagrangian L) :
    (∃ F : ℝ → (Manifold.FlatTorus 2 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Manifold.FlatTorus 2),
        (∀ t, ∃ a, F t = addDiffeo a) ∧
          ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
            (fun p : ℝ × Manifold.FlatTorus 2 => F p.1 p.2) ∧
            F 0 = addDiffeo (proj (pt (1 / 2) 0)) ∧
              F 1 = Diffeomorph.refl (𝓡 2) (Manifold.FlatTorus 2) ∞) ∧
      ∃ h : Morphism.IsMarkedDiffeo (markedTorus halfPoints hv hL) (markedTorus halfPoints hv hL)
          (addDiffeo (proj (pt (1 / 2) 0))),
        ¬ Morphism.Isotopic (⟨addDiffeo (proj (pt (1 / 2) 0)), h⟩ :
            Morphism.MarkedDiffeo (markedTorus halfPoints hv hL) (markedTorus halfPoints hv hL))
          ⟨Diffeomorph.refl (𝓡 2) (Manifold.FlatTorus 2) ∞, Morphism.isMarkedDiffeo_refl _⟩ := by
  refine ⟨exists_family_addDiffeo _, (Morphism.isMarkedDiffeo_markedTorus_iff _ _ _ _ _ hL hL).2
    ⟨preserves_addDiffeo _, addDiffeo_image_halfPoints, fun p _ => ?_⟩, fun hi => ?_⟩
  · rw [mfderiv_addDiffeo]
    exact SameRay.refl _
  · have h0 : (proj 0 : Manifold.FlatTorus 2) ∈ (markedTorus halfPoints hv hL).points :=
      proj_zero_mem_halfPoints
    have h1 : addDiffeo (proj (pt (1 / 2) 0)) (proj 0) = proj 0 := apply_eq_of_isotopic hi h0
    rw [addDiffeo_apply, proj_zero, add_zero] at h1
    exact proj_pt_half_ne (h1.trans proj_zero.symm)

/-- **The rays matter for isotopies**: on the torus marked at the origin with the ray of `∂/∂x`,
the full turn about the marked point is a diffeomorphism of marked surfaces: it fixes the origin and
its differential there is the identity.  It is joined to the identity by a smooth family of
diffeomorphisms which preserve the orientation and fix the marked point, but it is not isotopic to
the identity: the stages of an isotopy carry the ray onto the ray, and those of the family turn it
once around. -/
theorem not_isotopic_fullTurn (hL : flatTorus.IsCupLagrangian L) :
    (∃ F : ℝ → (Manifold.FlatTorus 2 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Manifold.FlatTorus 2),
        (∀ t, (Manifold.FlatTorus.orientation 2).Preserves (Manifold.FlatTorus.orientation 2)
            (F t) ∧ F t (proj 0) = proj 0) ∧
          ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
            (fun p : ℝ × Manifold.FlatTorus 2 => F p.1 p.2) ∧
            F 0 = fullTurn 1 ∧ F 1 = Diffeomorph.refl (𝓡 2) (Manifold.FlatTorus 2) ∞) ∧
      ∃ (h : Morphism.IsMarkedDiffeo (markedTorus {proj 0} single_zero_one_ne_zero hL)
          (markedTorus {proj 0} single_zero_one_ne_zero hL) (fullTurn 1))
        (h' : Morphism.IsMarkedDiffeo (markedTorus {proj 0} single_zero_one_ne_zero hL)
          (markedTorus {proj 0} single_zero_one_ne_zero hL)
          (Diffeomorph.refl (𝓡 2) (Manifold.FlatTorus 2) ∞)),
        ¬ Morphism.Isotopic (⟨fullTurn 1, h⟩ :
            Morphism.MarkedDiffeo (markedTorus {proj 0} single_zero_one_ne_zero hL)
              (markedTorus {proj 0} single_zero_one_ne_zero hL))
          ⟨Diffeomorph.refl (𝓡 2) (Manifold.FlatTorus 2) ∞, h'⟩ := by
  refine ⟨exists_family_fullTurn, (Morphism.isMarkedDiffeo_markedTorus_iff _ _ _ _ _ hL hL).2
    ⟨preserves_fullTurn 1, ?_, fun p hp => ?_⟩, Morphism.isMarkedDiffeo_refl _, ?_⟩
  · rw [Finset.coe_singleton, Set.image_singleton, fullTurn_proj_zero]
  · rw [Finset.mem_singleton.1 hp, mfderiv_fullTurn_one]
    exact SameRay.refl _
  · rintro ⟨F, hF, h0, h1⟩
    refine not_exists_isotopy_fullTurn ⟨fun t => (F t).1, hF, fun t => ?_, fun t => ?_,
      congrArg Subtype.val h0, congrArg Subtype.val h1⟩
    · have h := ((Morphism.isMarkedDiffeo_markedTorus_iff _ _ _ _ _ hL hL).1 (F t).2).2.1
      rw [Finset.coe_singleton, Set.image_singleton] at h
      exact Set.singleton_injective h
    · exact ((Morphism.isMarkedDiffeo_markedTorus_iff _ _ _ _ _ hL hL).1 (F t).2).2.2 _
        (Finset.mem_singleton_self _)

end Isotopy

section Lagrangian

/-- **No condition relates the Lagrangian subgroups**: the identity of the torus marked at the
origin with the ray of `∂/∂x` is a diffeomorphism of marked surfaces from the torus with the
subgroup spanned by the second winding class to the torus with the subgroup spanned by the first
winding class, and these subgroups are different. -/
theorem isMarkedDiffeo_refl_of_lagrangian_ne :
    Submodule.span ℤ {windingClassTwo ℤ} ≠ Submodule.span ℤ {windingClassOne ℤ} ∧
      Morphism.IsMarkedDiffeo
        (markedTorus {proj 0} single_zero_one_ne_zero
          isIntegralLagrangian_flatTorus_span_windingClassTwo)
        (markedTorus {proj 0} single_zero_one_ne_zero
          isIntegralLagrangian_flatTorus_span_windingClassOne)
        (Diffeomorph.refl (𝓡 2) (Manifold.FlatTorus 2) ∞) :=
  ⟨span_windingClassTwo_ne_span_windingClassOne,
    (isMarkedDiffeo_refl_markedTorus_iff _ _ _ _ _ _).2 ⟨rfl, SameRay.refl _⟩⟩

/-- Whether a diffeomorphism is a diffeomorphism of marked surfaces does not depend on the
Lagrangian subgroups of the two marked surfaces. -/
theorem isMarkedDiffeo_mk_lagrangian_iff (S₁ S₂ : MarkedSurface)
    (f : S₁.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S₂.surface.carrier)
    {L₁ : Submodule ℤ (singularCohomologyB ℤ S₁.surface.carrier ℤ 1)}
    {L₂ : Submodule ℤ (singularCohomologyB ℤ S₂.surface.carrier ℤ 1)}
    (h₁ : S₁.surface.IsCupLagrangian L₁) (h₂ : S₂.surface.IsCupLagrangian L₂) :
    Morphism.IsMarkedDiffeo ⟨S₁.surface, S₁.points, S₁.ray, L₁, h₁⟩
        ⟨S₂.surface, S₂.points, S₂.ray, L₂, h₂⟩ f ↔ Morphism.IsMarkedDiffeo S₁ S₂ f :=
  Iff.rfl

end Lagrangian

section Pairs

/-- **A morphism is a pair** of an isotopy class and an integer: every pair occurs once. -/
theorem bijective_isotopyClass_weight :
    Function.Bijective (fun m : Morphism S₁ S₂ => (m.isotopyClass, m.weight)) :=
  ⟨fun m m' h => by
    obtain ⟨c, s⟩ := m
    obtain ⟨c', s'⟩ := m'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rfl, fun p => ⟨⟨p.1, p.2⟩, rfl⟩⟩

/-- **The integer is part of a morphism**: every marked surface has two different morphisms to
itself with the same isotopy class. -/
theorem exists_ne_of_isotopyClass_eq (S : MarkedSurface) :
    ∃ m m' : Morphism S S, m.isotopyClass = m'.isotopyClass ∧ m ≠ m' :=
  ⟨⟨Quot.mk _ ⟨Diffeomorph.refl (𝓡 2) S.surface.carrier ∞, Morphism.isMarkedDiffeo_refl S⟩, 0⟩,
    ⟨Quot.mk _ ⟨Diffeomorph.refl (𝓡 2) S.surface.carrier ∞, Morphism.isMarkedDiffeo_refl S⟩, 1⟩,
    rfl, fun h => zero_ne_one (congrArg Morphism.weight h)⟩

/-- **The isotopy class is part of a morphism**: the marked torus has two different morphisms to
itself with the same integer, the classes of the Dehn twist and of the identity with the
integer `0`. -/
theorem exists_ne_of_weight_eq (hL : flatTorus.IsCupLagrangian L) :
    ∃ m m' : Morphism (markedTorus {proj 0} single_zero_one_ne_zero hL)
        (markedTorus {proj 0} single_zero_one_ne_zero hL),
      m.weight = m'.weight ∧ m ≠ m' :=
  ⟨⟨Quot.mk _ ⟨dehnTwist, isMarkedDiffeo_dehnTwist hL hL⟩, 0⟩,
    ⟨Quot.mk _ ⟨Diffeomorph.refl (𝓡 2) (Manifold.FlatTorus 2) ∞,
      Morphism.isMarkedDiffeo_refl _⟩, 0⟩, rfl, fun h =>
    not_isotopic_dehnTwist_refl _ _ hL (isMarkedDiffeo_dehnTwist hL hL)
      ((mk_eq_mk_iff_isotopic _ _).1 (congrArg Morphism.isotopyClass h))⟩

end Pairs

section Links

/-- **Without marked points** a diffeomorphism of marked surfaces is a diffeomorphism which
preserves orientation, a morphism of the category `Man₂` of closed oriented surfaces. -/
theorem isMarkedDiffeo_iff_preserves (h₁ : S₁.points = ∅) (h₂ : S₂.points = ∅)
    (f : S₁.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S₂.surface.carrier) :
    Morphism.IsMarkedDiffeo S₁ S₂ f ↔
      S₁.surface.orientation.Preserves S₂.surface.orientation f := by
  refine ⟨fun h => h.1, fun h => ⟨h, ?_, fun p => ?_⟩⟩
  · rw [h₁, h₂, Finset.coe_empty, Set.image_empty, Finset.coe_empty]
  · exact absurd (h₁ ▸ p.2 : (p : S₁.surface.carrier) ∈ (∅ : Finset S₁.surface.carrier))
      (Finset.notMem_empty _)

/-- **Forgetting the rays**: a diffeomorphism of a marked surface onto itself belongs to the
group `Diff⁺(Σ, P)` of the mapping class group of the surface with its marked points
(`Surface.MarkedMod`), and isotopic diffeomorphisms of marked surfaces have the same mapping
class. -/
theorem markedMod_mk_eq_of_isotopic {S : MarkedSurface} {f g : Morphism.MarkedDiffeo S S}
    (h : Morphism.Isotopic f g) :
    (QuotientGroup.mk ⟨f.1.toHomeomorph, Morphism.toHomeomorph_mem_markedDiffeoGroup f⟩ :
        Surface.MarkedMod S.surface.orientation (S.points : Set S.surface.carrier)) =
      QuotientGroup.mk ⟨g.1.toHomeomorph, Morphism.toHomeomorph_mem_markedDiffeoGroup g⟩ :=
  Surface.MarkedMod.mk_eq_mk_iff.2 h.smoothIsotopicThrough

end Links

section Composition

/-- The composite of two diffeomorphisms of marked surfaces is a diffeomorphism of marked
surfaces. -/
theorem isMarkedDiffeo_trans {f : S₁.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S₂.surface.carrier}
    {g : S₂.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S₃.surface.carrier}
    (hf : Morphism.IsMarkedDiffeo S₁ S₂ f) (hg : Morphism.IsMarkedDiffeo S₂ S₃ g) :
    Morphism.IsMarkedDiffeo S₁ S₃ (f.trans g) :=
  hf.trans hg

/-- The inverse of a diffeomorphism of marked surfaces is a diffeomorphism of marked surfaces,
so morphisms go both ways or neither. -/
theorem isMarkedDiffeo_symm {f : S₁.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S₂.surface.carrier}
    (hf : Morphism.IsMarkedDiffeo S₁ S₂ f) : Morphism.IsMarkedDiffeo S₂ S₁ f.symm :=
  hf.symm

end Composition

end BordismB.MarkedMorphismSanity
