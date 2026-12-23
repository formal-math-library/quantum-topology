/-
Tests for the circle as a closed oriented manifold.
-/
import Canon.Bordism.Circle
import Canon.Bordism.Reverse
import Canon.Bordism.DisjointUnion
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Lemmas.Manifold.OneManifold.Oriented
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Topology.UnitInterval
import Canon.Lemmas.Bordism.CircleMorphisms

/-!
# Tests for `Canon.Bordism.Circle`

The circle is the unit circle of the plane, connected, with the orientation for which
`t ↦ exp (i t)` preserves orientation from the real line, oriented by the vector `1`; this
fixes the orientation.  Rotations preserve it, and complex conjugation is an
orientation-preserving diffeomorphism from the circle to the circle with the opposite
orientation, which is another closed oriented manifold.  Every connected closed oriented
manifold of dimension one is diffeomorphic to the circle by an orientation-preserving
diffeomorphism, while the disjoint union of two circles is not even homeomorphic to it.

Every closed oriented manifold of dimension one is a disjoint union of finitely many circles.
An orientation-preserving diffeomorphism of the circle is isotopic to the identity, so that the
morphism of the bordism category attached to it is the identity of the circle, and a connected
closed oriented one-manifold is identified with the circle in only one way.  An
orientation-preserving diffeomorphism of the union of two circles gives the identity if it keeps
the two circles and the symmetry if it exchanges them, and these two morphisms are different: the
mapping classes of two circles are the two permutations of the circles.
-/

namespace BordismB.CircleSanity

open scoped Manifold ContDiff
open Module

/-- The points of the circle are the complex numbers of norm one. -/
theorem norm_eq_one (z : circle.carrier) : ‖((show Circle from z) : ℂ)‖ = 1 :=
  Circle.norm_coe z

/-- Every complex number of norm one is a point of the circle. -/
theorem exists_coe_eq {w : ℂ} (hw : ‖w‖ = 1) :
    ∃ z : circle.carrier, ((show Circle from z) : ℂ) = w :=
  ⟨(⟨w, by simpa [Submonoid.unitSphere] using hw⟩ : Circle), rfl⟩

/-- The circle is connected. -/
theorem connectedSpace_circle : ConnectedSpace circle.carrier :=
  inferInstanceAs (ConnectedSpace Circle)

/-- The curve `t ↦ exp (i t)` preserves orientation from the real line, oriented by the vector
`1`, to the circle. -/
theorem preserves_circleExp :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) ((Basis.singleton (Fin 1) ℝ).reindex
      (finCongr (finrank_self ℝ).symm)).orientation).Preserves circle.orientation Circle.exp :=
  Surface.preserves_circleExp

/-- The orientation of the circle is the only orientation of the unit circle for which
`t ↦ exp (i t)` preserves orientation from the real line. -/
theorem eq_orientation_of_preserves_circleExp {o : Manifold.Orientation (𝓡 1) Circle}
    (h : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) ((Basis.singleton (Fin 1) ℝ).reindex
      (finCongr (finrank_self ℝ).symm)).orientation).Preserves o Circle.exp) :
    o = circle.orientation :=
  Surface.eq_circleOrientation_of_preserves_circleExp h

/-- Rotations of the circle preserve its orientation. -/
theorem preserves_mul_left (a : Circle) :
    circle.orientation.Preserves circle.orientation fun z : Circle => a * z :=
  Surface.preserves_circleOrientation_mul_left a

/-- Complex conjugation preserves orientation from the circle to the circle with the opposite
orientation. -/
theorem preserves_reverse_inv :
    circle.orientation.Preserves circle.reverse.orientation
      (show Circle → Circle from fun z => z⁻¹) :=
  Surface.reverses_circleOrientation_inv

/-- The identity does not preserve orientation from the circle to the circle with the opposite
orientation, at any point. -/
theorem not_preservesAt_reverse_id (z : Circle) :
    ¬ circle.orientation.PreservesAt circle.reverse.orientation (fun w : Circle => w) z :=
  (circle.orientation.preservesAt_id z).not_neg

/-- Every connected closed oriented manifold of dimension one is diffeomorphic to the circle, by
a diffeomorphism which preserves orientation. -/
theorem exists_diffeomorph_preserves (M : ClosedOrientedManifold 1) [ConnectedSpace M.carrier] :
    ∃ φ : circle.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ M.carrier,
      circle.orientation.Preserves M.orientation φ :=
  Manifold.exists_diffeomorph_circle_preserves (M := M.carrier)
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)) M.orientation

/-- The disjoint union of two circles is not homeomorphic to the circle. -/
theorem isEmpty_homeomorph_sum : IsEmpty ((circle.sum circle).carrier ≃ₜ circle.carrier) := by
  refine ⟨fun e => ?_⟩
  have : ConnectedSpace circle.carrier := inferInstanceAs (ConnectedSpace Circle)
  have hc : ConnectedSpace (Circle ⊕ Circle) :=
    e.symm.surjective.connectedSpace e.symm.continuous
  exact not_connectedSpace_sum Circle Circle hc

/-! ### Unions of circles and diffeomorphisms of the circle -/

/-- The disjoint union of no circle is the empty manifold. -/
theorem tensorPow_circle_zero :
    BraidRep.tensorPow circle 0 = ClosedOrientedManifold.empty 1 :=
  rfl

/-- The disjoint union of `k + 1` circles is a circle together with the disjoint union of `k`
circles. -/
theorem tensorPow_circle_succ (k : ℕ) :
    BraidRep.tensorPow circle (k + 1) = circle.sum (BraidRep.tensorPow circle k) :=
  rfl

/-- Every closed oriented manifold of dimension one is a disjoint union of finitely many
circles: for some `k` there is an orientation-preserving diffeomorphism onto it from the
disjoint union of `k` circles. -/
theorem exists_diffeomorph_tensorPow_preserves (M : ClosedOrientedManifold 1) :
    ∃ (k : ℕ) (d : (BraidRep.tensorPow circle k).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ M.carrier),
      (BraidRep.tensorPow circle k).orientation.Preserves M.orientation d := by
  obtain ⟨k, -, d, hd, -⟩ := exists_isGeometric_labeling M
  exact ⟨k, d, hd⟩

/-- An orientation-preserving diffeomorphism `d` of the circle is isotopic to the identity:
there is a diffeomorphism of the cylinder `[0, 1] × S¹` which preserves the levels, is the
identity on the levels `s ≤ 1/3` and acts by `d` on the levels `s ≥ 2/3`. -/
theorem exists_isotopy_of_preserves (d : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle)
    (hd : circle.orientation.Preserves circle.orientation d) :
    ∃ Ψ : (Set.Icc (0 : ℝ) 1 × Circle) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), (𝓡∂ 1).prod (𝓡 1)⟯
        (Set.Icc (0 : ℝ) 1 × Circle),
      (∀ p, (Ψ p).1 = p.1) ∧
        (∀ p : Set.Icc (0 : ℝ) 1 × Circle, (p.1 : ℝ) ≤ 1 / 3 → Ψ p = p) ∧
        ∀ p : Set.Icc (0 : ℝ) 1 × Circle, 2 / 3 ≤ (p.1 : ℝ) → Ψ p = (p.1, d p.2) :=
  Circle.exists_diffeomorph_cylinder_of_preserves d hd

/-- The mapping class group of the oriented circle is trivial: in the bordism category the
morphism attached to an orientation-preserving diffeomorphism of the circle is the identity. -/
theorem mk_ofDiffeo_eq_id (d : circle.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ circle.carrier)
    (hd : circle.orientation.Preserves circle.orientation d) :
    (Hom.mk (ofDiffeo d hd) : circle ⟶ circle) = CategoryTheory.CategoryStruct.id circle :=
  mk_ofDiffeo_circle d hd

/-- A closed oriented one-manifold is identified with the circle in at most one way: two
orientation-preserving diffeomorphisms from the circle onto it give the same morphism of the
bordism category. -/
theorem mk_ofDiffeo_eq_mk_ofDiffeo {N : ClosedOrientedManifold 1}
    (f g : circle.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier)
    (hf : circle.orientation.Preserves N.orientation f)
    (hg : circle.orientation.Preserves N.orientation g) :
    (Hom.mk (ofDiffeo f hf) : circle ⟶ N) = Hom.mk (ofDiffeo g hg) :=
  mk_ofDiffeo_eq_of_circle f g hf hg

/-! ### Diffeomorphisms of two circles -/

section TwoCircles

open CategoryTheory MonoidalCategory

/-- An orientation-preserving diffeomorphism of the disjoint union of two circles which keeps
the first circle gives the identity morphism of the bordism category. -/
theorem mk_ofDiffeo_sum_eq_id_of_mem_range_inl
    (d : (circle.sum circle).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (circle.sum circle).carrier)
    (hd : (circle.sum circle).orientation.Preserves (circle.sum circle).orientation d)
    (h₀ : d (Sum.inl (1 : Circle)) ∈ Set.range (Sum.inl : Circle → Circle ⊕ Circle)) :
    (Hom.mk (ofDiffeo d hd) : circle ⊗ circle ⟶ circle ⊗ circle) = 𝟙 (circle ⊗ circle) := by
  have : ConnectedSpace circle.carrier := inferInstanceAs (ConnectedSpace Circle)
  obtain ⟨f₁, f₂, hf₁, hf₂, rfl⟩ :=
    ClosedOrientedManifold.exists_sumCongr_of_mem_range_inl d hd h₀
  have e := Hom.ofDiffeo_tensor_ofDiffeo f₁ hf₁ f₂ hf₂
  rw [Hom.ofDiffeo_circle, Hom.ofDiffeo_circle, Hom.id_tensor_id] at e
  exact e.symm

/-- An orientation-preserving diffeomorphism of the disjoint union of two circles which exchanges
the two circles gives the symmetry of the bordism category. -/
theorem mk_ofDiffeo_sum_eq_braiding_of_mem_range_inr
    (d : (circle.sum circle).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (circle.sum circle).carrier)
    (hd : (circle.sum circle).orientation.Preserves (circle.sum circle).orientation d)
    (h₀ : d (Sum.inl (1 : Circle)) ∈ Set.range (Sum.inr : Circle → Circle ⊕ Circle)) :
    (Hom.mk (ofDiffeo d hd) : circle ⊗ circle ⟶ circle ⊗ circle) = (β_ circle circle).hom := by
  obtain ⟨y, hy⟩ := h₀
  have hσ := ClosedOrientedManifold.preserves_sumComm circle circle
  have h1 := mk_ofDiffeo_sum_eq_id_of_mem_range_inl
    (d.trans (ClosedOrientedManifold.sumComm circle circle)) (preserves_trans hd hσ)
    ⟨y, by
      change Sum.inl y = Sum.swap (d (Sum.inl (1 : Circle)))
      rw [← hy]
      rfl⟩
  have h2 : (Hom.mk (ofDiffeo d hd) : circle ⊗ circle ⟶ circle ⊗ circle) ≫
      (β_ circle circle).hom = 𝟙 (circle ⊗ circle) :=
    (Hom.ofDiffeo_comp_ofDiffeo d hd _ hσ).trans h1
  calc (Hom.mk (ofDiffeo d hd) : circle ⊗ circle ⟶ circle ⊗ circle)
      = Hom.mk (ofDiffeo d hd) ≫ (β_ circle circle).hom ≫ (β_ circle circle).hom := by
        rw [SymmetricCategory.symmetry, Category.comp_id]
    _ = (β_ circle circle).hom := by
        rw [← Category.assoc, h2]
        exact Category.id_comp _

/-- The mapping class group of the disjoint union of two circles is the symmetric group on the
two circles: in the bordism category the morphism attached to an orientation-preserving
diffeomorphism of the union of two circles is the identity if the diffeomorphism keeps the two
circles, and the symmetry if it exchanges them. -/
theorem mk_ofDiffeo_sum_eq_id_or_braiding
    (d : (circle.sum circle).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (circle.sum circle).carrier)
    (hd : (circle.sum circle).orientation.Preserves (circle.sum circle).orientation d) :
    (Hom.mk (ofDiffeo d hd) : circle ⊗ circle ⟶ circle ⊗ circle) = 𝟙 (circle ⊗ circle) ∨
      (Hom.mk (ofDiffeo d hd) : circle ⊗ circle ⟶ circle ⊗ circle) = (β_ circle circle).hom := by
  rcases h : d (Sum.inl (1 : Circle)) with y | y
  · exact Or.inl (mk_ofDiffeo_sum_eq_id_of_mem_range_inl d hd ⟨y, h.symm⟩)
  · exact Or.inr (mk_ofDiffeo_sum_eq_braiding_of_mem_range_inr d hd ⟨y, h.symm⟩)

/-- The two classes of diffeomorphisms of the union of two circles are different: the symmetry
of two circles is not the identity. -/
theorem braiding_circle_ne_id : (β_ circle circle).hom ≠ 𝟙 (circle ⊗ circle) :=
  have : Nonempty circle.carrier := inferInstanceAs (Nonempty Circle)
  ClosedOrientedManifold.braiding_hom_ne_id circle

/-- The morphism attached to an orientation-preserving diffeomorphism of the union of two
circles is the identity exactly when the diffeomorphism keeps the two circles. -/
theorem mk_ofDiffeo_sum_eq_id_iff
    (d : (circle.sum circle).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ (circle.sum circle).carrier)
    (hd : (circle.sum circle).orientation.Preserves (circle.sum circle).orientation d) :
    (Hom.mk (ofDiffeo d hd) : circle ⊗ circle ⟶ circle ⊗ circle) = 𝟙 (circle ⊗ circle) ↔
      d (Sum.inl (1 : Circle)) ∈ Set.range (Sum.inl : Circle → Circle ⊕ Circle) := by
  refine ⟨fun h1 => ?_, mk_ofDiffeo_sum_eq_id_of_mem_range_inl d hd⟩
  rcases h : d (Sum.inl (1 : Circle)) with y | y
  · exact ⟨y, rfl⟩
  · exact absurd ((mk_ofDiffeo_sum_eq_braiding_of_mem_range_inr d hd ⟨y, h.symm⟩).symm.trans h1)
      braiding_circle_ne_id

end TwoCircles

end BordismB.CircleSanity
