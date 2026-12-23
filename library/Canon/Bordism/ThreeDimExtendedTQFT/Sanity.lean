/-
Tests for extended three-dimensional topological quantum field theories.
-/
import Canon.Bordism.ThreeDimExtendedTQFT
import Canon.Bordism.ExtendedTQFT.Sanity
import Canon.Bordism.TQFT.Sanity
import Canon.Bordism.ThreeDimTQFT.Sanity
import Canon.Lemmas.Bordism.ExtendedDuality

/-!
# Tests for `BordismB.ThreeDimExtendedTQFT`

* Examples: the trivial theory; for a unit `κ`, the theory of the empty 3-manifold, which sees
  the extension datum; every three-dimensional theory without extension data, so the theory of
  `n` colours, whose space of a connected surface has dimension `n`.
* For every theory: the pairing is nondegenerate on both sides, `-S` and `S` have spaces of one
  dimension, the empty surface has a line and disjoint unions multiply dimensions.
* The Maslov correction: on a torus two weightless cylinders compose to one of weight `1`.
* What is not a theory: planes on all surfaces, zero spaces on all surfaces, and families whose
  dimensions on a surface and on its opposite differ.
-/

noncomputable section

namespace BordismB.ThreeDimExtendedTQFTSanity

open scoped Manifold ContDiff TensorProduct
open AlgebraicTopology CategoryTheory MonoidalCategory ExtendedTQFTSanity Manifold.FlatTorus

variable {V : ExtendedSurface → Type*} [∀ S, AddCommGroup (V S)] [∀ S, Module ℂ (V S)]

/-! ### The surface with the opposite orientation and the bent cylinder -/

/-- Reversing twice gives the surface back. -/
theorem reverse_reverse (S : ExtendedSurface) : S.reverse.reverse = S := by
  obtain ⟨M, L, hL⟩ := S
  have h : M.reverse.reverse = M := ClosedOrientedManifold.reverse_reverse M
  unfold ExtendedSurface.reverse
  congr 1
  exact proof_irrel_heq _ _

/-- Reversal changes the sign of the intersection form and keeps the subspace isotropic. -/
theorem reverse_lagrangian_isotropic (S : ExtendedSurface)
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1)}
    (h : S.surface.IsCupPairing (p := 1) (q := 1) ℝ β) :
    S.reverse.surface.IsCupPairing (p := 1) (q := 1) ℝ
        (-β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1)) ∧
      ∀ a ∈ S.reverse.lagrangian, ∀ b ∈ S.reverse.lagrangian, -β a b = 0 := by
  refine ⟨h.reverse, fun a ha b hb => ?_⟩
  obtain ⟨γ, hγ, hL, -⟩ := S.isLagrangian
  rw [h.eq (k := 1) hγ, hL a ha b hb, neg_zero]

/-- The pairing of a theory, on vectors. -/
theorem pairing_apply (Z : ExtendedTQFTB V) (S : ExtendedSurface) (y : V S.reverse) (x : V S) :
    TensorProduct.curry (Z.unit.toLinearMap ∘ₗ Z.map (ExtendedBordismB.evaluation S) ∘ₗ
        (Z.tensor S.reverse S).toLinearMap) y x =
      Z.unit (Z.map (ExtendedBordismB.evaluation S) (Z.tensor S.reverse S (y ⊗ₜ[ℂ] x))) :=
  rfl

/-! ### Examples -/

/-- Every symmetric monoidal functor on representatives has finite values and perfect bent
pairings, so it is an extended theory: the two axioms follow from the others. -/
def ofExtendedTQFTB (Z : ExtendedTQFTB V) : ThreeDimExtendedTQFT V where
  toExtendedTQFTB := Z
  finiteDimensional S := (Z.finiteDimensional_and_bijective_pairing S).1
  bijective_pairing S := (Z.finiteDimensional_and_bijective_pairing S).2

/-- The trivial theory: a line for every surface. -/
def trivialTheory : ThreeDimExtendedTQFT fun _ : ExtendedSurface => ℂ :=
  ofExtendedTQFTB trivial

/-- A surface and the same surface with the opposite orientation are empty together. -/
theorem isEmpty_reverse_iff (S : ExtendedSurface) :
    IsEmpty S.reverse.surface.carrier ↔ IsEmpty S.surface.carrier :=
  Iff.rfl

/-- The bent cylinder over a surface without points has no points. -/
theorem isEmpty_evaluation (S : ExtendedSurface) (h : IsEmpty S.surface.carrier) :
    IsEmpty (ExtendedBordismB.evaluation S).toBordismB.carrier :=
  isEmpty_cylinder_carrier S.surface h

/-- In the theory of the empty 3-manifold the pairing of a surface without points multiplies the
two values: the weight of the bent cylinder is `0`. -/
theorem anomaly_pairing_apply (κ : ℂˣ) (S : ExtendedSurface) (h : IsEmpty S.surface.carrier)
    (y : AnomalySpace S.reverse) (x : AnomalySpace S) :
    TensorProduct.curry ((anomaly κ).unit.toLinearMap ∘ₗ
        (anomaly κ).map (ExtendedBordismB.evaluation S) ∘ₗ
        ((anomaly κ).tensor S.reverse S).toLinearMap) y x =
      y ⟨h⟩ * x ⟨h⟩ := by
  have hs : IsEmpty (S.reverse.sum S).surface.carrier :=
    ⟨fun z => Sum.elim h.false h.false z⟩
  exact (anomalyMap_apply_of_weight_eq_zero κ (ExtendedBordismB.evaluation S)
      (isEmpty_evaluation S h) rfl _ ⟨hs⟩ ⟨inferInstance⟩).trans
    (anomalyTensor_tmul S.reverse S y x ⟨hs⟩ ⟨h⟩ ⟨h⟩)

/-- **The theory of the empty 3-manifold**: for a unit `κ` a line on the surfaces without points,
zero on the others. -/
def anomalyTheory (κ : ℂˣ) : ThreeDimExtendedTQFT AnomalySpace :=
  ofExtendedTQFTB (anomaly κ)

/-- **The extension datum is seen**: for `κ = 2` the empty 3-manifold has the value `1` with the
weight `0` and `2` with the weight `1`, so a theory need not factor through plain cobordisms. -/
theorem exists_sees_weight :
    ∃ (V : ExtendedSurface → Type) (_ : ∀ S, AddCommGroup (V S)) (_ : ∀ S, Module ℂ (V S))
      (Z : ThreeDimExtendedTQFT V),
      ∃ (S S' : ExtendedSurface) (W W' : ExtendedBordismB S S'),
        W.toBordismB = W'.toBordismB ∧ Z.map W ≠ Z.map W' := by
  have h2 : IsUnit (2 : ℂ) := isUnit_iff_ne_zero.2 two_ne_zero
  refine ⟨AnomalySpace, inferInstance, inferInstance, anomalyTheory h2.unit,
    ExtendedSurface.empty, ExtendedSurface.empty, ⟨emptyBordism _ _, 0⟩, ⟨emptyBordism _ _, 1⟩,
    rfl, fun h => ?_⟩
  have h0 := zOf_anomaly_emptyBordism h2.unit 0
  have h1 := zOf_anomaly_emptyBordism h2.unit 1
  rw [zOf] at h0 h1
  rw [show (anomaly h2.unit).map _ = (anomaly h2.unit).map _ from h] at h0
  rw [h0] at h1
  simp at h1

/-- **The weight `0` of the bent cylinder matters**: a theory can give the same bordism with the
weight `1` another pairing. -/
theorem exists_map_ne_map_evaluation :
    ∃ (V : ExtendedSurface → Type) (_ : ∀ S, AddCommGroup (V S)) (_ : ∀ S, Module ℂ (V S))
      (Z : ThreeDimExtendedTQFT V) (S : ExtendedSurface),
      Z.map ⟨(ExtendedBordismB.evaluation S).toBordismB, 1⟩ ≠
        Z.map (ExtendedBordismB.evaluation S) := by
  let κ : ℂˣ := Units.mk0 2 two_ne_zero
  refine ⟨AnomalySpace, inferInstance, inferInstance, anomalyTheory κ, ExtendedSurface.empty,
    fun h => ?_⟩
  have hE : IsEmpty ExtendedSurface.empty.surface.carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)
  have hW := isEmpty_evaluation ExtendedSurface.empty hE
  have hs : IsEmpty (ExtendedSurface.empty.reverse.sum ExtendedSurface.empty).surface.carrier :=
    ⟨fun z => Sum.elim hE.false hE.false z⟩
  have h1 := congrFun (LinearMap.congr_fun h fun _ => 1) ⟨hE⟩
  have h2 := anomalyMap_apply_of_isEmpty κ
    ⟨(ExtendedBordismB.evaluation ExtendedSurface.empty).toBordismB, 1⟩ hW (fun _ => 1) ⟨hs⟩ ⟨hE⟩
  have h3 := anomalyMap_apply_of_weight_eq_zero κ
    (ExtendedBordismB.evaluation ExtendedSurface.empty) hW rfl (fun _ => 1) ⟨hs⟩ ⟨hE⟩
  have h4 := h2.symm.trans (h1.trans h3)
  simp [κ] at h4

/-- **Every theory without extension data is one with them**: forget the Lagrangian subspaces and
the weights. -/
def ofThreeDimTQFT (Z : ThreeDimTQFT) :
    ThreeDimExtendedTQFT fun S : ExtendedSurface => Z.obj S.surface :=
  ofExtendedTQFTB (ofTQFT Z.toTQFT)

/-- Without extension data the bent pairing is the pairing of the plain theory. -/
theorem ofThreeDimTQFT_pairing (Z : ThreeDimTQFT) (S : ExtendedSurface) :
    ∃ e : Z.obj S.surface.reverse ≃ₗ[ℂ] Module.Dual ℂ (Z.obj S.surface), ∀ y x, e y x =
      (ofThreeDimTQFT Z).unit ((ofThreeDimTQFT Z).map (ExtendedBordismB.evaluation S)
        ((ofThreeDimTQFT Z).tensor S.reverse S (y ⊗ₜ[ℂ] x))) := by
  obtain ⟨e, he⟩ := ThreeDimTQFTSanity.exists_dualEquiv Z S.surface
  exact ⟨e, fun y x => he y x⟩

/-- **The theory of `n` colours** is extended, with an `n`-dimensional space for every connected
surface, for instance the sphere. -/
theorem exists_colouring (n : ℕ) :
    ∃ (V : ExtendedSurface → Type) (_ : ∀ S, AddCommGroup (V S)) (_ : ∀ S, Module ℂ (V S))
      (_ : ThreeDimExtendedTQFT V),
      (∀ S : ExtendedSurface, ConnectedSpace S.surface.carrier →
        Module.finrank ℂ (V S) = n) ∧
      Module.finrank ℂ (V extendedTwoSphere) = n := by
  obtain ⟨Z, hZ, hs, -⟩ := ThreeDimTQFTSanity.exists_colouring n
  exact ⟨_, _, _, ofThreeDimTQFT Z, fun S h => hZ S.surface h, hs⟩

/-- The trivial theory exists: a line for every surface. -/
theorem nonempty_line : Nonempty (ThreeDimExtendedTQFT fun _ : ExtendedSurface => ℂ) :=
  ⟨trivialTheory⟩

/-- State spaces need not be lines. -/
theorem exists_finrank_eq_two :
    ∃ (V : ExtendedSurface → Type) (_ : ∀ S, AddCommGroup (V S)) (_ : ∀ S, Module ℂ (V S))
      (_ : ThreeDimExtendedTQFT V) (S : ExtendedSurface), Module.finrank ℂ (V S) = 2 := by
  obtain ⟨V, _, _, Z, -, hs⟩ := exists_colouring 2
  exact ⟨V, _, _, Z, extendedTwoSphere, hs⟩

/-- The bent cylinder is balanced: turning it over keeps its weight. -/
theorem weight_reverse_evaluation (S : ExtendedSurface) :
    (ExtendedBordismB.evaluation S).reverse.weight = (ExtendedBordismB.evaluation S).weight :=
  neg_zero

/-! ### Every theory -/

/-- The pairing finds every vector of `V S`: a vector that pairs to zero with all of `V (-S)` is
zero. -/
theorem eq_zero_of_forall_pairing (Z : ThreeDimExtendedTQFT V) (S : ExtendedSurface) (x : V S)
    (h : ∀ y : V S.reverse,
      Z.unit (Z.map (ExtendedBordismB.evaluation S) (Z.tensor S.reverse S (y ⊗ₜ[ℂ] x))) = 0) :
    x = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff ℂ x).1 fun f => ?_
  obtain ⟨y, rfl⟩ := (Z.bijective_pairing S).2 f
  exact h y

/-- The pairing finds every vector of `V (-S)`. -/
theorem eq_zero_of_forall_pairing_reverse (Z : ThreeDimExtendedTQFT V) (S : ExtendedSurface)
    (y : V S.reverse)
    (h : ∀ x : V S,
      Z.unit (Z.map (ExtendedBordismB.evaluation S) (Z.tensor S.reverse S (y ⊗ₜ[ℂ] x))) = 0) :
    y = 0 :=
  (injective_iff_map_eq_zero _).1 (Z.bijective_pairing S).1 y (LinearMap.ext h)

/-- `V (-S)` and `V S` have one dimension. -/
theorem finrank_reverse (Z : ThreeDimExtendedTQFT V) (S : ExtendedSurface) :
    Module.finrank ℂ (V S.reverse) = Module.finrank ℂ (V S) := by
  have := Z.finiteDimensional S
  rw [(LinearEquiv.ofBijective _ (Z.bijective_pairing S)).finrank_eq,
    Subspace.dual_finrank_eq]

/-- The empty surface has a line. -/
theorem finrank_obj_empty (Z : ThreeDimExtendedTQFT V) :
    Module.finrank ℂ (V ExtendedSurface.empty) = 1 :=
  finrank_empty Z.toExtendedTQFTB

/-- Multiplicativity: dimensions multiply under disjoint union. -/
theorem finrank_obj_sum (Z : ThreeDimExtendedTQFT V) (S S' : ExtendedSurface) :
    Module.finrank ℂ (V (S.sum S')) = Module.finrank ℂ (V S) * Module.finrank ℂ (V S') :=
  finrank_sum Z.toExtendedTQFTB S S'

/-- A diffeomorphism class has one map: gluing a cylinder to a bordism changes no value. -/
theorem map_gluing_cylinder (Z : ThreeDimExtendedTQFT V) {S T : ExtendedSurface}
    (W X : ExtendedBordismB S T) {j₁ : _ → X.toBordismB.carrier} {j₂ : _ → X.toBordismB.carrier}
    (h : W.IsGluing (ExtendedBordismB.cylinder T.surface T.isLagrangian T.isLagrangian) X j₁ j₂) :
    Z.map X = Z.map W := by
  rw [Z.map_gluing _ _ _ _ _ h, Z.map_cylinder]
  exact LinearMap.id_comp _

/-- **The Maslov correction is part of the law of composition.**  On the torus take the lines of
the first winding class, of the second and of their sum.  In every theory the composite of the
maps of the two weightless cylinders, from the first line to the second and from the second to the
third, is the map of a cylinder of weight `1`, not `0`. -/
theorem exists_map_comp_flatTorus (Z : ThreeDimExtendedTQFT V) :
    ∃ X : ExtendedBordismB (extendedTorus (windingClassOne ℝ) (windingClassOne_ne_zero ℝ))
        (extendedTorus (windingClassOne ℝ + windingClassTwo ℝ)
          windingClassOne_add_windingClassTwo_ne_zero),
      X.weight = 1 ∧ X.toBordismB.Equiv (BordismB.cylinder flatTorus) ∧
      Z.map X =
        Z.map (ExtendedBordismB.mappingCylinder
          (S := extendedTorus (windingClassTwo ℝ) (windingClassTwo_ne_zero ℝ))
          (S' := extendedTorus (windingClassOne ℝ + windingClassTwo ℝ)
            windingClassOne_add_windingClassTwo_ne_zero)
          (Diffeomorph.refl (𝓡 2) flatTorus.carrier ∞)
          (preserves_refl flatTorus)) ∘ₗ
        Z.map (ExtendedBordismB.mappingCylinder
          (S := extendedTorus (windingClassOne ℝ) (windingClassOne_ne_zero ℝ))
          (S' := extendedTorus (windingClassTwo ℝ) (windingClassTwo_ne_zero ℝ))
          (Diffeomorph.refl (𝓡 2) flatTorus.carrier ∞)
          (preserves_refl flatTorus)) := by
  obtain ⟨⟨X, j₁, j₂, h⟩, hX⟩ := exists_isGluing_mappingCylinder_flatTorus
  exact ⟨X, (hX X j₁ j₂ h).1, (hX X j₁ j₂ h).2, Z.map_gluing _ _ X j₁ j₂ h⟩

/-- The weight is no bare exponent: no theory on lines multiplies every bordism by `κ ^ weight`
with `κ ≠ 1`, since weights do not add up on gluing along a torus. -/
theorem not_forall_map_eq_zpow (κ : ℂˣ) (hκ : κ ≠ 1)
    (Z : ThreeDimExtendedTQFT fun _ : ExtendedSurface => ℂ) :
    ¬ ∀ (S S' : ExtendedSurface) (W : ExtendedBordismB S S'),
      Z.map W = ((κ ^ W.weight : ℂˣ) : ℂ) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ) := by
  intro h
  obtain ⟨X, hw, -, hX⟩ := exists_map_comp_flatTorus Z
  rw [h, h, h, hw] at hX
  have h1 := LinearMap.congr_fun hX 1
  simp [ExtendedBordismB.mappingCylinder] at h1
  exact hκ h1

/-! ### What is not a theory -/

/-- Planes on all surfaces carry no theory. -/
theorem isEmpty_plane : IsEmpty (ThreeDimExtendedTQFT fun _ : ExtendedSurface => ℂ × ℂ) :=
  ⟨fun Z => isEmpty_extendedTQFT_plane.false Z.toExtendedTQFTB⟩

/-- A family whose dimension at a surface differs from that at its opposite carries no theory. -/
theorem isEmpty_of_finrank_reverse_ne (S : ExtendedSurface)
    (h : Module.finrank ℂ (V S.reverse) ≠ Module.finrank ℂ (V S)) :
    IsEmpty (ThreeDimExtendedTQFT V) :=
  ⟨fun Z => h (finrank_reverse Z S)⟩

end BordismB.ThreeDimExtendedTQFTSanity

end
