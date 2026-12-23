import Canon.AlgebraicTopology.TQFT.Invertible.CentralExtension
import Canon.Bordism.P1.Category
import Canon.Lemmas.Bordism.P1.FramedSphere
import Canon.Lemmas.Bordism.P1.SurfaceStructure
import Canon.Lemmas.FurtherNotions.P1Number.Caps

/-!
# Tests of the `p₁`-structure bordisms

Every closed oriented surface has a `p₁`-structure, and every bordism between surfaces with
`p₁`-structure carries one that restricts to theirs; turning the structure of an end breaks the
restriction. Two bordisms can be glued, the class of the result depends on their classes only, and
gluing is associative with the product cylinders as units. Homotopic structures, such as two
different ones on the 3-sphere, give the same morphism.
-/

noncomputable section

namespace P1BordismSanity

open Manifold Module Set BordismB P1Cylinder P1Sphere
open scoped Manifold ContDiff Topology

variable {M N P Q : P1Surface}

/-! ### Surfaces -/

/-- The sphere with the `p₁`-structure of its embedding in `ℝ³`. -/
def sphereSurface : P1Surface where
  manifold := { carrier := S2, orientation := sphereOrientation 2 }
  p1Structure := P1Sphere.sphere

/-- Every closed oriented surface has a `p₁`-structure. -/
theorem exists_surface (M : ClosedOrientedManifold 2) : ∃ S : P1Surface, S.manifold = M :=
  (nonempty_p1Structure M).elim fun α => ⟨⟨M, α⟩, rfl⟩

/-- The line followed by a positive basis of the surface goes to vectors of positive
determinant. -/
theorem det_pos (M : P1Surface) (y : M.manifold.carrier)
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) y))
    (hb : b.orientation = M.manifold.orientation.toFun y) :
    0 < (Matrix.of fun i j => M.p1Structure.toFun y
      (stabilizedFrame M.p1Structure.add_finrank b j) i).det.re := by
  obtain ⟨r, -, hr, h⟩ := M.p1Structure.det_sign y b
  rw [h, Complex.ofReal_re]
  exact hr.2 hb

/-! ### Bordisms -/

/-- Every oriented bordism between surfaces with `p₁`-structure carries a `p₁`-structure that
restricts to those of its ends. -/
theorem exists_cobordism (W : BordismB M.manifold N.manifold) :
    ∃ X : P1Cobordism M N, X.bordism = W :=
  FurtherNotions.P1.exists_p1Cobordism W

/-- Every surface with `p₁`-structure has a bordism with `p₁`-structure to itself. -/
theorem nonempty_idCobordism (M : P1Surface) : Nonempty (P1Cobordism M M) :=
  ⟨.cylinder M⟩

/-- The same sphere with the structure turned by the diagonal matrix `(i, -i, 1)`. -/
def turnedSphere : P1Surface where
  manifold := sphereSurface.manifold
  p1Structure := P1Sphere.sphere.twist (fun _ => turn) continuous_const fun _ => hasPosDet_turn

/-- The two structures of the sphere differ at the pole. -/
theorem sphere_ne_turnedSphere :
    ∃ u, turnedSphere.p1Structure.toFun pole u ≠ sphereSurface.p1Structure.toFun pole u := by
  let e : (Fin 1 → ℝ) × EuclideanSpace ℝ (Fin 2) := (Pi.single 0 1, 0)
  have he : P1Sphere.sphere.toFun pole e 0 = 1 := by
    refine (congrFun (sphere_apply pole (Pi.single 0 1) 0) 0).trans ?_
    rw [map_zero]
    simp [toC, pole]
  refine ⟨e, fun h => ?_⟩
  have h0 : turn.mulVec (P1Sphere.sphere.toFun pole e) 0 = 1 := (congrFun h 0).trans he
  rw [turn, Matrix.mulVec_diagonal, he] at h0
  exact absurd (congrArg Complex.re h0) (by simp)

/-- The outgoing end fixes the structure: no bordism to the turned sphere has the values of the
first one there. -/
theorem not_restrict_outCollar : ¬ ∃ W : P1Cobordism sphereSurface turnedSphere, ∀ u,
    W.p1Structure.toFun (W.bordism.outCollar (halfLineMk 0, pole))
      (0, stableEndMap W.bordism.outCollar (-1) pole u) = P1Sphere.sphere.toFun pole u := by
  rintro ⟨W, hW⟩
  obtain ⟨u, hu⟩ := sphere_ne_turnedSphere
  exact hu ((W.restrict_outCollar pole u).symm.trans (hW u))

/-- The incoming end fixes the structure as well. -/
theorem not_restrict_inCollar : ¬ ∃ W : P1Cobordism turnedSphere sphereSurface, ∀ u,
    W.p1Structure.toFun (W.bordism.inCollar (halfLineMk 0, pole))
      (0, stableEndMap W.bordism.inCollar 1 pole u) = P1Sphere.sphere.toFun pole u := by
  rintro ⟨W, hW⟩
  obtain ⟨u, hu⟩ := sphere_ne_turnedSphere
  exact hu ((W.restrict_inCollar pole u).symm.trans (hW u))

/-! ### Gluing -/

/-- Two bordisms with `p₁`-structure can be glued along their common end. -/
theorem exists_isGluing (W₁ : P1Cobordism M N) (W₂ : P1Cobordism N P) :
    ∃ (X : P1Cobordism M P) (j₁ : W₁.bordism.carrier → X.bordism.carrier)
      (j₂ : W₂.bordism.carrier → X.bordism.carrier), W₁.IsGluing W₂ X j₁ j₂ :=
  P1CobordismClass.exists_isGluing W₁ W₂

/-- The class of a gluing depends on the classes of its parts only. -/
theorem mk_eq_of_isGluing {W₁ W₁' : P1Cobordism M N} {W₂ W₂' : P1Cobordism N P}
    {X X' : P1Cobordism M P} {j₁ : W₁.bordism.carrier → X.bordism.carrier}
    {j₂ : W₂.bordism.carrier → X.bordism.carrier} {j₁' : W₁'.bordism.carrier → X'.bordism.carrier}
    {j₂' : W₂'.bordism.carrier → X'.bordism.carrier} (h : W₁.IsGluing W₂ X j₁ j₂)
    (h' : W₁'.IsGluing W₂' X' j₁' j₂') (e₁ : W₁.Equiv W₁') (e₂ : W₂.Equiv W₂') :
    (Quot.mk _ X : P1CobordismClass M P) = Quot.mk _ X' :=
  Quot.sound (h.equiv_of_equiv h' e₁ e₂)

/-- Gluing is associative. -/
theorem exists_isGluing_assoc {W₁ : P1Cobordism M N} {W₂ : P1Cobordism N P} {W₃ : P1Cobordism P Q}
    {X₁₂ : P1Cobordism M P} {X₂₃ : P1Cobordism N Q} {Z : P1Cobordism M Q}
    {i₁ : W₁.bordism.carrier → X₁₂.bordism.carrier} {i₂ : W₂.bordism.carrier → X₁₂.bordism.carrier}
    {l₂ : W₂.bordism.carrier → X₂₃.bordism.carrier} {l₃ : W₃.bordism.carrier → X₂₃.bordism.carrier}
    {k₁₂ : X₁₂.bordism.carrier → Z.bordism.carrier} {k₃ : W₃.bordism.carrier → Z.bordism.carrier}
    (h₁₂ : W₁.IsGluing W₂ X₁₂ i₁ i₂) (h₂₃ : W₂.IsGluing W₃ X₂₃ l₂ l₃)
    (h : X₁₂.IsGluing W₃ Z k₁₂ k₃) :
    ∃ (k₁ : W₁.bordism.carrier → Z.bordism.carrier) (k₂₃ : X₂₃.bordism.carrier → Z.bordism.carrier),
      W₁.IsGluing X₂₃ Z k₁ k₂₃ :=
  ⟨_, _, h₁₂.assoc h₂₃ h⟩

/-- Gluing a product cylinder to either end changes nothing. -/
theorem exists_isGluing_cylinder (W : P1Cobordism M N) :
    (∃ (j₁ : (P1Cobordism.cylinder M).bordism.carrier → W.bordism.carrier)
      (j₂ : W.bordism.carrier → W.bordism.carrier), (P1Cobordism.cylinder M).IsGluing W W j₁ j₂) ∧
    ∃ (j₁ : W.bordism.carrier → W.bordism.carrier)
      (j₂ : (P1Cobordism.cylinder N).bordism.carrier → W.bordism.carrier),
      W.IsGluing (P1Cobordism.cylinder N) W j₁ j₂ :=
  ⟨W.exists_isGluing_cylinder_self, W.exists_isGluing_self_cylinder⟩

/-- A gluing stays one when its structure is moved by a homotopy relative to the boundary. -/
theorem isGluing_of_homotopic {W₁ : P1Cobordism M N} {W₂ : P1Cobordism N P} {X : P1Cobordism M P}
    {j₁ : W₁.bordism.carrier → X.bordism.carrier} {j₂ : W₂.bordism.carrier → X.bordism.carrier}
    (h : W₁.IsGluing W₂ X j₁ j₂) (θ : P1Lift X.bordism.orientation 0)
    (hθ : X.p1Structure.Homotopic θ) (hi ho) :
    W₁.IsGluing W₂ ⟨X.bordism, θ, hi, ho⟩ j₁ j₂ := by
  obtain ⟨hX, φ, hφ, h₁, h₂⟩ := h
  exact ⟨hX, φ, P1Lift.homotopic_equivalence.trans
    (P1Lift.homotopic_equivalence.symm hθ) hφ, h₁, h₂⟩

/-- A constant map of a bordism with two points is no gluing map. -/
theorem not_isGluing_const {W₁ : P1Cobordism M N} {W₂ : P1Cobordism N P} {X : P1Cobordism M P}
    (x : X.bordism.carrier) (w w' : W₁.bordism.carrier) (hw : w ≠ w')
    (j₂ : W₂.bordism.carrier → X.bordism.carrier) : ¬ W₁.IsGluing W₂ X (fun _ => x) j₂ :=
  fun h => hw (h.1.injective_left rfl)

/-! ### Classes -/

/-- Structures on one bordism homotopic relative to the boundary give the same morphism. -/
theorem mk_eq_of_homotopic (B : BordismB M.manifold N.manifold)
    (θ θ' : P1Lift B.orientation 0) (hi ho hi' ho') (h : θ.Homotopic θ') :
    (Quot.mk _ ⟨B, θ, hi, ho⟩ : P1CobordismClass M N) = Quot.mk _ ⟨B, θ', hi', ho'⟩ := by
  refine Quot.sound ⟨Diffeomorph.refl _ _ _, fun x => B.orientation.preservesAt_id x,
    ⟨1, one_pos, fun _ _ => rfl⟩, ⟨1, one_pos, fun _ _ => rfl⟩, θ', fun x u => ?_, h⟩
  change _ = θ'.toFun x (u.1, mfderiv (𝓡∂ 3) (𝓡∂ 3) id x u.2)
  rw [mfderiv_id]
  rfl

/-- The 3-sphere with the `p₁`-structure of its quaternion frame, as a closed bordism. -/
def closedSphere : P1Cobordism P1Surface.empty P1Surface.empty where
  bordism := BordismB.sphere 2
  p1Structure := sphereStructure
  restrict_inCollar y := isEmptyElim y
  restrict_outCollar y := isEmptyElim y

/-- The 3-sphere with the structure turned by the diagonal matrix `(i, -i, 1)`. -/
def closedTurnedSphere : P1Cobordism P1Surface.empty P1Surface.empty where
  bordism := BordismB.sphere 2
  p1Structure := sphereStructure.twist (fun _ => turn) continuous_const fun _ => hasPosDet_turn
  restrict_inCollar y := isEmptyElim y
  restrict_outCollar y := isEmptyElim y

/-- The two structures of the 3-sphere give the same morphism. -/
theorem mk_closedSphere_eq : (Quot.mk _ closedSphere : P1CobordismClass _ _) =
    Quot.mk _ closedTurnedSphere :=
  mk_eq_of_homotopic _ _ _ _ _ _ _ sphereStructure.homotopic_twist_turn

/-! ### The oriented bordism category -/

/-- Forgetting the structure gives the class of the oriented bordism. -/
theorem forget_mk (W : P1Cobordism M N) :
    P1CobordismClass.forget (Quot.mk _ W) = Hom.mk W.bordism := rfl

/-- Every morphism of the oriented bordism category is the image of one with `p₁`-structure. -/
theorem surjective_forget (M N : P1Surface) :
    Function.Surjective (P1CobordismClass.forget (M := M) (N := N)) := by
  intro f
  obtain ⟨W, rfl⟩ := Quotient.exists_rep f
  obtain ⟨X, rfl⟩ := exists_cobordism W
  exact ⟨Quot.mk _ X, rfl⟩

/-- A composite forgets to the composite in the oriented bordism category. -/
theorem forget_of_isGluing {W₁ : P1Cobordism M N} {W₂ : P1Cobordism N P} {X : P1Cobordism M P}
    {j₁ : W₁.bordism.carrier → X.bordism.carrier} {j₂ : W₂.bordism.carrier → X.bordism.carrier}
    (h : W₁.IsGluing W₂ X j₁ j₂) :
    (P1CobordismClass.forget (Quot.mk _ W₁)).comp (P1CobordismClass.forget (Quot.mk _ W₂)) =
      P1CobordismClass.forget (Quot.mk _ X) :=
  Hom.comp_eq_of_isComp ⟨_, _, _, j₁, j₂, rfl, rfl, rfl, h.1⟩

end P1BordismSanity

end
