/-
Tests of surfaces with a spin structure and a p₁-structure.
-/
import Canon.Bordism.SpinBordism.Sanity
import Canon.Bordism.SpinP1Bordism.Surface
import Canon.Lemmas.Bordism.P1.Coherence
import Canon.Lemmas.Bordism.P1.SurfaceStructure
import Canon.Lemmas.FurtherTheory.SphereSpin
import Canon.Lemmas.Manifold.P1Sphere

/-!
# Tests of surfaces with a spin structure and a p₁-structure

* Examples: the 2-sphere, and every closed oriented surface with a spin structure, such as the flat
  torus with any of its spin structures; the spin structure and the p₁-structure are two data, each
  of which may change while the other stays.
* Disjoint unions: two surfaces have exactly one; it is associative and commutative.
* The surface without points has one pair of structures only; it is the unit of the disjoint union
  on both sides, and up to diffeomorphism the only one.
-/

noncomputable section

namespace BordismB.SpinP1BordismSanity

open Manifold Manifold.OrientedFrameBundle Module
open scoped Manifold ContDiff

/-- The p₁-structure of a disjoint union pulls back to those of the parts. -/
theorem isPullback_sum {n k : ℕ} {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {M M' : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] [TopologicalSpace M'] [ChartedSpace H M']
    [IsManifold I 1 M'] {o : Manifold.Orientation I M} {o' : Manifold.Orientation I M'}
    (α : P1Lift o k) (β : P1Lift o' k) :
    α.IsPullback Sum.inl (α.sum β) ∧ β.IsPullback Sum.inr (α.sum β) :=
  ⟨fun x u => congrArg (fun v => α.toFun x (u.1, v))
      (mfderiv_inl_apply (E := EuclideanSpace ℝ (Fin n)) x u.2).symm,
    fun x u => congrArg (fun v => β.toFun x (u.1, v))
      (mfderiv_inr_apply (E := EuclideanSpace ℝ (Fin n)) x u.2).symm⟩

/-- The surface without points carries one pair of structures only. -/
theorem eq_empty (S : SpinP1Surface) (h : S.manifold = ClosedOrientedManifold.empty 2) :
    S = SpinP1Surface.empty := by
  obtain ⟨M, α, σ⟩ := S
  obtain rfl : M = ClosedOrientedManifold.empty 2 := h
  have : IsEmpty (ClosedOrientedManifold.empty 2).carrier := ExtendedSurface.isEmpty_surface_empty
  obtain rfl : α = SpinP1Surface.empty.p1Structure :=
    P1Lift.ext_toFun (funext fun x => isEmptyElim x)
  exact congrArg (SpinP1Surface.mk _ _) (RigidSpinStructure.eq_of_isEmpty σ _)

/-- The empty surface has no points. -/
theorem isEmpty_empty : IsEmpty (∅ : SpinP1Surface).manifold.carrier :=
  ExtendedSurface.isEmpty_surface_empty

/-- Two surfaces with both structures have exactly one disjoint union. -/
theorem existsUnique_isSum (S S' : SpinP1Surface) :
    ∃! τ : RigidSpinStructure (S.manifold.sum S'.manifold).orientation ×
      P1Lift (S.manifold.sum S'.manifold).orientation 1, S.IsSum S' τ.1 τ.2 := by
  obtain ⟨L, hL⟩ := SpinBordismSanity.exists_isLagrangianB S.manifold
  obtain ⟨L', hL'⟩ := SpinBordismSanity.exists_isLagrangianB S'.manifold
  obtain ⟨σ, hσ, hσu⟩ := SpinBordismSanity.existsUnique_isSum ⟨⟨S.manifold, L, hL⟩, S.spin⟩
    ⟨⟨S'.manifold, L', hL'⟩, S'.spin⟩
  obtain ⟨α, hα, hαu⟩ := P1Lift.existsUnique_sum S.p1Structure S'.p1Structure
  exact ⟨(σ, α), ⟨hσ, hα⟩, fun τ hτ => Prod.ext (hσu _ hτ.1) (hαu _ hτ.2)⟩

end BordismB.SpinP1BordismSanity

namespace Supplements.SpinP1SurfaceSanity

open BordismB Manifold Module
open scoped Manifold ContDiff

/-! ### Surfaces -/

/-- **Every closed oriented surface with a spin structure has a p₁-structure.** -/
theorem exists_toSpinSurface_eq (S : SpinSurface) : ∃ T : SpinP1Surface, T.toSpinSurface = S :=
  (nonempty_p1Structure S.surface).elim fun α => ⟨⟨S.surface, α, S.spin⟩, rfl⟩

/-- The 2-sphere with given structures. -/
def onSphere (α : P1Lift (sphereOrientation 2) 1) (σ : RigidSpinStructure (sphereOrientation 2)) :
    SpinP1Surface where
  manifold :=
    { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
      orientation := sphereOrientation 2 }
  p1Structure := α
  spin := σ

/-- **The 2-sphere** has a spin structure and the p₁-structure of its embedding in space, which
carries a multiple of the line and a tangent vector to their sum.  The p₁-structure is a datum of
its own: there is another one. -/
theorem exists_onSphere_ne : ∃ (α β : P1Lift (sphereOrientation 2) 1) (σ : _),
    (∀ x u i, α.toFun x u i = ((u.1 0 • (x : EuclideanSpace ℝ (Fin 3)) +
      mvfderiv (𝓡 2) (Subtype.val : _ → EuclideanSpace ℝ (Fin 3)) x u.2) i : ℝ)) ∧
    onSphere α σ ≠ onSphere β σ := by
  let β := P1Sphere.sphere.twist (fun _ => P1Sphere.turn) continuous_const
    fun _ => P1Sphere.hasPosDet_turn
  refine ⟨P1Sphere.sphere, β, Sphere.nonempty_rigidSpinStructure.some, fun _ _ _ => rfl,
    fun h => ?_⟩
  have h0 : P1Sphere.sphere = β := by
    unfold onSphere at h
    injection h
  let e : (Fin 1 → ℝ) × EuclideanSpace ℝ (Fin 2) := (Pi.single 0 1, 0)
  have h1 : P1Sphere.sphere.toFun P1Sphere.pole e 0 = 1 := by
    refine (congrFun (P1Sphere.sphere_apply P1Sphere.pole (Pi.single 0 1) 0) 0).trans ?_
    rw [map_zero]
    simp [P1Sphere.toC, P1Sphere.pole]
  have h2 : P1Sphere.sphere.toFun P1Sphere.pole e 0 =
      (P1Sphere.turn.mulVec (P1Sphere.sphere.toFun P1Sphere.pole e)) 0 :=
    congrArg (fun α : P1Lift (sphereOrientation 2) 1 => α.toFun P1Sphere.pole e 0) h0
  rw [P1Sphere.turn, Matrix.mulVec_diagonal, h1] at h2
  exact absurd (congrArg Complex.re h2) (by simp)

/-- The spin structure is a datum of its own: on the flat torus with one p₁-structure there are two
that are not isomorphic. -/
theorem exists_not_isPullback_id :
    ∃ S S' : SpinP1Surface, ∃ h : S.manifold = S'.manifold, HEq S.p1Structure S'.p1Structure ∧
      ¬ (h ▸ S.spin).IsPullback id S'.spin ∅ := by
  obtain ⟨σ, σ', h⟩ := SpinBordismSanity.exists_not_isomorphic_flatTorus
  obtain ⟨α⟩ := nonempty_p1Structure flatTorus
  exact ⟨⟨flatTorus, α, σ⟩, ⟨flatTorus, α, σ'⟩, rfl, .rfl, h⟩

/-! ### The unit -/

/-- **The empty surface is a left unit** for the disjoint union: dropping it is a diffeomorphism
that carries both structures of the disjoint union to those of `S`. -/
theorem exists_iso_of_empty_isSum (S : SpinP1Surface)
    (σ : RigidSpinStructure ((∅ : SpinP1Surface).manifold.sum S.manifold).orientation)
    (α : P1Lift ((∅ : SpinP1Surface).manifold.sum S.manifold).orientation 1)
    (h : (∅ : SpinP1Surface).IsSum S σ α) :
    ∃ f : ((∅ : SpinP1Surface).manifold.sum S.manifold).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.manifold.carrier,
      (∀ x, f (Sum.inr x) = x) ∧
      ((∅ : SpinP1Surface).manifold.sum S.manifold).orientation.Preserves S.manifold.orientation f ∧
      σ.IsPullback f S.spin Set.univ ∧ α.IsPullback f S.p1Structure := by
  obtain ⟨L, hL⟩ := SpinBordismSanity.exists_isLagrangianB S.manifold
  obtain rfl : α = (∅ : SpinP1Surface).p1Structure.sum S.p1Structure :=
    (P1Lift.existsUnique_sum _ _).unique h.2 (SpinP1BordismSanity.isPullback_sum _ _)
  have hp := P1Surface.preserves_emptySum ⟨S.manifold, S.p1Structure⟩
  refine ⟨ClosedOrientedManifold.emptySum S.manifold, fun _ => rfl, hp.orientation,
    SpinSurface.IsSum.isPullback_emptySum (S := ⟨⟨S.manifold, L, hL⟩, S.spin⟩) h.1, fun y u => ?_⟩
  exact (hp.p1Structure y u).symm

/-- **The empty surface is a right unit** for the disjoint union. -/
theorem exists_iso_of_isSum_empty (S : SpinP1Surface)
    (σ : RigidSpinStructure (S.manifold.sum (∅ : SpinP1Surface).manifold).orientation)
    (α : P1Lift (S.manifold.sum (∅ : SpinP1Surface).manifold).orientation 1) (h : S.IsSum ∅ σ α) :
    ∃ f : (S.manifold.sum (∅ : SpinP1Surface).manifold).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.manifold.carrier,
      (∀ x, f (Sum.inl x) = x) ∧
      (S.manifold.sum (∅ : SpinP1Surface).manifold).orientation.Preserves S.manifold.orientation f ∧
      σ.IsPullback f S.spin Set.univ ∧ α.IsPullback f S.p1Structure := by
  obtain ⟨L, hL⟩ := SpinBordismSanity.exists_isLagrangianB S.manifold
  obtain rfl : α = S.p1Structure.sum (∅ : SpinP1Surface).p1Structure :=
    (P1Lift.existsUnique_sum _ _).unique h.2 (SpinP1BordismSanity.isPullback_sum _ _)
  have hp := P1Surface.preserves_sumEmpty ⟨S.manifold, S.p1Structure⟩
  exact ⟨ClosedOrientedManifold.sumEmpty S.manifold, fun _ => rfl, hp.orientation,
    SpinSurface.IsSum.isPullback_sumEmpty (S := ⟨⟨S.manifold, L, hL⟩, S.spin⟩) h.1,
    fun y u => (hp.p1Structure y u).symm⟩

/-- **Only surfaces without points are units**: the disjoint union of `U` with every surface is
diffeomorphic to that surface exactly when `U` is diffeomorphic to the empty surface. -/
theorem forall_sum_iso_iff (U : SpinP1Surface) :
    (∀ S : SpinP1Surface,
        Nonempty ((S.manifold.sum U.manifold).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.manifold.carrier)) ↔
      Nonempty (U.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (∅ : SpinP1Surface).manifold.carrier) := by
  refine Iff.trans ⟨fun h S => ?_, fun h S => h S.toSpinSurface⟩
    (SpinBordismSanity.forall_sum_iso_iff U.toSpinSurface)
  obtain ⟨T, rfl⟩ := exists_toSpinSurface_eq S
  exact h T

/-! ### Disjoint unions -/

/-- **The disjoint union** of two surfaces with both structures. -/
def disjointUnion (S S' : SpinP1Surface) : SpinP1Surface where
  manifold := S.manifold.sum S'.manifold
  p1Structure := S.p1Structure.sum S'.p1Structure
  spin := (SpinP1BordismSanity.existsUnique_isSum S S').choose.1

/-- Its structures are the unions of those of the parts. -/
theorem isSum_disjointUnion (S S' : SpinP1Surface) :
    S.IsSum S' (disjointUnion S S').spin (disjointUnion S S').p1Structure :=
  ⟨(SpinP1BordismSanity.existsUnique_isSum S S').choose_spec.1.1,
    SpinP1BordismSanity.isPullback_sum _ _⟩

/-- The map `f` carries the orientation and both structures of `S` to those of `T`. -/
def Carries (S T : SpinP1Surface) (f : S.manifold.carrier → T.manifold.carrier) : Prop :=
  S.manifold.orientation.Preserves T.manifold.orientation f ∧
    S.spin.IsPullback f T.spin Set.univ ∧ S.p1Structure.IsPullback f T.p1Structure

/-- **The disjoint union is commutative**, by the exchange of the parts. -/
theorem carries_sumComm (S S' : SpinP1Surface) :
    Carries (disjointUnion S S') (disjointUnion S' S)
      (ClosedOrientedManifold.sumComm S.manifold S'.manifold) := by
  obtain ⟨L, hL⟩ := SpinBordismSanity.exists_isLagrangianB S.manifold
  obtain ⟨L', hL'⟩ := SpinBordismSanity.exists_isLagrangianB S'.manifold
  have h := P1Surface.preserves_sumComm ⟨S.manifold, S.p1Structure⟩ ⟨S'.manifold, S'.p1Structure⟩
  exact ⟨h.orientation, SpinSurface.IsSum.isPullback_sumComm
    (S := ⟨⟨S.manifold, L, hL⟩, S.spin⟩) (S' := ⟨⟨S'.manifold, L', hL'⟩, S'.spin⟩)
    (isSum_disjointUnion S S').1 (isSum_disjointUnion S' S).1, fun y u => (h.p1Structure y u).symm⟩

/-- **The disjoint union is associative**, by the reassociation of the parts. -/
theorem carries_sumAssoc (S S' S'' : SpinP1Surface) :
    Carries (disjointUnion (disjointUnion S S') S'') (disjointUnion S (disjointUnion S' S''))
      (ClosedOrientedManifold.sumAssoc S.manifold S'.manifold S''.manifold) := by
  obtain ⟨L, hL⟩ := SpinBordismSanity.exists_isLagrangianB S.manifold
  obtain ⟨L', hL'⟩ := SpinBordismSanity.exists_isLagrangianB S'.manifold
  obtain ⟨L'', hL''⟩ := SpinBordismSanity.exists_isLagrangianB S''.manifold
  have h := P1Surface.preserves_sumAssoc ⟨S.manifold, S.p1Structure⟩ ⟨S'.manifold, S'.p1Structure⟩
    ⟨S''.manifold, S''.p1Structure⟩
  exact ⟨h.orientation, SpinSurface.IsSum.isPullback_sumAssoc
    (S := ⟨⟨S.manifold, L, hL⟩, S.spin⟩) (S' := ⟨⟨S'.manifold, L', hL'⟩, S'.spin⟩)
    (S'' := ⟨⟨S''.manifold, L'', hL''⟩, S''.spin⟩) (isSum_disjointUnion S S').1
    (isSum_disjointUnion S' S'').1 (isSum_disjointUnion (disjointUnion S S') S'').1
    (isSum_disjointUnion S (disjointUnion S' S'')).1, fun y u => (h.p1Structure y u).symm⟩

end Supplements.SpinP1SurfaceSanity

end
