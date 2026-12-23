/-
Reflection positivity at all extended surfaces from positivity at the connected ones.
-/
import Canon.Bridge.Proofs.TQFT.Reconstruction.Classification
import Canon.Bridge.Proofs.TQFT.Reconstruction.SurfaceTheory

/-!
# Reflection positivity at all extended surfaces

A multiplicative value of the closed classes which the dagger conjugates, which is positive at
connected surfaces and for which any two surfaces with points have a join that multiplies pairings
by a positive number and leaves fewer components, is positive at every extended surface: a surface
which is not connected is unitarily the union of a component and the rest.

## Main results

* `Canon.ExtendedSurface.isPositive_of_join`.
-/

noncomputable section

open scoped Manifold ContDiff ComplexConjugate
open CategoryTheory MonoidalCategory TopologicalSpace

namespace Canon.ExtendedSurface

variable {τ : (𝟙_ ExtendedSurface ⟶ 𝟙_ ExtendedSurface) → ℂ}

/-- A homeomorphism keeps the number of components. -/
theorem natCard_connectedComponents_congr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : Nat.card (ConnectedComponents X) = Nat.card (ConnectedComponents Y) := by
  refine Nat.card_congr
    { toFun := e.continuous.connectedComponentsMap
      invFun := e.symm.continuous.connectedComponentsMap
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨x⟩
    exact congrArg ConnectedComponents.mk (e.symm_apply_apply x)
  · rintro ⟨x⟩
    exact congrArg ConnectedComponents.mk (e.apply_symm_apply x)

/-- **Positivity everywhere**: from connected surfaces through joins, which multiply pairings by
a positive number and leave fewer components. -/
theorem isPositive_of_join (hcomp : ∀ f g, τ (f ≫ g) = τ f * τ g)
    (hdag : ∀ f, τ (dag f) = conj (τ f))
    (hconn : ∀ F : ExtendedSurface, ConnectedSpace F.surface.carrier → reversal.IsPositive τ F)
    (hjoin : ∀ S S' : ExtendedSurface, Nonempty S.surface.carrier → Nonempty S'.surface.carrier →
      ∃ (F : ExtendedSurface) (J : S ⊗ S' ⟶ F),
        Nat.card (ConnectedComponents F.surface.carrier) <
          Nat.card (ConnectedComponents (S ⊗ S').surface.carrier) ∧ reversal.IsJoin τ J)
    (A : ExtendedSurface) : reversal.IsPositive τ A := by
  refine TensorReconstruction.Reversal.isPositive_of_descent
    (fun A => Nat.card (ConnectedComponents A.surface.carrier)) (fun A => ?_) A
  rcases isEmpty_or_nonempty A.surface.carrier with hA | ⟨⟨a⟩⟩
  · let φ : A.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (ClosedOrientedManifold.empty 2).carrier :=
      { toEquiv := Equiv.equivOfIsEmpty _ _
        contMDiff_toFun := fun x => isEmptyElim x
        contMDiff_invFun := fun x => isEmptyElim x }
    obtain ⟨e, he⟩ := exists_unitary_iso_of_diffeomorph (S := A) (T := ExtendedSurface.empty) φ
      fun x => isEmptyElim x
    exact .inl ((TensorReconstruction.Reversal.isPositive_unit hcomp hdag).of_isUnitary
      (R := reversal) (e := e) he)
  by_cases hc : ConnectedSpace A.surface.carrier
  · exact .inl (hconn A hc)
  refine .inr ?_
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) A.surface.carrier
  let U : Opens A.surface.carrier := ⟨connectedComponent a, isOpen_connectedComponent⟩
  let V : Opens A.surface.carrier :=
    ⟨(connectedComponent a)ᶜ, isClosed_connectedComponent.isOpen_compl⟩
  have hU : IsClosed (U : Set A.surface.carrier) := isClosed_connectedComponent
  have hV : IsClosed (V : Set A.surface.carrier) := isOpen_connectedComponent.isClosed_compl
  obtain ⟨f, -, hf⟩ := A.surface.exists_diffeomorph_parts hU hV isCompl_compl
  have hUne : Nonempty (A.surface.part U hU).carrier := ⟨⟨a, mem_connectedComponent⟩⟩
  have hVne : Nonempty (A.surface.part V hV).carrier := by
    by_contra h
    refine hc (connectedSpace_iff_univ.2 ?_)
    convert (isConnected_connectedComponent (x := a))
    exact (Set.eq_univ_of_forall fun x => by_contra fun hx => h ⟨⟨x, hx⟩⟩).symm
  have := ClosedOrientedManifold.finiteDimensional_realFirstCohomology (A.surface.part U hU)
  have := ClosedOrientedManifold.finiteDimensional_realFirstCohomology (A.surface.part V hV)
  obtain ⟨LU, hLU⟩ := Canon.exists_isLagrangian (A.surface.part U hU).cupForm_isAlt
  obtain ⟨LV, hLV⟩ := Canon.exists_isLagrangian (A.surface.part V hV).cupForm_isAlt
  obtain ⟨F, J, hlt, D, hD, hJ⟩ := hjoin ⟨_, LU, hLU⟩ ⟨_, LV, hLV⟩ hUne hVne
  obtain ⟨e, he⟩ := exists_unitary_iso_of_diffeomorph (S := A)
    (T := (⟨_, LU, hLU⟩ : ExtendedSurface) ⊗ ⟨_, LV, hLV⟩) f.symm hf.symm_diffeomorph
  refine ⟨F, e.hom ≫ J, hlt.trans_eq (natCard_connectedComponents_congr f.toHomeomorph),
    D, hD, fun x y => ?_⟩
  show τ (x ≫ (e.hom ≫ J) ≫ dag (y ≫ e.hom ≫ J)) = D * τ (x ≫ dag y)
  have h' : τ (x ≫ e.hom ≫ J ≫ dag ((y ≫ e.hom) ≫ J)) =
      D * τ ((x ≫ e.hom) ≫ dag (y ≫ e.hom)) := by
    have h := hJ (x ≫ e.hom) (y ≫ e.hom)
    simp only [Category.assoc] at h ⊢
    exact h
  simp only [Category.assoc] at h' ⊢
  rw [h', dag_comp, he, Iso.hom_inv_id_assoc]

end Canon.ExtendedSurface

end
