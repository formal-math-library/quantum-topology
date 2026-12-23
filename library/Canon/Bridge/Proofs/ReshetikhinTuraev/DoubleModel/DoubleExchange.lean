/-
The composite of two fillings as surgery on the standard double.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubleModel.MirrorTube
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BordismSurgeryReverse

/-!
# Surgery on both copies of the double

If two fillings are surgeries on the standard filling, the first glued to the reverse of the
second is surgery on the standard double along the inner tubes of the first in the first copy and
those of the second in the second copy, their cores run backwards.

## Main results

* `Canon.DoubleModel.HalfPresentation.exists_isSurgeryExchange`.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff ComplexConjugate

namespace Canon.DoubleModel

open Link (tubeCover)

variable {g : ℕ} {x y : Bordism (ClosedOrientedManifold.empty 2) (boundarySurface g)}

/-- The disc conjugated undoes the conjugation in the turn of the cover. -/
theorem discConj_tubeCover_turnTube (p : ℝ × ℂ) :
    discConj (tubeCover (turnTube p)) = tubeCover (-p.1, p.2) :=
  Prod.ext rfl (Complex.conj_conj p.2)

namespace HalfPresentation

variable (P : HalfPresentation x) (Q : HalfPresentation y)

/-- The inner tubes in the two copies of the double, in a closed model. -/
def bothTubes {C : Type*} (r : (doubleGluing g).Space → C) :
    Fin (P.link.numComponents + Q.link.numComponents) → ℝ × ℂ → C :=
  Fin.append (fun i p => r (upperCopy g (P.innerTube i (tubeCover p))))
    fun j p => r (lowerCopy g (Q.innerTube j (tubeCover (-p.1, p.2))))

/-- The composite of a filling and a reversed one is surgery on the double. -/
theorem exists_isSurgeryExchange {C₀ N : Type} [TopologicalSpace C₀]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) C₀] [IsManifold (𝓡 3) ∞ C₀] [T2Space C₀]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    [T2Space N] {o₀ : ManifoldOrientation (𝓡 3) C₀} {oN : ManifoldOrientation (𝓡 3) N}
    (κ₀ : C₀ ≃ₘ^∞⟮𝓡 3, collarModel 2⟯ (standardDouble g).carrier)
    (hκ₀ : IsOrientationPreserving o₀ (standardDouble g).orientation κ₀)
    (κ : N ≃ₘ^∞⟮𝓡 3, collarModel 2⟯ (x.comp y.reverse).carrier)
    (hκ : IsOrientationPreserving oN (x.comp y.reverse).orientation κ) :
    ∃ ρ φ, IsSurgeryExchange o₀ oN (P.bothTubes Q κ₀.symm) ρ φ := by
  set H := standardFilling g
  have : Nonempty C₀ := by
    obtain ⟨z⟩ := (inferInstance : Nonempty H.carrier)
    exact ⟨κ₀.symm ((doubleGluing g).inl z)⟩
  obtain ⟨ψ₁, hA, -, hAr⟩ := P.surgery.exists_comp H.reverse
  have hrev : ∀ V : Bordism (ClosedOrientedManifold.empty 2) (boundarySurface g),
      IsOrientationReversing V.orientation V.reverse.orientation
        (Diffeomorph.refl (collarModel 2) V.carrier ∞) := fun V p => by
    show PreservesOrientationAt V.orientation (- -V.orientation) id p
    rw [neg_neg]
    exact preservesOrientationAt_id p
  have hQ := Q.surgery.map_reverse (B := H.reverse) (B' := y.reverse) (Diffeomorph.refl _ _ ∞)
    (Diffeomorph.refl _ _ ∞) (hrev H) (hrev y) (fun _ => .rfl) (fun _ => .rfl) (fun _ => .rfl)
    fun _ => .rfl
  obtain ⟨ψ₂, hB, -, -⟩ := hQ.exists_comp_right x
  obtain ⟨C₁, κ₁, hκ₁⟩ := (x.comp H.reverse).exists_closedOrientedManifold_diffeomorph
  have E₁ := (hA.gluing.read κ₀ hκ₀ κ₁ hκ₁).isSurgeryExchange
  have E₂ := (hB.gluing.read κ₁ hκ₁ κ hκ).isSurgeryExchange.turn
  have hne : ∀ (i : Fin P.link.numComponents) (q : Circle × ℂ) (w : H.carrier),
      (x.gluing H.reverse).inl (P.newTube i q) ≠ (x.gluing H.reverse).inr w := fun i q w =>
    (x.gluing H.reverse).inl_ne_inr (x.tube_mem_away₁ P.surgery.range_newTube_subset H.reverse i q)
  have E := E₁.trans_of_disjoint E₂ fun i j p q e =>
    hne i (tubeCover p) (Q.innerTube j (discConj (tubeCover (turnTube q))))
      (κ₁.symm.injective e)
  suffices ∃ T, P.bothTubes Q κ₀.symm = T ∧ ∃ ρ φ, IsSurgeryExchange o₀ oN T ρ φ by
    obtain ⟨T, rfl, h⟩ := this
    exact h
  refine ⟨_, ?_, _, _, E⟩
  refine congrArg (Fin.append _) (funext fun j => funext fun p => ?_)
  -- the first exchange keeps the second copy
  set w := Q.innerTube j (tubeCover (-p.1, p.2))
  have hval : (κ₁.symm ∘ ψ₁ ∘ κ₀) (κ₀.symm (lowerCopy g w)) =
      κ₁.symm ((x.gluing H.reverse).inr w) := by
    show κ₁.symm (ψ₁ (κ₀ (κ₀.symm (lowerCopy g w)))) = _
    exact congrArg κ₁.symm
      ((congrArg ψ₁ (κ₀.apply_symm_apply (lowerCopy g w :))).trans (hAr w))
  have hoff : κ₀.symm (lowerCopy g w) ∈
      (tubeCores fun i => (κ₀.symm ∘ H.compTubes H.reverse P.innerTube i) ∘ tubeCover)ᶜ := by
    intro hm
    obtain ⟨i, t, e⟩ := mem_iUnion.1 hm
    exact (H.gluing H.reverse).inl_ne_inr
      (H.tube_mem_away₁ P.surgery.range_subset H.reverse i (tubeCover (t, 0)))
      (κ₀.symm.injective e)
  show κ₀.symm (lowerCopy g w) = invFunOn _ _ (κ₁.symm ((x.gluing H.reverse).inr
    (Q.innerTube j (discConj (tubeCover (turnTube p))))))
  rw [discConj_tubeCover_turnTube, ← hval]
  exact (E₁.injOn.leftInvOn_invFunOn hoff).symm

end HalfPresentation

end Canon.DoubleModel

end
