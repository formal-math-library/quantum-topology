import Canon.Bridge.Proofs.Surface.BorderedIntersectionForm
import Canon.Bridge.Proofs.Surface.JohnsonRealisation

/-!
# A boundary word frame of positive intersection

Exchanging `aᵢ` with `b_{g+1-i}` carries the surface word to its inverse, so with the boundary
circle run backwards it turns a boundary word frame into one with the opposite sign of the
intersection form.  Hence there is a frame in which `Q(aᵢ, bᵢ) = 1`.

## Main results

* `FiniteTypeFoundations.freeGroupCongr_flip_surfaceRelator`: the exchange inverts the word;
* `FiniteTypeFoundations.exists_positiveFrame`: the frame.
-/

open AlgebraicTopology Function Set
open FundamentalGroup (circleLoop fromPath)
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

variable {g : ℕ}

/-- The exchange of `aᵢ` with `b_{g+1-i}`. -/
def flipHandles (g : ℕ) : Fin g ⊕ Fin g ≃ Fin g ⊕ Fin g :=
  (Equiv.sumComm _ _).trans (Equiv.sumCongr Fin.revPerm Fin.revPerm)

/-- **The exchange inverts the surface word.** -/
theorem freeGroupCongr_flip_surfaceRelator (g : ℕ) :
    FreeGroup.freeGroupCongr (flipHandles g) (Surface.surfaceRelator g) =
      (Surface.surfaceRelator g)⁻¹ := by
  rw [Surface.surfaceRelator, map_list_prod, List.map_ofFn, List.prod_inv_reverse, List.map_ofFn]
  refine congrArg List.prod (List.ext_getElem (by simp) fun i h₁ h₂ => ?_)
  simp only [List.length_ofFn] at h₁
  simp only [List.getElem_reverse, List.getElem_ofFn, List.length_ofFn, comp_apply, map_mul,
    map_inv, mul_inv_rev, inv_inv, ← mul_assoc]
  have hi : (Fin.rev ⟨i, h₁⟩ : Fin g) = ⟨g - 1 - i, by omega⟩ := Fin.ext (by simp; omega)
  simp [FreeGroup.freeGroupCongr_apply, FreeGroup.map.of, flipHandles, hi]

/-- A circle run backwards has the inverse class. -/
theorem fromPath_circleLoop_reverse {X : Type*} [TopologicalSpace X] {x : X} (c : C(Circle, X))
    (c' : C(Circle, X)) (h : ∀ z, c' z = c z⁻¹) (hc : c 1 = x) (hc' : c' 1 = x) :
    fromPath (Path.Homotopic.Quotient.mk ((circleLoop c').cast hc'.symm hc'.symm)) =
      (fromPath (Path.Homotopic.Quotient.mk ((circleLoop c).cast hc.symm hc.symm)))⁻¹ := by
  refine Eq.trans (congrArg (fun p => fromPath (Path.Homotopic.Quotient.mk p)) ?_)
    (rfl : fromPath (Path.Homotopic.Quotient.mk ((circleLoop c).cast hc.symm hc.symm).symm) = _)
  ext t
  refine (h _).trans (congrArg c ?_)
  rw [← Circle.exp_neg, show -(2 * Real.pi * (t : ℝ)) =
    2 * Real.pi * ((unitInterval.symm t : unitInterval) : ℝ) - 2 * Real.pi by
      rw [unitInterval.coe_symm_eq]; ring, Circle.exp_sub, Circle.exp_two_pi, div_one]

/-- **A frame of positive intersection.** -/
theorem exists_positiveFrame {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (hS : Surface.IsOfType S g 1 0) (hg : 1 ≤ g) {x₀ : S}
    (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) :
    ∃ (E : FundamentalGroup S x₀ ≃* FreeGroup (Fin g ⊕ Fin g)) (c : C(Circle, S)) (hc : c 1 = x₀),
      Injective c ∧ range c = (𝓡∂ 2).boundary S ∧
      E (fromPath (Path.Homotopic.Quotient.mk ((circleLoop c).cast hc.symm hc.symm))) =
        Surface.surfaceRelator g ∧
      ∃ Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)),
        Manifold.IsHomologyIntersectionForm o (k := 1) Q ∧
        (∀ Q', Manifold.IsHomologyIntersectionForm o (k := 1) Q' → Q' = Q) ∧
        ∀ x y, Q (Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀
            (Additive.ofMul (E.symm (FreeGroup.of x))))
          (Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀
            (Additive.ofMul (E.symm (FreeGroup.of y)))) =
          Surface.symplecticSum (Pi.single x 1) (Pi.single y 1) := by
  obtain ⟨E, c, hc, hci, hcr, hE, -⟩ := Surface.exists_boundaryWordBasis o hg hS hx₀
  obtain ⟨Q, hQ, huniq, k, hk, hQv⟩ :=
    hS.exists_isHomologyIntersectionForm_of_boundaryWord o c hci hcr hc E hE
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hk with rfl | rfl
  · exact ⟨E, c, hc, hci, hcr, hE, Q, hQ, huniq, fun x y => by rw [hQv, one_mul]⟩
  let c' : C(Circle, S) := c.comp ⟨(·⁻¹), continuous_inv⟩
  have hc' : c' 1 = x₀ := by simp [c', hc]
  have hci' : Injective c' := hci.comp inv_injective
  have hcr' : range c' = (𝓡∂ 2).boundary S := by
    rw [← hcr]
    exact inv_surjective.range_comp c
  let E' : FundamentalGroup S x₀ ≃* FreeGroup (Fin g ⊕ Fin g) :=
    E.trans (FreeGroup.freeGroupCongr (flipHandles g))
  have hE' : E' (fromPath (Path.Homotopic.Quotient.mk
      ((circleLoop c').cast hc'.symm hc'.symm))) = Surface.surfaceRelator g := by
    rw [fromPath_circleLoop_reverse c c' (fun _ => rfl) hc hc', MulEquiv.trans_apply, map_inv, hE,
      map_inv, freeGroupCongr_flip_surfaceRelator, inv_inv]
  obtain ⟨Q', hQ', -, k', hk', hQv'⟩ :=
    hS.exists_isHomologyIntersectionForm_of_boundaryWord o c' hci' hcr' hc' E' hE'
  obtain rfl := huniq Q' hQ'
  have h := hQv' (Sum.inl ⟨0, hg⟩) (Sum.inr ⟨0, hg⟩)
  have hs : ∀ x, E'.symm (FreeGroup.of x) = E.symm (FreeGroup.of ((flipHandles g).symm x)) :=
    fun x => E'.injective (by simp [E', FreeGroup.freeGroupCongr_apply])
  rw [hs, hs, hQv] at h
  obtain rfl : k' = 1 := by
    simpa [flipHandles, Surface.symplecticSum, Pi.single_apply] using h.symm
  exact ⟨E', c', hc', hci', hcr', hE', Q', hQ', huniq, fun x y => by rw [hQv', one_mul]⟩

end FiniteTypeFoundations
