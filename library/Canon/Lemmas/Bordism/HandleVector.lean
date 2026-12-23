import Canon.Lemmas.FurtherProofs.PushPull.Theory.Components

/-!
# The handle element as the vector of a surface

In a two-dimensional theory whose value on the circle is the Frobenius algebra `A`, the torus with
one outgoing circle has the handle element of `A` as its output.

## Main results

* `BordismB.TQFT.operationOn_eq_handleElement_pow`
-/

open CategoryTheory MonoidalCategory FrobeniusAlgebra
open PiTensorProduct (tprod)
open scoped TensorProduct

universe u

noncomputable section

namespace BordismB.TQFT

/-- **The handle element is the output of the torus with one outgoing circle**, in every
two-dimensional theory with the Frobenius algebra `A` as its value on the circle.  A connected
surface of genus `g` with one outgoing circle multiplies the product of its inputs by the `g`-th
power of the handle element. -/
theorem operationOn_eq_handleElement_pow {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
    [Coalgebra k A] [FrobeniusAlgebra k A] (R : TQFT 1 (ModuleCat.{u} k)) (ψ : A ≃ₗ[k] R.obj circle)
    (hone : ψ 1 = R.circleUnit 1) (hmul : ∀ a b, ψ (a * b) = R.circleMul (ψ a ⊗ₜ ψ b))
    (hcounit : ∀ a, R.circleCounit (ψ a) = Coalgebra.counit a) {g b p : ℕ}
    (W : BordismB (BraidRep.tensorPow circle p) (BraidRep.tensorPow circle 1))
    (hW : Surface.IsOfType W.carrier g b 0) (a : Fin p → A) :
    R.operationOn ψ W (tprod k a) = tprod k fun _ => handleElement k A ^ g * ∏ i, a i := by
  let G : TQFT 1 (ModuleCat.{u} k) := stateSumTQFT genusData k A
  let χ : A ≃ₗ[k] G.obj circle := (stateSumCircleEquiv k A).symm
  have h₁ : χ 1 = G.circleUnit 1 := (LinearEquiv.symm_apply_eq _).2 ((LinearMap.congr_fun
    (stateSumCircleEquiv_comp_stateSumMap_disc genusData k A) 1).trans
      (map_one (algebraMap k A))).symm
  have h₂ (a b : A) : χ (a * b) = G.circleMul (χ a ⊗ₜ χ b) := by
    refine (LinearEquiv.symm_apply_eq _).2 (Eq.trans ?_ (LinearMap.congr_fun
      (stateSumCircleEquiv_comp_stateSumMap_pants genusData k A)
        ((stateSumCircleEquiv k A).symm a ⊗ₜ (stateSumCircleEquiv k A).symm b)).symm)
    simp
  have h₃ (a : A) : G.circleCounit (χ a) = Coalgebra.counit a :=
    (stateSumTQFT_circleCounit_apply genusData k A _).trans
      (congrArg _ (LinearEquiv.apply_symm_apply _ _))
  let h : R.obj circle ≃ₗ[k] G.obj circle := ψ.symm.trans χ
  have hh := isHom_of_linearEquiv (F := R) (G := G) h (by simp [h, ← hone, h₁])
    (fun x y => by
      obtain ⟨x, rfl⟩ := ψ.surjective x
      obtain ⟨y, rfl⟩ := ψ.surjective y
      simp [h, ← hmul, h₂]) fun x => by
      obtain ⟨x, rfl⟩ := ψ.surjective x
      simp [h, hcounit, h₃]
  obtain ⟨η, -, hη⟩ := exists_hom_of_compatible fun W => compatible_of_generated hh (generated W)
  have hχ : ψ.trans h = χ := LinearEquiv.ext fun x => by simp [h]
  refine (operationOn_eq_of_hom η h (fun n a => hη n _ _ a) ψ W _).symm.trans ?_
  rw [hχ]
  have := hW.connectedSpace
  let _ : Unique (ConnectedComponents W.carrier) := Classical.choice (nonempty_unique _)
  refine (LinearMap.congr_fun (operationOn_stateSumTQFT genusData k A W) _).trans ?_
  rw [stateSum_tprod_of_unique, show genusData.genus W default = g from
    genus_eq_of_isOfType W hW default]

end BordismB.TQFT
