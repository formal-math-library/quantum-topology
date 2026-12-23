/-
Inversion of the group as the exchange of the two copies acting on its cotangent bundle.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.CotangentBracket
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Evaluation
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.GeneratorSymmetry

/-!
# The exchange of the two sides of `T*G`

Inversion of the group lifts to the cotangent bundle as `(g, ν) ↦ (g⁻¹, -Ad*_g ν)`.  It is a
Poisson involution that exchanges the left and the right action and their comoment maps.

## Main results

* `HamiltonianAlgebra.IsCotangent.exists_swap`: the exchange of the two copies.
-/

noncomputable section

open TensorProduct HopfAlgebra WithConv ComplexAlgebraicGroup

namespace HamiltonianAlgebra

variable {G : ComplexAlgebraicGroup}

/-- An involution of `T*G` exchanges the left and the right copy of the group. -/
theorem IsCotangent.exists_swap [Algebra.Smooth ℂ G.functions]
    {T : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) (fun _ : Unit ↦ G))}
    (hT : T.IsCotangent) :
    ∃ ι : T.carrier ≃ₐ[ℂ] T.carrier, (∀ x, ι (ι x) = x) ∧
      (∀ a b, ι (T.poisson.bracket a b) = T.poisson.bracket (ι a) (ι b)) ∧
      (∀ (g : G.Point) x, ι ((T.action (.inl ())).act g x) = (T.action (.inr ())).act g (ι x)) ∧
      (∀ (g : G.Point) x, ι ((T.action (.inr ())).act g x) = (T.action (.inl ())).act g (ι x)) ∧
      (∀ ξ : G.LieAlg, ι ((T.action (.inl ())).comoment ξ) = (T.action (.inr ())).comoment ξ) ∧
      ∀ ξ : G.LieAlg, ι ((T.action (.inr ())).comoment ξ) = (T.action (.inl ())).comoment ξ := by
  obtain ⟨e, he⟩ := hT
  let tL : HamiltonianAction T.poisson G := T.action (.inl ())
  let tR : HamiltonianAction T.poisson G := T.action (.inr ())
  let S : G.functions →ₐ[ℂ] G.functions := antipodeAlgHom ℂ G.functions
  let b : G.functions →ₐ[ℂ] T.carrier :=
    e.toAlgHom.comp Algebra.TensorProduct.includeLeft
  have hb : ∀ f, e (baseFunction f) = b f := fun f ↦ rfl
  have hS : ∀ (h : G.Point) f, h (S f) = pointInv h f := fun _ _ ↦ rfl
  have hpinv : ∀ h : G.Point, pointInv (pointInv h) = h := fun h ↦
    congrArg ofConv (inv_inv (toConv h))
  have hfun : ∀ {u v : G.functions}, (∀ h : G.Point, h u = h v) → u = v := fun {u v} huv ↦ by
    have h1 : (1 : ℂ) ⊗ₜ[ℂ] u = (1 : ℂ) ⊗ₜ[ℂ] v :=
      evalPoint_ext fun h ↦ by rw [evalPoint_tmul, evalPoint_tmul, huv]
    simpa using congrArg (Algebra.TensorProduct.lid ℂ G.functions) h1
  let F : G.CotangentFunctions →ₐ[ℂ] T.carrier :=
    Algebra.TensorProduct.productMap (b.comp S) (SymmetricAlgebra.lift (-tL.comoment))
  have hFb : ∀ f, F (baseFunction f) = b (S f) := fun f ↦ by
    simp [F, baseFunction]
  have hFf : ∀ η, F (fibreFunction η) = -tL.comoment η := fun η ↦ by
    simp [F, fibreFunction]
  let ι : T.carrier →ₐ[ℂ] T.carrier := F.comp e.symm.toAlgHom
  have hιe : ∀ x, ι (e x) = F x := fun x ↦ by simp [ι]
  have hιb : ∀ f, ι (b f) = b (S f) := fun f ↦ (hιe _).trans (hFb f)
  have hιf : ∀ η, ι (e (fibreFunction η)) = -tL.comoment η := fun η ↦ (hιe _).trans (hFf η)
  have hR : ∀ η, tR.comoment η = -e (fibreFunction η) := he.comoment_right
  have hιR : ∀ η, ι (tR.comoment η) = tL.comoment η := fun η ↦ by
    rw [hR, map_neg, hιf, neg_neg]
  have hιL : ∀ ξ, ι (tL.comoment ξ) = tR.comoment ξ := fun ξ ↦ by
    refine e.symm.injective (restrictFibre_ext fun h ↦ ?_)
    let Ψ : SymmetricAlgebra ℂ G.LieAlg →ₐ[ℂ] SymmetricAlgebra ℂ G.LieAlg :=
      SymmetricAlgebra.lift
        (-(SymmetricAlgebra.ι ℂ G.LieAlg ∘ₗ PointDerivation.adjoint (pointInv h)))
    have hcomp : (restrictFibre h).comp (e.symm.toAlgHom.comp F) =
        Ψ.comp (restrictFibre (pointInv h)) := by
      refine cotangentFunctions_algHom_ext (fun f ↦ ?_) fun η ↦ ?_
      · simp only [AlgHom.comp_apply, hFb, AlgEquiv.coe_toAlgHom]
        rw [← hb, e.symm_apply_apply]
        simp [restrictFibre, Ψ, hS]
      · simp only [AlgHom.comp_apply, hFf, AlgEquiv.coe_toAlgHom, map_neg]
        rw [show restrictFibre h (e.symm (tL.comoment η)) = _ from he.comoment_left h η]
        simp [restrictFibre, Ψ, fibreFunction]
    have h1 := DFunLike.congr_fun hcomp (e.symm (tL.comoment ξ))
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at h1
    refine h1.trans ?_
    rw [show restrictFibre (pointInv h) (e.symm (tL.comoment ξ)) = _ from
      he.comoment_left (pointInv h) ξ, hpinv, hR, map_neg, e.symm_apply_apply]
    simp [Ψ, restrictFibre, fibreFunction, adjoint_pointInv_adjoint]
  have hgen : Algebra.adjoin ℂ (Set.range b ∪ Set.range tR.comoment) = ⊤ := by
    refine eq_top_iff.2 fun x _ ↦ ?_
    obtain ⟨c, rfl⟩ := e.surjective x
    have hc : c ∈ (Algebra.adjoin ℂ (Set.range b ∪ Set.range tR.comoment)).comap e.toAlgHom := by
      refine (eq_top_iff.1 adjoin_cotangentFunctions).trans (Algebra.adjoin_le ?_) Algebra.mem_top
      rintro _ (⟨f, rfl⟩ | ⟨η, rfl⟩)
      · exact Algebra.subset_adjoin (Or.inl ⟨f, rfl⟩)
      · show e (fibreFunction η) ∈ Algebra.adjoin ℂ (Set.range b ∪ Set.range tR.comoment)
        rw [← neg_mem_iff, ← hR]
        exact Algebra.subset_adjoin (Or.inr ⟨η, rfl⟩)
    exact hc
  have hinv : ι.comp ι = AlgHom.id ℂ T.carrier := AlgHom.ext_of_adjoin_eq_top hgen <| by
    rintro _ (⟨f, rfl⟩ | ⟨η, rfl⟩)
    · simp only [AlgHom.comp_apply, hιb, AlgHom.id_apply]
      refine congrArg b (hfun fun h ↦ ?_)
      rw [hS, hS, hpinv]
    · simp only [AlgHom.comp_apply, hιR, hιL, AlgHom.id_apply]
  have hι : ∀ x, ι (ι x) = x := DFunLike.congr_fun hinv
  have hlr : ∀ (g : G.Point) x, ι (tL.act g x) = tR.act g (ι x) := fun g ↦
    DFunLike.congr_fun <| AlgHom.ext_of_adjoin_eq_top (φ₁ := ι.comp (tL.act g))
      (φ₂ := (tR.act g).comp ι) hgen <| by
      rintro _ (⟨f, rfl⟩ | ⟨η, rfl⟩)
      · simp only [AlgHom.comp_apply, hιb]
        rw [← hb, ← hb, show tL.act g (e (baseFunction f)) = _ from he.act_left_base g f,
          show tR.act g (e (baseFunction (S f))) = _ from he.act_right_base g _, hb, hb, hιb]
        refine congrArg b (hfun fun h ↦ ?_)
        rw [hS, apply_leftShift_pointInv, apply_rightShift, hS]
        refine DFunLike.congr_fun (congrArg ofConv ?_) f
        show (toConv g)⁻¹ * (toConv h)⁻¹ = (toConv h * toConv g)⁻¹
        rw [mul_inv_rev]
      · simp only [AlgHom.comp_apply, hιR]
        rw [show tL.act g (tR.comoment η) = tR.comoment η from
            T.act_comoment _ _ Sum.inl_ne_inr g η, hιR,
          show tR.act g (tL.comoment η) = tL.comoment η from
            T.act_comoment _ _ Sum.inr_ne_inl g η]
  have hrl : ∀ (g : G.Point) x, ι (tR.act g x) = tL.act g (ι x) := fun g x ↦ by
    conv_lhs => rw [← hι x, ← hlr, hι]
  have hbr : ∀ x y, ι (T.poisson.bracket x y) = T.poisson.bracket (ι x) (ι y) := by
    have hcom : ∀ ξ y, ι (T.poisson.bracket (tR.comoment ξ) y) =
        T.poisson.bracket (ι (tR.comoment ξ)) (ι y) := fun ξ y ↦
      GarsideBaxter.MooreTachikawa.map_bracket_comoment tR tL hrl (hιR ξ) y
    refine GarsideBaxter.MooreTachikawa.map_bracket_of_adjoin_eq_top _ _ ι hgen ?_
    rintro _ (⟨f, rfl⟩ | ⟨η, rfl⟩) y hy
    · rcases hy with ⟨f', rfl⟩ | ⟨η', rfl⟩
      · rw [hιb, hιb, ← hb, ← hb, ← hb, ← hb, he.bracket_base, he.bracket_base, map_zero]
      · rw [T.poisson.bracket_swap (b f), map_neg, hcom, ← T.poisson.bracket_swap]
    · exact hcom η y
  exact ⟨AlgEquiv.ofAlgHom ι ι hinv hinv, hι, hbr, hlr, hrl, hιL, hιR⟩

end HamiltonianAlgebra

end
