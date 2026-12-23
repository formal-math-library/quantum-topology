import Canon.Bridge.Proofs.Surface.JohnsonRealisation
import Canon.Casson.Morita.Proofs.Core.Bridge
import Canon.FiniteTypeFoundations.MoritaCore
import Canon.Lemmas.FiniteTypeFoundations.MoritaDecomposition.SecondDisplacement
import Canon.Lemmas.SingularHomology.HurewiczCovering

/-!
# The second Johnson homomorphism and the quotient of Morita

In a boundary word frame a class of the Johnson kernel moves every word within the third term of
the lower central series, so its displacement modulo the fourth is the second Johnson
homomorphism; the functional of Morita's quotient factors through it.

## Main results

* `FiniteTypeFoundations.existsUnique_isSecondJohnsonHomomorphism`: existence and uniqueness;
* `FiniteTypeFoundations.exists_moritaQuotientHom`: the homomorphism on the image.
-/

open AlgebraicTopology Function
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

open MoritaCore

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {g : ℕ} {x₀ : S}
  (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) (E : FundamentalGroup S x₀ ≃* FreeGroup (Fin g ⊕ Fin g))
  (γ : Path x₀ x₀) (hγ : ∀ t, γ t ∈ (𝓡∂ 2).boundary S)
  (hE : E (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) = Surface.surfaceRelator g)

/-- A class of the Johnson kernel moves every word within the third term. -/
theorem frameHom_displacement_mem {φ : Surface.Mod o (∅ : Set S)}
    (hφ : φ ∈ Surface.johnsonFiltration o x₀ hx₀ 2) (x : FreeGroup (Fin g ⊕ Fin g)) :
    (frameHom o hx₀ E γ hγ hE φ : Aut g) x * x⁻¹ ∈
      (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 2 := by
  obtain ⟨f, rfl, hf⟩ := hφ
  have h := (QuotientGroup.eq).1 (DFunLike.congr_fun hf (QuotientGroup.mk (E.symm x)))
  have h' := inv_mem (Subgroup.map_mem_lowerCentralSeries E.toMonoidHom le_top h)
  rw [MulEquiv.coe_toMonoidHom, map_mul, map_inv, MulEquiv.apply_symm_apply, mul_inv_rev,
    inv_inv] at h'
  exact Subgroup.Normal.mem_comm inferInstance h'

/-- A representative moves the loops as the frame says. -/
theorem mapOfEq_eq_frameHom (f : Surface.diffeoGroup o (∅ : Set S)) (y : FundamentalGroup S x₀) :
    FundamentalGroup.mapOfEq ((f : S ≃ₜ S) : C(S, S)) (f.2.1.2 x₀ hx₀) y =
      E.symm ((frameHom o hx₀ E γ hγ hE (QuotientGroup.mk f) : Aut g) (E y)) := by
  rw [frameHom_mk, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]

include E γ hγ hE in
/-- The second Johnson homomorphism of a frame. -/
theorem exists_isSecondJohnsonHomomorphism [PathConnectedSpace S] :
    ∃ τ, IsSecondJohnsonHomomorphism o x₀ hx₀ τ := by
  let cls : FundamentalGroup S x₀ → (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)) := fun x =>
    Hurewicz.loopClass (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀ (Additive.ofMul x)
  have hcls : Surjective cls := fun a => by
    obtain ⟨y, rfl⟩ := Hurewicz.loopClass_surjective (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀ a
    exact ⟨y.toMul, rfl⟩
  let θ : Surface.johnsonFiltration o x₀ hx₀ 2 → FundamentalGroup S x₀ →* FundamentalGroup S x₀ :=
    fun φ => E.symm.toMonoidHom.comp ((frameHom o hx₀ E γ hγ hE
      (φ : Surface.Mod o (∅ : Set S)) : Aut g).toMonoidHom.comp E.toMonoidHom)
  have hθ : ∀ φ x, θ φ x * x⁻¹ ∈
      (⊤ : Subgroup (FundamentalGroup S x₀)).lowerCentralSeries 2 := fun φ x => by
    have h := Subgroup.map_mem_lowerCentralSeries E.symm.toMonoidHom le_top
      (frameHom_displacement_mem hx₀ E γ hγ hE φ.2 (E x))
    rw [MulEquiv.coe_toMonoidHom, map_mul, map_inv, MulEquiv.symm_apply_apply] at h
    exact h
  let val : Surface.johnsonFiltration o x₀ hx₀ 2 → FundamentalGroup S x₀ →
      Group.lowerCentralPiece (FundamentalGroup S x₀) 2 := fun φ x =>
    ⟨QuotientGroup.mk' _ (θ φ x * x⁻¹), Subgroup.mem_map_of_mem _ (hθ φ x)⟩
  have hmul : ∀ φ x y, val φ (x * y) = val φ x * val φ y := fun φ x y =>
    Subtype.ext (mk_displacement_mul (hθ φ) x y)
  have hwd : ∀ φ x y, cls x = cls y → val φ x = val φ y := fun φ x y h => by
    have hab := (Hurewicz.loopClass_eq_iff _ x₀ x y).1 h
    have hc : x⁻¹ * y ∈ (⊤ : Subgroup (FundamentalGroup S x₀)).lowerCentralSeries 1 :=
      (QuotientGroup.eq).1 hab
    have h1 : val φ (x⁻¹ * y) = 1 := Subtype.ext (mk_displacement_eq_one (hθ φ) hc)
    rw [show y = x * (x⁻¹ * y) by group, hmul, h1, mul_one]
  let τ : Surface.johnsonFiltration o x₀ hx₀ 2 →*
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)) →
        Group.lowerCentralPiece (FundamentalGroup S x₀) 2) :=
    MonoidHom.mk' (fun φ a => val φ (surjInv hcls a)) fun φ ψ => funext fun a => Subtype.ext (by
      simp only [Pi.mul_apply, Subgroup.coe_mul]
      refine Eq.trans ?_ (mk_displacement_comp (hθ φ) (hθ ψ) _)
      refine congrArg (fun z => QuotientGroup.mk' _ (z * _)) ?_
      simp [θ])
  refine ⟨τ, fun φ f hf => ⟨fun a b => ?_, fun x => ?_⟩⟩
  · show val φ (surjInv hcls (a + b)) = val φ (surjInv hcls a) * val φ (surjInv hcls b)
    rw [← hmul]
    refine hwd φ _ _ ?_
    rw [surjInv_eq hcls]
    simp only [cls, ofMul_mul, map_add]
    exact (congrArg₂ (· + ·) (surjInv_eq hcls a) (surjInv_eq hcls b)).symm
  · refine (congrArg Subtype.val (hwd φ _ x (surjInv_eq hcls (cls x)))).trans ?_
    simp only [mapOfEq_eq_frameHom hx₀ E γ hγ hE f, hf]
    rfl

/-- **The second Johnson homomorphism exists and is unique.** -/
theorem existsUnique_isSecondJohnsonHomomorphism (hS : Surface.IsOfType S g 1 0) (hg : 1 ≤ g)
    [T2Space S] : ∃! τ, IsSecondJohnsonHomomorphism o x₀ hx₀ τ := by
  have := hS.pathConnectedSpace
  obtain ⟨E, b, hb, hbi, hrange, hE, hreal⟩ := Surface.exists_boundaryWordBasis o hg hS hx₀
  obtain ⟨τ, hτ⟩ := exists_isSecondJohnsonHomomorphism (o := o) hx₀ E
    ((FundamentalGroup.circleLoop b).cast hb.symm hb.symm)
    (fun t => by rw [← hrange]; exact ⟨_, rfl⟩) hE
  refine ⟨τ, hτ, fun τ' hτ' => MonoidHom.ext fun φ => funext fun a => Subtype.ext ?_⟩
  obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective (φ : Surface.Mod o (∅ : Set S))
  obtain ⟨y, rfl⟩ :=
    Hurewicz.loopClass_surjective (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x₀ a
  exact ((hτ' φ f hf).2 y.toMul).trans ((hτ φ f hf).2 y.toMul).symm

/-- **The functional of Morita's quotient factors through the second Johnson homomorphism.** -/
theorem exists_moritaQuotientHom (Θ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℚ)
    {τ : Surface.johnsonFiltration o x₀ hx₀ 2 →*
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)) →
        Group.lowerCentralPiece (FundamentalGroup S x₀) 2)}
    (hτ : IsSecondJohnsonHomomorphism o x₀ hx₀ τ) :
    ∃ q : τ.range →* Multiplicative ℚ, ∀ φ : Surface.johnsonFiltration o x₀ hx₀ 2,
      Multiplicative.toAdd (q (τ.rangeRestrict φ)) = moritaQuotient Θ (fun a =>
        (frameHom o hx₀ E γ hγ hE (φ : Surface.Mod o (∅ : Set S)) : Aut g) (FreeGroup.of a) *
          (FreeGroup.of a)⁻¹) := by
  let D : Surface.johnsonFiltration o x₀ hx₀ 2 → Fin g ⊕ Fin g → FreeGroup (Fin g ⊕ Fin g) :=
    fun φ a => (frameHom o hx₀ E γ hγ hE (φ : Surface.Mod o (∅ : Set S)) : Aut g)
      (FreeGroup.of a) * (FreeGroup.of a)⁻¹
  have hD : ∀ φ a, D φ a ∈ (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 2 :=
    fun φ a => frameHom_displacement_mem hx₀ E γ hγ hE φ.2 _
  have hadd : ∀ φ ψ, moritaQuotient Θ (D (φ * ψ)) =
      moritaQuotient Θ (D φ) + moritaQuotient Θ (D ψ) := fun φ ψ => by
    rw [← moritaQuotient_mul Θ (hD φ)]
    refine moritaQuotient_congr Θ (fun a => mul_mem (hD φ a) (hD ψ a)) fun a => ?_
    refine (QuotientGroup.eq).1 (Eq.symm ?_)
    have e := mk_displacement_comp
      (θ := (frameHom o hx₀ E γ hγ hE (φ : Surface.Mod o (∅ : Set S)) : Aut g).toMonoidHom)
      (θ' := (frameHom o hx₀ E γ hγ hE (ψ : Surface.Mod o (∅ : Set S)) : Aut g).toMonoidHom)
      (frameHom_displacement_mem hx₀ E γ hγ hE φ.2) (frameHom_displacement_mem hx₀ E γ hγ hE ψ.2)
      (FreeGroup.of a)
    rw [← map_mul] at e
    simp only [D, Subgroup.coe_mul, map_mul, MulAut.mul_apply]
    exact e
  let Φ : Surface.johnsonFiltration o x₀ hx₀ 2 →* Multiplicative ℚ :=
    MonoidHom.mk' (fun φ => Multiplicative.ofAdd (moritaQuotient Θ (D φ))) fun φ ψ => by
      rw [hadd, ofAdd_add]
  have hker : τ.ker ≤ Φ.ker := fun φ hφ => by
    obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective (φ : Surface.Mod o (∅ : Set S))
    have h3 : ∀ a, D φ a ∈ (⊤ : Subgroup (FreeGroup (Fin g ⊕ Fin g))).lowerCentralSeries 3 :=
      fun a => by
        have e := (hτ φ f hf).2 (E.symm (FreeGroup.of a))
        rw [MonoidHom.mem_ker.1 hφ, Pi.one_apply, OneMemClass.coe_one] at e
        have h := Subgroup.map_mem_lowerCentralSeries E.toMonoidHom le_top
          ((QuotientGroup.eq_one_iff _).1 e.symm)
        simp only [mapOfEq_eq_frameHom hx₀ E γ hγ hE f, hf, MulEquiv.coe_toMonoidHom, map_mul,
          map_inv, MulEquiv.apply_symm_apply] at h
        exact h
    have h0 : moritaQuotient Θ (D φ) = 0 := by
      rw [moritaQuotient_congr Θ (D' := fun _ => 1) (fun _ => one_mem _)
        (fun a => by rw [inv_one, one_mul]; exact h3 a)]
      simp [moritaQuotient, coefficientThree, Unitriangular.one_eq]
    exact MonoidHom.mem_ker.2 (congrArg Multiplicative.ofAdd h0)
  refine ⟨(QuotientGroup.lift τ.ker Φ hker).comp
    (QuotientGroup.quotientKerEquivRange τ).symm.toMonoidHom, fun φ => ?_⟩
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    show (QuotientGroup.quotientKerEquivRange τ).symm (τ.rangeRestrict φ) = QuotientGroup.mk φ from
      (MulEquiv.symm_apply_eq _).2 rfl]
  rfl

end FiniteTypeFoundations
