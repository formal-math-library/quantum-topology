import Canon.AGS.Monodromy
import Canon.Lemmas.AGS.GraphPresentation.Basic
import Canon.Lemmas.AGS.GraphPresentation.Operators

/-!
# The monodromies of the loops as matrices

## Main results

* `AGS.GraphPresentation.IsSymmetry.isRibbon`: the square of the root `κ` acts as the inverse of the
  twist.
* `AGS.GraphPresentation.monodromy_eq`: the matrices `AGS.loopMonodromy` of the loops of the graph
  algebra are those of the coend algebra, divided by `κ`.
-/

open TensorProduct Hopf Hopf.LatticeAlgebra CategoryTheory MonoidalCategory BraidedCategory

noncomputable section

namespace AGS.GraphPresentation

variable {H : Type*} [Ring H] [HopfAlgebra ℂ H] {ι : Type*} {n : ι → Type} [∀ I, Fintype (n I)]
  [∀ I, DecidableEq (n I)] {D : GaugeData (fun _ : Unit => H) n} [BraidedCategory (FDRep ℂ H)]
  {θ : 𝟭 (FDRep ℂ H) ≅ 𝟭 (FDRep ℂ H)} {κ : H} (hθ : ∀ V, (θ.hom.app V).1 = V.ρ κ)

include hθ in
/-- The square of the root `κ` of the ribbon element acts as the inverse of the twist. -/
theorem IsSymmetry.isRibbon {v : H} (h : IsSymmetry D v κ)
    (hβ : ∀ V W : FDRep ℂ H, (β_ V W).hom.1 =
      (TensorProduct.comm ℂ V.V W.V).toLinearMap ∘ₗ FDRep.tensorAction V W (D.rMatrix ())) :
    TensorCat.IsRibbon (θ ≪≫ θ).symm := by
  have e : θ ≪≫ θ = (FDRep.ribbonTwist h.isRibbonElement).1.symm := by
    ext V
    refine FDRep.hom_ext ?_
    refine (congrArg₂ (fun f g => f ∘ₗ g) (hθ V) (hθ V)).trans ?_
    exact (map_mul V.ρ κ κ).symm.trans (congrArg V.ρ h.sq)
  have hc : ∀ V W : FDRep ℂ H, (β_ V W).hom = (FDRep.braiding (D.isUniversal ()) V W).hom :=
    fun V W => FDRep.hom_ext (hβ V W)
  rw [e]
  refine ⟨fun V W => ?_, (FDRep.ribbonTwist h.isRibbonElement).2.2⟩
  rw [hc, hc]
  exact (FDRep.ribbonTwist h.isRibbonElement).2.1 V W

variable [∀ X : FDRep ℂ H, (tensorLeft X).IsLeftAdjoint]
  (F : CoendAlgebra (FDRep ℂ H)) (g m : ℕ)

/-- The factor of a loop in the graph algebra. -/
abbrev loopIncl (p : Loop g m) : F.X ⟶ (graphAlgebra F g m).X :=
  factorIncl F.one (2 * g + m) p.position

variable {F g m}

include hθ in
/-- The matrices of the loops of the graph algebra are those of the coend algebra, divided by
`κ`. -/
theorem monodromy_eq (hr : TensorCat.IsRibbon (θ ≪≫ θ).symm) {c : ℂ} {I : ι}
    (hc : D.rep () I κ = algebraMap ℂ _ c) (p : Loop g m) (a b : n I) :
    (loopMonodromy θ (graphPattern g m) F p.position (object D I)).1
        ((LinearMap.proj a : Module.Dual ℂ (n I → ℂ)) ⊗ₜ[ℂ] (Pi.single b 1 : n I → ℂ)) =
      (c⁻¹ • entries (loopIncl F g m p) (object D I) (basis D I)) a b := by
  have h1 : ∀ x, (θ.inv.app (object D I)).1 x = c⁻¹ • x := fun x => by
    have h2 : (θ.inv.app (object D I)).1 ((θ.hom.app (object D I)).1 x) = x :=
      LinearMap.congr_fun (congrArg Subtype.val (θ.hom_inv_id_app (object D I))) x
    have h3 : (object D I).ρ κ x = c • x :=
      LinearMap.congr_fun ((congrArg Matrix.toLinAlgEquiv' hc).trans (AlgEquiv.commutes _ _)) x
    rw [hθ, h3, map_smul] at h2
    rcases eq_or_ne c 0 with rfl | h0
    · rw [zero_smul] at h2
      rw [← h2, map_zero, smul_zero]
    · rw [← h2, inv_smul_smul₀ h0, h2]
  have h4 : basis D I b = (Pi.single b 1 : n I → ℂ) := Pi.basisFun_apply ℂ (n I) b
  have h5 : (basis D I).coord a = (LinearMap.proj a : Module.Dual ℂ (n I → ℂ)) :=
    LinearMap.ext fun x => Pi.basisFun_repr ℂ (n I) x a
  rw [← h4, ← h5, loopMonodromy_apply hr]
  refine (congrArg (fun x => (F.ι (object D I) ≫ loopIncl F g m p).1
    ((basis D I).coord a ⊗ₜ[ℂ] x)) (h1 _)).trans ?_
  rw [TensorProduct.tmul_smul]
  exact map_smul _ _ _

end AGS.GraphPresentation

end
