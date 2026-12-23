import Canon.Lemmas.AGS.GraphPresentation.Proofs.Relations
import Canon.Lemmas.AGS.GraphPresentation.TrivialLabel
import Canon.Lemmas.AGS.GraphPresentation.Universal

/-!
# The map of the presented algebra to the graph algebra

## Main results

* `AGS.GraphPresentation.IsSymmetry.exists_algHom`: the presented algebra maps to the graph algebra,
  the generators to the monodromies.
-/

open TensorProduct Hopf Hopf.LatticeAlgebra CategoryTheory MonoidalCategory BraidedCategory

noncomputable section

namespace AGS.GraphPresentation

variable {H : Type*} [Ring H] [HopfAlgebra ℂ H] {ι : Type*} {n : ι → Type} [∀ I, Fintype (n I)]
  [∀ I, DecidableEq (n I)] {D : GaugeData (fun _ : Unit => H) n} [BraidedCategory (FDRep ℂ H)]
  [∀ X : FDRep ℂ H, (tensorLeft X).IsLeftAdjoint] {θ : 𝟭 (FDRep ℂ H) ≅ 𝟭 (FDRep ℂ H)} {v κ : H}

/-- The presented algebra maps to the graph algebra: the entries of the generating matrices to the
entries of the monodromies of the loops. -/
theorem IsSymmetry.exists_algHom (h : IsSymmetry D v κ)
    (hβ : ∀ V W : FDRep ℂ H, (β_ V W).hom.1 =
      (TensorProduct.comm ℂ V.V W.V).toLinearMap ∘ₗ FDRep.tensorAction V W (D.rMatrix ()))
    (hθ : ∀ V, (θ.hom.app V).1 = V.ρ κ) (F : CoendAlgebra (FDRep ℂ H)) (g m : ℕ) :
    ∃ f : Presented D g m →ₐ[ℂ] Carrier (graphAlgebra F g m).X, ∀ p I a b,
      f (generator D p I a b) =
        (loopMonodromy θ (graphPattern g m) F p.position (object D I)).1
          ((LinearMap.proj a : Module.Dual ℂ (n I → ℂ)) ⊗ₜ[ℂ] (Pi.single b 1 : n I → ℂ)) := by
  obtain ⟨c, hc, hp⟩ := h.phase
  obtain ⟨f, hf, -⟩ := existsUnique_lift (g := g) (m := m) (h.eq_of_relation (F := F) hβ hp)
    fun p I hI => by
      rw [h.root_eq_one hp hI, inv_one, one_smul]
      exact entries_of_trivial (L := (graphAlgebra F g m).X) (FurtherTheory.AGS.factor_algebra
        (graphPattern g m) F (f := factorIncl F.one) (fun _ => rfl) p.position).2 hI
  refine ⟨f, fun p I a b => ?_⟩
  rw [monodromy_eq hθ (h.isRibbon hθ hβ) (hc I)]
  exact congrFun (congrFun (hf p I) a) b

end AGS.GraphPresentation

end
