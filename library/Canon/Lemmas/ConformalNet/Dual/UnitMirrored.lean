/-
The unit sector mirrored.
-/
import Canon.Lemmas.ConformalNet.CentralElement
import Canon.Lemmas.ConformalNet.Dual.ConstantSector
import Canon.Lemmas.ConformalNet.Dual.FoldedDefectPieces
import Canon.Lemmas.ConformalNet.Dual.IdentityExchanged

/-!
# The unit sector mirrored

The unit sector is a representation of the algebra of a constant fusion, turned upside down. When
an antiunitary involution of the space exchanges the images of the two defects as the mirror does,
the sector is its own mirror; everything else on it acts by scalars.

## Main results

* `ConformalNet.BicolouredNet.exists_unit_mirrored`: the unitary onto the mirrored sector.
-/

open VonNeumannAlgebra

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar instHomCoe instElementsCoe

open BiInterval (standard isUpper_standard isLower_standard_reverse standardExchanged)

namespace Net

/-- A linear map intertwines any two representations of the trivial net. -/
theorem intertwine_trivial {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (ρ : scalarAlgebra.Elements →⋆ₐ[ℂ] (H →L[ℂ] H))
    (σ : scalarAlgebra.Elements →⋆ₐ[ℂ] (K →L[ℂ] K)) (V : H ≃ₗᵢ[ℂ] K)
    (x : scalarAlgebra.Elements) (v : H) : V (ρ x v) = σ x (V v) := by
  obtain ⟨c, rfl⟩ := exists_eq_smul_one x
  have h₁ : ρ (c • 1) = c • 1 := (map_smul ρ c 1).trans (congrArg (c • ·) (_root_.map_one ρ))
  have h₂ : σ (c • 1) = c • 1 := (map_smul σ c 1).trans (congrArg (c • ·) (_root_.map_one σ))
  rw [h₁, h₂]
  exact map_smul V c v

end Net

namespace BicolouredNet

variable {A : Net} {s : BicolouredNet Net.trivial A} {r : BicolouredNet A Net.trivial}
  {G : BicolouredNet Net.trivial Net.trivial} (ψ : Fusion s r G) {M : VonNeumannAlgCat.{0}}
  (θ' : ∀ I, (G.alg I).Elements →ₗ[ℂ] M.Elements)
  (hθ' : ∀ I : BiInterval, IsOrientedHom (I.positive = true) (θ' I))
  (hnat : ∀ {I J : BiInterval} (f : BiInterval.Emb I J) x, θ' J (G.map f x) = θ' I x)
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : M.Elements →⋆ₐ[ℂ] (H →L[ℂ] H)) (hπ : IsNormalMap fun m => π m)

/-- **The unit sector is its own mirror.** `β` and `γ` identify each defect with the other one
exchanged, `κ` the fusion with its exchanged one, and `Θ` exchanges the two images in the same
way. -/
theorem exists_unit_mirrored (β : DefectIso r s.exchanged) (γ : DefectIso s r.exchanged)
    (κ : DefectIso G G.exchanged)
    (hκl : ∀ I x, κ.hom I (ψ.left I x) = ψ.exchanged.left I (γ.hom I.leftPart x))
    (hκr : ∀ I y, κ.hom I (ψ.right I y) = ψ.exchanged.right I (β.hom I.rightPart y))
    {Θ : H ≃ₗᵢ⋆[ℂ] H} (hinv : ∀ v, Θ (Θ v) = v)
    (hl : ∀ x, transpose Θ (π (θ' standard (ψ.right standard
        (r.map BiInterval.standardRightExchanged (γ.hom standard.leftPart x))))) =
      π (θ' standard (ψ.left standard x)))
    (hr : ∀ y, transpose Θ (π (θ' standard (ψ.left standard
        (s.map BiInterval.standardLeftExchanged (s.map standard.rightPartExchanged
          (β.hom standard.rightPart y)))))) =
      π (θ' standard (ψ.right standard y)))
    {j₀ : H ≃ₗᵢ⋆[ℂ] H} (hj₀ : ∀ v, j₀ (j₀ v) = v) {j : H ≃ₗᵢ⋆[ℂ] H} (hj : ∀ v, j (j v) = v) :
    let η := (constantSector θ' hθ' π hnat hπ).turned (j := j₀) hj₀
    let η' := ((η.rotated.turned (j := j) hj).congrUpper
      (identityExchanged Net.trivial).symm).congrLower κ
    ∃ V : η.space ≃ₗᵢ[ℂ] η'.space,
      (∀ x v, V (η.upper _ isUpper_standard x v) = η'.upper _ isUpper_standard x (V v)) ∧
      ∀ x v, V (η.lower _ isLower_standard_reverse x v) =
        η'.lower _ isLower_standard_reverse x (V v) := by
  intro η η'
  let V : H ≃ₗᵢ[ℂ] H := ((j₀.trans Θ).trans j₀).trans j
  have key : ∀ (a b : H →L[ℂ] H), transpose Θ b = a → ∀ v : H,
      V (transpose j₀ a v) = transpose j (transpose j₀ b) (V v) := by
    intro a b h v
    rw [← h]
    show j (j₀ (Θ (j₀ (transpose j₀ (transpose Θ b) v)))) =
      transpose j (transpose j₀ b) (j (j₀ (Θ (j₀ v))))
    rw [transpose_apply, transpose_apply, ← transpose_star hj₀, transpose_apply,
      ← transpose_star hinv, transpose_apply, star_star, hj₀, hinv, hj, hj₀]
  refine ⟨V, Net.intertwine_trivial _ _ V, fun z v => ?_⟩
  obtain ⟨z₀, rfl⟩ := G.map_flip_surjective standard z
  have e₁ : η.lower _ isLower_standard_reverse (G.map standard.flip z₀) =
      transpose j₀ (π (θ' standard z₀)) :=
    congrArg (fun m => transpose j₀ (π m)) ((hnat _ _).trans (hnat _ _))
  have e₂ : η'.lower _ isLower_standard_reverse (G.map standard.flip z₀) =
      transpose j (transpose j₀ (π (θ' standard.exchanged (κ.hom standard z₀)))) := by
    refine congrArg (fun m => transpose j (transpose j₀ (π m))) ?_
    show θ' _ (G.map _ (G.map _ (κ.hom standard.reverse (G.map standard.flip z₀)))) = _
    exact (((hnat _ _).trans (hnat _ _)).trans
      (congrArg (θ' _) (κ.natural standard.flip z₀))).trans (hnat _ _)
  refine Eq.trans (congrArg (fun T : H →L[ℂ] H => V (T v)) e₁) (Eq.trans (key _ _ ?_ v)
    (congrArg (fun T : H →L[ℂ] H => T (V v)) e₂).symm)
  have hp : ¬ (standard.exchanged.positive = true) := Bool.false_ne_true
  let σ := compHom π (θ' standard) (hθ' standard) rfl
  have hσ : IsNormalMap fun w => σ w :=
    isNormalMap_comp (φ := fun x => θ' standard x) (π := fun m => π m) (hθ' standard).normal hπ
  let ρ := (transposedHom hinv π (θ' standard.exchanged) (hθ' _) hp).comp
    (κ.hom standard).toStarAlgHom
  have hρ : IsNormalMap fun w => ρ w :=
    (isNormalMap_transposedHom hinv π _ (hθ' _) hp hπ).comp (κ.hom standard)
  refine DFunLike.congr_fun (IsNormalMap.eq_of_eqOn_generators
    ((ψ.generate standard).2 (subset_generated _)) ρ σ hρ hσ ?_) z₀
  rintro _ (⟨x, rfl⟩ | ⟨y, rfl⟩)
  · refine ⟨ψ.left standard x, rfl, ?_⟩
    show transpose Θ (π (θ' standard.exchanged (κ.hom standard (ψ.left standard x)))) = _
    refine Eq.trans (congrArg (fun m => transpose Θ (π m))
      ((hnat standardExchanged _).symm.trans (congrArg (θ' standard)
        ((congrArg (G.map standardExchanged) (hκl standard x)).trans
          (ψ.right_natural _ _ BiInterval.isRightContinuation_standardRightExchanged _).symm))))
      (hl x)
  · refine ⟨ψ.right standard y, rfl, ?_⟩
    show transpose Θ (π (θ' standard.exchanged (κ.hom standard (ψ.right standard y)))) = _
    refine Eq.trans (congrArg (fun m => transpose Θ (π m))
      ((hnat standardExchanged _).symm.trans (congrArg (θ' standard)
        ((congrArg (G.map standardExchanged) (hκr standard y)).trans
          (ψ.left_natural _ _ BiInterval.isLeftContinuation_standardLeftExchanged _).symm))))
      (hr y)

end BicolouredNet

end ConformalNet
