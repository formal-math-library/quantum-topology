/-
Dualisable sectors of constant defects.
-/
import Canon.Lemmas.ConformalNet.Dual.ConstantSector
import Canon.Lemmas.ConformalNet.Dual.SectorConjugate
import Canon.Lemmas.VonNeumann.AdjunctionTransport
import Canon.Lemmas.VonNeumann.ConjugateBimodule.Pinching

/-!
# Dualisable sectors of constant defects

A representation of the algebra of a constant defect whose image is all operators that commute
with finitely many orthogonal projections of sum one gives a dualisable sector: as a bimodule over
the algebra and the scalars it has an adjoint, and the right action of the algebra on the adjoint,
transposed, is a representation whose sector, turned upside down, is this adjoint.

## Main results

* `ConformalNet.BicolouredNet.isDualizable_constantSector`: the sector is dualisable.
-/

open VonNeumannAlgebra VonNeumannAlgebra.ScalarBimodule

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

namespace BicolouredNet

variable {G : BicolouredNet Net.trivial Net.trivial} {M : VonNeumannAlgCat.{0}}
  {θ : ∀ I, M.Elements →ₗ[ℂ] (G.alg I).Elements}
  {θ' : ∀ I, (G.alg I).Elements →ₗ[ℂ] M.Elements}

/-- **Sectors of block diagonal representations are dualisable.** -/
theorem isDualizable_constantSector (hθ : ∀ I, IsOrientedHom (I.positive = true) (θ I))
    (hθ' : ∀ I : BiInterval, IsOrientedHom (I.positive = true) (θ' I))
    (h₁ : ∀ I x, θ' I (θ I x) = x) (h₂ : ∀ I x, θ I (θ' I x) = x)
    (hnat : ∀ {I J : BiInterval} (f : BiInterval.Emb I J) x, θ' J (G.map f x) = θ' I x)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : M.Elements →⋆ₐ[ℂ] (H →L[ℂ] H)) (hπ : IsNormalMap fun m => π m)
    (S : StandardForm (G.alg BiInterval.standard).alg) {n : ℕ} (q : Fin n → H →L[ℂ] H)
    (hq : ∀ i, IsStarProjection (q i)) (ho : ∀ i j, i ≠ j → q i * q j = 0) (hone : ∑ i, q i = 1)
    (hfull : ∀ b, (∃ m, π m = b) ↔ ∀ i, Commute (q i) b) :
    (constantSector θ' hθ' π hnat hπ).IsDualizable := by
  let T : StandardForm ((BicolouredNet.identity Net.trivial).alg BiInterval.standard).alg :=
    ScalarBimodule.standard
  let X := (constantSector θ' hθ' π hnat hπ).toBimodule
  have hright : ∀ a : H →L[ℂ] H, a ∈ X.rightCommutant := fun a =>
    Bimodule.mem_rightCommutant.2 fun y => ContinuousLinearMap.ext fun v => map_smul a _ v
  have hleft : ∀ b, b ∈ X.leftImage ↔ b ∈ X.rightCommutant ∧ ∀ i, Commute (q i) b := fun b => by
    refine IsNormalMap.mem_range.trans ⟨?_, fun hb => ?_⟩
    · rintro ⟨x, rfl⟩
      exact ⟨hright _, (hfull _).1 ⟨θ' _ x, rfl⟩⟩
    · obtain ⟨m, rfl⟩ := (hfull b).2 hb.2
      exact ⟨θ _ m, congrArg π (h₁ _ m)⟩
  obtain ⟨Y, S', T', ⟨a⟩⟩ :=
    Bimodule.isDualizable_of_pinching S T X q hq (fun i => hright (q i)) ho hone hleft
  obtain ⟨k, hk⟩ := exists_conjugation Y.space
  let π' : M.Elements →⋆ₐ[ℂ] (Y.space →L[ℂ] Y.space) :=
    compHom ((transposeHom hk).comp Y.right) (θ BiInterval.standard) (hθ _) rfl
  have hπ' : IsNormalMap fun m => π' m :=
    isNormalMap_comp (φ := fun m => θ BiInterval.standard m)
      (π := fun z => transpose k (Y.right z).unop) (hθ _).normal
      (IsNormalMap.transpose hk Y.right_normal)
  refine ⟨(constantSector θ' hθ' π' hnat hπ').turned hk, S', T', ?_⟩
  refine (Sector.turned_toBimodule (constantSector θ' hθ' π' hnat hπ') hk).symm ▸ ?_
  refine a.nonempty_congr (LinearIsometryEquiv.refl ℂ Y.space) (fun z v => ?_) fun x v => ?_
  · have hz : ∀ (l : scalar.toStarSubalgebra →⋆ₐ[ℂ] (Y.space →L[ℂ] Y.space)) y,
        l y = transpose k (act Y.space y) := fun l y => by
      conv_lhs => rw [eq_smul_one y, map_smul, map_one l]
      exact ((map_smul (transpose k) _ _).trans (congrArg _ (transpose_one hk))).symm
    exact congrArg (fun b : Y.space →L[ℂ] Y.space => b v) (hz Y.left z)
  · refine congrArg (fun b : Y.space →L[ℂ] Y.space => b v) ?_
    show (Y.right x).unop = transpose k
      (transpose k (Y.right (θ _ (θ' BiInterval.standard x))).unop)
    rw [h₂, transpose_transpose hk]

end BicolouredNet

end ConformalNet
