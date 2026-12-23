/-
Proof of Torres's formula for links in integral homology 3-spheres.
-/
import Canon.Lemmas.Alexander.FoxPolynomialCyclic
import Canon.Lemmas.FurtherTheorems.Torres.LinkingValue
import Canon.Lemmas.FurtherTheorems.Torres.Proofs.Formula
import Canon.Lemmas.FurtherTheorems.TorresFormula.LinkHomology
import Canon.FurtherTheorems.TorresFormula.Statements

/-!
# The Torres formula: proof

The formula is proved for the orders of the Alexander modules of the groups of the two links, read
on a closed braid, and carried to the Alexander polynomials by inverting all variables.
-/

open scoped Manifold ContDiff
open AddMonoidAlgebra FundamentalGroup FurtherTheorems.Torres

namespace FurtherTheorems.TorresFormula

/-- Products that are associated in the inverted variables are associated, if the first factors do
not change up to units when the variables are inverted. -/
private theorem associated_mul_of_invert {n : ℕ} {a b x y : AddMonoidAlgebra ℤ (Fin n → ℤ)}
    (ha : Associated (mapDomain (fun s => -s) a) a) (hb : Associated (mapDomain (fun s => -s) b) b)
    (h : Associated (a * mapDomain (fun s => -s) x) (b * mapDomain (fun s => -s) y)) :
    Associated (a * x) (b * y) := by
  let N := mapDomainRingEquiv ℤ (AddEquiv.neg (Fin n → ℤ))
  have hN : ∀ z, N (N z) = z := mapDomain_mapDomain_symm (AddEquiv.neg (Fin n → ℤ))
  have h' : Associated (N (a * N x)) (N (b * N y)) := h.map N
  rw [map_mul, map_mul, hN, hN] at h'
  exact (ha.symm.mul_right x).trans (h'.trans (hb.mul_right y))

/-- The Torres formula for links in integral homology 3-spheres.

Route: the source cites its Proposition 1, the passage between one variable and several, its Lemma
7, the effect of leaving out a component on one-variable polynomials, and its Lemma 2, by which one
variable suffices. Departure: the three are replaced by
`FurtherTheorems.Torres.associated_mapDomain_castSucc`, the analogue of Lemma 7 in several variables
at once, proved without Seifert surfaces. The homology sphere is surgery on a link of the 3-sphere,
and this link together with the given one is drawn as a closed braid, which presents the group of
the given link (`FurtherTheorems.Torres.exists_closurePresentation`); at colour one a cofactor of its
Alexander matrix splits into `t^l - 1` and a cofactor of the smaller link
(`FurtherTheorems.Torres.associated_mapDomain_of_isRelPrime`, and
`FurtherTheorems.Torres.associated_mapDomain_of_generator` for two components). The homomorphism that
counts meridians exists by `FurtherTheorems.Torres.exists_monoidHom_meridianCurve`, and its value on
the last component consists of the linking numbers
(`FurtherTheorems.Torres.apply_eq_of_isLinkingNumber`). -/
theorem torres_formula_proved {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (o : Manifold.Orientation (𝓡 3) M)
    {m : ℕ} (hm : 1 ≤ m) (L : Knot.Link (𝓡 3) M (m + 1)) :
    (∀ i : Fin m, ∃! l : ℤ, IsLinkingNumber o L i.castSucc (Fin.last m) l) ∧
      (∃ Δ, IsAlexanderPolynomial o L Δ) ∧
      (∀ Δ₁ Δ₂, IsAlexanderPolynomial o L Δ₁ → IsAlexanderPolynomial o L Δ₂ → Associated Δ₁ Δ₂) ∧
      (∃ Δ', IsAlexanderPolynomial o (L.sublink Fin.castSuccEmb) Δ') ∧
      (∀ Δ₁ Δ₂, IsAlexanderPolynomial o (L.sublink Fin.castSuccEmb) Δ₁ →
        IsAlexanderPolynomial o (L.sublink Fin.castSuccEmb) Δ₂ → Associated Δ₁ Δ₂) ∧
      ∀ (l : Fin m → ℤ) (Δ : AddMonoidAlgebra ℤ (Fin (m + 1) → ℤ))
        (Δ' : AddMonoidAlgebra ℤ (Fin m → ℤ)),
        (∀ i, IsLinkingNumber o L i.castSucc (Fin.last m) (l i)) → IsAlexanderPolynomial o L Δ →
          IsAlexanderPolynomial o (L.sublink Fin.castSuccEmb) Δ' →
            (m = 1 → ∃ P : AddMonoidAlgebra ℤ (Fin m → ℤ),
              P * (single 1 1 - 1) = single l 1 - 1 ∧
                Associated (mapDomain (fun s i => s i.castSucc) Δ) (P * Δ')) ∧
            (2 ≤ m → Associated (mapDomain (fun s i => s i.castSucc) Δ)
              ((single l 1 - 1) * Δ')) := by
  obtain ⟨Δ₀, hΔ₀⟩ := exists_forall_isAlexanderPolynomial_iff hM o L
  obtain ⟨Δ₀', hΔ₀'⟩ := exists_forall_isAlexanderPolynomial_iff hM o (L.sublink Fin.castSuccEmb)
  refine ⟨fun i => existsUnique_isLinkingNumber hM o L (Fin.castSucc_lt_last i).ne,
    ⟨Δ₀, (hΔ₀ _).2 (Associated.refl _)⟩, fun Δ₁ Δ₂ h₁ h₂ => ((hΔ₀ _).1 h₁).symm.trans ((hΔ₀ _).1 h₂),
    ⟨Δ₀', (hΔ₀' _).2 (Associated.refl _)⟩,
    fun Δ₁ Δ₂ h₁ h₂ => ((hΔ₀' _).1 h₁).symm.trans ((hΔ₀' _).1 h₂), fun l Δ Δ' hl hΔ hΔ' => ?_⟩
  have := hM.2.2.1
  have := hM.2.2.2.2.1
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M
  obtain ⟨T, hT⟩ := exists_tube_preservesOrientation L o
  have hT' : (T.sublink Fin.castSuccEmb).PreservesOrientation o := fun i => hT i.castSucc
  have := isPathConnected_iff_pathConnectedSpace.1 (Manifold3.isPathConnected_complement_of_tube T)
  have := isPathConnected_iff_pathConnectedSpace.1
    (Manifold3.isPathConnected_complement_of_tube (T.sublink Fin.castSuccEmb))
  let x : L.complement := Classical.arbitrary _
  obtain ⟨ψ, hψ, hker, hmer⟩ := exists_monoidHom_meridianCurve hM o T x
  obtain ⟨ψ', hψ', hker', hmer'⟩ := exists_monoidHom_meridianCurve hM o
    (T.sublink Fin.castSuccEmb) (sublinkInclusion L Fin.castSuccEmb x)
  obtain ⟨γ, hγ⟩ := exists_componentCurve T Fin.castSuccEmb (i := Fin.last m)
    fun ⟨i, hi⟩ => (Fin.castSucc_lt_last i).ne hi
  have h := associated_mapDomain_castSucc (M := ⟨M, o⟩) hT hm hψ hker hmer hψ' hmer' hγ
    (fun g hg => apply_eq_of_isLinkingNumber hT hmer' hl hγ hg)
    ((isAlexanderPolynomial_iff_isOrder hM ψ hψ hker
      (fun i g hg => hmer i g (hg.representsLoop hT)) Δ).1 hΔ)
    ((isAlexanderPolynomial_iff_isOrder hM ψ' hψ' hker'
      (fun i g hg => hmer' i g (hg.representsLoop hT')) Δ').1 hΔ')
  let r : (Fin (m + 1) → ℤ) → Fin m → ℤ := fun s i => s i.castSucc
  have hr : mapDomain r (mapDomain (fun s => -s) Δ) = mapDomain (fun s => -s) (mapDomain r Δ) :=
    (mapDomain_mapDomain' _ _ _).trans (mapDomain_mapDomain' (fun s => -s) r Δ).symm
  rw [hr] at h
  refine ⟨fun hm1 => ?_, fun hm2 => ?_⟩
  · subst hm1
    obtain ⟨P, hP⟩ := Alexander.exists_eq_mul_single_sub_one (1 : Fin 1 → ℤ) (l 0)
    have hl1 : l 0 • (1 : Fin 1 → ℤ) = l := by
      funext i
      simp [Subsingleton.elim i 0]
    have h1 : (Pi.single 0 1 : Fin 1 → ℤ) = 1 := by
      funext i
      simp [Subsingleton.elim i 0]
    rw [hl1] at hP
    have h2 := associated_mul_of_invert (associated_mapDomain_neg_single_sub_one _)
      (associated_mapDomain_neg_single_sub_one l) (h1 ▸ h.2 rfl 0)
    rw [hP, mul_comm P, mul_assoc] at h2
    exact ⟨P, hP.symm, h2.of_mul_left (Associated.refl _) (h1 ▸ (prime_single_sub_one 0).ne_zero)⟩
  · have h1 := associated_mul_of_invert (a := 1) (x := mapDomain r Δ)
      (by rw [AddMonoidAlgebra.one_def, mapDomain_single, neg_zero])
      (associated_mapDomain_neg_single_sub_one l) (by rw [one_mul]; exact h.1 hm2)
    rwa [one_mul] at h1

end FurtherTheorems.TorresFormula
