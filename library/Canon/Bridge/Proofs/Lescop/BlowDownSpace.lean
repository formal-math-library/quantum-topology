/-
Fenn–Rourke blow-downs and Lescop's formula, read on links of space.
-/
import Canon.Bridge.Proofs.Lescop.ZetaSphere
import Canon.Lemmas.Lescop.BlowDown

/-!
# The formula under a blow-down, with `ζ` read in space

The coefficients `ζ` of the sublinks of the two links of a blow-down are read on links of space
isotopic to them.  The identity of the two surgery sums, in the numbering by the surgered
component `none` and the others, then gives the same invariant.

## Main results

* `Lescop.ofFormulaValue_eq_of_space`.
* `Lescop.ofFormulaValue_eq_of_twistData`: the same from the potential families of the two links
  with an auxiliary knot.
-/

noncomputable section

open scoped Manifold
open Metric

namespace Lescop

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- **`(-1)^(b₋) F` under a blow-down**, with `ζ` read in space. -/
theorem ofFormulaValue_eq_of_space {m n : ℕ} {L : Knot.IntFramedLink (𝓡 3) S3 m}
    {L' : Knot.IntFramedLink (𝓡 3) S3 n}
    {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {L₀' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : L.toLink.IsotopicB L₀.toSphere) (hL' : L'.toLink.IsotopicB L₀'.toSphere) {k : Fin m}
    {f : Fin n ↪ Fin m} (hf : Set.range f = {k}ᶜ) (hε : L.framing k = 1 ∨ L.framing k = -1)
    (hM : ∀ a b, L'.toLink.linkingMatrix L'.framing a b =
      L.toLink.linkingMatrix L.framing (f a) (f b) - L.framing k *
        L.toLink.linkingMatrix L.framing (f a) k * L.toLink.linkingMatrix L.framing k (f b))
    {σ : Option (Fin n) ≃ Fin m} (hk : σ none = k) (hσ : ∀ a, σ (some a) = f a)
    {e : Matrix (Fin n) (Fin n) ℤ} {l : Fin n → ℤ}
    (he : ∀ a b, e a b = L.toLink.linkingMatrix L.framing (f a) (f b))
    (hl : ∀ a, l a = L.toLink.linkingMatrix L.framing k (f a))
    {ζ : Finset (Option (Fin n)) → ℚ} {ζ' : Finset (Fin n) → ℚ}
    (hζ : ∀ J : Finset (Option (Fin n)), J.Nonempty →
      (L₀.toPeriodOne.sublink (J.map σ.toEmbedding)).HasZeta (ζ J))
    (hζ' : ∀ J : Finset (Fin n), J.Nonempty → (L₀'.toPeriodOne.sublink J).HasZeta (ζ' J))
    (hid : formulaSum (consMatrix e l (L.framing k)) ζ +
        ((blowDownMatrix e l (L.framing k)).det : ℚ) / 8 =
      L.framing k * formulaSum (blowDownMatrix e l (L.framing k)) ζ')
    {x x' : ℚ} (hx : IsFormulaValue L x) (hx' : IsFormulaValue L' x') :
    IsLescopInvariant.ofFormulaValue L x = IsLescopInvariant.ofFormulaValue L' x' :=
  ofFormulaValue_eq_of_consMatrix (fun _ L hn => existsUnique_isZeta L hn) hf hε hM hk
    hσ he hl (fun J hJ => isZeta_sublink_of_hasZeta hL hJ.map (hζ J hJ))
    (fun J hJ => isZeta_sublink_of_hasZeta hL' hJ (hζ' J hJ)) hid hx hx'

/-- **`(-1)^(b₋) F` under a blow-down**, from the twist of the potential families: `none` is the
auxiliary knot, `some none` the surgered component. -/
theorem ofFormulaValue_eq_of_twistData
    {m n : ℕ} {L : Knot.IntFramedLink (𝓡 3) S3 m}
    {L' : Knot.IntFramedLink (𝓡 3) S3 n}
    {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    {L₀' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : L.toLink.IsotopicB L₀.toSphere) (hL' : L'.toLink.IsotopicB L₀'.toSphere) {k : Fin m}
    {f : Fin n ↪ Fin m} (hf : Set.range f = {k}ᶜ) (hε : L.framing k = 1 ∨ L.framing k = -1)
    (hM : ∀ a b, L'.toLink.linkingMatrix L'.framing a b =
      L.toLink.linkingMatrix L.framing (f a) (f b) - L.framing k *
        L.toLink.linkingMatrix L.framing (f a) k * L.toLink.linkingMatrix L.framing k (f b))
    {σ : Option (Fin n) ≃ Fin m} (hk : σ none = k) (hσ : ∀ a, σ (some a) = f a)
    (T : TwistData
      (auxMatrix ((L.toLink.linkingMatrix L.framing).submatrix f f))
      (auxVector fun a => L.toLink.linkingMatrix L.framing k (f a)) (L.framing k))
    (hU : T.source.zeta {none} = -1 / 24)
    (hζ : ∀ J : Finset (Option (Fin n)), J.Nonempty →
      (L₀.toPeriodOne.sublink (J.map σ.toEmbedding)).HasZeta
        (T.source.zeta (J.map (Function.Embedding.some.optionMap))))
    (hζ' : ∀ J : Finset (Fin n), J.Nonempty →
      (L₀'.toPeriodOne.sublink J).HasZeta (T.target.zeta (J.map .some)))
    {x x' : ℚ} (hx : IsFormulaValue L x) (hx' : IsFormulaValue L' x') :
    IsLescopInvariant.ofFormulaValue L x = IsLescopInvariant.ofFormulaValue L' x' :=
  ofFormulaValue_eq_of_space hL hL' hf hε hM hk hσ (fun _ _ => rfl) (fun _ => rfl) hζ hζ'
    (formulaSum_blowDown _ ((Knot.Link.linkingMatrix_isSymm L.toLink L.framing).submatrix f) _ hε
      T hU) hx hx'
end Lescop
