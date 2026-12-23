/-
A unit step of surgery on the last knot of a framed link, in Lescop's formula.
-/
import Canon.Bridge.Proofs.Lescop.Invariance
import Canon.Bridge.Proofs.Lescop.WalkerValue
import Canon.Bridge.Proofs.Lescop.ZetaSphere
import Canon.Lemmas.Lescop.UnitStep

/-!
# Lescop's formula under a change of the framing of the last knot

The linking matrix of a link of `n + 1` components is the matrix of the first `n` bordered by the
linking numbers with the last one and by its framing.  So twice the values of the formula over
the determinants, on the link and on the first `n` components, differ by Walker's jump.

## Main results

* `Lescop.two_mul_formulaValue_div_sub`
* `Lescop.walkerValue_sub_eq_surgeryJump`
-/

noncomputable section

open scoped Manifold
open Metric Finset Matrix

namespace Lescop

variable {n : ℕ} (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1))

/-- The linking numbers of the components with the last one. -/
def lastLinking : Fin n → ℤ := fun i => L.sphereLinkingNumber i.castSucc (Fin.last n)

/-- The linking matrix is that of the first components, bordered. -/
theorem linkingMatrix_submatrix_eq_consMatrix (f : Fin (n + 1) → ℤ) :
    (L.linkingMatrix f).submatrix finSuccEquivLast.symm finSuccEquivLast.symm =
      consMatrix ((L.sublink Fin.castSuccEmb).linkingMatrix fun i => f i.castSucc) (lastLinking L)
        (f (Fin.last n)) := by
  ext (_ | i) (_ | j) <;> simp only [submatrix_apply, finSuccEquivLast_symm_none,
    finSuccEquivLast_symm_some, consMatrix, lastLinking]
  · exact Knot.Link.linkingMatrix_apply_self _ _ _
  · rw [Knot.Link.linkingMatrix_apply_of_ne _ _ (Fin.castSucc_lt_last j).ne',
      Knot.Link.sphereLinkingNumber_symm]
  · rw [Knot.Link.linkingMatrix_apply_of_ne _ _ (Fin.castSucc_lt_last i).ne]
  · by_cases hij : i = j
    · subst hij
      simp
    · rw [Knot.Link.linkingMatrix_apply_of_ne _ _ hij,
        Knot.Link.linkingMatrix_apply_of_ne _ _ ((Fin.castSucc_injective n).ne hij),
        Knot.Link.sphereLinkingNumber_sublink]
      rfl

/-- **The values of the formula under a change of the framing of the last knot.**  With `ζ` the
coefficients of the sublinks, `e w = l`, `q = l w`, `y₁ / y₂ = q - f` and
`Γ = (δ y₂) ^ 2 (2 A / det e + 1 / 12) + 1 / 12`, where the sum with the framing `f` is
`A + r F - r ^ 2 det e / 24` for `r = f - q`, twice the values over the determinants differ by
Walker's jump. -/
theorem two_mul_formulaValue_div_sub (f : Fin (n + 1) → ℤ) (m : ℤ) {xM xN : ℚ}
    (hxM : IsFormulaValue ⟨L.sublink Fin.castSuccEmb, fun i => f i.castSucc⟩ xM)
    (hxN : IsFormulaValue ⟨L, Function.update f (Fin.last n) (f (Fin.last n) + m)⟩ xN)
    (hD : ((L.sublink Fin.castSuccEmb).linkingMatrix fun i => f i.castSucc).det ≠ 0)
    (hdet : (L.linkingMatrix (Function.update f (Fin.last n) (f (Fin.last n) + m))).det ≠ 0)
    (ζ : Finset (Fin (n + 1)) → ℚ)
    (hζ : ∀ J : Finset (Fin (n + 1)), J.Nonempty →
      IsZeta (L.sublink (J.orderEmbOfFin rfl).toEmbedding) (ζ J))
    {w : Fin n → ℚ}
    (hw : ((L.sublink Fin.castSuccEmb).linkingMatrix fun i => f i.castSucc).map
      (Int.cast : ℤ → ℚ) *ᵥ w = fun i => (lastLinking L i : ℚ))
    {A : ℚ}
    (hA : formulaSum (consMatrix ((L.sublink Fin.castSuccEmb).linkingMatrix fun i => f i.castSucc)
        (lastLinking L) (f (Fin.last n))) (fun J => ζ (J.map finSuccEquivLast.symm.toEmbedding)) =
      A + ((f (Fin.last n) : ℚ) - ∑ i, (lastLinking L i : ℚ) * w i) *
          formulaSum ((L.sublink Fin.castSuccEmb).linkingMatrix fun i => f i.castSucc)
            (fun J => ζ (J.map Fin.castSuccEmb)) -
        ((f (Fin.last n) : ℚ) - ∑ i, (lastLinking L i : ℚ) * w i) ^ 2 *
          (((L.sublink Fin.castSuccEmb).linkingMatrix fun i => f i.castSucc).det : ℚ) / 24)
    {x y : ℤ × ℤ} {δ : ℕ} (hδ : δ ≠ 0) (hxy : Casson.IsWalkerInvariant.bracket x y = 1)
    (hy : y.2 ≠ 0)
    (hyq : (y.1 : ℚ) / y.2 = (∑ i, (lastLinking L i : ℚ) * w i) - f (Fin.last n)) {Γ : ℚ}
    (hΓ : Γ = ((δ : ℚ) * y.2) ^ 2 * (2 * A /
      (((L.sublink Fin.castSuccEmb).linkingMatrix fun i => f i.castSucc).det : ℚ) + 1 / 12) +
        1 / 12) :
    2 * xN / ((L.linkingMatrix (Function.update f (Fin.last n) (f (Fin.last n) + m))).det : ℚ) -
      2 * xM / (((L.sublink Fin.castSuccEmb).linkingMatrix fun i => f i.castSucc).det : ℚ) =
      Casson.IsWalkerInvariant.surgeryJump x y (m, 1) δ Γ := by
  set e := (L.sublink Fin.castSuccEmb).linkingMatrix fun i => f i.castSucc with he
  set g := Function.update f (Fin.last n) (f (Fin.last n) + m) with hgdef
  have hg : (fun i : Fin n => g i.castSucc) = fun i => f i.castSucc :=
    funext fun i => Function.update_of_ne (Fin.castSucc_lt_last i).ne _ _
  have hgl : g (Fin.last n) = f (Fin.last n) + m := Function.update_self _ _ _
  have hcons : (L.linkingMatrix g).submatrix finSuccEquivLast.symm finSuccEquivLast.symm =
      consMatrix e (lastLinking L) (f (Fin.last n) + m) := by
    rw [linkingMatrix_submatrix_eq_consMatrix, hg, hgl]
  have hmap : ∀ J : Finset (Fin n),
      (J.map Function.Embedding.some).map finSuccEquivLast.symm.toEmbedding =
        J.map Fin.castSuccEmb := fun J => by
    rw [Finset.map_map]
    exact congrArg (J.map ·) (Function.Embedding.ext fun i => finSuccEquivLast_symm_some i)
  have huniq : ∀ {k : ℕ} (L' : Knot.Link (𝓡 3) _ k) {a b : ℚ},
      0 < k → IsZeta L' a → IsZeta L' b → a = b :=
    fun L' _ _ hk ha hb => (existsUnique_isZeta L' hk).unique ha hb
  obtain ⟨ζN, hζN, rfl⟩ := (isFormulaValue_iff_formulaSum _ _).1 hxN
  obtain ⟨ζM, hζM, rfl⟩ := (isFormulaValue_iff_formulaSum _ _).1 hxM
  dsimp only at hζN hζM ⊢
  have hsumN : formulaSum (L.linkingMatrix g) ζN = formulaSum
      (consMatrix e (lastLinking L) (f (Fin.last n) + m))
      (fun J => ζ (J.map finSuccEquivLast.symm.toEmbedding)) := by
    refine (formulaSum_conj finSuccEquivLast.symm (fun _ => 1) (fun _ => one_mul 1)
      (fun a b => ?_) fun J hJ => ?_).symm
    · rw [← hcons]; simp
    · exact (huniq _ (Finset.card_pos.2 hJ.map) (hζN _ hJ.map) (hζ _ hJ.map)).symm
  have hsumM : formulaSum e ζM = formulaSum e (fun J => ζ (J.map Fin.castSuccEmb)) := by
    refine Finset.sum_congr rfl fun J hJ => ?_
    have hne := (Finset.mem_filter.1 hJ).2
    have h := IsZeta.sublink_of_range (hζ (J.map Fin.castSuccEmb) hne.map)
      (g := (J.orderEmbOfFin rfl).toEmbedding.trans Fin.castSuccEmb) (by
        rw [Function.Embedding.coe_trans, Set.range_comp]
        simp)
    rw [huniq _ (Finset.card_pos.2 hne) (hζM J hne) h]
  have key := two_mul_div_sub_eq_surgeryJump hw (Knot.Link.linkingMatrix_isSymm _ _) hD
    (f (Fin.last n)) m ?_ (fun J => ζ (J.map finSuccEquivLast.symm.toEmbedding))
    (A := A) (by simpa only [hmap] using hA) hδ hxy hy hyq hΓ
  · have hsig : ((L.linkingMatrix g).map (Int.cast : ℤ → ℝ)).signature =
        ((consMatrix e (lastLinking L) (f (Fin.last n) + m)).map
          (Int.cast : ℤ → ℝ)).signature := by
      rw [← hcons, ← submatrix_map, signature_submatrix_equiv]
    rw [← hcons, det_submatrix_equiv_self] at key
    simp only [hmap, hcons] at key
    rw [hsumN, hsumM, hsig]
    exact key
  · rw [← hcons, det_submatrix_equiv_self]
    exact hdet

/-- The rational number `q = lᵀ e⁻¹ l` for the linking numbers `l` with the last knot. -/
def lastLinkingForm (f : Fin (n + 1) → ℤ) : ℚ :=
  (fun i => (lastLinking L i : ℚ)) ⬝ᵥ
    ((((L.sublink Fin.castSuccEmb).linkingMatrix fun i => f i.castSucc).map
        (Int.cast : ℤ → ℚ))⁻¹ *ᵥ
      fun i => (lastLinking L i : ℚ))

/-- The constant `A` in the sum `A + r F - r ^ 2 det e / 24`, `r = f - q`, of the link as a
function of the framing of the last knot: the sum at the framing `q` that makes the linking
matrix singular. -/
def singularSum (f : Fin (n + 1) → ℤ) (ζ : Finset (Fin (n + 1)) → ℚ) : ℚ :=
  formulaSum (consMatrix ((L.sublink Fin.castSuccEmb).linkingMatrix fun i => f i.castSucc)
      (lastLinking L) (f (Fin.last n))) (fun J => ζ (J.map finSuccEquivLast.symm.toEmbedding)) -
    ((f (Fin.last n) : ℚ) - lastLinkingForm L f) *
      formulaSum ((L.sublink Fin.castSuccEmb).linkingMatrix fun i => f i.castSucc)
        (fun J => ζ (J.map Fin.castSuccEmb)) +
    ((f (Fin.last n) : ℚ) - lastLinkingForm L f) ^ 2 *
      (((L.sublink Fin.castSuccEmb).linkingMatrix fun i => f i.castSucc).det : ℚ) / 24

/-- The leading block of the linking matrix is that of the first components. -/
theorem linkingMatrix_castSucc (f : Fin (n + 1) → ℤ) :
    (L.linkingMatrix f).submatrix Fin.castSucc Fin.castSucc =
      (L.sublink Fin.castSuccEmb).linkingMatrix fun i => f i.castSucc := by
  ext i j
  have h := congrFun (congrFun (linkingMatrix_submatrix_eq_consMatrix L f) (some i)) (some j)
  simpa [consMatrix] using h

/-- The last column of the linking matrix. -/
theorem linkingMatrix_castSucc_last (f : Fin (n + 1) → ℤ) (i : Fin n) :
    L.linkingMatrix f i.castSucc (Fin.last n) = lastLinking L i :=
  Knot.Link.linkingMatrix_apply_of_ne _ _ (Fin.castSucc_lt_last i).ne

/-- **Walker's formula for the slope `(m, 1)` on a presentation.**  If the first `n` components
present `M` and the whole link, with `m` added to the last framing, presents `N`, and `δ y` with
`y₁ / y₂ = q - f` is the rational longitude, the values of `M` and `N` differ by Walker's jump for
`Γ = (δ y₂) ^ 2 (2 A / det e + 1 / 12) + 1 / 12`. -/
theorem walkerValue_sub_eq_surgeryJump (f : Fin (n + 1) → ℤ) (m : ℤ)
    {M N : BordismB.ClosedOrientedManifold 3}
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    (hLM : Kirby.IsSurgery ⟨L.sublink Fin.castSuccEmb, fun i => f i.castSucc⟩
      M.carrier M.orientation)
    (hLN : Kirby.IsSurgery ⟨L, Function.update f (Fin.last n) (f (Fin.last n) + m)⟩
      N.carrier N.orientation)
    {x y : ℤ × ℤ} {δ : ℕ} (hδ : δ ≠ 0) (hxy : Casson.IsWalkerInvariant.bracket x y = 1)
    (hy : y.2 ≠ 0) (hyq : (y.1 : ℚ) / y.2 = lastLinkingForm L f - f (Fin.last n)) {Γ : ℚ}
    (hΓ : ∀ ζ : Finset (Fin (n + 1)) → ℚ,
      (∀ J : Finset (Fin (n + 1)), J.Nonempty →
        IsZeta (L.sublink (J.orderEmbOfFin rfl).toEmbedding) (ζ J)) →
      Γ = ((δ : ℚ) * y.2) ^ 2 * (2 * singularSum L f ζ /
        (((L.sublink Fin.castSuccEmb).linkingMatrix fun i => f i.castSucc).det : ℚ) + 1 / 12) +
          1 / 12) :
    walkerValue N hN - walkerValue M hM =
      Casson.IsWalkerInvariant.surgeryJump x y (m, 1) δ Γ := by
  have hD := hLM.isRationalHomologySphere_iff_det_ne_zero.1 hM
  obtain ⟨xM, hxM⟩ := (wellDefined.1 n ⟨L.sublink Fin.castSuccEmb, fun i => f i.castSucc⟩).exists
  obtain ⟨xN, hxN⟩ := (wellDefined.1 (n + 1)
    ⟨L, Function.update f (Fin.last n) (f (Fin.last n) + m)⟩).exists
  obtain ⟨ζ, hζ, -⟩ := (isFormulaValue_iff_formulaSum _ _).1 hxN
  rw [walkerValue_eq hM hLM hxM, walkerValue_eq hN hLN hxN]
  refine two_mul_formulaValue_div_sub L f m hxM hxN hD
    (hLN.isRationalHomologySphere_iff_det_ne_zero.1 hN) ζ hζ (A := singularSum L f ζ)
    (w := (((L.sublink Fin.castSuccEmb).linkingMatrix fun i => f i.castSucc).map
      (Int.cast : ℤ → ℚ))⁻¹ *ᵥ fun i => (lastLinking L i : ℚ)) ?_ ?_ hδ hxy hy hyq (hΓ ζ hζ)
  · have hu : IsUnit (((L.sublink Fin.castSuccEmb).linkingMatrix fun i => f i.castSucc).map
        (Int.cast : ℤ → ℚ)).det := isUnit_iff_ne_zero.2 (by
      rw [← Int.cast_det]; exact Int.cast_ne_zero.2 hD)
    rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  · simp only [singularSum, lastLinkingForm, dotProduct]
    ring

end Lescop

end
