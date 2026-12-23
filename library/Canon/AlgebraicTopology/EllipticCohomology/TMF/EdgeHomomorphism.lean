import Canon.AlgebraicTopology.EllipticCohomology.TMF.Descent

noncomputable section

universe v u

open CategoryTheory Limits MvPolynomial

namespace CategoryTheory.ConvergentSpectralSequence

variable {E₂ : ℤ → ℤ → AddCommGrpCat.{v}} {H : ℤ → AddCommGrpCat.{u}}
  (S : ConvergentSpectralSequence E₂ H)

/-- The inclusion `E_{2+k}^{0,q} ↪ E₂^{0,q}`. Page `r + 1` is the homology of page `r`.
At `(0, q)` the incoming `d_r` starts at `(-r, q + r - 1)`, where page `r` vanishes, so
`E_{r+1}^{0,q} ≅ ker (d_r : E_r^{0,q} → E_r^{r,q-r+1}) ⊂ E_r^{0,q}`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §9.3, unnumbered (displayed formula
preceding Definition 9.18).
Catalogue: ht-con-edge-homomorphism-of-a-spectral-sequence. -/
def zeroColumnι (q : ℤ) : (k : ℕ) → (S.E.page (2 + k)).X (0, q) ⟶ (S.E.page 2).X (0, q)
  | 0 => (S.E.pageXIsoOfEq (0, q) (2 + ((0 : ℕ) : ℤ)) 2).hom
  | k + 1 =>
    have hz : IsZero ((S.E.page (2 + k)).X (-(2 + k), q + (2 + k) - 1)) := by
      have h : ∀ (r : ℤ) (hr : 2 ≤ r), IsZero ((S.E.page r).X (-(2 + k), q + (2 + k) - 1)) := by
        intro r hr
        induction r, hr using Int.leInduction with
        | base => exact S.isZero _ _ (by omega)
        | succ r hr ih =>
          exact IsZero.of_iso (ShortComplex.isZero_homology_of_isZero_X₂
            (S := (S.E.page r).sc (-(2 + k), q + (2 + k) - 1)) ih)
            (S.E.iso r (r + 1) (-(2 + k), q + (2 + k) - 1)).symm
      exact h _ (by omega)
    (S.E.pageXIsoOfEq (0, q) (2 + ((k + 1 : ℕ) : ℤ)) (2 + k + 1)).hom ≫
      (S.E.iso (2 + k) (2 + k + 1) (0, q)).inv ≫
      ((S.E.page (2 + k)).isoHomologyπ (-(2 + k), q + (2 + k) - 1) (0, q)
        ((ComplexShape.up' ((2 + (k : ℤ), 1 - (2 + (k : ℤ))) : ℤ × ℤ)).prev_eq'
          (show ((-(2 + (k : ℤ)), q + (2 + (k : ℤ)) - 1) : ℤ × ℤ) +
              ((2 + (k : ℤ), 1 - (2 + (k : ℤ))) : ℤ × ℤ) = (0, q) by
            ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring))
        (hz.eq_of_src _ _)).inv ≫
      (S.E.page (2 + k)).iCycles (0, q) ≫ zeroColumnι q k

/-- The inclusion `E_∞^{0,-n} = E_{r₀}^{0,-n} ↪ E₂^{0,-n}`, followed by the chosen
identification of `E₂^{0,-n}` with the `E₂`-term `E₂ 0 (-n)`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §9.3, unnumbered (displayed formula
preceding Definition 9.18).
Catalogue: ht-con-edge-homomorphism-of-a-spectral-sequence. -/
def eInftyZeroι (n : ℤ) :
    (S.E.page (S.r₀ n 0) (S.two_le_r₀ n 0)).X (((0 : ℕ) : ℤ), -n - ((0 : ℕ) : ℤ)) ⟶ E₂ 0 (-n) :=
  ((S.E.page (S.r₀ n 0) (S.two_le_r₀ n 0)).XIsoOfEq (by simp)).hom ≫
    (S.E.pageXIsoOfEq (0, -n) (S.r₀ n 0) (2 + ((S.r₀ n 0 - 2).toNat : ℤ))
      (by have := S.two_le_r₀ n 0; omega) (S.two_le_r₀ n 0)).hom ≫
    S.zeroColumnι (-n) _ ≫ (S.e₂Iso 0 (-n)).hom

/-- The edge homomorphism `e : H_n → E₂^{0,-n}` of a convergent spectral sequence: the quotient
`H_n = F^0 H_n → F^0 H_n / F^1 H_n ≅ E_∞^{0,-n}`, followed by `E_∞^{0,-n} ↪ E₂^{0,-n}`. Its kernel
is `F^1 H_n`, and its image is `E_∞^{0,-n}`, the permanent cycles of filtration `0`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §9.3, unnumbered (displayed formula
preceding Definition 9.18).
Catalogue: ht-con-edge-homomorphism-of-a-spectral-sequence. -/
def edge (n : ℤ) : H n →+ E₂ 0 (-n) :=
  (S.eInftyZeroι n).hom.comp <| (S.eInftyIso n 0).toAddMonoidHom.comp <|
    (QuotientAddGroup.mk' _).comp <|
      (AddMonoidHom.id (H n)).codRestrict (S.F n 0) fun x => by
        rw [S.F_zero]; exact AddSubgroup.mem_top x

end CategoryTheory.ConvergentSpectralSequence

namespace EInfinityModel

variable (M : EInfinityModel.{u})

/-- The edge homomorphism `e : π_n(tmf) → E₂^{0,-n}` of the descent spectral sequence
`H^s(M̄_ell; ω^{⊗k}) ⟹ π_{2k-s}(Tmf)`. It is `π_n(tmf) → π_n(Tmf)` (the connective cover)
followed by the edge homomorphism of the spectral sequence. The target is
`H^0(M̄_ell; ω^{⊗k}) = mf_k` (`H 0 k`) for `n = 2k`, and `0` for `n` odd.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §9.3, unnumbered (displayed formula
preceding Definition 9.18).
Catalogue: ht-con-edge-homomorphism-of-a-spectral-sequence. -/
def DescentSpectralSequence.tmfEdge {Tmf : M.W.Localization} (tmf : M.ConnectiveTMF Tmf)
    {H : ℤ → ℤ → AddCommGrpCat.{v}} (S : M.SheafSpectralSequence Tmf H) (n : ℤ) :
    (M.homotopyGroup n).obj tmf.obj →+ descentE₂ H 0 (-n) :=
  (ConvergentSpectralSequence.edge S n).comp ((M.homotopyGroup n).map tmf.map).hom

end EInfinityModel

namespace ModularForm

/-- The ring `mf_*/2 = ℤ[c₄, c₆, Δ]/(c₄³ - c₆² - 1728Δ)` of integral modular forms of
level one, with `c₄, c₆, Δ = X 0, X 1, X 2`, graded by `integralWeight`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, equation (9.5), §9.3.
Catalogue: ht-def-ring-homomorphism-iota-mf-2-mf-1-3-2-and-the-edge-homomorphi. -/
abbrev IntegralRing : Type :=
  MvPolynomial (Fin 3) ℤ ⧸ Ideal.span {(X 0 ^ 3 - X 1 ^ 2 - 1728 * X 2 : MvPolynomial (Fin 3) ℤ)}

/-- The weights `*/2` of `c₄, c₆, Δ`, namely `4, 6, 12` (topological degrees `8, 12, 24`).
See more: Bruner–Rognes, The Adams spectral sequence for tmf, equation (9.5), §9.3.
Catalogue: ht-def-ring-homomorphism-iota-mf-2-mf-1-3-2-and-the-edge-homomorphi. -/
def integralWeight : Fin 3 → ℕ := ![4, 6, 12]

/-- The ring `mf_1(3)_*/2 = ℤ[a₁, a₃]`, with `a₁, a₃ = X 0, X 1`, graded by
`gammaOneThreeWeight`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, equation (9.5), §9.3.
Catalogue: ht-def-ring-homomorphism-iota-mf-2-mf-1-3-2-and-the-edge-homomorphi. -/
abbrev GammaOneThreeRing : Type := MvPolynomial (Fin 2) ℤ

/-- The weights `*/2` of `a₁, a₃`, namely `1, 3` (topological degrees `2, 6`).
See more: Bruner–Rognes, The Adams spectral sequence for tmf, equation (9.5), §9.3.
Catalogue: ht-def-ring-homomorphism-iota-mf-2-mf-1-3-2-and-the-edge-homomorphi. -/
def gammaOneThreeWeight : Fin 2 → ℕ := ![1, 3]

end ModularForm

namespace WeierstrassCurve

/-- The curve `y² + a₁xy + a₃y = x³` over `ℤ[a₁, a₃]`, the universal curve with a
`Γ₁(3)`-structure (the point `(0, 0)` of exact order `3`).
See more: Bruner–Rognes, The Adams spectral sequence for tmf, equation (9.5), §9.3.
Catalogue: ht-def-ring-homomorphism-iota-mf-2-mf-1-3-2-and-the-edge-homomorphi. -/
def gammaOneThree : WeierstrassCurve (MvPolynomial (Fin 2) ℤ) := ⟨X 0, 0, X 1, 0, 0⟩

end WeierstrassCurve

namespace ModularForm

/-- The ring homomorphism `ι : mf_*/2 → mf_1(3)_*/2` that `ι : tmf → tmf_1(3)` induces on the
targets of the edge homomorphisms. It sends `c₄, c₆, Δ` to the invariants of
`y² + a₁xy + a₃y = x³`: `c₄ ↦ a₁(a₁³ - 24a₃)`, `c₆ ↦ -a₁⁶ + 36a₁³a₃ - 216a₃²` and
`Δ ↦ a₃³(a₁³ - 27a₃)`. It is well defined by `c₄³ - c₆² = 1728Δ`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, equation (9.5), §9.3.
Catalogue: ht-def-ring-homomorphism-iota-mf-2-mf-1-3-2-and-the-edge-homomorphi. -/
def toGammaOneThree : IntegralRing →+* GammaOneThreeRing :=
  Ideal.Quotient.lift _ (eval₂Hom (Int.castRingHom _) ![WeierstrassCurve.gammaOneThree.c₄,
      WeierstrassCurve.gammaOneThree.c₆, WeierstrassCurve.gammaOneThree.Δ])
    fun a ha => by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      simp only [map_mul, map_sub, map_pow, map_ofNat, eval₂Hom_X']
      change _ * (WeierstrassCurve.gammaOneThree.c₄ ^ 3 - WeierstrassCurve.gammaOneThree.c₆ ^ 2 -
        1728 * WeierstrassCurve.gammaOneThree.Δ) = 0
      rw [WeierstrassCurve.gammaOneThree.c_relation, sub_self, mul_zero]

end ModularForm
