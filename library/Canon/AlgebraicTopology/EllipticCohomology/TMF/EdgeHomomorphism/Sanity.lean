import Canon.AlgebraicTopology.EllipticCohomology.TMF.EdgeHomomorphism

noncomputable section

universe v u

open CategoryTheory Limits MvPolynomial

namespace CategoryTheory.ConvergentSpectralSequence

variable {E₂ : ℤ → ℤ → AddCommGrpCat.{v}} {H : ℤ → AddCommGrpCat.{u}}
  (S : ConvergentSpectralSequence E₂ H)

/-- `E_{2+k}^{0,q} → E₂^{0,q}` is a monomorphism: `E_∞^{0,q}` is a subgroup of `E₂^{0,q}`. Fails
if the page-to-page map in column `0` is not the inclusion of `ker d_r` (for instance the zero map).
Catalogue: ht-con-edge-homomorphism-of-a-spectral-sequence. -/
theorem mono_zeroColumnι (q : ℤ) (k : ℕ) : Mono (S.zeroColumnι q k) := by
  induction k with
  | zero => dsimp only [zeroColumnι]; infer_instance
  | succ k ih => have := ih; dsimp only [zeroColumnι]; infer_instance

/-- `E_∞^{0,-n} → E₂^{0,-n}` is injective.
Catalogue: ht-con-edge-homomorphism-of-a-spectral-sequence. -/
theorem injective_eInftyZeroι (n : ℤ) : Function.Injective (S.eInftyZeroι n).hom := by
  have := S.mono_zeroColumnι (-n) (S.r₀ n 0 - 2).toNat
  have : Mono (S.eInftyZeroι n) := by dsimp only [eInftyZeroι]; infer_instance
  exact (AddCommGrpCat.mono_iff_injective _).1 this

/-- The kernel of the edge homomorphism is the first filtration: `e(x) = 0 ↔ x ∈ F^1 H_n`. Fails
if the edge map forgets the page inclusion `E_∞ ↪ E₂`, or if it is the zero map.
Catalogue: ht-con-edge-homomorphism-of-a-spectral-sequence. -/
theorem edge_eq_zero_iff (n : ℤ) (x : H n) : S.edge n x = 0 ↔ x ∈ S.F n 1 := by
  have hι : ∀ y, (S.eInftyZeroι n).hom y = 0 ↔ y = 0 :=
    (injective_iff_map_eq_zero' _).1 (S.injective_eInftyZeroι n)
  have hx : x ∈ S.F n 0 := by rw [S.F_zero]; exact AddSubgroup.mem_top x
  change (S.eInftyZeroι n).hom (S.eInftyIso n 0 (QuotientAddGroup.mk ⟨x, hx⟩)) = 0 ↔ _
  rw [hι, AddEquiv.map_eq_zero_iff, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]

/-- Degenerate case: a spectral sequence that is concentrated in the column `p = 0` at `E₂`. Then
every differential into or out of the column lands in a zero group, so `E_∞^{0,-n} = E₂^{0,-n}`,
`F^1 H_n = 0`, and the edge homomorphism `H_n → E₂^{0,-n}` is bijective. Fails if the edge map is
zero, or if the page-to-page map in column `0` is not the inclusion of `ker d_r`.
Catalogue: ht-con-edge-homomorphism-of-a-spectral-sequence. -/
theorem bijective_edge_of_isZero (hE : ∀ p q, p ≠ 0 → IsZero ((S.E.page 2).X (p, q)))
    (n : ℤ) : Function.Bijective (S.edge n) := by
  have hz : ∀ (r : ℤ) (hr : 2 ≤ r) (p q : ℤ), p ≠ 0 → IsZero ((S.E.page r hr).X (p, q)) := by
    intro r hr p q hp
    induction r, hr using Int.leInduction with
    | base => exact hE p q hp
    | succ r hr ih =>
      exact IsZero.of_iso (ShortComplex.isZero_homology_of_isZero_X₂
        (S := (S.E.page r).sc (p, q)) ih) (S.E.iso r (r + 1) (p, q)).symm
  have hι : ∀ (q : ℤ) (k : ℕ), IsIso (S.zeroColumnι q k) := by
    intro q k
    induction k with
    | zero => dsimp only [zeroColumnι]; infer_instance
    | succ k ih =>
      have := (S.E.page (2 + k)).isIso_iCycles (0, q) ((2 + k : ℤ), q + (1 - (2 + k : ℤ)))
        ((ComplexShape.up' ((2 + (k : ℤ), 1 - (2 + (k : ℤ))) : ℤ × ℤ)).next_eq'
          (show ((0, q) : ℤ × ℤ) + ((2 + (k : ℤ), 1 - (2 + (k : ℤ))) : ℤ × ℤ) =
              ((2 + k : ℤ), q + (1 - (2 + k : ℤ))) from
            Prod.ext (zero_add _) rfl))
        ((hz _ _ _ _ (by omega)).eq_of_tgt _ _)
      dsimp only [zeroColumnι]; infer_instance
  have hF : S.F n 1 = ⊥ := by
    have hs : ∀ s : ℕ, S.F n 1 ≤ S.F n (s + 1) := by
      intro s
      induction s with
      | zero => exact le_rfl
      | succ s ih =>
        intro x hx
        have := AddCommGrpCat.subsingleton_of_isZero
          (hz _ (S.two_le_r₀ n (s + 1)) ((s + 1 : ℕ) : ℤ) (-n - ((s + 1 : ℕ) : ℤ)) (by omega))
        have : Subsingleton
            (S.F n (s + 1) ⧸ (S.F n (s + 1 + 1)).addSubgroupOf (S.F n (s + 1))) :=
          (S.eInftyIso n (s + 1)).injective.subsingleton
        have h0 := QuotientAddGroup.eq_zero_iff (N := (S.F n (s + 1 + 1)).addSubgroupOf
          (S.F n (s + 1))) ⟨x, ih hx⟩ |>.1 (Subsingleton.elim _ _)
        exact AddSubgroup.mem_addSubgroupOf.1 h0
    refine eq_bot_iff.2 ((le_iInf fun s => ?_).trans (S.iInf_F n).le)
    cases s with
    | zero => rw [S.F_zero]; exact le_top
    | succ s => exact hs s
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
  · have := (S.edge_eq_zero_iff n x).1 hx
    rwa [hF, AddSubgroup.mem_bot] at this
  · have hι' : IsIso (S.eInftyZeroι n) := by
      have := hι (-n) (S.r₀ n 0 - 2).toNat
      dsimp only [eInftyZeroι]; infer_instance
    obtain ⟨z, rfl⟩ := (ConcreteCategory.bijective_of_isIso (S.eInftyZeroι n)).2 y
    obtain ⟨⟨x, hx⟩, hz⟩ := QuotientAddGroup.mk_surjective ((S.eInftyIso n 0).symm z)
    refine ⟨x, ?_⟩
    change (S.eInftyZeroι n).hom (S.eInftyIso n 0 (QuotientAddGroup.mk ⟨x, hx⟩)) = _
    rw [hz, AddEquiv.apply_symm_apply]

end CategoryTheory.ConvergentSpectralSequence

namespace EInfinityModel

variable (M : EInfinityModel.{u})

/-- The edge homomorphism of `tmf` kills exactly the classes whose image in `π_n(Tmf)` has
positive filtration. Fails if `tmfEdge` is the zero map or forgets the page inclusion.
Catalogue: ht-con-edge-homomorphism-of-a-spectral-sequence. -/
theorem DescentSpectralSequence.tmfEdge_eq_zero_iff {Tmf : M.W.Localization}
    (tmf : M.ConnectiveTMF Tmf) {H : ℤ → ℤ → AddCommGrpCat.{u}}
    (S : M.SheafSpectralSequence Tmf H) (n : ℤ) (x : (M.homotopyGroup n).obj tmf.obj) :
    DescentSpectralSequence.tmfEdge M tmf S n x = 0 ↔
      (M.homotopyGroup n).map tmf.map x ∈ S.F n 1 :=
  ConvergentSpectralSequence.edge_eq_zero_iff S n _

end EInfinityModel

namespace ModularForm

/-- `ι(c₄) = a₁(a₁³ - 3·2³a₃)` (Bruner–Rognes (9.5)). Fails for a wrong `Γ₁(3)`-curve (such as
`y² + a₁xy = x³ + a₃`, giving `a₁⁴`), or a misindexed `ι` on generators.
Catalogue: ht-def-ring-homomorphism-iota-mf-2-mf-1-3-2-and-the-edge-homomorphi. -/
theorem toGammaOneThree_c₄ :
    toGammaOneThree (Ideal.Quotient.mk _ (X 0)) =
      (X 0 * (X 0 ^ 3 - 3 * 2 ^ 3 * X 1) : MvPolynomial (Fin 2) ℤ) := by
  rw [toGammaOneThree, Ideal.Quotient.lift_mk, eval₂Hom_X']
  change WeierstrassCurve.gammaOneThree.c₄ = _
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.gammaOneThree]
  ring

/-- `ι(c₆) = -a₁⁶ + 9·2²a₁³a₃ - 27·2³a₃²` (Bruner–Rognes (9.5)). Fails for a sign
error in `c₆`.
Catalogue: ht-def-ring-homomorphism-iota-mf-2-mf-1-3-2-and-the-edge-homomorphi. -/
theorem toGammaOneThree_c₆ :
    toGammaOneThree (Ideal.Quotient.mk _ (X 1)) =
      (-X 0 ^ 6 + 9 * 2 ^ 2 * X 0 ^ 3 * X 1 - 27 * 2 ^ 3 * X 1 ^ 2 : MvPolynomial (Fin 2) ℤ) := by
  rw [toGammaOneThree, Ideal.Quotient.lift_mk, eval₂Hom_X']
  change WeierstrassCurve.gammaOneThree.c₆ = _
  simp only [WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.gammaOneThree]
  ring

/-- `ι(Δ) = a₃³(a₁³ - 27a₃)` (Bruner–Rognes (9.5)). Fails for the opposite sign
convention for `Δ`.
Catalogue: ht-def-ring-homomorphism-iota-mf-2-mf-1-3-2-and-the-edge-homomorphi. -/
theorem toGammaOneThree_Δ :
    toGammaOneThree (Ideal.Quotient.mk _ (X 2)) =
      (X 1 ^ 3 * (X 0 ^ 3 - 27 * X 1) : MvPolynomial (Fin 2) ℤ) := by
  rw [toGammaOneThree, Ideal.Quotient.lift_mk, eval₂Hom_X']
  change WeierstrassCurve.gammaOneThree.Δ = _
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, WeierstrassCurve.gammaOneThree]
  ring

/-- `ι` is graded: under the `u`-action `a₁ ↦ u a₁`, `a₃ ↦ u³ a₃` (weights `gammaOneThreeWeight`),
`ι(c₄), ι(c₆), ι(Δ)` scale by `u⁴, u⁶, u¹²` (weights `integralWeight`). Fails if the weights are
the topological degrees on one side only (`8, 12, 24`).
Catalogue: ht-def-ring-homomorphism-iota-mf-2-mf-1-3-2-and-the-edge-homomorphi. -/
theorem toGammaOneThree_weight (u : ℤ) :
    let σ : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] MvPolynomial (Fin 2) ℤ :=
      aeval fun j => C u ^ gammaOneThreeWeight j * X j
    σ (toGammaOneThree (Ideal.Quotient.mk _ (X 0))) =
        C u ^ integralWeight 0 * toGammaOneThree (Ideal.Quotient.mk _ (X 0)) ∧
      σ (toGammaOneThree (Ideal.Quotient.mk _ (X 1))) =
        C u ^ integralWeight 1 * toGammaOneThree (Ideal.Quotient.mk _ (X 1)) ∧
      σ (toGammaOneThree (Ideal.Quotient.mk _ (X 2))) =
        C u ^ integralWeight 2 * toGammaOneThree (Ideal.Quotient.mk _ (X 2)) := by
  intro σ
  rw [toGammaOneThree_c₄, toGammaOneThree_c₆, toGammaOneThree_Δ]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [σ, map_mul, map_sub, map_neg, map_add, map_pow, map_ofNat, aeval_X] <;>
    simp only [gammaOneThreeWeight, integralWeight, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
    ring

end ModularForm
