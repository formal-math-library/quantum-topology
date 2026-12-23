import Canon.AlgebraicTopology.EllipticCohomology.TMF.Descent
import Canon.AlgebraicTopology.EllipticCohomology.TMF.Descent.Cohomology.Sanity
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

noncomputable section

universe w' w v u

open CategoryTheory Limits Opposite TopPair MvPolynomial

namespace WeierstrassCurve

/-- `ηR` classifies the target `C • W`: `ηR(a₁) = a₁ + 2s`. Fails if `ηR = ηL` (trivial action),
if the target is `C⁻¹ • W` (`a₁ - 2s`), or if `r` and `s` trade places in `strictChange`.
Catalogue: ht-con-weierstrass-hopf-algebroid-3. -/
theorem hopfAlgebroid_ηR_a₁ :
    hopfAlgebroid.ηR.hom (X 0) =
      (X (Sum.inl 0) + 2 * X (Sum.inr 1) : MvPolynomial (Fin 5 ⊕ Fin 3) ℤ) := by
  change classify (R := MvPolynomial (Fin 5 ⊕ Fin 3) ℤ) _ (X 0) = _
  simp [classify, strictAct, strictChange, ofCoeffs, variableChange_a₁]

/-- `ηR(a₆) = a₆ + r a₄ + r² a₂ + r³ - t a₃ - t² - r t a₁`. Fails if `a₄` and `a₆` are misindexed
in `ofCoeffs`/`classify`, or if `r` and `t` are confused.
Catalogue: ht-con-weierstrass-hopf-algebroid-3. -/
theorem hopfAlgebroid_ηR_a₆ :
    hopfAlgebroid.ηR.hom (X 4) =
      (X (Sum.inl 4) + X (Sum.inr 0) * X (Sum.inl 3) + X (Sum.inr 0) ^ 2 * X (Sum.inl 1) +
        X (Sum.inr 0) ^ 3 - X (Sum.inr 2) * X (Sum.inl 2) - X (Sum.inr 2) ^ 2 -
        X (Sum.inr 0) * X (Sum.inr 2) * X (Sum.inl 0) : MvPolynomial (Fin 5 ⊕ Fin 3) ℤ) := by
  change classify (R := MvPolynomial (Fin 5 ⊕ Fin 3) ℤ) _ (X 4) = _
  simp [classify, strictAct, strictChange, ofCoeffs, variableChange_a₆]

/-- `Δ` composes `(W, C₁)` then `(C₁ • W, C₂)` as `C₂ * C₁`: `Δ(t) = t + r' s + t'`. Fails under
the opposite composition order (`t + r s' + t'`) or a coordinatewise sum.
Catalogue: ht-con-weierstrass-hopf-algebroid-3. -/
theorem hopfAlgebroid_Δ_t :
    hopfAlgebroid.Δ.hom (X (Sum.inr 2) : MvPolynomial (Fin 5 ⊕ Fin 3) ℤ) =
      (X (Sum.inr (Sum.inl 2)) + X (Sum.inr (Sum.inr 0)) * X (Sum.inr (Sum.inl 1)) +
        X (Sum.inr (Sum.inr 2)) : MvPolynomial (Fin 5 ⊕ Fin 3 ⊕ Fin 3) ℤ) := by
  change classifyArrow (R := MvPolynomial (Fin 5 ⊕ Fin 3 ⊕ Fin 3) ℤ) _ _ (X (Sum.inr 2)) = _
  simp [classifyArrow, strictChange, VariableChange.mul_def]
  ring

/-- The antipode is the inverse change: `c(t) = r s - t`. Fails for the coordinatewise negation
`(-r, -s, -t)`, which is not the inverse of a strict change.
Catalogue: ht-con-weierstrass-hopf-algebroid-3. -/
theorem hopfAlgebroid_c_t :
    hopfAlgebroid.c.hom (X (Sum.inr 2) : MvPolynomial (Fin 5 ⊕ Fin 3) ℤ) =
      (X (Sum.inr 0) * X (Sum.inr 1) - X (Sum.inr 2) : MvPolynomial (Fin 5 ⊕ Fin 3) ℤ) := by
  change classifyArrow (R := MvPolynomial (Fin 5 ⊕ Fin 3) ℤ) _ _ (X (Sum.inr 2)) = _
  simp [classifyArrow, strictChange, VariableChange.inv_def]

/-- The counit is the identity change `C = 1`: `ε(r) = ε(s) = ε(t) = 0`. Fails if `ε` classifies a
non-identity change or reads `r, s, t` off the curve's coefficients.
Catalogue: ht-con-weierstrass-hopf-algebroid-3. -/
theorem hopfAlgebroid_ε_rst :
    hopfAlgebroid.ε.hom (X (Sum.inr 0) : MvPolynomial (Fin 5 ⊕ Fin 3) ℤ) = 0 ∧
      hopfAlgebroid.ε.hom (X (Sum.inr 1) : MvPolynomial (Fin 5 ⊕ Fin 3) ℤ) = 0 ∧
      hopfAlgebroid.ε.hom (X (Sum.inr 2) : MvPolynomial (Fin 5 ⊕ Fin 3) ℤ) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    change classifyArrow (R := MvPolynomial (Fin 5) ℤ) _ _ (X (Sum.inr _)) = 0 <;>
    simp [classifyArrow, VariableChange.one_def]

/-- Bauer's grading: `ηR(a₁) = a₁ + 2s` is homogeneous of weight `|a₁| = 2`. Fails if `|s| ≠ 2`
or if `ηR(a₁)` mixes weights.
Catalogue: ht-con-weierstrass-hopf-algebroid-3. -/
theorem hopfAlgebroid_ηR_a₁_isWeightedHomogeneous :
    (hopfAlgebroid.ηR.hom (X 0) : MvPolynomial (Fin 5 ⊕ Fin 3) ℤ).IsWeightedHomogeneous
      bauerWeight 2 := by
  rw [hopfAlgebroid_ηR_a₁, two_mul]
  exact (isWeightedHomogeneous_X ℤ bauerWeight _).add
    ((isWeightedHomogeneous_X ℤ bauerWeight _).add (isWeightedHomogeneous_X ℤ bauerWeight _))

/-- Bauer's grading: `ηR(a₆)` is homogeneous of weight `|a₆| = 12`. Fails if `|r| ≠ 4`,
`|t| ≠ 6`, or the weights of `a₂, a₃, a₄, a₆` are misindexed.
Catalogue: ht-con-weierstrass-hopf-algebroid-3. -/
theorem hopfAlgebroid_ηR_a₆_isWeightedHomogeneous :
    (hopfAlgebroid.ηR.hom (X 4) : MvPolynomial (Fin 5 ⊕ Fin 3) ℤ).IsWeightedHomogeneous
      bauerWeight 12 := by
  have hX (i : Fin 5 ⊕ Fin 3) := isWeightedHomogeneous_X ℤ bauerWeight i
  have hw {φ : MvPolynomial (Fin 5 ⊕ Fin 3) ℤ} {m n : ℕ} (h : m = n) :
      φ.IsWeightedHomogeneous bauerWeight m → φ.IsWeightedHomogeneous bauerWeight n := h ▸ id
  rw [hopfAlgebroid_ηR_a₆]
  refine .sub (.sub (.sub (.add (.add (.add ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · exact hX _
  · exact hw rfl ((hX _).mul (hX _))
  · exact hw rfl (((hX _).pow 2).mul (hX _))
  · exact hw rfl ((hX _).pow 3)
  · exact hw rfl ((hX _).mul (hX _))
  · exact hw rfl ((hX _).pow 2)
  · exact hw rfl (((hX _).mul (hX _)).mul (hX _))

/-- Bauer's grading on `Γ ⊗_A Γ` (`r', s', t'` weighted as `r, s, t`): `Δ(t) = t + r' s + t'` is
homogeneous of weight `|t| = 6`. Fails if `Δ` is not graded (e.g. `|r| + |s| ≠ |t|`).
Catalogue: ht-con-weierstrass-hopf-algebroid-3. -/
theorem hopfAlgebroid_Δ_t_isWeightedHomogeneous :
    (hopfAlgebroid.Δ.hom (X (Sum.inr 2) : MvPolynomial (Fin 5 ⊕ Fin 3) ℤ) :
      MvPolynomial (Fin 5 ⊕ Fin 3 ⊕ Fin 3) ℤ).IsWeightedHomogeneous
      (Sum.elim (fun i => bauerWeight (Sum.inl i))
        (Sum.elim (fun j => bauerWeight (Sum.inr j)) fun j => bauerWeight (Sum.inr j))) 6 := by
  rw [hopfAlgebroid_Δ_t]
  refine ((isWeightedHomogeneous_X ℤ _ _).add ?_).add (isWeightedHomogeneous_X ℤ _ _)
  exact (isWeightedHomogeneous_X ℤ _ (Sum.inr (Sum.inr 0))).mul
    (isWeightedHomogeneous_X ℤ _ (Sum.inr (Sum.inl 1)))

end WeierstrassCurve

namespace EInfinityModel

variable (M : EInfinityModel.{u})

/-- `π_n X = X^{-n}(∗)`: the homological sign convention. Fails if `π_n X = X^n(∗)`.
Catalogue: ht-def-connective-topological-modular-forms-tmf. -/
theorem homotopyGroup_obj (n : ℤ) (X : M.W.Localization) :
    (M.homotopyGroup n).obj X =
      ((M.forgetLocalized.obj X).A (-n)).obj (op (incl.obj (TopCat.of PUnit))) :=
  rfl

/-- An E∞-ring with `X^n(∗) = 0` for `n > 0` (i.e. `π_n X = 0` for `n < 0`) is its own connective
cover via the identity. Fails if `π_n X = X^n(∗)` or if the cover must also kill `π_0`.
Catalogue: ht-def-connective-topological-modular-forms-tmf. -/
theorem nonempty_connectiveCover_self (X : M.W.Localization)
    (hX : ∀ n : ℤ, 0 < n →
      IsZero (((M.forgetLocalized.obj X).A n).obj (op (incl.obj (TopCat.of PUnit))))) :
    Nonempty (M.ConnectiveCover X) :=
  ⟨{ obj := X, map := 𝟙 X, isZero := fun n hn => hX (-n) (by omega),
     isIso := fun n _ => by rw [CategoryTheory.Functor.map_id]; infer_instance }⟩

/-- A connective cover `tmf → Tmf` is an isomorphism on `π_0`. Fails if the isomorphism is only
required in positive degrees.
Catalogue: ht-def-connective-topological-modular-forms-tmf. -/
theorem ConnectiveCover.isIso_zero {X : M.W.Localization} (T : M.ConnectiveTMF X) :
    IsIso ((M.homotopyGroup 0).map T.map) :=
  T.isIso 0 le_rfl

/-- If `π_{-1} X ≠ 0`, no connective cover of `X` has `X` itself as source. Fails if a
connective cover need not kill `π_{-1}` (vanishing only below `-1`, or no vanishing condition).
Catalogue: ht-def-connective-topological-modular-forms-tmf. -/
theorem ConnectiveCover.obj_ne_of_not_isZero {X : M.W.Localization}
    (h : ¬ IsZero ((M.homotopyGroup (-1)).obj X)) (T : M.ConnectiveTMF X) : T.obj ≠ X := by
  intro hT
  apply h
  have := T.isZero (-1) (by norm_num)
  rwa [hT] at this

end EInfinityModel

namespace CategoryTheory

variable {E₂ : ℤ → ℤ → AddCommGrpCat.{v}} {H : ℤ → AddCommGrpCat.{u}}

/-- If `E₂^{p,q} = 0` whenever `p + q = -n`, the abutment `H_n` is zero. Fails if the abutment
is `H_{p+q}` or the filtration is not Hausdorff.
Catalogue: ht-con-descent-spectral-sequence-for-tmf. -/
theorem ConvergentSpectralSequence.subsingleton_of_isZero (ss : ConvergentSpectralSequence E₂ H)
    (n : ℤ) (h : ∀ p q, p + q = -n → IsZero (E₂ p q)) : Subsingleton (H n) := by
  have hE : ∀ (s : ℕ) (r : ℤ) (hr : 2 ≤ r), IsZero ((ss.E.page r).X (s, -n - s)) := by
    intro s r hr
    induction r, hr using Int.leInduction with
    | base => exact (h s (-n - s) (by ring)).of_iso (ss.e₂Iso _ _)
    | succ r hr ih =>
      exact IsZero.of_iso (ShortComplex.isZero_homology_of_isZero_X₂
        (S := (ss.E.page r).sc (s, -n - s)) ih) (ss.E.iso r (r + 1) (s, -n - s)).symm
  have hF : ∀ s, ss.F n s ≤ ss.F n (s + 1) := by
    intro s x hx
    have : Subsingleton ((ss.E.page (ss.r₀ n s) (ss.two_le_r₀ n s)).X (s, -n - s)) :=
      AddCommGrpCat.subsingleton_of_isZero (hE s _ (ss.two_le_r₀ n s))
    have h0 : (QuotientAddGroup.mk ⟨x, hx⟩ :
        ss.F n s ⧸ (ss.F n (s + 1)).addSubgroupOf (ss.F n s)) = 0 :=
      (ss.eInftyIso n s).injective (Subsingleton.elim _ _)
    rwa [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h0
  have htop : ∀ s, ss.F n s = ⊤ := by
    intro s
    induction s with
    | zero => exact ss.F_zero n
    | succ s ih => exact eq_top_iff.2 (by rw [← ih]; exact hF s)
  have hb : (⊤ : AddSubgroup (H n)) = ⊥ := by rw [← ss.iInf_F n]; simp [htop]
  exact (AddSubgroup.subsingleton_iff).1 ((subsingleton_iff_bot_eq_top).1 hb.symm)

/-- The `E₂`-term puts `H^s(ω^{⊗k})` at `t = 2k`: `descentE₂ H s (-2k) = H s k`. Fails if it
sits at `t = k`.
Catalogue: ht-con-elliptic-spectral-sequence. -/
theorem descentE₂_even (H : ℤ → ℤ → AddCommGrpCat.{u}) (s k : ℤ) :
    descentE₂ H s (-(2 * k)) = H s k := by
  rw [descentE₂, if_pos (by omega)]
  congr 1
  omega

/-- The odd rows `E₂^{s,t}`, `t` odd, of `descentE₂` vanish. Fails if the odd rows are filled.
Catalogue: ht-con-elliptic-spectral-sequence. -/
theorem descentE₂_isZero_of_odd (H : ℤ → ℤ → AddCommGrpCat.{u}) (p q : ℤ) (hq : Odd q) :
    IsZero (descentE₂ H p q) := by
  have : q % 2 ≠ 0 := by obtain ⟨k, rfl⟩ := hq; omega
  rw [descentE₂, if_neg this]
  exact AddCommGrpCat.isZero_of_subsingleton _

end CategoryTheory

namespace EInfinityModel

variable (M : EInfinityModel.{u})

open AlgebraicGeometry.EllipticCurve in
/-- Elliptic spectral sequence: if `H^s(M_ell; ω^{⊗k}) = 0` whenever `2k - s = n`, then
`π_n TMF = 0`. Fails if `H^s(ω^{⊗k})` sits at `t = k` or the `E₂`-term is `H^s(ω^{⊗t})`.
Catalogue: ht-con-elliptic-spectral-sequence. -/
theorem EllipticSpectralSequence.subsingleton {P : TopCat.{u}} {μ : TopCat.of (P × P) ⟶ P}
    {O : HomotopyPresheaf P μ} {L : O.Lift M} [M.constLocalized.IsLeftAdjoint]
    {ω : ℤ → Sheaf etaleTopology.{u} AddCommGrpCat.{w}} [HasSheafify etaleTopology.{u}
    AddCommGrpCat.{w}] [HasExt.{w'} (Sheaf etaleTopology.{u} AddCommGrpCat.{w})]
    (ss : M.EllipticSpectralSequence L ω) (n : ℤ)
    (h : ∀ (s : ℕ) (k : ℤ), 2 * k - s = n → Subsingleton (Sheaf.H (ω k) s)) :
    Subsingleton ((M.homotopyGroup n).obj L.periodicTMF) :=
  ConvergentSpectralSequence.subsingleton_of_isZero ss n fun p q hpq => by
    unfold descentE₂
    beta_reduce
    split_ifs with hq hp
    · have := h p.toNat (-q / 2) (by omega)
      exact AddCommGrpCat.isZero_of_subsingleton _
    · exact AddCommGrpCat.isZero_of_subsingleton _
    · exact AddCommGrpCat.isZero_of_subsingleton _

/-- Descent spectral sequence for `Tmf`: if `H^s(M̄_ell; ω^{⊗k}) = 0` whenever `2k - s = n`,
then `π_n Tmf = 0`. Fails if `H^s(ω^{⊗k})` sits at `t = k` or the abutment is `π_{-n}`.
Catalogue: ht-con-descent-spectral-sequence-for-tmf. -/
theorem SheafSpectralSequence.subsingleton {X : M.W.Localization}
    {H : ℤ → ℤ → AddCommGrpCat.{v}} (ss : M.SheafSpectralSequence X H) (n : ℤ)
    (h : ∀ s k, 2 * k - s = n → IsZero (H s k)) : Subsingleton ((M.homotopyGroup n).obj X) :=
  ConvergentSpectralSequence.subsingleton_of_isZero ss n fun p q hpq => by
    unfold descentE₂
    split_ifs with hq
    · exact h p (-q / 2) (by omega)
    · exact AddCommGrpCat.isZero_of_subsingleton _

/-- Descent spectral sequence for `Tmf`: the odd rows of its `E₂`-page vanish. Fails if the odd
rows are filled.
Catalogue: ht-con-descent-spectral-sequence-for-tmf. -/
theorem SheafSpectralSequence.isZero_odd {X : M.W.Localization}
    {H : ℤ → ℤ → AddCommGrpCat.{v}} (ss : M.SheafSpectralSequence X H) (p q : ℤ)
    (hq : Odd q) : IsZero ((ss.E.page 2).X (p, q)) :=
  (descentE₂_isZero_of_odd H p q hq).of_iso (ss.e₂Iso p q)

/-- An element of order `2` of `H^1(ω)` is one of `E₂^{1,2}`. -/
theorem SheafSpectralSequence.exists_addOrderOf_eq_two {X : M.W.Localization}
    {H : ℤ → ℤ → AddCommGrpCat.{v}} (ss : M.SheafSpectralSequence X H)
    (h : ∃ η : H 1 1, addOrderOf η = 2) : ∃ η : (ss.E.page 2).X (1, -2), addOrderOf η = 2 := by
  obtain ⟨η, hη⟩ := h
  let e : (ss.E.page 2).X (1, -2) ≃+ H 1 1 := (ss.e₂Iso 1 (-2)).addCommGroupIsoToAddEquiv
  exact ⟨e.symm η, (addOrderOf_injective e.symm.toAddMonoidHom e.symm.injective η).trans hη⟩

/-- The `E₂`-term of the descent spectral sequence contains the Hopf class `η`, of order `2`, in
filtration `1` and stem `1`. So no spectral sequence with an `E₂`-term in filtration `0` is one. -/
theorem DescentSpectralSequence.exists_eta {Tmf : M.W.Localization}
    (ss : M.DescentSpectralSequence Tmf) : ∃ η : (ss.E.page 2).X (1, -2), addOrderOf η = 2 :=
  SheafSpectralSequence.exists_addOrderOf_eq_two M ss
    WeierstrassCurve.CohomologySanity.exists_eta_compactified

/-- So does that of Bauer's spectral sequence. -/
theorem BauerSpectralSequence.exists_eta {Tmf : M.W.Localization} {tmf : M.ConnectiveTMF Tmf}
    (ss : M.BauerSpectralSequence tmf) : ∃ η : (ss.E.page 2).X (1, -2), addOrderOf η = 2 :=
  SheafSpectralSequence.exists_addOrderOf_eq_two M ss
    WeierstrassCurve.CohomologySanity.exists_eta_weierstrass

/-- Bauer's spectral sequence abuts to the connective `tmf`: its filtration vanishes in negative
degrees. Fails if the abutment is the non-connective `Tmf`.
Catalogue: ht-con-bauer-s-spectral-sequence-converging-to-tmf. -/
theorem BauerSpectralSequence.F_eq_bot_of_neg {Tmf : M.W.Localization}
    {tmf : M.ConnectiveTMF Tmf} (ss : M.BauerSpectralSequence tmf) (n : ℤ) (hn : n < 0) (s : ℕ) :
    ss.F n s = ⊥ := by
  have := AddCommGrpCat.subsingleton_of_isZero (tmf.isZero n hn)
  exact eq_bot_iff.2 fun x _ => (AddSubgroup.mem_bot).2 (Subsingleton.elim x 0)

end EInfinityModel
