/-
Bijectivity of the map of the exchange of two pairs.
-/
import Canon.FoamCategories.Webster.Proofs.CupFirst.CapReflection
import Canon.FoamCategories.Webster.Proofs.CupFirst.ExchangeColumnParts
import Canon.FoamCategories.Webster.Proofs.CupFirst.ExchangeParts
import Canon.FoamCategories.Webster.Proofs.CupFirst.ExchangeTargetPart
import Canon.FoamCategories.Webster.Proofs.RedKLR.RotatedProduct

/-!
# The exchange of a cap and a cup is bijective

The map of the exchange of two pairs is bijective at every arrangement with the box of a pair in
front: there the product of the cap with the cup is spanned by the columns and the diagrams ending
in the box at the shuffles of the colours beside it, and these go to a spanning family without
further relations.

## Main statements

* `FloerLinks.Webster.CupFirst.exists_exchangePairing`: the factor in the cup at a shuffle.
* `FloerLinks.Webster.CupFirst.exists_columnPart`: the part of the cap at an arrangement.
* `FloerLinks.Webster.CupFirst.bijective_exchangeHom`: the map is bijective.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap QuantumGroup MulOpposite CategoryTheory BalancedTensorProduct
open RightGradedModuleCat RightGradedModuleCat.GradedBimodule
open KLR.StendhalTriple
open Canon.Stendhal (RedAlgebra redUnit redUnit_mul_toSeq toSeq_mul_redUnit Triple extParams
  redValue)
open FloerLinks.Webster.Stendhal (boxLabels)
open FloerLinks.Webster.RedKLR
open scoped TensorProduct Classical

attribute [local instance high] instBEqOfDecidableEq
attribute [local instance] IsIdempotentElem.Corner.instModule IsIdempotentElem.Corner.instAlgebra
attribute [local instance] instModuleCrossedCup pairRightModule smulCommClass_pairRightPart
  smulCommClass_crossedCup smulCommClass_crossedCup' pairRightFlipModule
  smulCommClass_pairRightFlipModule

variable {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)]

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- Relabelling the arrangement of the same colours. -/
theorem relabelEquiv_idem_tripleEquiv {n : ℕ} {T T' : Fin n → I → ℕ} (e : T = T') {μ : I →₀ ℕ}
    (z : Triple μ n) :
    relabelEquiv Q e rfl (TensorProductAlgebra.idem Q T
        ((tripleEquiv (lam := T) (rfl : Finsupp.toMultiset μ = _)).symm z)) =
      TensorProductAlgebra.idem Q T'
        ((tripleEquiv (lam := T') (rfl : Finsupp.toMultiset μ = _)).symm z) := by
  subst e
  rfl

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- A ring acting on the first factor passes an elementary tensor at one index. -/
theorem single_smul_tmul {ι : Type*} [DecidableEq ι] {A : Type*} [Ring A] {M N : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] [∀ i, AddCommGroup (N i)]
    [∀ i, Module k (N i)] [∀ i, Module A (M i)] [∀ i, SMulCommClass k A (M i)] {c : A} {i : ι}
    {x x' : M i} (h : x' = c • x) (y : N i) :
    (Pi.single i (x' ⊗ₜ[k] y) : ∀ i, M i ⊗[k] N i) = c • Pi.single i (x ⊗ₜ[k] y) := by
  rw [h, ← TensorProduct.smul_tmul', Pi.single_smul]

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- An algebra map into a block, read at an equal content. -/
theorem exists_algHom_cast {n : ℕ} {ls : Fin n → I → ℕ} {α β : Multiset I} (h : α = β) {B : Type*}
    [Ring B] [Module k B] (f : B →ₙₐ[k] TensorProductAlgebra Q ls α) :
    ∃ f' : B →ₙ+* TensorProductAlgebra Q ls β,
      ∀ b, f' b = (h ▸ f b : TensorProductAlgebra Q ls β) := by
  subst h
  exact ⟨↑f, fun _ => rfl⟩

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- A linear map killed by a right ideal is a pairing with the quotient. -/
theorem exists_quotientPairing {A P H : Type*} [Ring A] [AddCommGroup P] [Module k P] [Module A P]
    [SMulCommClass k A P] [AddCommGroup H] [Module k H] (S : Ideal Aᵐᵒᵖ) (J : P →ₗ[k] H)
    (h : ∀ b ∈ S, ∀ x, J (b.unop • x) = 0) :
    ∃ ι : (Aᵐᵒᵖ ⧸ S) →+ (P →ₗ[k] H), (∀ (c : A) ℓ x, ι (op c • ℓ) x = ι ℓ (c • x)) ∧
      ∀ x, ι (Submodule.Quotient.mk 1) x = J x := by
  let act : A → (P →ₗ[k] P) := fun b =>
    { toFun := fun x => b • x
      map_add' := smul_add b
      map_smul' := fun c x => (smul_comm c b x).symm }
  let g₁ : Aᵐᵒᵖ →+ (P →ₗ[k] H) := AddMonoidHom.mk' (fun b => J ∘ₗ act b.unop) fun b b' =>
    LinearMap.ext fun x => (congrArg J (add_smul b.unop b'.unop x)).trans (map_add J _ _)
  refine ⟨QuotientAddGroup.lift S.toAddSubgroup g₁ fun b hb => LinearMap.ext fun x => h b hb x,
    fun c ℓ x => ?_, fun x => congrArg J (one_smul A x)⟩
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ ℓ
  exact congrArg J (mul_smul b.unop c x)

variable {D : ℕ} {w : List I}

section Symm

variable {l : ℕ} {lamPlus : Fin (l + 2) → I → ℕ} {ν : Multiset I}

omit [Fintype I] in
/-- The reflected classes in front, read in a module identified with the cup. -/
theorem exists_symm_frontClass {M : Type*} [AddCommGroup M] [Module k M]
    (φ : M ≃+ (cupBimodule C Q D w lamPlus (0 : Fin (l + 1)) ν).carrier)
    (hφ : ∀ (c : k) x, φ (c • x) =
      (c • (1 : TensorProductAlgebra Q (lamPlus ∘ gapSkip (0 : Fin (l + 1))) ν)) • φ x) :
    ∃ E : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus 0) →ₗ[k] M,
      ∀ y, E y = φ.symm (frontClass C Q D w lamPlus ν (TensorProductAlgebra.flip Q lamPlus y)) :=
  ⟨{ toFun := fun y => φ.symm (frontClass C Q D w lamPlus ν (TensorProductAlgebra.flip Q lamPlus y))
     map_add' := fun y y' => by
       refine Eq.trans (congrArg φ.symm ?_) (map_add φ.symm _ _)
       exact (congrArg _ (map_add (TensorProductAlgebra.flip Q lamPlus) y y')).trans (map_add _ _ _)
     map_smul' := fun c y => φ.injective ((φ.apply_symm_apply _).trans
       (((congrArg _ (map_smul (TensorProductAlgebra.flip Q lamPlus) c y)).trans
         (smul_one_smul_frontClass c _).symm).trans
         ((hφ c _).trans (congrArg _ (φ.apply_symm_apply _))).symm)) }, fun _ => rfl⟩

end Symm

omit [Fintype I] in
/-- The box of the pair passes from the vectors kept by an arrangement to the class in front. -/
theorem prodTmul_frontClass_placedBox_smul {l lr : ℕ} {R : Fin (l + 2) → I → ℕ} {ν : Multiset I}
    {ls : Fin lr → I → ℕ} {νs : Multiset I}
    (X : GradedBimodule (grading C Q D R (ν + capContent C w R 0)) (grading C Q D ls νs) ℤ)
    (t : StendhalTriple (R ∘ gapSkip (0 : Fin (l + 1))) ν)
    (b : Block C Q w (R (0 : Fin (l + 1)).castSucc) (R (0 : Fin (l + 1)).succ)) (y : X.carrier) :
    prodTmul (cupBimodule C Q D w R (0 : Fin (l + 1)) ν) X (frontClass C Q D w R ν 1)
        (placedBox C Q w R t b • placedBox C Q w R t 1 • y) =
      prodTmul (cupBimodule C Q D w R (0 : Fin (l + 1)) ν) X
        (frontClass C Q D w R ν (boxBelow C Q w R ν b)) (placedBox C Q w R t 1 • y) := by
  have hy : placedBox C Q w R t b • placedBox C Q w R t 1 • y =
      boxBelow C Q w R ν b • placedBox C Q w R t 1 • y := by
    rw [← mul_smul, ← mul_smul, boxBelow_mul_placedBox, ← map_mul, mul_one]
  refine ((congrArg _ hy).trans (tmulHom_smul _ _ _).symm).trans (congrArg
    (fun x => prodTmul (cupBimodule C Q D w R (0 : Fin (l + 1)) ν) X x _) ?_)
  exact (op_smul_frontClass _ _).trans (congrArg _ (one_mul _))

variable [NeZero D] {m : ℕ} {lam : Fin (m + 2 + 2) → I → ℕ}
  {τ : Equiv.Perm (Fin (m + 2 + 2))} {μr g g₂ : I →₀ ℕ} (hQ : IsParameterPolynomials C Q)
  (hg : Finsupp.toMultiset g = capContent C w lam (0 : Fin (m + 2 + 1)))
  (hgL : Finsupp.toMultiset g = capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
      (0 : Fin (m + 1)))
  (hgL₂ : Finsupp.toMultiset g₂ = capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1)))
      (0 : Fin (m + 1)))
  (hg₂ : Finsupp.toMultiset g₂ = capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)))
  (hτb : τ⁻¹ 0 = (pairPlace m).castSucc) (hτb' : τ⁻¹ 1 = (pairPlace m).succ)
  (hτr : ∀ c, τ⁻¹ (gapSkip (0 : Fin (m + 2 + 1)) c) = gapSkip (pairPlace m) c)
  (hν' : Finsupp.toMultiset (μr + g) = (Finsupp.toMultiset μr + capContent C w
      ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1))))
  (tr : Triple (μr + g) (m + 2))
  (e : (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) ∘ gapSkip (0 : Fin (m + 1)) =
      ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) ∘ gapSkip (0 : Fin (m + 1)))

section Cup

variable {H : GradedBimodule (grading C Q D (((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) ∘
    gapSkip (0 : Fin (m + 1))) (Finsupp.toMultiset μr))
    (grading C Q D (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (Finsupp.toMultiset μr + capContent C w
        (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)))) ℤ}
  (φ : H.carrier ≃+ (cupBimodule C Q D w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1))
      (Finsupp.toMultiset μr)).carrier)
  (hφl : ∀ (t : TensorProductAlgebra Q (((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) ∘ gapSkip
      (0 : Fin (m + 1))) (Finsupp.toMultiset μr)) x,
    φ (t • x) = relabelEquiv Q e.symm rfl t • φ x)
  (hmod₂ : HasCapModules C Q D w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) 0 (Finsupp.toMultiset μr))

variable [Module k H.carrier]
  [IsScalarTower k (TensorProductAlgebra Q (((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) ∘ gapSkip
      (0 : Fin (m + 1))) (Finsupp.toMultiset μr)) H.carrier]

include hg₂ hgL₂ hτb hτb' hτr hφl in
omit [NeZero D] [Fintype I] in
/-- The classes in front of the endings in the box factor through the right part. -/
theorem exists_rightPartToCup (f : Canon.KLR.Shuffle (embedContent (boxColour (0 : Fin (m + 2 + 1)))
    g 2) (pairsRest m μr)
      (pairColumnSeq tr)) :
    ∃ J : PairRightPart C Q w lam τ tr f →ₗ[k] H.carrier, ∀ z, J ((rightPairValue C Q w
        (L := (lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m)) hQ rfl hg₂
        (restRow_eq hτb hτb' hτr) (pairsRest_right μr g₂)
        (restArrangement ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m)) tr f) z)) =
      φ.symm (frontClass C Q D w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (Finsupp.toMultiset μr)
          (TensorProductAlgebra.flip Q _
        (exchangeEnding hQ hgL₂ tr f z))) := by
  have hsmul : ∀ (c : k) (x : H.carrier), φ (c • x) =
      (c • (1 : TensorProductAlgebra Q ((lam ∘ gapSkip (0 : Fin (m + 2 + 1))) ∘ gapSkip
          (0 : Fin (m + 1))) (Finsupp.toMultiset μr))) • φ x := fun c x =>
    (congrArg φ (algebraMap_smul
      (TensorProductAlgebra Q (((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) ∘ gapSkip
          (0 : Fin (m + 1))) (Finsupp.toMultiset μr)) c x).symm).trans
      ((hφl _ x).trans (congrArg (· • φ x)
        (((relabelEquiv Q e.symm rfl).commutes c).trans (Algebra.algebraMap_eq_smul_one c))))
  have h₂ := exists_symm_frontClass φ hsmul
  obtain ⟨E₂, hE₂⟩ := h₂
  let E : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
      (embedContent (boxColour (pairPlace m)) g₂ 2 + pairsRest m μr) →ₗ[k] H.carrier :=
    E₂ ∘ₗ exchangeEnding hQ hgL₂ tr f
  have hk : ∀ z, (rightPairValue C Q w (L := (lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m)) hQ rfl hg₂
        (restRow_eq hτb hτb' hτr) (pairsRest_right μr g₂)
        (restArrangement ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m)) tr f) z) = 0 → E z = 0
            := fun z hz =>
    (congrArg E₂ (exchangeEnding_eq_zero hQ hgL₂ hg₂ hτb hτb' hτr tr f hz)).trans (map_zero E₂)
  have hJ := exists_comp_eq (rightPairValue C Q w (L := (lam ∘ ⇑τ⁻¹) ∘ gapSkip
      (pairPlace m)) hQ rfl hg₂
        (restRow_eq hτb hτb' hτr) (pairsRest_right μr g₂)
        (restArrangement ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m)) tr f)) E hk
  obtain ⟨J, hJ⟩ := hJ
  exact ⟨J, fun z => (LinearMap.congr_fun hJ z).trans (hE₂ _)⟩

omit [NeZero D] [Fintype I]
  [IsScalarTower k (TensorProductAlgebra Q (((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) ∘ gapSkip
      (0 : Fin (m + 1))) (Finsupp.toMultiset μr)) H.carrier] in
/-- Such a map kills the box on the right. -/
theorem rightPartToCup_smul_eq_zero (f : Canon.KLR.Shuffle (embedContent
    (boxColour (0 : Fin (m + 2 + 1))) g 2) (pairsRest m μr)
      (pairColumnSeq tr))
    (J : PairRightPart C Q w lam τ tr f →ₗ[k] H.carrier)
    (hJ : ∀ z, J ((rightPairValue C Q w (L := (lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m)) hQ rfl hg₂
        (restRow_eq hτb hτb' hτr) (pairsRest_right μr g₂)
        (restArrangement ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m)) tr f) z)) = φ.symm
            (frontClass C Q D w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (Finsupp.toMultiset μr)
            (TensorProductAlgebra.flip Q _
      (exchangeEnding hQ hgL₂ tr f z))))
    {b : (Block C Q w ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).castSucc)
        ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).succ))ᵐᵒᵖ} (hb : b ∈ boxRightKilled C Q D w
            ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).castSucc)
      ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).succ))
    (x : PairRightPart C Q w lam τ tr f) : J (b.unop • x) = 0 := by
  obtain ⟨z, rfl⟩ := rightPairValue_surjective (L := (lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m)) hQ
    rfl hg₂ (restRow_eq hτb hτb' hτr) (pairsRest_right μr g₂)
    (restArrangement ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m)) tr f) x
  obtain ⟨d, hd, hdb⟩ := exists_frontPairValue_eq (j := pairPlace m) hQ hg₂ hτb hτb'
    (TensorProductAlgebra.flip Q _ b.unop)
  show J (op (TensorProductAlgebra.flip Q _ b.unop) • ((rightPairValue C Q w
      (L := (lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m)) hQ rfl hg₂
        (restRow_eq hτb hτb' hτr) (pairsRest_right μr g₂)
        (restArrangement ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m)) tr f) z))) = 0
  exact ((congrArg J ((rightPairValue_mul_frontPair hτb hτb' hτr hQ rfl hg₂ _ z d hd).trans
    (congrArg (op · • _) hdb))).symm.trans (hJ _)).trans ((congrArg φ.symm
      (frontClass_flip_exchangeEnding_eq_zero hQ hgL₂ hg₂ hτb hτb' tr f z hd (hdb ▸ hb))).trans
        (map_zero φ.symm))

include hgL₂ hφl hmod₂ in
omit [NeZero D] [Fintype I] [Module k H.carrier]
  [IsScalarTower k (TensorProductAlgebra Q (((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) ∘ gapSkip
      (0 : Fin (m + 1))) (Finsupp.toMultiset μr)) H.carrier] in
/-- The classes in front of the endings fill the cup at the arrangement beside the box. -/
theorem exists_frontClass_exchangeEnding (f : Canon.KLR.Shuffle (embedContent
    (boxColour (0 : Fin (m + 2 + 1))) g 2) (pairsRest m μr)
      (pairColumnSeq tr)) (y : H.carrier) :
    ∃ z, φ.symm (frontClass C Q D w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (Finsupp.toMultiset μr)
        (TensorProductAlgebra.flip Q _
        (exchangeEnding hQ hgL₂ tr f z))) =
      TensorProductAlgebra.idem Q (((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) ∘ gapSkip
          (0 : Fin (m + 1)))
        (restArrangement ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) tr f) • y := by
  have h₂ := frontClass_surjective (C := C) (D := D) (w := w) (lamPlus :=
      (lam ∘ gapSkip (0 : Fin (m + 2 + 1))))
    (Multiset.toFinsupp_toMultiset _) (Multiset.toFinsupp_toMultiset _) hQ hmod₂ (φ y)
  obtain ⟨c, hc⟩ := h₂
  have h₃ := exists_exchangeEnding_eq (D := D) hQ hgL₂ tr f c
  obtain ⟨z, hz⟩ := h₃
  refine ⟨z, φ.injective ((φ.apply_symm_apply _).trans ?_)⟩
  rw [← hz, hφl, restArrangement, restArrangement, relabelEquiv_idem_tripleEquiv]
  exact congrArg (_ • ·) hc

include hg₂ hgL₂ hτb hτb' hτr hφl hmod₂ in
omit [NeZero D] [Fintype I] in
/-- **The factor in the cup at a shuffle**: classes of the box of the pair with right parts. -/
theorem exists_exchangePairing (f : Canon.KLR.Shuffle (embedContent (boxColour
    (0 : Fin (m + 2 + 1))) g 2) (pairsRest m μr)
      (pairColumnSeq tr)) :
    ∃ ι : BoxModule C Q D w ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).castSucc)
          ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).succ) →+
        (PairRightPart C Q w lam τ tr f →ₗ[k] H.carrier),
      (∀ (c : Block C Q w ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).castSucc)
        ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).succ)) ℓ x, ι (op c • ℓ) x = ι ℓ (c • x)) ∧
      (∀ z, ι (Submodule.Quotient.mk 1) ((rightPairValue C Q w (L := (lam ∘ ⇑τ⁻¹) ∘ gapSkip
          (pairPlace m)) hQ rfl hg₂
        (restRow_eq hτb hτb' hτr) (pairsRest_right μr g₂)
        (restArrangement ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m)) tr f) z)) =
        φ.symm (frontClass C Q D w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (Finsupp.toMultiset μr)
            (TensorProductAlgebra.flip Q _
          (exchangeEnding hQ hgL₂ tr f z)))) ∧
      ∀ y, ∃ ℓ x, ι ℓ x = TensorProductAlgebra.idem Q (((lam ∘ ⇑τ⁻¹) ∘ gapSkip
          (0 : Fin (m + 2 + 1))) ∘ gapSkip (0 : Fin (m + 1)))
        (restArrangement ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) tr f) • y := by
  have hJ := exists_rightPartToCup hQ hgL₂ hg₂ hτb hτb' hτr tr e φ hφl f
  obtain ⟨J, hJ⟩ := hJ
  have hι := exists_quotientPairing (A := Block C Q w ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).castSucc)
        ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).succ)) _ J fun b hb x =>
    rightPartToCup_smul_eq_zero hQ hgL₂ hg₂ hτb hτb' hτr tr φ f J hJ hb x
  obtain ⟨ι, hιs, hι₁⟩ := hι
  refine ⟨ι, hιs, fun z => (hι₁ _).trans (hJ z), fun y => ?_⟩
  have hz := exists_frontClass_exchangeEnding hQ hgL₂ tr e φ hφl hmod₂ f y
  obtain ⟨z, hz⟩ := hz
  exact ⟨Submodule.Quotient.mk 1, (rightPairValue C Q w (L := (lam ∘ ⇑τ⁻¹) ∘ gapSkip
      (pairPlace m)) hQ rfl hg₂
        (restRow_eq hτb hτb' hτr) (pairsRest_right μr g₂)
        (restArrangement ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m)) tr f) z), (hι₁ _).trans
            ((hJ z).trans hz)⟩

omit [NeZero D] [Fintype I]
  [IsScalarTower k (TensorProductAlgebra Q (((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) ∘ gapSkip
      (0 : Fin (m + 1))) (Finsupp.toMultiset μr)) H.carrier] in
/-- Such a pairing at a class of the box: the ending absorbs the box. -/
theorem exchangePairing_mk (f : Canon.KLR.Shuffle (embedContent (boxColour (0 : Fin (m + 2 + 1))) g
    2) (pairsRest m μr)
      (pairColumnSeq tr))
    (ι : BoxModule C Q D w ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).castSucc)
          ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).succ) →+
        (PairRightPart C Q w lam τ tr f →ₗ[k] H.carrier))
    (hιs : ∀ (c : Block C Q w ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).castSucc)
        ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).succ)) ℓ x, ι (op c • ℓ) x = ι ℓ (c • x))
    (hι₁ : ∀ z, ι (Submodule.Quotient.mk 1) ((rightPairValue C Q w (L := (lam ∘ ⇑τ⁻¹) ∘ gapSkip
        (pairPlace m)) hQ rfl hg₂
        (restRow_eq hτb hτb' hτr) (pairsRest_right μr g₂)
        (restArrangement ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m)) tr f)) z) =
      φ.symm (frontClass C Q D w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (Finsupp.toMultiset μr)
          (TensorProductAlgebra.flip Q _
        (exchangeEnding hQ hgL₂ tr f z))))
    (b : Block C Q w ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).castSucc)
        ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).succ))
    (z : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
      (embedContent (boxColour (pairPlace m)) g₂ 2 + pairsRest m μr))
    (d : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
      (embedContent (boxColour (pairPlace m)) g₂ 2))
    (hd : frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb' * d *
      frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb' = d)
    (hdb : frontPairValue C Q w lam (pairPlace m) τ hQ hg₂ hτb hτb' d =
      TensorProductAlgebra.flip Q _ b) :
    ι (Submodule.Quotient.mk (op b)) ((rightPairValue C Q w (L := (lam ∘ ⇑τ⁻¹) ∘ gapSkip
        (pairPlace m)) hQ rfl hg₂
        (restRow_eq hτb hτb' hτr) (pairsRest_right μr g₂)
        (restArrangement ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m)) tr f)) z) =
      φ.symm (frontClass C Q D w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (Finsupp.toMultiset μr)
          (TensorProductAlgebra.flip Q _
        (exchangeEnding hQ hgL₂ tr f (z * Canon.KLR.juxtapose _ _ _ (d ⊗ₜ 1))))) := by
  refine Eq.trans ?_ (hι₁ _)
  refine (congrArg (fun ℓ => ι ℓ ((rightPairValue C Q w (L := (lam ∘ ⇑τ⁻¹) ∘ gapSkip
      (pairPlace m)) hQ rfl hg₂
        (restRow_eq hτb hτb' hτr) (pairsRest_right μr g₂)
        (restArrangement ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m)) tr f)) z)) ?_).trans
            ((hιs b _ _).trans (congrArg _
    ((rightPairValue_mul_frontPair hτb hτb' hτr hQ rfl hg₂ _ z d hd).trans
      (congrArg (op · • _) hdb)).symm))
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]

end Cup

section Cap

omit [NeZero D] [Fintype I] in
/-- The strands beside both boxes above a column. -/
theorem op_smul_exchangeColumn (f : Canon.KLR.Shuffle (embedContent (boxColour
    (0 : Fin (m + 2 + 1))) g 2) (pairsRest m μr)
      (pairColumnSeq tr))
    (a : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
      (embedContent (boxColour (0 : Fin (m + 2 + 1))) g 2))
    (b : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam) (pairsRest m μr)) :
    op (TensorProductAlgebra.flip Q _ (topValue Q ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
        (rfl : Finsupp.toMultiset μr = _) hQ
        ((tailColours hQ.toOther lam μr _ (redValue_tailColour (redValue_frontRest hτr))).symm
          (b * Canon.KLR.e _ f.rightSeq)))) • exchangeColumn D hQ hgL hτr tr f a =
      columnClass D (rfl : Finsupp.toMultiset μr = _) hgL hQ (redValue_frontRest hτr)
        (Canon.KLR.juxtapose (extParams hQ.toOther lam) _ _
            ((a * Canon.KLR.e _ f.leftSeq) ⊗ₜ (b * Canon.KLR.e _ f.rightSeq)) *
          (Canon.KLR.crossingWord _ _ (Canon.KLR.shuffleLetters 0 f.1) *
            Canon.KLR.e _ (pairColumnSeq tr))) := by
  let tC := tailColours hQ.toOther lam μr (((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) ∘ gapSkip
      (0 : Fin (m + 1)))
    (redValue_tailColour (redValue_frontRest hτr))
  refine (op_smul_columnClass _ hgL hQ _ _ _).trans ((columnClass_units_mul _ hgL hQ _ _).symm.trans
    (Eq.trans (congrArg _ ?_) (columnClass_units_mul _ hgL hQ _ _)))
  have he : tC (redUnit hQ.toOther _ μr) * Canon.KLR.e _ f.rightSeq = Canon.KLR.e _ f.rightSeq := by
    rw [← tailColours_e hQ.toOther _ (redValue_tailColour (redValue_frontRest hτr)) _ f.rightSeq
      (val_rightSeq_restArrangement ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) tr f)]
    exact (map_mul tC _ _).symm.trans (congrArg tC (redUnit_mul_toSeq _))
  have hu : tC (redUnit hQ.toOther _ μr) * tC (redUnit hQ.toOther _ μr) =
      tC (redUnit hQ.toOther _ μr) := (map_mul tC _ _).symm.trans
    (congrArg tC (Canon.Stendhal.isIdempotentElem_redUnit _ _ _).eq)
  have ht : ∀ x, tC (redUnit hQ.toOther _ μr * tC.symm x * redUnit hQ.toOther _ μr) =
      tC (redUnit hQ.toOther _ μr) * x * tC (redUnit hQ.toOther _ μr) := fun x =>
    (map_mul tC _ _).trans (congrArg (· * _) ((map_mul tC _ _).trans
      (congrArg (_ * ·) (tC.apply_symm_apply x))))
  simp only [← mul_assoc]
  rw [← map_mul, ← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ht]
  congr 4
  change tC (redUnit hQ.toOther _ μr) * _ * _ = tC (redUnit hQ.toOther _ μr) * _
  simp only [mul_assoc]
  rw [he, Canon.KLR.e_mul_self, ← mul_assoc (tC _) (tC _), hu]

variable [Module k (actedPart (capBimodule C Q D w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
    (0 : Fin (m + 1)) (Finsupp.toMultiset μr))
    (TensorProductAlgebra.idem Q ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
      ((tripleEquiv (lam := ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))) hν').symm tr)))]
  [IsScalarTower k (TensorProductAlgebra Q (((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) ∘ gapSkip
      (0 : Fin (m + 1))) (Finsupp.toMultiset μr))ᵐᵒᵖ
    (actedPart (capBimodule C Q D w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1))
        (Finsupp.toMultiset μr))
      (TensorProductAlgebra.idem Q ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
          ((tripleEquiv (lam := ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))) hν').symm tr)))]

include hgL hτr hg in
omit [NeZero D] [Fintype I] in
/-- **The part of the cap at an arrangement**: the columns, with the strands beside both boxes. -/
theorem exists_columnPart (hmod₀ : HasCapModules C Q D w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip
    (0 : Fin (m + 2 + 1))) 0 (Finsupp.toMultiset μr)) :
    ∃ (Θ : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
          (embedContent (boxColour (0 : Fin (m + 2 + 1))) g 2 + pairsRest m μr) →ₗ[k]
        actedPart (capBimodule C Q D w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
            (0 : Fin (m + 1)) (Finsupp.toMultiset μr))
          (TensorProductAlgebra.idem Q ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
              ((tripleEquiv (lam := ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))) hν').symm tr)))
      (β : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam) (pairsRest m μr) →
        TensorProductAlgebra Q (((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) ∘ gapSkip
            (0 : Fin (m + 1))) (Finsupp.toMultiset μr)),
      (∀ n, ∃ r, Θ (Canon.KLR.concatUnit _ _ _ * r * Canon.KLR.e _ (pairColumnSeq tr)) = n) ∧
      (∀ (f : Canon.KLR.Shuffle (embedContent (boxColour (0 : Fin (m + 2 + 1))) g 2)
          (pairsRest m μr)
      (pairColumnSeq tr)) a, (Θ ((Canon.KLR.juxtapose (extParams hQ.toOther lam) _ _
          ((a * Canon.KLR.e _ f.leftSeq) ⊗ₜ Canon.KLR.e _ f.rightSeq) *
        (Canon.KLR.crossingWord _ _ (Canon.KLR.shuffleLetters 0 f.1) *
          Canon.KLR.e _ (pairColumnSeq tr))))).1 = exchangeColumn D hQ hgL hτr tr f a) ∧
      (∀ (f : Canon.KLR.Shuffle (embedContent (boxColour (0 : Fin (m + 2 + 1))) g 2)
          (pairsRest m μr)
      (pairColumnSeq tr)) a, a * Canon.KLR.e _ f.leftSeq ∈ cupBoxKilled C Q D w hg hQ →
        Θ ((Canon.KLR.juxtapose (extParams hQ.toOther lam) _ _
          ((a * Canon.KLR.e _ f.leftSeq) ⊗ₜ Canon.KLR.e _ f.rightSeq) *
        (Canon.KLR.crossingWord _ _ (Canon.KLR.shuffleLetters 0 f.1) *
          Canon.KLR.e _ (pairColumnSeq tr)))) = 0) ∧
      (∀ (f : Canon.KLR.Shuffle (embedContent (boxColour (0 : Fin (m + 2 + 1))) g 2)
          (pairsRest m μr)
      (pairColumnSeq tr)) a b, Θ (Canon.KLR.juxtapose (extParams hQ.toOther lam) _ _
            ((a * Canon.KLR.e _ f.leftSeq) ⊗ₜ (b * Canon.KLR.e _ f.rightSeq)) *
          (Canon.KLR.crossingWord _ _ (Canon.KLR.shuffleLetters 0 f.1) *
            Canon.KLR.e _ (pairColumnSeq tr))) =
        op (β (b * Canon.KLR.e _ f.rightSeq)) • Θ ((Canon.KLR.juxtapose
            (extParams hQ.toOther lam) _ _
          ((a * Canon.KLR.e _ f.leftSeq) ⊗ₜ Canon.KLR.e _ f.rightSeq) *
        (Canon.KLR.crossingWord _ _ (Canon.KLR.shuffleLetters 0 f.1) *
          Canon.KLR.e _ (pairColumnSeq tr))))) ∧
      ∀ f : Canon.KLR.Shuffle (embedContent (boxColour (0 : Fin (m + 2 + 1))) g 2) (pairsRest m μr)
      (pairColumnSeq tr), β (Canon.KLR.e _ f.rightSeq) = TensorProductAlgebra.idem Q _
        (restArrangement ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) tr f) := by
  let v := pairColumnSeq tr
  let hL := redValue_frontRest (lam := lam) hτr
  let tC := tailColours hQ.toOther lam μr (((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) ∘ gapSkip
      (0 : Fin (m + 1)))
    (redValue_tailColour hL)
  let tU := tC (redUnit hQ.toOther _ μr)
  have hidem : toBelow C Q w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) 0
      (rfl : Finsupp.toMultiset μr = _) hgL hQ
      (Canon.StendhalAlgebra.e _ _ tr) =
        TensorProductAlgebra.idem Q ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
            ((tripleEquiv (lam := ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))))
            hν').symm tr) := by
    rw [toBelow_apply, StendhalAlgebra.ofOther_e, TensorProductAlgebra.mk_idem]
  have hfix : ∀ q, TensorProductAlgebra.idem Q ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
      ((tripleEquiv (lam := ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))) hν').symm tr) •
      columnClass D (rfl : Finsupp.toMultiset μr = _) hgL hQ hL q =
        columnClass D rfl hgL hQ hL (q * Canon.KLR.e _ v) := fun q =>
    hidem ▸ idem_smul_columnClass rfl hgL hQ hL tr q
  have hscal : ∀ (c : k) q, op (c • (1 : TensorProductAlgebra Q
      (((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) ∘ gapSkip (0 : Fin (m + 1)))
          (Finsupp.toMultiset μr))) •
        columnClass D (rfl : Finsupp.toMultiset μr = _) hgL hQ hL q =
      columnClass D rfl hgL hQ hL (c • q) := fun c q => by
    refine (op_smul_one_smul_capFrontClass c _).trans (congrArg _ ?_)
    show c • belowValue C Q w _ (rfl : Finsupp.toMultiset μr = _) hgL hQ
      ((leftColours hQ.toOther μr g hL).symm.toAlgHom.toLinearMap q) =
      belowValue C Q w _ (rfl : Finsupp.toMultiset μr = _) hgL hQ
        ((leftColours hQ.toOther μr g hL).symm.toAlgHom.toLinearMap (c • q))
    rw [map_smul, map_smul]
  let Θ : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
        (embedContent (boxColour (0 : Fin (m + 2 + 1))) g 2 + pairsRest m μr) →ₗ[k]
      actedPart (capBimodule C Q D w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
          (0 : Fin (m + 1)) (Finsupp.toMultiset μr))
        (TensorProductAlgebra.idem Q ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
            ((tripleEquiv (lam := ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))) hν').symm tr)) :=
    { toFun := fun q => ⟨columnClass D rfl hgL hQ hL (q * Canon.KLR.e _ v),
        (hfix _).trans (congrArg _ ((mul_assoc _ _ _).trans
          (congrArg _ (Canon.KLR.e_mul_self _ v))))⟩
      map_add' := fun q q' => Subtype.ext ((congrArg _ (add_mul q q' _)).trans (map_add _ _ _))
      map_smul' := fun c q => by
        refine Eq.trans (Subtype.ext ?_) (algebraMap_smul (TensorProductAlgebra Q
          (((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) ∘ gapSkip (0 : Fin (m + 1)))
              (Finsupp.toMultiset μr))ᵐᵒᵖ c _)
        show columnClass D rfl hgL hQ hL (c • q * Canon.KLR.e _ v) = algebraMap k
          (TensorProductAlgebra Q (((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) ∘ gapSkip
              (0 : Fin (m + 1))) (Finsupp.toMultiset μr))ᵐᵒᵖ c •
            columnClass D rfl hgL hQ hL (q * Canon.KLR.e _ v)
        rw [MulOpposite.algebraMap_apply, Algebra.algebraMap_eq_smul_one, smul_mul_assoc]
        exact (hscal c _).symm }
  have hcolv : ∀ (f : Canon.KLR.Shuffle (embedContent (boxColour (0 : Fin (m + 2 + 1))) g 2)
      (pairsRest m μr)
      (pairColumnSeq tr)) a, (Θ ((Canon.KLR.juxtapose (extParams hQ.toOther lam) _ _
          ((a * Canon.KLR.e _ f.leftSeq) ⊗ₜ Canon.KLR.e _ f.rightSeq) *
        (Canon.KLR.crossingWord _ _ (Canon.KLR.shuffleLetters 0 f.1) *
          Canon.KLR.e _ (pairColumnSeq tr))))).1 = exchangeColumn D hQ hgL hτr tr f a
              := fun f a => by
    show columnClass D rfl hgL hQ hL (_ * Canon.KLR.e _ v) = _
    rw [mul_assoc, mul_assoc, Canon.KLR.e_mul_self]
    rfl
  refine ⟨Θ, fun b => TensorProductAlgebra.flip Q _
    (topValue Q ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (rfl : Finsupp.toMultiset μr = _) hQ
        (tC.symm b)), fun n => ?_, fun f a => ?_,
    fun f a ha => ?_, fun f a b => ?_, fun f => ?_⟩
  · obtain ⟨r, hr⟩ := exists_columnClass_eq (D := D) rfl hgL hQ hL hmod₀ tr n.1
      ((congrArg (· • n.1) hidem).trans n.2)
    refine ⟨r, Subtype.ext ?_⟩
    show columnClass D rfl hgL hQ hL (_ * Canon.KLR.e _ v) = n.1
    rw [mul_assoc, Canon.KLR.e_mul_self]
    exact hr
  · exact hcolv f a
  · refine Subtype.ext ?_
    show columnClass D rfl hgL hQ hL (_ * Canon.KLR.e _ v) = 0
    rw [mul_assoc, mul_assoc, Canon.KLR.e_mul_self]
    exact exchangeColumn_eq_zero hQ hgL hg hτr tr f hmod₀ ha
  · refine Subtype.ext (Eq.trans ?_ ((op_smul_exchangeColumn (D := D) hQ hgL hτr tr f
        a b).symm.trans
      (congrArg (_ • ·) (hcolv f a).symm)))
    show columnClass D rfl hgL hQ hL (_ * Canon.KLR.e _ v) = _
    rw [mul_assoc, mul_assoc, Canon.KLR.e_mul_self]
  · have hz : tC.symm (Canon.KLR.e _ f.rightSeq) = Canon.KLR.e _
        ((restArrangement ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) tr
            f).toTriple rfl).toSeq :=
      tC.symm_apply_eq.2 (tailColours_e hQ.toOther _ (redValue_tailColour hL) _ f.rightSeq
        (val_rightSeq_restArrangement ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) tr f)).symm
    show TensorProductAlgebra.flip Q _ (topValue Q ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
        rfl hQ (tC.symm _)) = _
    rw [hz, topValue_eq_mk rfl hQ (cornerValue_toSeq_eq_idem _ rfl hQ _),
      TensorProductAlgebra.mk_idem, TensorProductAlgebra.flip_idem]

end Cap

section Map

variable (hbox : τ 0 < τ 1) (hrest : StrictMono fun c => τ (gapSkip (0 : Fin (m + 2 + 1)) c))
  (hν₂ : Finsupp.toMultiset (μr + g₂) = (Finsupp.toMultiset μr + capContent C w
      (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1))))
  (hN : (Finsupp.toMultiset μr + capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
      (0 : Fin (m + 1))) + capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)) =
    (Finsupp.toMultiset μr + capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)))
        + capContent C w lam (0 : Fin (m + 2 + 1)))
  {H : GradedBimodule (grading C Q D (((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) ∘ gapSkip
      (0 : Fin (m + 1))) (Finsupp.toMultiset μr))
    (grading C Q D (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (Finsupp.toMultiset μr + capContent C w
        (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)))) ℤ}
  (φ : H.carrier ≃+ (cupBimodule C Q D w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1))
      (Finsupp.toMultiset μr)).carrier)
  (hφr : ∀ (c : TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (m + 2 + 1)))
      (Finsupp.toMultiset μr + capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1)))
      (0 : Fin (m + 1)))) x, φ (op c • x) = op c • φ x)
  {X : GradedBimodule (grading C Q D (lam ∘ ⇑τ⁻¹)
      ((Finsupp.toMultiset μr + capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
          (0 : Fin (m + 1))) + capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1))))
    (grading C Q D (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (Finsupp.toMultiset μr + capContent C w
        (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)))) ℤ}
  (ρ : (crossedCup C Q D w lam (Finsupp.toMultiset μr + capContent C w
      (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1))) τ).carrier ≃+ X.carrier)
  (hρl : ∀ (a : TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (m + 2 + 1)))
      (Finsupp.toMultiset μr + capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1)))
      (0 : Fin (m + 1)))) z,
    ρ (a • z) = op (TensorProductAlgebra.flip Q _ a) • ρ z)
  (hρr : ∀ (c : TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹)
      ((Finsupp.toMultiset μr + capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
          (0 : Fin (m + 1))) + capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)))) z,
    ρ (op (hN ▸ c : TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹) ((Finsupp.toMultiset μr + capContent C w
        (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1))) + capContent C w lam
        (0 : Fin (m + 2 + 1)))) • z) = TensorProductAlgebra.flip Q _ c • ρ z)
  (F : prodBimodule (capBimodule C Q D w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
      (0 : Fin (m + 1)) (Finsupp.toMultiset μr)) H ⟶
    prodBimodule (cupBimodule C Q D w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1))
        (Finsupp.toMultiset μr + capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
        (0 : Fin (m + 1)))) X)
  (hF : ∀ (a : TensorProductAlgebra Q ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
      (Finsupp.toMultiset μr + capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
      (0 : Fin (m + 1)))) (c : TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (m + 2 + 1)))
      (Finsupp.toMultiset μr + capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1)))
      (0 : Fin (m + 1)))),
    F.1 (prodTmul (capBimodule C Q D w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
        (0 : Fin (m + 1)) (Finsupp.toMultiset μr)) H
        (a • capFrontClass C Q D w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
            (Finsupp.toMultiset μr) 1)
        (op c • φ.symm (frontClass C Q D w (lam ∘ gapSkip (0 : Fin (m + 2 + 1)))
            (Finsupp.toMultiset μr) 1))) =
      a • op c • prodTmul (cupBimodule C Q D w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1))
          (Finsupp.toMultiset μr + capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
          (0 : Fin (m + 1)))) X
        (frontClass C Q D w (lam ∘ ⇑τ⁻¹) _ 1) (ρ (frontPairClass (D := D) (τ := τ) hν₂ hg hQ
            (pairsRest_right μr g₂)
          (exchangeTail (extParams hQ.toOther lam) _ _ _
              (leftColours hQ.toOther μr g (redValue_frontRest hτr)
                (boxJoin 0 ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) hQ.toOther μr g
                  (redUnit hQ.toOther _ g ⊗ₜ redUnit hQ.toOther _ μr))) *
            frontLift (extParams hQ.toOther lam) _ _ _
              (frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb')))))
  (χ : Block C Q w ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).castSucc)
        ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).succ) →ₙ+* TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹)
            ((Finsupp.toMultiset μr + capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1)))
            (0 : Fin (m + 1))) + capContent C w lam (0 : Fin (m + 2 + 1))))
  (hχ : ∀ b, χ b = (hN ▸ placedBox C Q w (lam ∘ ⇑τ⁻¹)
      ((tripleEquiv (lam := ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))) hν').symm tr) b :
          TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹) ((Finsupp.toMultiset μr + capContent C w
          (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1))) + capContent C w lam
          (0 : Fin (m + 2 + 1)))))
  (hmod : HasCapModules C Q D w lam 0 (Finsupp.toMultiset μr + capContent C w
      (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1))))

include hgL hgL₂ hbox hrest hχ hmod in
/-- A column and a diagram of the cup, past the exchange, with the pair below. -/
theorem exists_exchangeTensor_values (f : Canon.KLR.Shuffle (embedContent
    (boxColour (0 : Fin (m + 2 + 1))) g 2) (pairsRest m μr)
      (pairColumnSeq tr))
    (a : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
      (embedContent (boxColour (0 : Fin (m + 2 + 1))) g 2))
    (z : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
      (embedContent (boxColour (pairPlace m)) g₂ 2 + pairsRest m μr))
    (d : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
      (embedContent (boxColour (pairPlace m)) g₂ 2))
    (hd : frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb' * d *
      frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb' = d) :
    ∃ b b₂, exchangeColumn D hQ hgL hτr tr f a =
        TensorProductAlgebra.flip Q _ (topValue Q (lam ∘ ⇑τ⁻¹) hν' hQ b) •
          capFrontClass C Q D w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
              (Finsupp.toMultiset μr) 1 ∧
      exchangeEnding hQ hgL₂ tr f (z * Canon.KLR.juxtapose _ _ _ (d ⊗ₜ 1)) =
        topValue Q lam hν₂ hQ b₂ ∧
      op (hN ▸ restBelow C Q w (lam ∘ ⇑τ⁻¹) hν' hg₂ hQ b : TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹)
          ((Finsupp.toMultiset μr + capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1)))
          (0 : Fin (m + 1))) + capContent C w lam (0 : Fin (m + 2 + 1)))) •
          topValue Q lam hν₂ hQ b₂ • (frontPairClass (D := D) (τ := τ) hν₂ hg hQ
              (pairsRest_right μr g₂)
          (exchangeTail (extParams hQ.toOther lam) _ _ _
              (leftColours hQ.toOther μr g (redValue_frontRest hτr)
                (boxJoin 0 ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) hQ.toOther μr g
                  (redUnit hQ.toOther _ g ⊗ₜ redUnit hQ.toOther _ μr))) *
            frontLift (extParams hQ.toOther lam) _ _ _
              (frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb'))) =
        op (χ (frontPairValue C Q w lam (pairPlace m) τ hQ hg₂ hτb hτb' d)) •
          op (χ 1) • frontPairClass (D := D) (τ := τ) hν₂ hg hQ (pairsRest_right μr g₂)
            (rotatedSum (pairColumnSeq tr) (Pi.single f (a ⊗ₜ z)) *
              frontLift (extParams hQ.toOther lam) _ _ _
                (frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb')) := by
  have hP := by
    with_reducible_and_instances
      exact exists_crossedPartEquiv (D := D) hτb hτb' hτr tr hQ hν₂ hg χ hν' hg₂ hN hχ
        hbox hrest hmod
  obtain ⟨Φ, hΦ⟩ := hP
  have hG := by
    with_reducible_and_instances
      exact exists_exchange_generators (D := D) hQ hgL hgL₂ hg hg₂ hτb hτb' hτr tr f
        hbox hrest hν₂ hν' hN χ hχ hmod Φ hΦ a (z * Canon.KLR.juxtapose _ _ _ (d ⊗ₜ 1))
  obtain ⟨b, b₂, hcol, hend, hval⟩ := hG
  refine ⟨b, b₂, hcol, hend, hval.trans ?_⟩
  refine (congrArg Subtype.val ((congrArg Φ (single_smul_tmul (i := f)
    (M := fun f : Canon.KLR.Shuffle (embedContent (boxColour (0 : Fin (m + 2 + 1))) g 2)
        (pairsRest m μr)
      (pairColumnSeq tr) => PairRightPart C Q w lam τ tr f)
    (rightPairValue_mul_frontPair hτb hτb' hτr hQ rfl hg₂
      (restArrangement ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m)) tr f) z d hd) _)).trans
      (map_smul Φ _ _))).trans ?_
  exact congrArg (op (χ _) • ·) (congrArg Subtype.val
    ((congrArg Φ (comm_map_single _ _ f a z).symm).trans (hΦ _)))

include hφr hρl hρr in
/-- The map on reflected diagrams times the generators. -/
theorem map_flip_topValue
    (P : (crossedCup C Q D w lam (Finsupp.toMultiset μr + capContent C w
        (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1))) τ).carrier)
    (hF : ∀ (a : TensorProductAlgebra Q ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
        (Finsupp.toMultiset μr + capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
        (0 : Fin (m + 1)))) (c : TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (m + 2 + 1)))
        (Finsupp.toMultiset μr + capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1)))
        (0 : Fin (m + 1)))),
      F.1 (prodTmul (capBimodule C Q D w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
          (0 : Fin (m + 1)) (Finsupp.toMultiset μr)) H
          (a • capFrontClass C Q D w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
              (Finsupp.toMultiset μr) 1)
          (op c • φ.symm (frontClass C Q D w (lam ∘ gapSkip (0 : Fin (m + 2 + 1)))
              (Finsupp.toMultiset μr) 1))) =
        a • op c • prodTmul (cupBimodule C Q D w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1))
            (Finsupp.toMultiset μr + capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
            (0 : Fin (m + 1)))) X
          (frontClass C Q D w (lam ∘ ⇑τ⁻¹) _ 1) (ρ P))
    (b : RedAlgebra hQ.toOther ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (μr + g))
        (Y : TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (m + 2 + 1)))
        (Finsupp.toMultiset μr + capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1)))
        (0 : Fin (m + 1)))) :
    F.1 (prodTmul (capBimodule C Q D w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
        (0 : Fin (m + 1)) (Finsupp.toMultiset μr)) H
        (TensorProductAlgebra.flip Q _ (topValue Q (lam ∘ ⇑τ⁻¹) hν' hQ b) •
          capFrontClass C Q D w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
              (Finsupp.toMultiset μr) 1)
        (φ.symm (frontClass C Q D w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (Finsupp.toMultiset μr)
            (TensorProductAlgebra.flip Q _ Y)))) =
      prodTmul (cupBimodule C Q D w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1))
          (Finsupp.toMultiset μr + capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
          (0 : Fin (m + 1)))) X
        (frontClass C Q D w (lam ∘ ⇑τ⁻¹) _ 1)
        (ρ (op (hN ▸ restBelow C Q w (lam ∘ ⇑τ⁻¹) hν' hg₂ hQ b : TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹)
            ((Finsupp.toMultiset μr + capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1)))
            (0 : Fin (m + 1))) + capContent C w lam (0 : Fin (m + 2 + 1)))) • Y • P)) := by
  have hy : φ.symm (frontClass C Q D w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (Finsupp.toMultiset μr)
      (TensorProductAlgebra.flip Q _ Y)) =
      op (TensorProductAlgebra.flip Q _ Y) • φ.symm (frontClass C Q D w
          (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (Finsupp.toMultiset μr) 1) :=
    φ.injective ((φ.apply_symm_apply _).trans (((congrArg _ (one_mul _).symm).trans
      (op_smul_frontClass _ _).symm).trans ((hφr _ _).trans
        (congrArg _ (φ.apply_symm_apply _))).symm))
  refine ((congrArg (fun y => F.1 (prodTmul (capBimodule C Q D w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip
      (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)) (Finsupp.toMultiset μr)) H
    _ y)) hy).trans (hF _ _)).trans ?_
  refine (congrArg (_ • ·) (Eq.trans rfl (congrArg (prodTmul
    (cupBimodule C Q D w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)) (Finsupp.toMultiset μr + capContent C w
        ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)))) X
      (frontClass C Q D w (lam ∘ ⇑τ⁻¹) _ 1)) (hρl Y P).symm))).trans ?_
  exact (flip_topValue_smul_prodTmul_frontClass X hν' hg₂ hQ b _).trans
    (congrArg _ (hρr _ _).symm)

include hgL hgL₂ hbox hrest hφr hρl hρr hF hχ hmod in
/-- **The map on a column and a diagram of the cup**, reflected. -/
theorem map_exchangeTensor (f : Canon.KLR.Shuffle (embedContent (boxColour (0 : Fin (m + 2 + 1))) g
    2) (pairsRest m μr)
      (pairColumnSeq tr)) (a : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
      (embedContent (boxColour (0 : Fin (m + 2 + 1))) g 2))
    (z : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
      (embedContent (boxColour (pairPlace m)) g₂ 2 + pairsRest m μr))
    (d : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
      (embedContent (boxColour (pairPlace m)) g₂ 2))
    (hd : frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb' * d *
      frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb' = d) :
    F.1 (prodTmul (capBimodule C Q D w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
        (0 : Fin (m + 1)) (Finsupp.toMultiset μr)) H
        (exchangeColumn D hQ hgL hτr tr f a)
        (φ.symm (frontClass C Q D w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (Finsupp.toMultiset μr)
            (TensorProductAlgebra.flip Q _
          (exchangeEnding hQ hgL₂ tr f (z * Canon.KLR.juxtapose _ _ _ (d ⊗ₜ 1))))))) =
      prodTmul (cupBimodule C Q D w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1))
          (Finsupp.toMultiset μr + capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
          (0 : Fin (m + 1)))) X
        (frontClass C Q D w (lam ∘ ⇑τ⁻¹) _ 1)
        (ρ (op (χ (frontPairValue C Q w lam (pairPlace m) τ hQ hg₂ hτb hτb' d)) •
          op (χ 1) • frontPairClass (D := D) (τ := τ) hν₂ hg hQ (pairsRest_right μr g₂)
            (rotatedSum (pairColumnSeq tr) (Pi.single f (a ⊗ₜ z)) *
              frontLift (extParams hQ.toOther lam) _ _ _
                (frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb')))) := by
  obtain ⟨b, b₂, hcol, hend, hval⟩ := exists_exchangeTensor_values (D := D) hQ hg hgL hgL₂ hg₂ hτb
    hτb' hτr hν' tr hbox hrest hν₂ hN χ hχ hmod f a z d hd
  refine ((congrArg (fun x => F.1 (prodTmul (capBimodule C Q D w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip
      (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)) (Finsupp.toMultiset μr)) H x
      (φ.symm (frontClass C Q D w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (Finsupp.toMultiset μr)
          (TensorProductAlgebra.flip Q _
        (exchangeEnding hQ hgL₂ tr f (z * Canon.KLR.juxtapose _ _ _ (d ⊗ₜ 1)))))))) hcol).trans
    (congrArg (fun y => F.1 (prodTmul (capBimodule C Q D w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip
        (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)) (Finsupp.toMultiset μr)) H _
      (φ.symm (frontClass C Q D w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (Finsupp.toMultiset μr)
          (TensorProductAlgebra.flip Q _ y))))) hend)).trans ?_
  exact (map_flip_topValue hQ hg₂ hν' hN φ hφr ρ hρl hρr F _ hF b _).trans
    (congrArg (fun y => prodTmul (cupBimodule C Q D w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1))
        (Finsupp.toMultiset μr + capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
        (0 : Fin (m + 1)))) X
      (frontClass C Q D w (lam ∘ ⇑τ⁻¹) _ 1) (ρ y)) hval)

include hρr hχ in
/-- The box of the pair passes from the reflected crossed cup to the class in front. -/
theorem prodTmul_frontClass_op_smul (x : Block C Q w ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).castSucc)
        ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).succ)) (P : (crossedCup C Q D w lam
            (Finsupp.toMultiset μr + capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1)))
            (0 : Fin (m + 1))) τ).carrier) :
    prodTmul (cupBimodule C Q D w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)) (Finsupp.toMultiset μr +
        capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)))) X
        (frontClass C Q D w (lam ∘ ⇑τ⁻¹) _ 1) (ρ (op (χ x) • op (χ 1) • P)) =
      prodTmul (cupBimodule C Q D w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1))
          (Finsupp.toMultiset μr + capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
          (0 : Fin (m + 1)))) X
        (frontClass C Q D w (lam ∘ ⇑τ⁻¹) _
          (boxBelow C Q w (lam ∘ ⇑τ⁻¹) _ (TensorProductAlgebra.flip Q _ x)))
        (placedBox C Q w (lam ∘ ⇑τ⁻¹) ((tripleEquiv (lam := ((lam ∘ ⇑τ⁻¹) ∘ gapSkip
            (0 : Fin (m + 2 + 1)))) hν').symm tr) 1 • ρ P) := by
  have hact : ∀ b z, ρ (op (χ b) • z) = placedBox C Q w (lam ∘ ⇑τ⁻¹)
      ((tripleEquiv (lam := ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))) hν').symm tr)
          (TensorProductAlgebra.flip Q _ b) • ρ z :=
    fun b z => (congrArg (fun a => ρ (op a • z)) (hχ b)).trans
      ((hρr _ z).trans (congrArg (· • ρ z) (flip_placedBox _ b)))
  refine Eq.trans (congrArg _ ((hact x _).trans (congrArg (_ • ·) ((hact 1 P).trans
    (congrArg (fun b => placedBox C Q w (lam ∘ ⇑τ⁻¹) _ b • ρ P)
      ((TensorProductAlgebra.flip_apply Q _ 1).trans
        ((congrArg unop (map_one _)).trans unop_one))))))) ?_
  exact prodTmul_frontClass_placedBox_smul X _ _ _

include hgL hgL₂ hbox hrest hφr hρl hρr hF hmod hχ in
/-- A column and a class of a pairing, with the box of the pair read below. -/
theorem map_exchangePairing_of (f : Canon.KLR.Shuffle (embedContent (boxColour
    (0 : Fin (m + 2 + 1))) g 2) (pairsRest m μr)
      (pairColumnSeq tr)) [Module k H.carrier]
    (ι : BoxModule C Q D w ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).castSucc)
          ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).succ) →+
        (PairRightPart C Q w lam τ tr f →ₗ[k] H.carrier))
    (hιs : ∀ (c : Block C Q w ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).castSucc)
        ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).succ)) ℓ x, ι (op c • ℓ) x = ι ℓ (c • x))
    (hι₁ : ∀ z, ι (Submodule.Quotient.mk 1) ((rightPairValue C Q w (L := (lam ∘ ⇑τ⁻¹) ∘ gapSkip
        (pairPlace m)) hQ rfl hg₂
        (restRow_eq hτb hτb' hτr) (pairsRest_right μr g₂)
        (restArrangement ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m)) tr f)) z) =
      φ.symm (frontClass C Q D w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (Finsupp.toMultiset μr)
          (TensorProductAlgebra.flip Q _
        (exchangeEnding hQ hgL₂ tr f z))))
    (a : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
      (embedContent (boxColour (0 : Fin (m + 2 + 1))) g 2))
    (z : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
      (embedContent (boxColour (pairPlace m)) g₂ 2 + pairsRest m μr))
    (b : Block C Q w ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).castSucc)
        ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).succ)) :
    F.1 (prodTmul (capBimodule C Q D w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
        (0 : Fin (m + 1)) (Finsupp.toMultiset μr)) H
        (exchangeColumn D hQ hgL hτr tr f a) (ι (Submodule.Quotient.mk (op b))
            ((rightPairValue C Q w (L := (lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m)) hQ rfl hg₂
        (restRow_eq hτb hτb' hτr) (pairsRest_right μr g₂)
        (restArrangement ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m)) tr f)) z))) =
      prodTmul (cupBimodule C Q D w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1))
          (Finsupp.toMultiset μr + capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
          (0 : Fin (m + 1)))) X
        (frontClass C Q D w (lam ∘ ⇑τ⁻¹) _ (boxBelow C Q w (lam ∘ ⇑τ⁻¹) _ b))
        (placedBox C Q w (lam ∘ ⇑τ⁻¹) ((tripleEquiv (lam := ((lam ∘ ⇑τ⁻¹) ∘ gapSkip
            (0 : Fin (m + 2 + 1)))) hν').symm tr) 1 •
          ρ (frontPairClass (D := D) (τ := τ) hν₂ hg hQ (pairsRest_right μr g₂)
            (rotatedSum (pairColumnSeq tr) (Pi.single f (a ⊗ₜ z)) *
              frontLift (extParams hQ.toOther lam) _ _ _
                (frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb')))) := by
  refine (exists_frontPairValue_eq (j := pairPlace m) hQ hg₂ hτb hτb'
    (TensorProductAlgebra.flip Q _ b)).elim fun d hd => ?_
  refine ((congrArg (fun y => F.1 (prodTmul (capBimodule C Q D w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip
      (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)) (Finsupp.toMultiset μr)) H
    (exchangeColumn D hQ hgL hτr tr f a) y))
    (exchangePairing_mk hQ hgL₂ hg₂ hτb hτb' hτr tr φ f ι hιs hι₁ b z d hd.1 hd.2)).trans
    (map_exchangeTensor hQ hg hgL hgL₂ hg₂ hτb hτb' hτr hν' tr hbox hrest hν₂ hN φ hφr ρ hρl hρr
      F hF χ hχ hmod f a z d hd.1)).trans ?_
  refine (prodTmul_frontClass_op_smul hν' tr hN ρ hρr χ hχ _ _).trans ?_
  exact congrArg (fun c => prodTmul (cupBimodule C Q D w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1))
      (Finsupp.toMultiset μr + capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
      (0 : Fin (m + 1)))) X
    (frontClass C Q D w (lam ∘ ⇑τ⁻¹) _ (boxBelow C Q w (lam ∘ ⇑τ⁻¹) _ c)) _)
      ((congrArg (TensorProductAlgebra.flip Q _) hd.2).trans (TensorProductAlgebra.flip_flip _ _ b))

include hgL hgL₂ hbox hrest hφr hρl hρr hF hmod in
/-- **The map on a column and a class of a pairing**, in the part of the arrangement. -/
theorem map_exchangePairing (f : Canon.KLR.Shuffle (embedContent (boxColour (0 : Fin (m + 2 + 1))) g
    2) (pairsRest m μr)
      (pairColumnSeq tr)) [Module k H.carrier]
    (ι : BoxModule C Q D w ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).castSucc)
          ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).succ) →+
        (PairRightPart C Q w lam τ tr f →ₗ[k] H.carrier))
    (hιs : ∀ (c : Block C Q w ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).castSucc)
        ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).succ)) ℓ x, ι (op c • ℓ) x = ι ℓ (c • x))
    (hι₁ : ∀ z, ι (Submodule.Quotient.mk 1) ((rightPairValue C Q w (L := (lam ∘ ⇑τ⁻¹) ∘ gapSkip
        (pairPlace m)) hQ rfl hg₂
        (restRow_eq hτb hτb' hτr) (pairsRest_right μr g₂)
        (restArrangement ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m)) tr f)) z) =
      φ.symm (frontClass C Q D w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (Finsupp.toMultiset μr)
          (TensorProductAlgebra.flip Q _
        (exchangeEnding hQ hgL₂ tr f z))))
    (a : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
      (embedContent (boxColour (0 : Fin (m + 2 + 1))) g 2))
    (z : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
      (embedContent (boxColour (pairPlace m)) g₂ 2 + pairsRest m μr))
    (b : Block C Q w ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).castSucc)
        ((lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).succ)) :
    F.1 (prodTmul (capBimodule C Q D w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
        (0 : Fin (m + 1)) (Finsupp.toMultiset μr)) H
        (exchangeColumn D hQ hgL hτr tr f a) (ι (Submodule.Quotient.mk (op b))
            ((rightPairValue C Q w (L := (lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m)) hQ rfl hg₂
        (restRow_eq hτb hτb' hτr) (pairsRest_right μr g₂)
        (restArrangement ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m)) tr f)) z))) =
      prodTmul (cupBimodule C Q D w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1))
          (Finsupp.toMultiset μr + capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
          (0 : Fin (m + 1)))) X
        (frontClass C Q D w (lam ∘ ⇑τ⁻¹) _ (boxBelow C Q w (lam ∘ ⇑τ⁻¹) _ b))
        (placedBox C Q w (lam ∘ ⇑τ⁻¹) ((tripleEquiv (lam := ((lam ∘ ⇑τ⁻¹) ∘ gapSkip
            (0 : Fin (m + 2 + 1)))) hν').symm tr) 1 •
          ρ (frontPairClass (D := D) (τ := τ) hν₂ hg hQ (pairsRest_right μr g₂)
            (rotatedSum (pairColumnSeq tr) (Pi.single f (a ⊗ₜ z)) *
              frontLift (extParams hQ.toOther lam) _ _ _
                (frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb')))) := by
  refine (exists_algHom_cast (Q := Q) (ls := lam ∘ ⇑τ⁻¹) hN
    (placedBox C Q w (lam ∘ ⇑τ⁻¹) ((tripleEquiv (lam := ((lam ∘ ⇑τ⁻¹) ∘ gapSkip
        (0 : Fin (m + 2 + 1)))) hν').symm tr))).elim fun χ hχ => ?_
  with_reducible_and_instances
    exact map_exchangePairing_of hQ hg hgL hgL₂ hg₂ hτb hτb' hτr hν' tr hbox hrest hν₂ hN φ hφr ρ
      hρl hρr F hF χ hχ hmod f ι hιs hι₁ a z b

end Map

attribute [local instance] tensorLeftModule tensorRightModule

include hg hgL hgL₂ hg₂ hτb hτb' hτr hν' in
/-- Bijectivity at every arrangement. -/
theorem bijective_partHom (hbox : τ 0 < τ 1)
    (hrest : StrictMono fun c => τ (gapSkip (0 : Fin (m + 2 + 1)) c))
    (hν₂ : Finsupp.toMultiset (μr + g₂) = (Finsupp.toMultiset μr + capContent C w
        (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1))))
    (hN : (Finsupp.toMultiset μr + capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
        (0 : Fin (m + 1))) + capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)) =
      (Finsupp.toMultiset μr + capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1)))
          (0 : Fin (m + 1))) + capContent C w lam (0 : Fin (m + 2 + 1)))
    (hmod : HasCapModules C Q D w lam 0 (Finsupp.toMultiset μr + capContent C w
        (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1))))
    (hmodR : HasCapModules C Q D w (lam ∘ ⇑τ⁻¹) 0 (Finsupp.toMultiset μr + capContent C w
        ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1))))
    (hmod₀ : HasCapModules C Q D w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) 0
        (Finsupp.toMultiset μr)) (hmod₂ : HasCapModules C Q D w (lam ∘ gapSkip
        (0 : Fin (m + 2 + 1))) 0 (Finsupp.toMultiset μr))
    {H : GradedBimodule (grading C Q D (((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) ∘ gapSkip
        (0 : Fin (m + 1))) (Finsupp.toMultiset μr))
      (grading C Q D (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (Finsupp.toMultiset μr + capContent C w
          (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)))) ℤ}
    (φ : H.carrier ≃+ (cupBimodule C Q D w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1))
        (Finsupp.toMultiset μr)).carrier)
    (hφl : ∀ (t : TensorProductAlgebra Q (((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) ∘ gapSkip
        (0 : Fin (m + 1))) (Finsupp.toMultiset μr)) x,
      φ (t • x) = relabelEquiv Q e.symm rfl t • φ x)
    (hφr : ∀ (c : TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (m + 2 + 1)))
        (Finsupp.toMultiset μr + capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1)))
        (0 : Fin (m + 1)))) x, φ (op c • x) = op c • φ x)
    {X : GradedBimodule (grading C Q D (lam ∘ ⇑τ⁻¹)
        ((Finsupp.toMultiset μr + capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
            (0 : Fin (m + 1))) + capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1))))
      (grading C Q D (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (Finsupp.toMultiset μr + capContent C w
          (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)))) ℤ}
    (ρ : (crossedCup C Q D w lam (Finsupp.toMultiset μr + capContent C w
        (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1))) τ).carrier ≃+ X.carrier)
    (hρl : ∀ (a : TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (m + 2 + 1)))
        (Finsupp.toMultiset μr + capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1)))
        (0 : Fin (m + 1)))) z,
      ρ (a • z) = op (TensorProductAlgebra.flip Q _ a) • ρ z)
    (hρr : ∀ (c : TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹)
        ((Finsupp.toMultiset μr + capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
            (0 : Fin (m + 1))) + capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)))) z,
      ρ (op (hN ▸ c : TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹) ((Finsupp.toMultiset μr + capContent C w
          (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1))) + capContent C w lam
          (0 : Fin (m + 2 + 1)))) • z) = TensorProductAlgebra.flip Q _ c • ρ z)
    (F : prodBimodule (capBimodule C Q D w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
        (0 : Fin (m + 1)) (Finsupp.toMultiset μr)) H ⟶
      prodBimodule (cupBimodule C Q D w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1))
          (Finsupp.toMultiset μr + capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
          (0 : Fin (m + 1)))) X)
    (hF : ∀ (a : TensorProductAlgebra Q ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
        (Finsupp.toMultiset μr + capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
        (0 : Fin (m + 1)))) (c : TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (m + 2 + 1)))
        (Finsupp.toMultiset μr + capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1)))
        (0 : Fin (m + 1)))),
      F.1 (prodTmul (capBimodule C Q D w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
          (0 : Fin (m + 1)) (Finsupp.toMultiset μr)) H
          (a • capFrontClass C Q D w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
              (Finsupp.toMultiset μr) 1)
          (op c • φ.symm (frontClass C Q D w (lam ∘ gapSkip (0 : Fin (m + 2 + 1)))
              (Finsupp.toMultiset μr) 1))) =
        a • op c • prodTmul (cupBimodule C Q D w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1))
            (Finsupp.toMultiset μr + capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
            (0 : Fin (m + 1)))) X
          (frontClass C Q D w (lam ∘ ⇑τ⁻¹) _ 1) (ρ (frontPairClass (D := D) (τ := τ) hν₂ hg hQ
              (pairsRest_right μr g₂)
          (exchangeTail (extParams hQ.toOther lam) _ _ _
              (leftColours hQ.toOther μr g (redValue_frontRest hτr)
                (boxJoin 0 ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) hQ.toOther μr g
                  (redUnit hQ.toOther _ g ⊗ₜ redUnit hQ.toOther _ μr))) *
            frontLift (extParams hQ.toOther lam) _ _ _
              (frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb')))))
    (ψ : BalancedTensorProduct (TensorProductAlgebra Q (((lam ∘ ⇑τ⁻¹) ∘ gapSkip
        (0 : Fin (m + 2 + 1))) ∘ gapSkip (0 : Fin (m + 1))) (Finsupp.toMultiset μr))
        (actedPart (capBimodule C Q D w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
            (0 : Fin (m + 1)) (Finsupp.toMultiset μr))
          (TensorProductAlgebra.idem Q _ ((tripleEquiv (lam := ((lam ∘ ⇑τ⁻¹) ∘ gapSkip
              (0 : Fin (m + 2 + 1)))) hν').symm tr))) H.carrier →+ _)
    (hψ : ∀ n y, cupPartHom X ((tripleEquiv (lam := ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))))
        hν').symm tr) (ψ (tmulHom _ _ _ n y)) =
      F.1 (prodTmul (capBimodule C Q D w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
          (0 : Fin (m + 1)) (Finsupp.toMultiset μr)) H n.1 y)) :
    Function.Bijective ψ := by
  let B := TensorProductAlgebra Q (((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) ∘ gapSkip
      (0 : Fin (m + 1))) (Finsupp.toMultiset μr)
  let : Module k H.carrier := instModuleAlgebraMap k B H.carrier
  have : IsScalarTower k B H.carrier := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let N := actedPart (capBimodule C Q D w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
      (0 : Fin (m + 1)) (Finsupp.toMultiset μr))
    (TensorProductAlgebra.idem Q _ ((tripleEquiv (lam := ((lam ∘ ⇑τ⁻¹) ∘ gapSkip
        (0 : Fin (m + 2 + 1)))) hν').symm tr))
  let : Module k N := instModuleAlgebraMap k Bᵐᵒᵖ N
  have : IsScalarTower k Bᵐᵒᵖ N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let : Module k X.carrier := instModuleAlgebraMap k (TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹)
    ((Finsupp.toMultiset μr + capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
        (0 : Fin (m + 1))) + capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)))) X.carrier
  have : SMulCommClass k (TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹)
      ((Finsupp.toMultiset μr + capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
          (0 : Fin (m + 1))) + capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)))) X.carrier :=
    smulCommClass_algebraMap k _ X.carrier
  have hT := exists_exchangeTargetPart (D := D) tr hQ hν₂ hg hν' hg₂ hN hτb hτb'
    hτr hbox hrest hmod X ρ hρr
  obtain ⟨Θ, Φ, hΦs, hΦ, hΘ⟩ := hT
  have hC := exists_columnPart (D := D) hQ hg hgL hτr hν' tr hmod₀
  obtain ⟨Θ', β, hgen, hval, hX, hside, hβ⟩ := hC
  choose ι hιs hι₁ hι using exists_exchangePairing (D := D) hQ hgL₂ hg₂ hτb hτb' hτr tr e φ hφl
    hmod₂
  refine bijective_rotatedProduct
    (fun f => rightPairValue C Q w (L := (lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m)) hQ rfl hg₂
      (restRow_eq hτb hτb' hτr) (pairsRest_right μr g₂)
      (restArrangement ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m)) tr f))
    (fun f => rightPairValue_surjective (L := (lam ∘ ⇑τ⁻¹) ∘ gapSkip (pairPlace m)) hQ rfl
      hg₂ _ _ _)
    (frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb') Θ Φ hΦs hΦ β Θ' hgen hX hside ι hιs
    (fun f y => by rw [hβ]; exact hι f y) ψ fun f ℓ a z => ?_
  refine cupPartHom_injective X _ hmodR ((hψ _ _).trans ?_)
  refine Quotient.inductionOn' ℓ fun b => ?_
  refine ((congrArg (fun x => F.1 (prodTmul (capBimodule C Q D w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip
      (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)) (Finsupp.toMultiset μr)) H x
    _)) (hval f a)).trans (map_exchangePairing hQ hg hgL hgL₂ hg₂ hτb hτb' hτr hν' tr hbox hrest
      hν₂ hN φ hφr ρ hρl hρr F hF hmod f (ι f) (hιs f) (hι₁ f) a z b.unop)).trans ?_
  exact (congrArg (prodTmul (cupBimodule C Q D w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1))
      (Finsupp.toMultiset μr + capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
      (0 : Fin (m + 1)))) X _)
    (hΘ _).symm).trans (cupPartHom_tmul X _ b.unop _).symm

omit hgL hgL₂ hν' tr e

include hg₂ hτb hτb' hτr in
/-- **The map of the exchange is bijective.** -/
theorem bijective_exchangeHom {μ : Multiset I} (hμ : Finsupp.toMultiset μr = μ)
    (hν₂ : Finsupp.toMultiset (μr + g₂) = (μ + capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1)))
        (0 : Fin (m + 1))))
    (hN : (μ + capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1))) +
        capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)) =
      (μ + capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1))) + capContent C w
          lam (0 : Fin (m + 2 + 1)))
    (hbox : τ 0 < τ 1) (hrest : StrictMono fun c => τ (gapSkip (0 : Fin (m + 2 + 1)) c))
    (hmod : HasCapModules C Q D w lam 0 (μ + capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1)))
        (0 : Fin (m + 1))))
    (hmodR : HasCapModules C Q D w (lam ∘ ⇑τ⁻¹) 0 (μ + capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip
        (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1))))
    (hmod₀ : HasCapModules C Q D w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) 0 μ)
        (hmod₂ : HasCapModules C Q D w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) 0 μ)
    (e : (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) ∘ gapSkip (0 : Fin (m + 1)) =
        ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) ∘ gapSkip (0 : Fin (m + 1)))
    {H : GradedBimodule (grading C Q D (((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) ∘ gapSkip
        (0 : Fin (m + 1))) μ)
      (grading C Q D (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (μ + capContent C w
          (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)))) ℤ}
    (φ : H.carrier ≃+ (cupBimodule C Q D w (lam ∘ gapSkip (0 : Fin (m + 2 + 1)))
        (0 : Fin (m + 1)) μ).carrier)
    (hφl : ∀ (t : TensorProductAlgebra Q (((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) ∘ gapSkip
        (0 : Fin (m + 1))) μ) x,
      φ (t • x) = relabelEquiv Q e.symm rfl t • φ x)
    (hφr : ∀ (c : TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (m + 2 + 1)))
        (μ + capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)))) x, φ
        (op c • x) = op c • φ x)
    {X : GradedBimodule (grading C Q D (lam ∘ ⇑τ⁻¹)
        ((μ + capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1))) +
            capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1))))
      (grading C Q D (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (μ + capContent C w
          (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)))) ℤ}
    (ρ : (crossedCup C Q D w lam (μ + capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1)))
        (0 : Fin (m + 1))) τ).carrier ≃+ X.carrier)
    (hρl : ∀ (a : TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (m + 2 + 1)))
        (μ + capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)))) z,
      ρ (a • z) = op (TensorProductAlgebra.flip Q _ a) • ρ z)
    (hρr : ∀ (c : TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹)
        ((μ + capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1))) +
            capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)))) z,
      ρ (op (hN ▸ c : TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹)
        ((μ + capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1))) + capContent C
            w lam (0 : Fin (m + 2 + 1)))) • z) =
        TensorProductAlgebra.flip Q _ c • ρ z)
    (F : prodBimodule (capBimodule C Q D w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
        (0 : Fin (m + 1)) μ) H ⟶
      prodBimodule (cupBimodule C Q D w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1))
          (μ + capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)))) X)
    (hF : ∀ (a : TensorProductAlgebra Q ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
        (μ + capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1))))
        (c : TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (m + 2 + 1)))
        (μ + capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)))),
      F.1 (prodTmul (capBimodule C Q D w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
          (0 : Fin (m + 1)) μ) H
          (a • capFrontClass C Q D w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) μ 1)
          (op c • φ.symm (frontClass C Q D w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) μ 1))) =
        a • op c • prodTmul (cupBimodule C Q D w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1))
            (μ + capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)))) X
          (frontClass C Q D w (lam ∘ ⇑τ⁻¹) _ 1) (ρ (frontPairClass (D := D) (τ := τ) hν₂ hg hQ
              (pairsRest_right μr g₂)
          (exchangeTail (extParams hQ.toOther lam) _ _ _
              (leftColours hQ.toOther μr g (redValue_frontRest hτr)
                (boxJoin 0 ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) hQ.toOther μr g
                  (redUnit hQ.toOther _ g ⊗ₜ redUnit hQ.toOther _ μr))) *
            frontLift (extParams hQ.toOther lam) _ _ _
              (frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb'))))) :
    Function.Bijective F.1 := by
  subst hμ
  have hgL₂ : Finsupp.toMultiset g₂ = capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1)))
      (0 : Fin (m + 1)) := by
    rw [map_add] at hν₂
    exact add_left_cancel hν₂
  have hgL : Finsupp.toMultiset g = capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
      (0 : Fin (m + 1)) := by
    rw [hg]
    refine (add_left_cancel (a := Finsupp.toMultiset μr + capContent C w
        (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)))
      ?_).symm
    refine Eq.trans ?_ hN
    rw [← hg₂, hgL₂, add_right_comm]
  have hν' : Finsupp.toMultiset (μr + g) = (Finsupp.toMultiset μr + capContent C w
      ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1))) := by rw [map_add, hgL]
  refine bijective_of_cupParts F hmodR
    ((tripleEquiv (lam := ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))))
        hν').symm.surjective.forall.2 fun tr => ?_)
  exact fun ψ hψ => bijective_partHom hQ hg hgL hgL₂ hg₂ hτb hτb' hτr hν' tr e hbox
      hrest hν₂ hN hmod
    hmodR hmod₀ hmod₂ φ hφl hφr ρ hρl hρr F hF ψ hψ

end FloerLinks.Webster.CupFirst

end
