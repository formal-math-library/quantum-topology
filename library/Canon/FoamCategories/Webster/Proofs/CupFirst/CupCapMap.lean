import Canon.FoamCategories.Webster.Proofs.CupFirst.ExchangeSides
import Canon.FoamCategories.Webster.Proofs.CupFirst.GeneratorLift
import Canon.FoamCategories.Webster.Proofs.CupFirst.BoxValues
import Canon.FoamCategories.Webster.Proofs.CupFirst.CrossedPartProjective
import Canon.FoamCategories.Webster.Proofs.CupFirst.CapReflection

/-!
# The map of a cap above a cup into a cup above a cap on the next pair

Let `τ` bring the second pair of red strands to the first places. The tensor of the generators of
the cap and of the cup at the first places of the rows without a pair goes to the generator of the
cup of the longer row above the exchanged generator, reflected. This value has their degree, is
fixed by the boxes, killed by what they kill, and balanced for the strands beside both.

## Main statements

* `FloerLinks.Webster.CupFirst.exists_exchangeHom_of_values`: the map, from values with the
  rules of the exchange.
* `FloerLinks.Webster.CupFirst.exists_exchangeHom`: the map of the exchange.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open CategoryTheory
open FoamCat.Webster KLR KLR.CupCap QuantumGroup MulOpposite
open RightGradedModuleCat RightGradedModuleCat.GradedBimodule
open Canon.Stendhal (RedAlgebra redUnit extParams redValue)
open FloerLinks.Webster.Stendhal (boxLabels)
open FloerLinks.Webster.RedKLR
open scoped TensorProduct Classical

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

attribute [local instance high] instBEqOfDecidableEq

attribute [local instance] instModuleCrossedCup

variable {I : Type u} [Fintype I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [NeZero D] [Fact (IsParameterPolynomials C Q)]
  {w : List I} {m : ℕ} {lam : Fin (m + 2 + 2) → I → ℕ} {τ : Equiv.Perm (Fin (m + 2 + 2))}
  {ν ν' : Multiset I} {μr g g₂ : I →₀ ℕ}

omit [Fintype I] [NeZero D] in
/-- A diagram with a value in what is killed in the box, on rows with the same ends. -/
theorem exists_boxBlockClass_mem_of_labels {a b a' b' : I → ℕ} (ha : a = a') (hb : b = b')
    (hQ : IsParameterPolynomials C Q) {g : I →₀ ℕ}
    (hg : Finsupp.toMultiset g = content C w a) (hg' : Finsupp.toMultiset g = content C w a')
    {A : Type*} [Ring A] [Algebra k A] (ψ : RedAlgebra hQ.toOther ![a, b] g →ₐ[k] A)
    (ψ' : RedAlgebra hQ.toOther ![a', b'] g →ₐ[k] A)
    (he : ∀ s, ψ (Canon.KLR.e _ s) = ψ' (Canon.KLR.e _ s))
    (hx : ∀ p, ψ (Canon.KLR.x _ _ p) = ψ' (Canon.KLR.x _ _ p))
    (ht : ∀ p, ψ (Canon.KLR.tau _ _ p) = ψ' (Canon.KLR.tau _ _ p))
    {x : RedAlgebra hQ.toOther ![a, b] g}
    (h : ((TensorProductAlgebra.otherEquiv hQ ![a, b] hg).symm
          (Canon.TensorProductAlgebra.ofStendhal _ _ _ (cornerValue hQ.toOther ![a, b] g x))) ∈
      Submodule.span (Block C Q w a b) (killed C Q D w a b : Set (Block C Q w a b))) :
    ∃ x' : RedAlgebra hQ.toOther ![a', b'] g, ψ x = ψ' x' ∧
      ((TensorProductAlgebra.otherEquiv hQ ![a', b'] hg').symm
          (Canon.TensorProductAlgebra.ofStendhal _ _ _ (cornerValue hQ.toOther ![a', b'] g x'))) ∈
        Submodule.span (Block C Q w a' b')
          (killed C Q D w a' b' : Set (Block C Q w a' b')) := by
  subst ha hb
  exact ⟨x, DFunLike.congr_fun (Canon.KLR.algHom_ext he hx ht) x, h⟩

omit [Fintype I] [NeZero D] in
/-- What is killed in the box, read on the block. -/
theorem mem_span_killed_of_eq {a b : I → ℕ} {u : Block C Q w a b} {c : (Block C Q w a b)ᵐᵒᵖ}
    (hc : c ∈ boxRightKilled C Q D w a b)
    (hu : u = TensorProductAlgebra.flip Q ![a, b] c.unop) :
    u ∈ Submodule.span (Block C Q w a b) (killed C Q D w a b : Set (Block C Q w a b)) := by
  subst hu
  exact hc

omit [Fintype I] [NeZero D] in
/-- A killed value of the box below, reflected onto the right factor, kills the generator. -/
theorem prodTmul_flip_boxBelow_smul_eq_zero {l : ℕ} {L : Fin (l + 2) → I → ℕ} {ν : Multiset I}
    {m' : ℕ} {L' : Fin m' → I → ℕ} {μ' : Multiset I}
    (X : GradedBimodule (grading C Q D L (ν + capContent C w L (0 : Fin (l + 1))))
      (grading C Q D L' μ') ℤ)
    {v u : Block C Q w (L (0 : Fin (l + 1)).castSucc) (L (0 : Fin (l + 1)).succ)} (hvu : v = u)
    (hv : u ∈ Submodule.span
      (Block C Q w (L (0 : Fin (l + 1)).castSucc) (L (0 : Fin (l + 1)).succ))
      (killed C Q D w (L (0 : Fin (l + 1)).castSucc) (L (0 : Fin (l + 1)).succ) :
        Set (Block C Q w (L (0 : Fin (l + 1)).castSucc) (L (0 : Fin (l + 1)).succ))))
    (y : X.carrier) :
    prodTmul (cupBimodule C Q D w L (0 : Fin (l + 1)) ν) X (frontClass C Q D w L ν 1)
      (TensorProductAlgebra.flip Q L (boxBelow C Q w L ν v) • y) = 0 := by
  subst hvu
  rw [flip_boxBelow]
  refine (tmulHom_smul _ _ _).symm.trans ?_
  rw [op_smul_frontClass_one, ← mul_one (boxBelow C Q w L _ _)]
  refine (congrArg (fun z => prodTmul (cupBimodule C Q D w L (0 : Fin (l + 1)) ν) X z y)
    (frontClass_boxBelow_mul_eq_zero (b := op (TensorProductAlgebra.flip Q _ v)) ?_ 1)).trans
      (DFunLike.congr_fun (map_zero (prodTmul _ X)) _)
  change TensorProductAlgebra.flip Q ![L (0 : Fin (l + 1)).castSucc, L (0 : Fin (l + 1)).succ]
      (TensorProductAlgebra.flip Q ![L (0 : Fin (l + 1)).castSucc, L (0 : Fin (l + 1)).succ] v) ∈
    Submodule.span (Block C Q w (L (0 : Fin (l + 1)).castSucc) (L (0 : Fin (l + 1)).succ))
      (killed C Q D w (L (0 : Fin (l + 1)).castSucc) (L (0 : Fin (l + 1)).succ) :
        Set (Block C Q w (L (0 : Fin (l + 1)).castSucc) (L (0 : Fin (l + 1)).succ)))
  rw [TensorProductAlgebra.flip_flip]
  exact hv

omit [Fintype I] [NeZero D] in
/-- The same for the boxes at the first places of two rows. -/
theorem exists_boxBlockClass_mem_of_rows {l l' : ℕ} {L : Fin (l + 2) → I → ℕ}
    {L' : Fin (l' + 2) → I → ℕ}
    (h₀ : L (0 : Fin (l + 1)).castSucc = L' (0 : Fin (l' + 1)).castSucc)
    (h₁ : L (0 : Fin (l + 1)).succ = L' (0 : Fin (l' + 1)).succ)
    (hQ : IsParameterPolynomials C Q) {g : I →₀ ℕ}
    (hg : Finsupp.toMultiset g = capContent C w L (0 : Fin (l + 1)))
    (hg' : Finsupp.toMultiset g = capContent C w L' (0 : Fin (l' + 1)))
    {A : Type*} [Ring A] [Algebra k A]
    (ψ : RedAlgebra hQ.toOther (boxLabels L (0 : Fin (l + 1))) g →ₐ[k] A)
    (ψ' : RedAlgebra hQ.toOther (boxLabels L' (0 : Fin (l' + 1))) g →ₐ[k] A)
    (he : ∀ s, ψ (Canon.KLR.e _ s) = ψ' (Canon.KLR.e _ s))
    (hx : ∀ p, ψ (Canon.KLR.x _ _ p) = ψ' (Canon.KLR.x _ _ p))
    (ht : ∀ p, ψ (Canon.KLR.tau _ _ p) = ψ' (Canon.KLR.tau _ _ p))
    {x : RedAlgebra hQ.toOther (boxLabels L (0 : Fin (l + 1))) g}
    (h : boxBlockClass C Q w L hg hQ x ∈
      Submodule.span (Block C Q w (L (0 : Fin (l + 1)).castSucc) (L (0 : Fin (l + 1)).succ))
        (killed C Q D w (L (0 : Fin (l + 1)).castSucc) (L (0 : Fin (l + 1)).succ) :
          Set (Block C Q w (L (0 : Fin (l + 1)).castSucc) (L (0 : Fin (l + 1)).succ)))) :
    ∃ x', ψ x = ψ' x' ∧ boxBlockClass C Q w L' hg' hQ x' ∈
      Submodule.span (Block C Q w (L' (0 : Fin (l' + 1)).castSucc) (L' (0 : Fin (l' + 1)).succ))
        (killed C Q D w (L' (0 : Fin (l' + 1)).castSucc) (L' (0 : Fin (l' + 1)).succ) :
          Set (Block C Q w (L' (0 : Fin (l' + 1)).castSucc) (L' (0 : Fin (l' + 1)).succ))) :=
  exists_boxBlockClass_mem_of_labels h₀ h₁ hQ hg hg' ψ ψ' he hx ht h

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- The units of the box have the class one. -/
theorem boxBlockClass_redUnit {l : ℕ} {L : Fin (l + 2) → I → ℕ} {g : I →₀ ℕ}
    (hg : Finsupp.toMultiset g = capContent C w L (0 : Fin (l + 1)))
    (hQ : IsParameterPolynomials C Q) :
    boxBlockClass C Q w L hg hQ (redUnit hQ.toOther _ g) = 1 := by
  show (TensorProductAlgebra.otherEquiv hQ _ hg).symm (Canon.TensorProductAlgebra.ofStendhal _ _ _
    (cornerValue _ _ _ _)) = _
  rw [cornerValue_redUnit, map_one, map_one]

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- The reflection commutes with renaming equal rows. -/
theorem flip_relabelEquiv {l : ℕ} {a b : Fin l → I → ℕ} (e : a = b) {μ : Multiset I}
    (x : TensorProductAlgebra Q a μ) :
    TensorProductAlgebra.flip Q b (relabelEquiv Q e rfl x) =
      relabelEquiv Q e rfl (TensorProductAlgebra.flip Q a x) := by
  subst e
  rfl

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- The reflection fixes one. -/
theorem tensorFlip_one {l : ℕ} {a : Fin l → I → ℕ} {μ : Multiset I} :
    TensorProductAlgebra.flip Q a (1 : TensorProductAlgebra Q a μ) = 1 := by
  rw [TensorProductAlgebra.flip_apply, map_one, unop_one]

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] [NeZero D] in
/-- A diagram beside the box of a row read inside a longer row. -/
theorem belowValue_eq_topValue {l : ℕ} {L : Fin (l + 2 + 2) → I → ℕ} {μ₀ g₀ : I →₀ ℕ}
    {μ₁ : Multiset I}
    (hμ₁ : Finsupp.toMultiset μ₀ = μ₁)
    (hg₀ : Finsupp.toMultiset g₀ =
      capContent C w (L ∘ gapSkip (0 : Fin (l + 2 + 1))) (0 : Fin (l + 1)))
    (hν₀ : Finsupp.toMultiset (μ₀ + g₀) =
      μ₁ + capContent C w (L ∘ gapSkip (0 : Fin (l + 2 + 1))) (0 : Fin (l + 1)))
    (hQ : IsParameterPolynomials C Q)
    (x : RedAlgebra hQ.toOther (L ∘ gapSkip (0 : Fin (l + 2 + 1))) (μ₀ + g₀)) :
    belowValue C Q w (L ∘ gapSkip (0 : Fin (l + 2 + 1))) hμ₁ hg₀ hQ x = topValue Q L hν₀ hQ x :=
  rfl

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] [NeZero D] in
/-- The same for what is beside the box. -/
theorem restBelow_eq_topValue {l : ℕ} {L : Fin (l + 2 + 2) → I → ℕ} {μ₀ g₀ : I →₀ ℕ}
    {μ₁ : Multiset I}
    (hμ₁ : Finsupp.toMultiset μ₀ = μ₁)
    (hg₀ : Finsupp.toMultiset g₀ =
      capContent C w (L ∘ gapSkip (0 : Fin (l + 2 + 1))) (0 : Fin (l + 1)))
    (hν₀ : Finsupp.toMultiset (μ₀ + g₀) =
      μ₁ + capContent C w (L ∘ gapSkip (0 : Fin (l + 2 + 1))) (0 : Fin (l + 1)))
    (hQ : IsParameterPolynomials C Q)
    (b : RedAlgebra hQ.toOther
      ((L ∘ gapSkip (0 : Fin (l + 2 + 1))) ∘ gapSkip (0 : Fin (l + 1))) μ₀) :
    restBelow C Q w (L ∘ gapSkip (0 : Fin (l + 2 + 1))) hμ₁ hg₀ hQ b =
      topValue Q L hν₀ hQ (boxJoin 0 (L ∘ gapSkip (0 : Fin (l + 2 + 1))) hQ.toOther μ₀ g₀
        (redUnit hQ.toOther _ g₀ ⊗ₜ
          (redUnit hQ.toOther _ μ₀ * b * redUnit hQ.toOther _ μ₀))) :=
  belowValue_eq_topValue hμ₁ hg₀ hν₀ hQ _

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] [NeZero D] in
/-- One is a unit of the algebra of diagrams, read with its own product. -/
theorem klr_mul_one {J : Type u} {E : Canon.CartanDatum J} {P : Canon.KLRParameters E k}
    {κ : J →₀ ℕ} (x : Canon.KLR.KLRAlgebra P κ) : x * 1 = x :=
  mul_one x

omit [Fintype I] in
/-- Two diagrams below that commute act in either order. -/
theorem op_cast_smul_op_cast_smul {n : ℕ} {ls : Fin n → I → ℕ} {μ₁ μ₂ : Multiset I}
    (h : μ₁ = μ₂) {M : Type*} [AddCommGroup M] [Module (TensorProductAlgebra Q ls μ₂)ᵐᵒᵖ M]
    {x y : TensorProductAlgebra Q ls μ₁} (hxy : y * x = x * y) (z : M) :
    op (h ▸ x : TensorProductAlgebra Q ls μ₂) • op (h ▸ y : TensorProductAlgebra Q ls μ₂) • z =
      op (h ▸ y : TensorProductAlgebra Q ls μ₂) •
        op (h ▸ x : TensorProductAlgebra Q ls μ₂) • z := by
  subst h
  rw [smul_smul, ← op_mul, hxy, op_mul, mul_smul]

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- Of two diagrams below, the product acts as the second after the first. -/
theorem op_cast_smul_op_cast_smul_eq_mul {n : ℕ} {ls : Fin n → I → ℕ} {μ₁ μ₂ : Multiset I}
    (h : μ₁ = μ₂) {M : Type*} [AddCommGroup M] [Module (TensorProductAlgebra Q ls μ₂)ᵐᵒᵖ M]
    (x y : TensorProductAlgebra Q ls μ₁) (z : M) :
    op (h ▸ x : TensorProductAlgebra Q ls μ₂) • op (h ▸ y : TensorProductAlgebra Q ls μ₂) • z =
      op (h ▸ (y * x) : TensorProductAlgebra Q ls μ₂) • z := by
  subst h
  rw [smul_smul, ← op_mul]

variable (hQ : IsParameterPolynomials C Q)
  (hν : Finsupp.toMultiset (μr + g₂) = ν)
  (hg : Finsupp.toMultiset g = capContent C w lam (0 : Fin (m + 2 + 1)))
  (hτb : τ⁻¹ 0 = (pairPlace m).castSucc) (hτb' : τ⁻¹ 1 = (pairPlace m).succ)
  (hτr : ∀ c, τ⁻¹ (gapSkip (0 : Fin (m + 2 + 1)) c) = gapSkip (pairPlace m) c)

omit [Fintype I] [NeZero D] [Fact (IsParameterPolynomials C Q)] in
/-- The units of the two parts are fixed by the units of both. -/
theorem redUnit_mul_boxJoin_units_mul_redUnit {L : Fin (m + 2) → I → ℕ} :
    redUnit hQ.toOther L (μr + g) *
        boxJoin 0 L hQ.toOther μr g (redUnit hQ.toOther _ g ⊗ₜ redUnit hQ.toOther _ μr) *
        redUnit hQ.toOther L (μr + g) =
      boxJoin 0 L hQ.toOther μr g (redUnit hQ.toOther _ g ⊗ₜ redUnit hQ.toOther _ μr) :=
  redUnit_mul_boxJoin_mul_redUnit hQ.toOther
    (by rw [(Canon.Stendhal.isIdempotentElem_redUnit _ _ g).eq,
      (Canon.Stendhal.isIdempotentElem_redUnit _ _ g).eq])
    (by rw [(Canon.Stendhal.isIdempotentElem_redUnit _ _ μr).eq,
      (Canon.Stendhal.isIdempotentElem_redUnit _ _ μr).eq])

omit [Fintype I] [NeZero D] [Fact (IsParameterPolynomials C Q)] in
/-- Units of the two parts multiply as units. -/
theorem boxJoin_units_mul_self {L : Fin (m + 2) → I → ℕ} :
    boxJoin 0 L hQ.toOther μr g (redUnit hQ.toOther _ g ⊗ₜ redUnit hQ.toOther _ μr) *
        boxJoin 0 L hQ.toOther μr g (redUnit hQ.toOther _ g ⊗ₜ redUnit hQ.toOther _ μr) =
      boxJoin 0 L hQ.toOther μr g (redUnit hQ.toOther _ g ⊗ₜ redUnit hQ.toOther _ μr) := by
  rw [← boxJoin_mul_tmul, (Canon.Stendhal.isIdempotentElem_redUnit _ _ g).eq,
    (Canon.Stendhal.isIdempotentElem_redUnit _ _ μr).eq]

omit [Fintype I] [NeZero D] [Fact (IsParameterPolynomials C Q)] in
/-- The diagrams of a row without the second pair in the colours of the longer row, computed. -/
theorem leftColours_apply {L : Fin (m + 2) → I → ℕ}
    (hL : ∀ c, redValue L c = redValue lam (restColour (pairPlace m) c))
    (x : RedAlgebra hQ.toOther L (μr + g)) :
    leftColours hQ.toOther μr g hL x = Canon.KLR.weightCast _ (pairsRest_left μr g).symm
      (embedIso hQ.toOther (μr + g) hL x) := rfl

section Values

/-! A value `F c d` for a diagram `c` beside the second pair and `d` of that pair, with the rules of
`c` carried past the box of the cup next to `d`. -/

variable (hν' : Finsupp.toMultiset (μr + g) = ν')
  (hg₂ : Finsupp.toMultiset g₂ = capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)))
  (hN : ν' + capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)) =
    ν + capContent C w lam (0 : Fin (m + 2 + 1)))
  {M : Type*} [AddCommGroup M]
  [Module (TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹)
    (ν + capContent C w lam (0 : Fin (m + 2 + 1))))ᵐᵒᵖ M]
  {F : RedAlgebra hQ.toOther ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (μr + g) →
    Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
      (embedContent (boxColour (pairPlace m)) g₂ 2) → M}
  (hrule : ∀ {c}, redUnit hQ.toOther _ (μr + g) * c * redUnit hQ.toOther _ (μr + g) = c →
    ∀ {d}, d * frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb' = d →
      op (hN ▸ restBelow C Q w (lam ∘ ⇑τ⁻¹) hν' hg₂ hQ c :
          TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹) (ν + capContent C w lam (0 : Fin (m + 2 + 1)))) •
        F (redUnit hQ.toOther _ (μr + g)) d = F c d)

include hν' hg₂ hN hτb hτb' hrule in
omit [Fintype I] [NeZero D] [Fact (IsParameterPolynomials C Q)] in
/-- **A diagram beside the box below multiplies the one carried past.** -/
theorem op_restBelow_smul_of_rule
    {b r : RedAlgebra hQ.toOther ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (μr + g)}
    (hb : redUnit hQ.toOther _ (μr + g) * b * redUnit hQ.toOther _ (μr + g) = b)
    (hr : redUnit hQ.toOther _ (μr + g) * r * redUnit hQ.toOther _ (μr + g) = r)
    {d : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
      (embedContent (boxColour (pairPlace m)) g₂ 2)}
    (hd : d * frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb' = d) :
    op (hN ▸ restBelow C Q w (lam ∘ ⇑τ⁻¹) hν' hg₂ hQ b :
        TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹) (ν + capContent C w lam (0 : Fin (m + 2 + 1)))) •
      F r d = F (r * b) d := by
  have hU := (Canon.Stendhal.isIdempotentElem_redUnit hQ.toOther
    ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (μr + g)).eq
  have hrU : r * redUnit hQ.toOther _ (μr + g) = r := by
    conv_lhs => rw [← hr, mul_assoc, hU]
    exact hr
  have hrb : redUnit hQ.toOther _ (μr + g) * (r * b) * redUnit hQ.toOther _ (μr + g) = r * b := by
    have hUr : redUnit hQ.toOther _ (μr + g) * r = r := by
      conv_lhs => rw [← hr, ← mul_assoc, ← mul_assoc, hU]
      exact hr
    have hbU : b * redUnit hQ.toOther _ (μr + g) = b := by
      conv_lhs => rw [← hb, mul_assoc, hU]
      exact hb
    rw [← mul_assoc, hUr, mul_assoc, hbU]
  rw [← hrule hr hd, op_cast_smul_op_cast_smul_eq_mul hN, ← restBelow_mul hν' hg₂ hQ, hrU,
    hrule hrb hd]

include hν' hg₂ hN hτb hτb' hrule in
omit [Fintype I] [NeZero D] in
/-- **The box of the cup below gives a diagram of the pair.** -/
theorem op_boxBelow_smul_of_rule
    {d : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
      (embedContent (boxColour (pairPlace m)) g₂ 2)}
    (hd : frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb' * d *
      frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb' = d)
    (hbox : op (hN ▸ boxBelow C Q w (lam ∘ ⇑τ⁻¹) ν'
          (frontPairValue C Q w lam (pairPlace m) τ hQ hg₂ hτb hτb' d) :
        TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹) (ν + capContent C w lam (0 : Fin (m + 2 + 1)))) •
      F (redUnit hQ.toOther _ (μr + g)) (frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb') =
        F (redUnit hQ.toOther _ (μr + g)) d) :
    op (hN ▸ boxBelow C Q w (lam ∘ ⇑τ⁻¹) ν'
          (frontPairValue C Q w lam (pairPlace m) τ hQ hg₂ hτb hτb' d) :
        TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹) (ν + capContent C w lam (0 : Fin (m + 2 + 1)))) •
      F (boxJoin 0 ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) hQ.toOther μr g
          (redUnit hQ.toOther _ g ⊗ₜ redUnit hQ.toOther _ μr))
        (frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb') =
    F (boxJoin 0 ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) hQ.toOther μr g
        (redUnit hQ.toOther _ g ⊗ₜ redUnit hQ.toOther _ μr)) d := by
  have hdu : d * frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb' = d := by
    conv_lhs => rw [← hd, mul_assoc, frontPairUnit_mul_self]
    exact hd
  obtain ⟨x, -, hxv⟩ := exists_boxBlockClass_eq (L := lam ∘ ⇑τ⁻¹) hg₂ hQ
    (frontPairValue C Q w lam (pairPlace m) τ hQ hg₂ hτb hτb' d)
  rw [← hrule (redUnit_mul_boxJoin_units_mul_redUnit hQ) (frontPairUnit_mul_self hQ hτb hτb'),
    op_cast_smul_op_cast_smul hN, hbox, hrule (redUnit_mul_boxJoin_units_mul_redUnit hQ) hdu]
  rw [← hxv, boxBelow_boxBlockClass hν' hg₂ hQ]
  exact restBelow_mul_boxJoin hν' hg₂ hQ _ x

include hν' hg₂ hN hτb hτb' hrule in
omit [Fintype I] [NeZero D] [Fact (IsParameterPolynomials C Q)] in
/-- **The algebra above the cup acts past the exchange.** -/
theorem topValue_smul_of_rule
    [Module (TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) ν) M]
    [SMulCommClass (TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) ν)
      (TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹) (ν + capContent C w lam (0 : Fin (m + 2 + 1))))ᵐᵒᵖ M]
    {a : RedAlgebra hQ.toOther (boxLabels (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)))
      g₂} (ha : redUnit hQ.toOther _ g₂ * a * redUnit hQ.toOther _ g₂ = a)
    {y₀ : RedAlgebra hQ.toOther
      (((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) ∘ gapSkip (0 : Fin (m + 1))) μr}
    (hy₀ : redUnit hQ.toOther _ μr * y₀ * redUnit hQ.toOther _ μr = y₀)
    (t : TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) ν)
    (htop : t • F (redUnit hQ.toOther _ (μr + g))
        (frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb') =
      F (boxJoin 0 ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) hQ.toOther μr g
          (redUnit hQ.toOther _ g ⊗ₜ y₀))
        (embedIso hQ.toOther g₂ (redValue_restPair (j := pairPlace m) rfl rfl) a)) :
    t • F (boxJoin 0 ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) hQ.toOther μr g
          (redUnit hQ.toOther _ g ⊗ₜ redUnit hQ.toOther _ μr))
        (frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb') =
      F (boxJoin 0 ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) hQ.toOther μr g
          (redUnit hQ.toOther _ g ⊗ₜ y₀))
        (embedIso hQ.toOther g₂ (redValue_restPair (j := pairPlace m) rfl rfl) a) := by
  have hug := (Canon.Stendhal.isIdempotentElem_redUnit hQ.toOther
    (boxLabels ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1))) g).eq
  have hur := (Canon.Stendhal.isIdempotentElem_redUnit hQ.toOther
    (((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) ∘ gapSkip (0 : Fin (m + 1))) μr).eq
  have hd : embedIso hQ.toOther g₂ (redValue_restPair (j := pairPlace m) rfl rfl) a *
      frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb' =
        embedIso hQ.toOther g₂ (redValue_restPair (j := pairPlace m) rfl rfl) a := by
    rw [show frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb' =
      embedIso hQ.toOther g₂ (redValue_restPair (j := pairPlace m) rfl rfl)
        (redUnit hQ.toOther _ g₂) from embedIso_redUnit_congr hQ.toOther _ _, ← map_mul]
    refine congrArg _ ?_
    conv_lhs => rw [← ha, mul_assoc, (Canon.Stendhal.isIdempotentElem_redUnit _ _ g₂).eq]
    exact ha
  rw [← hrule (redUnit_mul_boxJoin_units_mul_redUnit hQ) (frontPairUnit_mul_self hQ hτb hτb'),
    smul_comm, htop, op_restBelow_smul_of_rule hQ hτb hτb' hν' hg₂ hN hrule
      (redUnit_mul_boxJoin_units_mul_redUnit hQ)
      (redUnit_mul_boxJoin_mul_redUnit hQ.toOther (by rw [hug, hug]) hy₀) hd,
    ← boxJoin_mul_tmul, hug]
  refine congrArg (fun x => F (boxJoin 0 _ hQ.toOther μr g (_ ⊗ₜ x)) _) ?_
  conv_lhs => rw [← hy₀, mul_assoc, hur]
  exact hy₀

end Values

section Class

variable (hbox : τ 0 < τ 1) (hrest : StrictMono fun c => τ (gapSkip (0 : Fin (m + 2 + 1)) c))
  (hmod : HasCapModules C Q D w lam 0 ν)

include hν hg hbox hrest hmod in
/-- What the box behind kills is killed past the exchange. -/
theorem exchangeClass_boxJoin_eq_zero
    {hg₀ : Finsupp.toMultiset g =
      capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1))}
    {a : RedAlgebra hQ.toOther
      (boxLabels ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1))) g}
    (ha : a ∈ boxKilledColours hQ.toOther ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) 0 g
      (boxSubmodule C Q D w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) hg₀ hQ))
    (y : RedAlgebra hQ.toOther
      (((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) ∘ gapSkip (0 : Fin (m + 1))) μr)
    (d : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
      (embedContent (boxColour (pairPlace m)) g₂ 2)) :
    frontPairClass (D := D) (τ := τ) hν hg hQ (pairsRest_right μr g₂)
        (exchangeTail (extParams hQ.toOther lam) _ _ _
            (leftColours hQ.toOther μr g (redValue_frontRest hτr)
              (boxJoin 0 ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) hQ.toOther μr g (a ⊗ₜ y))) *
          frontLift (extParams hQ.toOther lam) _ _ _ d) = 0 := by
  have hlab : ∀ c, redValue (boxLabels ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
      (0 : Fin (m + 1))) c = redValue (boxLabels lam (0 : Fin (m + 2 + 1))) c := fun c => by
    rw [redValue_boxColour_zero (redValue_frontRest hτr), redValue_boxColour]
  obtain ⟨x, hx, hxe⟩ := exists_mem_boxKilledColours_of_rows (D := D) hQ (hlab 0) (hlab 1) hg₀ hg
    (embedIso hQ.toOther g (redValue_boxColour_zero (redValue_frontRest hτr))).toAlgHom
    (embedIso hQ.toOther g (redValue_boxColour (0 : Fin (m + 2 + 1)) lam)).toAlgHom
    (fun s => by
      exact (embedIso_e hQ.toOther g (redValue_boxColour_zero (redValue_frontRest hτr)) s).trans
        (embedIso_e hQ.toOther g (redValue_boxColour (0 : Fin (m + 2 + 1)) lam) s).symm)
    (fun p => by
      exact (embedIso_x hQ.toOther g (redValue_boxColour_zero (redValue_frontRest hτr)) p).trans
        (embedIso_x hQ.toOther g (redValue_boxColour (0 : Fin (m + 2 + 1)) lam) p).symm)
    (fun p => by
      exact (embedIso_tau hQ.toOther g
        (redValue_boxColour_zero (redValue_frontRest hτr)) p).trans
        (embedIso_tau hQ.toOther g (redValue_boxColour (0 : Fin (m + 2 + 1)) lam) p).symm) ha
  have hxe' : embedIso hQ.toOther g (redValue_boxColour (0 : Fin (m + 2 + 1)) lam) x =
      embedIso hQ.toOther g (redValue_boxColour_zero (redValue_frontRest hτr)) a := hxe.symm
  refine (congrArg (fun t => frontPairClass (D := D) (τ := τ) hν hg hQ (pairsRest_right μr g₂)
    (exchangeTail (extParams hQ.toOther lam) _ _ _ t *
      frontLift (extParams hQ.toOther lam) _ _ _ d))
    ((leftColours_boxJoin hQ.toOther (redValue_frontRest hτr) a y).trans
      (klr_mul_one _).symm)).trans ?_
  exact frontPairClass_exchangeTail_eq_zero hν hg hQ (pairsRest_right μr g₂) hmod hbox hrest le_rfl
    ⟨x, hx, hxe'⟩ _ _ _

end Class

section Hom

variable {μ : Multiset I} (hμ : Finsupp.toMultiset μr = μ)
  (hν₂ : Finsupp.toMultiset (μr + g₂) =
    μ + capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)))
  (hg₂ : Finsupp.toMultiset g₂ = capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)))
  (hN : μ + capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)) +
      capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)) =
    μ + capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)) +
      capContent C w lam (0 : Fin (m + 2 + 1)))
  (hbox : τ 0 < τ 1) (hrest : StrictMono fun c => τ (gapSkip (0 : Fin (m + 2 + 1)) c))

include hμ hν₂ hg₂ hN hτb hτb' hτr hg in
set_option maxHeartbeats 2400000 in -- the four rules read in one large context
/-- A map out of the product of the cap and the cup from values with the rules of the exchange. -/
theorem exists_exchangeHom_of_values
    (hmod₀ : HasCapModules C Q D w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) 0 μ)
    (hmod₂ : HasCapModules C Q D w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) 0 μ)
    (e : (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) ∘ gapSkip (0 : Fin (m + 1)) =
      ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) ∘ gapSkip (0 : Fin (m + 1)))
    {H : GradedBimodule
      (grading C Q D (((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) ∘ gapSkip (0 : Fin (m + 1))) μ)
      (grading C Q D (lam ∘ gapSkip (0 : Fin (m + 2 + 1)))
        (μ + capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)))) ℤ}
    (φ : H.carrier ≃+
      (cupBimodule C Q D w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)) μ).carrier)
    (hφl : ∀ (t : TensorProductAlgebra Q
        (((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) ∘ gapSkip (0 : Fin (m + 1))) μ) x,
      φ (t • x) = relabelEquiv Q e.symm rfl t • φ x)
    (hφr : ∀ (c : TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (m + 2 + 1)))
        (μ + capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)))) x,
      φ (op c • x) = op c • φ x)
    (hφdeg : ∀ (z : ℤ) x, x ∈ H.deg z ↔ φ x ∈
      (cupBimodule C Q D w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)) μ).deg z)
    {X : GradedBimodule
      (grading C Q D (lam ∘ ⇑τ⁻¹)
        (μ + capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)) +
          capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1))))
      (grading C Q D (lam ∘ gapSkip (0 : Fin (m + 2 + 1)))
        (μ + capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)))) ℤ}
    (ρ : (crossedCup C Q D w lam
      (μ + capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1))) τ).carrier ≃+
        X.carrier)
    (hρl : ∀ (a : TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (m + 2 + 1)))
        (μ + capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)))) z,
      ρ (a • z) = op (TensorProductAlgebra.flip Q _ a) • ρ z)
    (hρr : ∀ (c : TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹)
        (μ + capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)) +
          capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)))) z,
      ρ (op (hN ▸ c : TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹)
        (μ + capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)) +
          capContent C w lam (0 : Fin (m + 2 + 1)))) • z) =
        TensorProductAlgebra.flip Q _ c • ρ z)
    (hν' : Finsupp.toMultiset (μr + g) =
      μ + capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)))
    {F : RedAlgebra hQ.toOther ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (μr + g) →
      Canon.KLR.KLRAlgebra (extParams hQ.toOther lam)
      (embedContent (boxColour (pairPlace m)) g₂ 2) →
      (crossedCup C Q D w lam
        (μ + capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1))) τ).carrier}
    (hrule : ∀ {c}, redUnit hQ.toOther _ (μr + g) * c * redUnit hQ.toOther _ (μr + g) = c →
      ∀ {d}, d * frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb' = d →
        op (hN ▸ restBelow C Q w (lam ∘ ⇑τ⁻¹) hν' hg₂ hQ c : TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹)
          (μ + capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)) +
            capContent C w lam (0 : Fin (m + 2 + 1)))) •
          F (redUnit hQ.toOther _ (μr + g)) d = F c d)
    (hpairU : ∀ d, frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb' * d *
        frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb' = d →
      op (hN ▸ boxBelow C Q w (lam ∘ ⇑τ⁻¹)
        (μ + capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)))
        (frontPairValue C Q w lam (pairPlace m) τ hQ hg₂ hτb hτb' d) :
          TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹)
            (μ + capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)) +
              capContent C w lam (0 : Fin (m + 2 + 1)))) •
        F (redUnit hQ.toOther _ (μr + g)) (frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb') =
          F (redUnit hQ.toOther _ (μr + g)) d)
    (htopU : ∀ {a : RedAlgebra hQ.toOther
        (boxLabels (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1))) g₂},
      redUnit hQ.toOther _ g₂ * a * redUnit hQ.toOther _ g₂ = a →
      ∀ {y₂ : RedAlgebra hQ.toOther
        ((lam ∘ gapSkip (0 : Fin (m + 2 + 1))) ∘ gapSkip (0 : Fin (m + 1))) μr},
      redUnit hQ.toOther _ μr * y₂ * redUnit hQ.toOther _ μr = y₂ →
      ∀ {y₀ : RedAlgebra hQ.toOther
        (((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) ∘ gapSkip (0 : Fin (m + 1))) μr},
      redUnit hQ.toOther _ μr * y₀ * redUnit hQ.toOther _ μr = y₀ →
      ∀ (hT : ∀ c, redValue ((lam ∘ gapSkip (0 : Fin (m + 2 + 1))) ∘ gapSkip (0 : Fin (m + 1))) c =
        redValue lam (tailColour m c)),
      tailColours hQ.toOther lam μr _ hT y₂ =
        tailColours hQ.toOther lam μr _ (redValue_tailColour (redValue_frontRest hτr)) y₀ →
      topValue Q lam hν₂ hQ (boxJoin 0 (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) hQ.toOther μr g₂
          (a ⊗ₜ y₂)) • F (redUnit hQ.toOther _ (μr + g))
            (frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb') =
        F (boxJoin 0 ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) hQ.toOther μr g
            (redUnit hQ.toOther _ g ⊗ₜ y₀))
          (embedIso hQ.toOther g₂ (redValue_restPair (j := pairPlace m) rfl rfl) a))
    (hkilled : ∀ (hg₀ : Finsupp.toMultiset g =
        capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)))
      {a : RedAlgebra hQ.toOther
        (boxLabels ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1))) g},
      a ∈ boxKilledColours hQ.toOther ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) 0 g
        (boxSubmodule C Q D w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) hg₀ hQ) →
      ∀ (y : RedAlgebra hQ.toOther
        (((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) ∘ gapSkip (0 : Fin (m + 1))) μr) d,
      F (boxJoin 0 ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) hQ.toOther μr g (a ⊗ₜ y)) d = 0)
    (hgen : ρ (F (boxJoin 0 ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) hQ.toOther μr g
          (redUnit hQ.toOther _ g ⊗ₜ redUnit hQ.toOther _ μr))
        (frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb')) ∈
      X.deg (-(D * boxShift C w (lam 0) : ℤ))) :
    ∃ f : prodBimodule
        (capBimodule C Q D w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)) μ) H ⟶
        prodBimodule (cupBimodule C Q D w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1))
          (μ + capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)))) X,
      ∀ (a : TensorProductAlgebra Q ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
          (μ + capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1))))
        (c : TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (m + 2 + 1)))
          (μ + capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)))),
        f.1 (prodTmul (capBimodule C Q D w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
            (0 : Fin (m + 1)) μ) H
            (a • capFrontClass C Q D w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) μ 1)
            (op c • φ.symm
              (frontClass C Q D w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) μ 1))) =
          a • op c • prodTmul (cupBimodule C Q D w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1))
              (μ + capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1))))
            X (frontClass C Q D w (lam ∘ ⇑τ⁻¹) _ 1)
            (ρ (F (boxJoin 0 ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) hQ.toOther μr g
                (redUnit hQ.toOther _ g ⊗ₜ redUnit hQ.toOther _ μr))
              (frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb'))) := by
  obtain rfl : μr = Multiset.toFinsupp μ := by rw [← hμ, Finsupp.toMultiset_toFinsupp]
  have hg₀ : Finsupp.toMultiset g =
      capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)) := by
    refine hg.trans (congrArg (content C w) (congrArg lam ((hτr 0).trans ?_).symm))
    exact Fin.ext (by simp [gapSkip_val])
  have hg₂₂ : Finsupp.toMultiset g₂ =
      capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)) := by
    refine hg₂.trans (congrArg (content C w) (congrArg lam (hτb.trans ?_)))
    exact Fin.ext (by simp [gapSkip_val])
  obtain rfl : g = Multiset.toFinsupp
      (capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1))) := by
    rw [← hg₀, Finsupp.toMultiset_toFinsupp]
  obtain rfl : g₂ = Multiset.toFinsupp
      (capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1))) := by
    rw [← hg₂₂, Finsupp.toMultiset_toFinsupp]
  have hbelow : ∀ b, _ → _ := fun b hb =>
    op_restBelow_smul_of_rule hQ hτb hτb' hν' hg₂ hN hrule (b := b) hb
      (redUnit_mul_boxJoin_units_mul_redUnit hQ) (frontPairUnit_mul_self hQ hτb hτb')
  have hpair : ∀ d, _ → _ := fun d hd =>
    op_boxBelow_smul_of_rule hQ hτb hτb' hν' hg₂ hN hrule (d := d) hd (hpairU d hd)
  set gen := F (boxJoin 0 ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) hQ.toOther _ _
      (redUnit hQ.toOther _ _ ⊗ₜ redUnit hQ.toOther _ _))
    (frontPairUnit lam _ (pairPlace m) τ hQ hτb hτb')
  let GR := cupBimodule C Q D w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1))
    (μ + capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)))
  set p := prodTmul GR X (frontClass C Q D w (lam ∘ ⇑τ⁻¹) _ 1) (ρ gen) with hp
  -- the two actions on the value, read on the exchanged generator
  have hleft : ∀ c : RedAlgebra hQ.toOther ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) _,
      TensorProductAlgebra.flip Q _ (topValue Q (lam ∘ ⇑τ⁻¹) hν' hQ c) • p =
        prodTmul GR X (frontClass C Q D w (lam ∘ ⇑τ⁻¹) _ 1)
          (ρ (op (hN ▸ restBelow C Q w (lam ∘ ⇑τ⁻¹) hν' hg₂ hQ c : TensorProductAlgebra Q
            (lam ∘ ⇑τ⁻¹) (μ + capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1)))
              (0 : Fin (m + 1)) + capContent C w lam (0 : Fin (m + 2 + 1)))) • gen)) := fun c =>
    (flip_topValue_smul_prodTmul_frontClass X hν' hg₂ hQ c (ρ gen)).trans
      (congrArg (prodTmul GR X _) (hρr _ gen).symm)
  have hright : ∀ t : TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) _,
      op t • p = prodTmul GR X (frontClass C Q D w (lam ∘ ⇑τ⁻¹) _ 1)
        (ρ (TensorProductAlgebra.flip Q _ t • gen)) := fun t => by
    rw [hρl, TensorProductAlgebra.flip_flip]
    show rightAct (op t) (prodTmul GR X _ _) = _
    exact rightAct_tmul _ _ _
  have hug := (Canon.Stendhal.isIdempotentElem_redUnit hQ.toOther
    (boxLabels ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)))
    (Multiset.toFinsupp (capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
      (0 : Fin (m + 1))))).eq
  have hur := (Canon.Stendhal.isIdempotentElem_redUnit hQ.toOther
    (((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) ∘ gapSkip (0 : Fin (m + 1)))
    (Multiset.toFinsupp μ)).eq
  have hug₂ := (Canon.Stendhal.isIdempotentElem_redUnit hQ.toOther
    (boxLabels (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)))
    (Multiset.toFinsupp (capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1)))
      (0 : Fin (m + 1))))).eq
  have hur₂ := (Canon.Stendhal.isIdempotentElem_redUnit hQ.toOther
    ((lam ∘ gapSkip (0 : Fin (m + 2 + 1))) ∘ gapSkip (0 : Fin (m + 1)))
    (Multiset.toFinsupp μ)).eq
  have hT : ∀ c, redValue ((lam ∘ gapSkip (0 : Fin (m + 2 + 1))) ∘ gapSkip (0 : Fin (m + 1))) c =
      redValue lam (tailColour m c) := fun c =>
    (redValue_restColour (0 : Fin (m + 1)) _ c).trans (redValue_restColour 0 lam _)
  have hunit : embedIso hQ.toOther _ (redValue_restPair (j := pairPlace m) rfl rfl)
      (redUnit hQ.toOther (boxLabels (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)))
        (Multiset.toFinsupp (capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1)))
          (0 : Fin (m + 1))))) = frontPairUnit lam _ (pairPlace m) τ hQ hτb hτb' :=
    embedIso_redUnit_congr hQ.toOther _ _
  have hone₂ : boxBelow C Q w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) μ 1 =
      belowValue C Q w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) hμ hg₂₂ hQ (boxJoin 0 _ hQ.toOther _ _
        (redUnit hQ.toOther _ _ ⊗ₜ redUnit hQ.toOther _ _)) := by
    rw [← boxBlockClass_redUnit hg₂₂ hQ, boxBelow_boxBlockClass hμ hg₂₂ hQ, hug₂, hug₂]
  have hone₀ : boxBelow C Q w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) μ 1 =
      belowValue C Q w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) hμ hg₀ hQ
        (boxJoin 0 _ hQ.toOther _ _ (redUnit hQ.toOther _ _ ⊗ₜ redUnit hQ.toOther _ _)) := by
    rw [← boxBlockClass_redUnit hg₀ hQ, boxBelow_boxBlockClass hμ hg₀ hQ, hug, hug]
  have hfix₂ : op (boxBelow C Q w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) μ 1) • p = p := by
    rw [hright, flip_boxBelow, tensorFlip_one, hone₂]
    rw [belowValue_eq_topValue hμ hg₂₂ hν₂ hQ,
      topValue_smul_of_rule hQ hτb hτb' hν' hg₂ hN hrule (by rw [hug₂, hug₂]) (by rw [hur, hur]) _
        (htopU (by rw [hug₂, hug₂]) (by rw [hur₂, hur₂]) (by rw [hur, hur]) hT
          (tailColours_redUnit_congr hQ.toOther hT _)), hunit]
  have hkill₂ : ∀ b ∈ boxRightKilled C Q D w
      ((lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)).castSucc)
      ((lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)).succ),
      op (boxBelow C Q w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) μ (unop b)) • p = 0 := by
    intro b hb
    obtain ⟨x, hx, hxv⟩ := exists_boxBlockClass_eq (L := lam ∘ gapSkip (0 : Fin (m + 2 + 1)))
      hg₂₂ hQ (TensorProductAlgebra.flip Q _ b.unop)
    rw [hright, flip_boxBelow]
    conv_lhs => rw [← hxv, boxBelow_boxBlockClass hμ hg₂₂ hQ, hx]
    obtain ⟨d, hd'⟩ : ∃ d,
        d = embedIso hQ.toOther _ (redValue_restPair (j := pairPlace m) rfl rfl) x := ⟨_, rfl⟩
    rw [belowValue_eq_topValue hμ hg₂₂ hν₂ hQ,
      (topValue_smul_of_rule hQ hτb hτb' hν' hg₂ hN hrule hx (by rw [hur, hur]) _
        (htopU hx (by rw [hur₂, hur₂]) (by rw [hur, hur]) hT
          (tailColours_redUnit_congr hQ.toOther hT _))).trans (congrArg _ hd'.symm)]
    have hd : frontPairUnit lam _ (pairPlace m) τ hQ hτb hτb' * d *
        frontPairUnit lam _ (pairPlace m) τ hQ hτb hτb' = d := by
      rw [← hunit, hd', ← map_mul, ← map_mul, hx]
    have h₀ : (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)).castSucc =
        (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).castSucc :=
      congrArg lam (Eq.symm (hτb.trans (Fin.ext (by simp [gapSkip_val]))))
    have h₁ : (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)).succ =
        (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)).succ :=
      congrArg lam (Eq.symm (hτb'.trans (Fin.ext (by simp [gapSkip_val]))))
    let ψ : RedAlgebra hQ.toOther
        (boxLabels (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)))
        (Multiset.toFinsupp (capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1)))
          (0 : Fin (m + 1)))) →ₐ[k] _ :=
      (embedIso hQ.toOther _ (redValue_restPair (j := pairPlace m) rfl rfl)).toAlgHom
    let ψ' : RedAlgebra hQ.toOther (boxLabels (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)))
        (Multiset.toFinsupp (capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1)))
          (0 : Fin (m + 1)))) →ₐ[k] _ :=
      (embedIso hQ.toOther _ (redValue_frontPair hτb hτb')).toAlgHom
    have he : ∀ s, ψ (Canon.KLR.e _ s) = ψ' (Canon.KLR.e _ s) := fun s => by
      exact (embedIso_e hQ.toOther _ _ s).trans (embedIso_e hQ.toOther _ _ s).symm
    have hX : ∀ q, ψ (Canon.KLR.x _ _ q) = ψ' (Canon.KLR.x _ _ q) := fun q => by
      exact (embedIso_x hQ.toOther _ _ q).trans (embedIso_x hQ.toOther _ _ q).symm
    have hTau : ∀ q, ψ (Canon.KLR.tau _ _ q) = ψ' (Canon.KLR.tau _ _ q) := fun q => by
      exact (embedIso_tau hQ.toOther _ _ q).trans (embedIso_tau hQ.toOther _ _ q).symm
    have hm := mem_span_killed_of_eq (D := D) hb hxv
    have hf := exists_boxBlockClass_mem_of_rows (D := D)
      (L := lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (L' := lam ∘ ⇑τ⁻¹) h₀ h₁ hQ hg₂₂ hg₂
      (A := Canon.KLR.KLRAlgebra (extParams hQ.toOther lam) (embedContent (boxColour (pairPlace m))
        (Multiset.toFinsupp (capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1)))
          (0 : Fin (m + 1)))) 2))
      ψ ψ' he hX hTau (x := x) hm
    obtain ⟨x', hxe, hx'⟩ := hf
    have hv : frontPairValue C Q w lam (pairPlace m) τ hQ hg₂ hτb hτb' d =
        boxBlockClass C Q w (lam ∘ ⇑τ⁻¹) hg₂ hQ x' := by
      refine congrArg (boxBlockClass C Q w (lam ∘ ⇑τ⁻¹) hg₂ hQ) ?_
      rw [hd']
      exact (AlgEquiv.symm_apply_eq _).2 hxe
    have hop := hpair d hd
    have hρ := hρr (boxBelow C Q w (lam ∘ ⇑τ⁻¹)
      (μ + capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)))
      (frontPairValue C Q w lam (pairPlace m) τ hQ hg₂ hτb hτb' d)) gen
    exact (congrArg (prodTmul GR X (frontClass C Q D w (lam ∘ ⇑τ⁻¹)
        (μ + capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1))) 1))
        ((congrArg ρ hop.symm).trans hρ)).trans
      (prodTmul_flip_boxBelow_smul_eq_zero (L := lam ∘ ⇑τ⁻¹)
        (ν := μ + capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)))
        X hv hx' (ρ gen))
  have hB : redUnit hQ.toOther ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) _ *
      boxJoin 0 _ hQ.toOther _ _ (redUnit hQ.toOther _ _ ⊗ₜ redUnit hQ.toOther _ _) *
      redUnit hQ.toOther _ _ = _ :=
    redUnit_mul_boxJoin_mul_redUnit hQ.toOther (by rw [hug, hug]) (by rw [hur, hur])
  refine exists_capCupHom hmod₀ hmod₂ e φ hφl hφr hφdeg (p := p) ?_ ?_ ?_ hfix₂ hkill₂ ?_
  · refine AddSubgroup.subset_closure ⟨-(D * boxShift C w ((lam ∘ ⇑τ⁻¹) 0) : ℤ),
      -(D * boxShift C w (lam 0) : ℤ), _, frontClass_one_mem C Q D w (lam ∘ ⇑τ⁻¹) _, _, hgen, ?_,
      rfl⟩
    have e₀ : ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) 0 = lam 0 :=
      congrArg lam ((hτr 0).trans (Fin.ext (by simp [gapSkip_val])))
    have e₂ : (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) 0 = (lam ∘ ⇑τ⁻¹) 0 :=
      congrArg lam (Eq.symm (hτb.trans (Fin.ext (by simp [gapSkip_val]))))
    rw [e₀, e₂]
    ring
  · rw [← TensorProductAlgebra.flip_flip Q _ (boxBelow C Q w _ μ 1), flip_boxBelow,
      tensorFlip_one, hone₀]
    refine (hleft _).trans (congrArg (fun z => prodTmul GR X _ (ρ z)) ?_)
    rw [hbelow _ hB, boxJoin_units_mul_self]
  · intro b hb
    obtain ⟨x, hx, hxv, hxk⟩ := exists_boxBlockClass_killed (D := D)
      (L := (lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) hg₀ hQ (b := b.unop) hb
    rw [← hxv, boxBelow_boxBlockClass hμ hg₀ hQ, hx]
    refine (hleft _).trans ((congrArg (fun z => prodTmul GR X _ (ρ z)) ?_).trans
      ((congrArg (prodTmul GR X _) (map_zero ρ)).trans (map_zero _)))
    rw [hbelow _ (redUnit_mul_boxJoin_mul_redUnit hQ.toOther (b := redUnit hQ.toOther _ _) hx
        (by rw [hur, hur])), ← boxJoin_mul_tmul, hur,
      show redUnit hQ.toOther _ _ * x = x by rw [← hx, ← mul_assoc, ← mul_assoc, hug]]
    exact hkilled hg₀ hxk _ _
  · intro b b₂ hbb
    obtain ⟨b', hb', hb''⟩ := exists_flip_restBelow (C := C) (w := w) hμ hg₀ hQ b
    obtain ⟨b₃, ht, hb₃⟩ := exists_tailColours_eq hQ hμ e hT
      (redValue_tailColour (redValue_frontRest hτr)) b'
    obtain ⟨c, hc, hc'⟩ := exists_flip_restBelow (C := C) (w := w) hμ hg₂₂ hQ b₃
    have hkey : topValue Q (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) hμ hQ c =
        topValue Q (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) hμ hQ b₂ := by
      refine hc.trans ?_
      have h₃ : relabelEquiv Q e rfl (topValue Q _ hμ hQ b₃) = relabelEquiv Q e rfl
          (TensorProductAlgebra.flip Q _ (topValue Q _ hμ hQ b₂)) := by
        rw [← hb₃, hb', ← flip_relabelEquiv, hbb]
      rw [(relabelEquiv Q e rfl).injective h₃, TensorProductAlgebra.flip_flip]
    have hsub : op (restBelow C Q w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) hμ hg₂₂ hQ b₂) • p =
        op (restBelow C Q w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) hμ hg₂₂ hQ c) • p := by
      rw [← sub_eq_zero, ← sub_smul, ← MulOpposite.op_sub, ← map_sub]
      refine op_smul_eq_zero_of_frontClass_eq_zero hmod₂ hfix₂ hkill₂ ?_
      rw [← mul_one (restBelow C Q w _ hμ hg₂₂ hQ _), ← tmul_one_smul_frontClass, map_sub, hkey,
        sub_self, TensorProduct.zero_tmul]
      exact zero_smul _ _
    obtain rfl : hμ = Multiset.toFinsupp_toMultiset μ := rfl
    obtain rfl : hg₀ = Multiset.toFinsupp_toMultiset _ := rfl
    obtain rfl : hg₂₂ = Multiset.toFinsupp_toMultiset _ := rfl
    obtain rfl : hQ = (Fact.out : IsParameterPolynomials C Q) := rfl
    refine Eq.trans ?_ hsub.symm
    conv_lhs => rw [← TensorProductAlgebra.flip_flip Q _
      (restBelow C Q w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) _ _ _ b), ← hb'']
    refine (hleft _).trans (Eq.trans ?_ (hright _).symm)
    refine congrArg (fun z => prodTmul GR X _ (ρ z)) ?_
    have hy₀' : redUnit _ _ (Multiset.toFinsupp μ) * (redUnit _ _ (Multiset.toFinsupp μ) * b' *
        redUnit _ _ (Multiset.toFinsupp μ)) * redUnit _ _ (Multiset.toFinsupp μ) =
        redUnit _ _ (Multiset.toFinsupp μ) * b' * redUnit _ _ (Multiset.toFinsupp μ) := by
      rw [← mul_assoc, ← mul_assoc, hur, mul_assoc _ (redUnit _ _ _), hur]
    rw [hc', TensorProductAlgebra.flip_flip]
    rw [hbelow _ (redUnit_mul_boxJoin_mul_redUnit (Fact.out : IsParameterPolynomials C Q).toOther
          (a := redUnit _ _ _)
          (b := redUnit _ _ (Multiset.toFinsupp μ) * b' * redUnit _ _ (Multiset.toFinsupp μ))
          (by rw [hug, hug]) hy₀'),
      restBelow_eq_topValue (Multiset.toFinsupp_toMultiset μ) (Multiset.toFinsupp_toMultiset _) hν₂
        (Fact.out : IsParameterPolynomials C Q) b₃,
      topValue_smul_of_rule _ hτb hτb' hν' hg₂ hN hrule (by rw [hug₂, hug₂]) hy₀' _
        (htopU (by rw [hug₂, hug₂]) (by rw [← mul_assoc, ← mul_assoc, hur₂,
          mul_assoc _ (redUnit _ _ _), hur₂]) hy₀' hT ht)]
    rw [← boxJoin_mul_tmul, hug, ← mul_assoc, ← mul_assoc, hur, hunit]

include hμ hg₂ hN hbox hrest in
/-- **The map of the exchange**, with the cap on the second pair read through any reflection of
the cup above the exchanged pairs. -/
theorem exists_exchangeHom
    (hmod : HasCapModules C Q D w lam 0
      (μ + capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1))))
    (hmod₀ : HasCapModules C Q D w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) 0 μ)
    (hmod₂ : HasCapModules C Q D w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) 0 μ)
    (e : (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) ∘ gapSkip (0 : Fin (m + 1)) =
      ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) ∘ gapSkip (0 : Fin (m + 1)))
    {H : GradedBimodule
      (grading C Q D (((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) ∘ gapSkip (0 : Fin (m + 1))) μ)
      (grading C Q D (lam ∘ gapSkip (0 : Fin (m + 2 + 1)))
        (μ + capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)))) ℤ}
    (φ : H.carrier ≃+
      (cupBimodule C Q D w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)) μ).carrier)
    (hφl : ∀ (t : TensorProductAlgebra Q
        (((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) ∘ gapSkip (0 : Fin (m + 1))) μ) x,
      φ (t • x) = relabelEquiv Q e.symm rfl t • φ x)
    (hφr : ∀ (c : TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (m + 2 + 1)))
        (μ + capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)))) x,
      φ (op c • x) = op c • φ x)
    (hφdeg : ∀ (z : ℤ) x, x ∈ H.deg z ↔ φ x ∈
      (cupBimodule C Q D w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)) μ).deg z)
    {X : GradedBimodule
      (grading C Q D (lam ∘ ⇑τ⁻¹)
        (μ + capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)) +
          capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1))))
      (grading C Q D (lam ∘ gapSkip (0 : Fin (m + 2 + 1)))
        (μ + capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)))) ℤ}
    (ρ : (crossedCup C Q D w lam
      (μ + capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1))) τ).carrier ≃+
        X.carrier)
    (hρl : ∀ (a : TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (m + 2 + 1)))
        (μ + capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)))) z,
      ρ (a • z) = op (TensorProductAlgebra.flip Q _ a) • ρ z)
    (hρr : ∀ (c : TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹)
        (μ + capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)) +
          capContent C w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1)))) z,
      ρ (op (hN ▸ c : TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹)
        (μ + capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)) +
          capContent C w lam (0 : Fin (m + 2 + 1)))) • z) =
        TensorProductAlgebra.flip Q _ c • ρ z)
    (hgen : ρ (frontPairClass (D := D) (τ := τ) hν₂ hg hQ (pairsRest_right μr g₂)
        (exchangeTail (extParams hQ.toOther lam) _ _ _
            (leftColours hQ.toOther μr g (redValue_frontRest hτr)
              (boxJoin 0 ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) hQ.toOther μr g
                (redUnit hQ.toOther _ g ⊗ₜ redUnit hQ.toOther _ μr))) *
          frontLift (extParams hQ.toOther lam) _ _ _
            (frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb'))) ∈
      X.deg (-(D * boxShift C w (lam 0) : ℤ))) :
    ∃ f : prodBimodule
        (capBimodule C Q D w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)) μ) H ⟶
        prodBimodule (cupBimodule C Q D w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1))
          (μ + capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)))) X,
      ∀ (a : TensorProductAlgebra Q ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
          (μ + capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1))))
        (c : TensorProductAlgebra Q (lam ∘ gapSkip (0 : Fin (m + 2 + 1)))
          (μ + capContent C w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)))),
        f.1 (prodTmul (capBimodule C Q D w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
            (0 : Fin (m + 1)) μ) H
            (a • capFrontClass C Q D w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) μ 1)
            (op c • φ.symm
              (frontClass C Q D w (lam ∘ gapSkip (0 : Fin (m + 2 + 1))) μ 1))) =
          a • op c • prodTmul (cupBimodule C Q D w (lam ∘ ⇑τ⁻¹) (0 : Fin (m + 2 + 1))
              (μ + capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1))))
            X (frontClass C Q D w (lam ∘ ⇑τ⁻¹) _ 1)
            (ρ (frontPairClass (D := D) (τ := τ) hν₂ hg hQ (pairsRest_right μr g₂)
        (exchangeTail (extParams hQ.toOther lam) _ _ _
            (leftColours hQ.toOther μr g (redValue_frontRest hτr)
              (boxJoin 0 ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) hQ.toOther μr g
                (redUnit hQ.toOther _ g ⊗ₜ redUnit hQ.toOther _ μr))) *
          frontLift (extParams hQ.toOther lam) _ _ _
            (frontPairUnit lam g₂ (pairPlace m) τ hQ hτb hτb')))) := by
  have hg₀ : Finsupp.toMultiset g =
      capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1))) (0 : Fin (m + 1)) := by
    refine hg.trans (congrArg (content C w) (congrArg lam ((hτr 0).trans ?_).symm))
    exact Fin.ext (by simp [gapSkip_val])
  have hν' := toMultiset_add_capContent C w ((lam ∘ ⇑τ⁻¹) ∘ gapSkip (0 : Fin (m + 2 + 1)))
    (0 : Fin (m + 1)) hμ hg₀
  exact exists_exchangeHom_of_values hQ hg hτb hτb' hτr hμ hν₂ hg₂ hN hmod₀ hmod₂ e φ hφl hφr hφdeg
    ρ hρl hρr hν'
    (F := fun c d => frontPairClass (D := D) (τ := τ) hν₂ hg hQ (pairsRest_right μr g₂)
      (exchangeTail (extParams hQ.toOther lam) _ _ _
          (leftColours hQ.toOther μr g (redValue_frontRest hτr) c) *
        frontLift (extParams hQ.toOther lam) _ _ _ d))
    (fun hc _ hd => op_restBelow_smul_exchange_frontLift hQ hν₂ hν' hg hg₂ hN hτb hτb' hτr hc hd)
    (fun d hd => by
      rw [leftColours_apply hQ (redValue_frontRest hτr) (redUnit hQ.toOther _ _)]
      exact (exchange_frontLift_eq hν₂ hg hQ (pairsRest_right μr g₂) hg₂ hτb hτb' hτr hN hν'
        (pairsRest_left μr g).symm d hd).symm)
    (fun ha _ hy₂ _ hy₀ hT hy =>
      topValue_boxJoin_smul_exchange hQ hν₂ hg hτb hτb' hτr hbox hrest hmod hT ha hy₂ hy₀ hy)
    (fun _ _ ha y d => exchangeClass_boxJoin_eq_zero hQ hν₂ hg hτr hbox hrest hmod ha y d)
    hgen

end Hom

end FloerLinks.Webster.CupFirst

end
