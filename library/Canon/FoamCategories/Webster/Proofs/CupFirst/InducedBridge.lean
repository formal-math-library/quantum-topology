/-
The bimodule of a cup at the first place as a module induced from the box.
-/
import Canon.FoamCategories.Webster.Proofs.CupFirst.InducedKernel
import Canon.FoamCategories.Webster.Proofs.RedStrip.BlockPull
import Canon.Lemmas.FloerLinks.Webster.CapQuotient

/-!
# The bimodule of a cup at the first place is induced from the box

For every order of the red strands that begins with the two ends, the bimodule of the cup is the
module induced from the box and the corner of the other strands. The algebra of the order acts on
the right through its corner in the block of all orders, that of the other strands acts on their
corner, and the generator has one degree for all orders.

## Main statements

* `FloerLinks.Webster.CupFirst.exists_inducedBridge`: the identification.
* `FloerLinks.Webster.CupFirst.frontClass_one_mem_deg`: the degree of the generator.
-/

noncomputable section

universe u v

open MulOpposite BalancedTensorProduct
open scoped TensorProduct Classical

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap
open Canon.Stendhal (finP RedAlgebra redUnit)
open FloerLinks.Webster.Stendhal (boxLabels)
open FloerLinks.Webster.RedKLR

attribute [local instance high] instBEqOfDecidableEq
attribute [local instance] IsIdempotentElem.Corner.instModule IsIdempotentElem.Corner.instAlgebra
  tensorLeftModule tensorRightModule
attribute [local instance] instModuleAbove instIsScalarTowerAbove

variable {I : Type u} [Fintype I] {l : ℕ} {k : Type v} [Field k]
  (C : QuantumGroup.CartanDatum I) (Q : I → I → MvPolynomial (Fin 2) k)
  [Fact (IsParameterPolynomials C Q)] (hQ : IsParameterPolynomials C Q)
  (Lam : Fin (l + 2) → I → ℕ) (μ g : I →₀ ℕ) (D : ℕ) (w₀ : List I)
  (hg : Finsupp.toMultiset g = capContent C w₀ Lam (0 : Fin (l + 1)))
  {w : Equiv.Perm (Fin (l + 2))} (h₀ : w 0 = 0) (h₁ : w 1 = 1) {ν : Multiset I}
  (hν : Finsupp.toMultiset μ = ν)

variable {C Q D w₀}

/-- The juxtaposed idempotents, as an element of the strip. -/
def pairStrip : Strip (firstBlock (finP hQ.toOther Lam) (endsWeight l g) (restWeight l μ))
    (isIdempotentElem_pairIdem hQ Lam μ g w) (NonUnitalRingHom.id _)
    (isIdempotentElem_wholeIdem hQ Lam μ g w) :=
  Strip.mk (firstBlock _ _ _ (pairIdem hQ Lam μ g w))
    (by rw [← map_mul, (isIdempotentElem_pairIdem hQ Lam μ g w).eq]) firstBlock_mul_orderIdem.1

variable {μ g}

omit [Fintype I] in
/-- The algebra above acts beside the box, on diagrams. -/
theorem smul_bridgeMap_firstBlock
    (a : Canon.KLR.KLRAlgebra (finP hQ.toOther Lam) (endsWeight l g))
    (q s : Canon.KLR.SizeAlgebra (finP hQ.toOther Lam) (Canon.KLR.size (restWeight l μ)))
    (X : WholeAlgebra hQ Lam μ g) :
    restColourValue hQ Lam hν h₀ h₁ q • bridgeMap C Q hQ Lam μ g D w₀ hg h₀ h₁ hν
        (firstBlock _ _ _ (a ⊗ₜ[k]
          (restOrderIdem hQ Lam μ w * s * restOrderIdem hQ Lam μ w)) * X) =
      bridgeMap C Q hQ Lam μ g D w₀ hg h₀ h₁ hν
        (firstBlock _ _ _ (a ⊗ₜ[k] (restOrderIdem hQ Lam μ w * q * restOrderIdem hQ Lam μ w * s *
          restOrderIdem hQ Lam μ w)) * X) := by
  rw [bridgeMap, LinearMap.comp_apply, LinearMap.comp_apply, frontValue_apply, frontValue_apply,
    Pi.mul_apply, Pi.mul_apply, map_mul (fullColours h₀ h₁ μ g hQ.toOther Lam),
    map_mul (fullColours h₀ h₁ μ g hQ.toOther Lam), fullColours_firstBlock, fullColours_firstBlock]
  simp only [Pi.mul_apply, map_mul (restColours h₀ h₁ μ hQ.toOther Lam), restColours_restOrderIdem]
  show topValue Q (Lam ∘ ⇑w⁻¹) hν hQ (restColours h₀ h₁ μ hQ.toOther Lam (q (restSize μ))) • _ = _
  generalize restColours h₀ h₁ μ hQ.toOther Lam (q (restSize μ)) = q'
  generalize restColours h₀ h₁ μ hQ.toOther Lam (s (restSize μ)) = s'
  generalize fullColours h₀ h₁ μ g hQ.toOther Lam (X (wholeSize μ g)) = X'
  generalize boxColours h₀ h₁ g hQ.toOther Lam a = A
  rw [← frontClass_restTop_mul hν (capContent_comp Lam g hg h₀) hQ q', ← mul_assoc,
    ← boxJoin_mul_tmul, one_mul]
  simp only [mul_assoc]
  have huu : ∀ r, redUnit hQ.toOther ((Lam ∘ ⇑w⁻¹) ∘ gapSkip (0 : Fin (l + 1))) μ *
      (redUnit hQ.toOther _ μ * r) = redUnit hQ.toOther _ μ * r := fun r => by
    rw [← mul_assoc, (Canon.Stendhal.isIdempotentElem_redUnit _ _ μ).eq]
  simp only [huu]

omit [Fintype I] in
/-- The algebra below acts by diagrams in the order. -/
theorem op_smul_bridgeMap (z a : WholeAlgebra hQ Lam μ g)
    (ha : wholeIdem hQ Lam μ g w * a = a) :
    belowAction C Q D w₀ (Lam ∘ ⇑w⁻¹) ν (frontValue C Q hQ Lam μ g w₀ hg h₀ h₁ hν a)
        (bridgeMap C Q hQ Lam μ g D w₀ hg h₀ h₁ hν z) =
      bridgeMap C Q hQ Lam μ g D w₀ hg h₀ h₁ hν (z * a) := by
  rw [bridgeMap, LinearMap.comp_apply, LinearMap.comp_apply, belowAction_frontClass,
    ← frontValue_mul, mul_assoc, ha]

omit [Fact (IsParameterPolynomials C Q)] in
/-- An element of the algebra below is the value of its diagram. -/
theorem eq_frontValue
    (h : Canon.KLR.size (μ + g) + (l + 2) = Canon.KLR.size (endsWeight l g + restWeight l μ))
    {t : TensorProductAlgebra Q (Lam ∘ ⇑w⁻¹)
      (ν + capContent C w₀ (Lam ∘ ⇑w⁻¹) (0 : Fin (l + 1)))}
    (a : (isIdempotentElem_wholeIdem hQ Lam μ g w).Corner)
    (ht : (RedStrip.algebraValue hQ Lam
        (toMultiset_add_capContent C w₀ (Lam ∘ ⇑w⁻¹) (0 : Fin (l + 1)) hν
          (capContent_comp Lam g hg h₀)) w rfl t).val =
      RedStrip.toBlock hQ.toOther Lam h (cornerVal a)) :
    t = frontValue C Q hQ Lam μ g w₀ hg h₀ h₁ hν (cornerVal a) := by
  refine (RedStrip.algebraValue hQ Lam
    (toMultiset_add_capContent C w₀ (Lam ∘ ⇑w⁻¹) (0 : Fin (l + 1)) hν
      (capContent_comp Lam g hg h₀)) w rfl).injective (IsIdempotentElem.Corner.val_injective ?_)
  rw [ht, val_algebraValue_frontValue hQ Lam μ g hg h₀ h₁ hν h, mul_cornerVal, cornerVal_mul_self]

/-- A tensor in the two blocks is a multiple of the generator. -/
theorem mk_tmul_eq_op_smul (a : (isIdempotentElem_blockOrder (finP hQ.toOther Lam) (endsWeight l g)
      (RedCut.redColours I (l + 2)) (endsOrder I l)).Corner)
    {p : Canon.KLR.SizeAlgebra (finP hQ.toOther Lam) (Canon.KLR.size (restWeight l μ))}
    (hp : restOrderIdem hQ Lam μ w * p * restOrderIdem hQ Lam μ w = p)
    {y : RestStrip hQ Lam μ w} (hy : y.val = restCut hQ.toOther Lam μ p) :
    ∃ c : (isIdempotentElem_pairIdem hQ Lam μ g w).Corner, cornerVal c = cornerVal a ⊗ₜ[k] p ∧
      (Submodule.Quotient.mk a : BoxQuotient C Q hQ Lam g D w₀ hg) ⊗ₜ[k] y =
        op c • sourceGen C Q hQ Lam μ g D w₀ hg w := by
  have he : restOrderIdem hQ Lam μ w * restOrderIdem hQ Lam μ w = restOrderIdem hQ Lam μ w :=
    isIdempotentElem_restOrderIdem hQ Lam
  refine ⟨toCorner _ (cornerVal a ⊗ₜ[k] p) ?_ ?_, rfl, ?_⟩
  · rw [Algebra.TensorProduct.tmul_mul_tmul, mul_cornerVal, ← hp, ← mul_assoc, ← mul_assoc, he]
  · rw [Algebra.TensorProduct.tmul_mul_tmul, cornerVal_mul_self, ← hp, mul_assoc _ (restOrderIdem
      hQ Lam μ w) (restOrderIdem hQ Lam μ w), he]
  rw [op_smul_sourceGen, cornerVal_toCorner, TensorProduct.map_tmul, boxQuotientClass_apply]
  refine congrArg₂ (· ⊗ₜ[k] ·) (congrArg Submodule.Quotient.mk
    (IsIdempotentElem.Corner.val_injective ?_)) (Strip.ext ?_)
  · rw [IsIdempotentElem.Corner.val_mk']
    exact ((congrArg (· * _) (mul_cornerVal a)).trans (cornerVal_mul_self a)).symm
  · rw [val_restClass, hy, hp]

/-- Idempotents absorb the middle. -/
theorem idem_mul_mul_mul {A : Type*} [Ring A] {e : A} (he : e * e = e) (p : A) :
    e * (e * p * e) * e = e * p * e := by
  rw [← mul_assoc, ← mul_assoc, he, mul_assoc _ e e, he]

/-- Idempotents absorb the middle of a product. -/
theorem idem_mul_mul_mul_mul {A : Type*} [Ring A] {e : A} (he : e * e = e) (q s : A) :
    e * (e * q * e * s * e) * e = e * q * e * s * e := by
  rw [mul_assoc (e * q) e s, mul_assoc e q (e * s)]
  exact idem_mul_mul_mul he _

include h₁ hν in
/-- A tensor in the two blocks and its multiple by an element above, as multiples of the
generator. -/
theorem exists_op_smul_smul
    (t : TensorProductAlgebra Q ((Lam ∘ ⇑w⁻¹) ∘ gapSkip (0 : Fin (l + 1))) ν)
    (b : BoxQuotient C Q hQ Lam g D w₀ hg) (y : RestStrip hQ Lam μ w) :
    ∃ c₁ c₂ : (isIdempotentElem_pairIdem hQ Lam μ g w).Corner,
      b ⊗ₜ[k] y = op c₁ • sourceGen C Q hQ Lam μ g D w₀ hg w ∧
      b ⊗ₜ[k] (restCornerEquiv hQ Lam hν h₀ h₁ t • y) =
        op c₂ • sourceGen C Q hQ Lam μ g D w₀ hg w ∧
      ∀ X, t • bridgeMap C Q hQ Lam μ g D w₀ hg h₀ h₁ hν (firstBlock _ _ _ (cornerVal c₁) * X) =
        bridgeMap C Q hQ Lam μ g D w₀ hg h₀ h₁ hν (firstBlock _ _ _ (cornerVal c₂) * X) := by
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ b
  obtain ⟨q, hq⟩ := restColourValue_surjective hQ Lam hν h₀ h₁ t
  obtain ⟨s, hs⟩ := restCut_surjective y.val
  have he : restOrderIdem hQ Lam μ w * restOrderIdem hQ Lam μ w = restOrderIdem hQ Lam μ w :=
    isIdempotentElem_restOrderIdem hQ Lam
  have hy₁ : y.val = restCut hQ.toOther Lam μ
      (restOrderIdem hQ Lam μ w * s * restOrderIdem hQ Lam μ w) := by
    rw [map_mul, map_mul, hs]
    exact ((congrArg (· * _) y.left_val).trans y.val_right).symm
  have hy₂ : (restCornerEquiv hQ Lam hν h₀ h₁ t • y).val =
      restCut hQ.toOther Lam μ (restOrderIdem hQ Lam μ w * q * restOrderIdem hQ Lam μ w * s *
        restOrderIdem hQ Lam μ w) := by
    rw [← hq, Strip.val_smul, NonUnitalRingHom.id_apply, hy₁]
    show (restCornerEquiv hQ Lam hν h₀ h₁ (restColourValue hQ Lam hν h₀ h₁ q)).val * _ = _
    rw [restCornerEquiv_restColourValue, ← map_mul, ← mul_assoc, ← mul_assoc,
      mul_assoc _ (restOrderIdem hQ Lam μ w) (restOrderIdem hQ Lam μ w), he]
  obtain ⟨c₁, hc₁, hm₁⟩ := mk_tmul_eq_op_smul hQ Lam hg a (idem_mul_mul_mul he s) hy₁
  obtain ⟨c₂, hc₂, hm₂⟩ := mk_tmul_eq_op_smul hQ Lam hg a (idem_mul_mul_mul_mul he q s) hy₂
  refine ⟨c₁, c₂, (congrArg (· ⊗ₜ[k] _) ha.symm).trans hm₁,
    (congrArg (· ⊗ₜ[k] _) ha.symm).trans hm₂, fun X => ?_⟩
  rw [hc₁, hc₂, ← hq]
  exact smul_bridgeMap_firstBlock hQ Lam hg h₀ h₁ hν (cornerVal a) q s X

omit [Fintype I] in
/-- The idempotent of the order goes to the generator. -/
theorem bridgeMap_wholeIdem :
    bridgeMap C Q hQ Lam μ g D w₀ hg h₀ h₁ hν (wholeIdem hQ Lam μ g w) =
      frontClass C Q D w₀ (Lam ∘ ⇑w⁻¹) ν 1 := by
  rw [bridgeMap, LinearMap.comp_apply, frontValue_wholeIdem]

include h₁ hν in
/-- **The bimodule of a cup at the first place is induced from the box.** -/
theorem exists_inducedBridge
    (h : Canon.KLR.size (μ + g) + (l + 2) = Canon.KLR.size (endsWeight l g + restWeight l μ))
    (hcap : HasCapModules C Q D w₀ (Lam ∘ ⇑w⁻¹) (0 : Fin (l + 1)) ν) :
    letI := (cupBimodule C Q D w₀ (Lam ∘ ⇑w⁻¹) (0 : Fin (l + 1)) ν).isLeftModule
    letI := (cupBimodule C Q D w₀ (Lam ∘ ⇑w⁻¹) (0 : Fin (l + 1)) ν).isRightModule
    ∃ κ : (cupBimodule C Q D w₀ (Lam ∘ ⇑w⁻¹) (0 : Fin (l + 1)) ν).carrier ≃+
        InducedModule C Q hQ Lam μ g D w₀ hg w,
      (∀ (t : TensorProductAlgebra Q (Lam ∘ ⇑w⁻¹)
            (ν + capContent C w₀ (Lam ∘ ⇑w⁻¹) (0 : Fin (l + 1))))
          (a : (isIdempotentElem_wholeIdem hQ Lam μ g w).Corner)
          (x : (cupBimodule C Q D w₀ (Lam ∘ ⇑w⁻¹) (0 : Fin (l + 1)) ν).carrier),
          (RedStrip.algebraValue hQ Lam
              (toMultiset_add_capContent C w₀ (Lam ∘ ⇑w⁻¹) (0 : Fin (l + 1)) hν
                (capContent_comp Lam g hg h₀)) w rfl t).val =
            RedStrip.toBlock hQ.toOther Lam h (cornerVal a) →
          κ (op t • x) = op a • κ x) ∧
      (∀ (t : TensorProductAlgebra Q ((Lam ∘ ⇑w⁻¹) ∘ gapSkip (0 : Fin (l + 1))) ν)
          (b : BoxQuotient C Q hQ Lam g D w₀ hg) (y : RestStrip hQ Lam μ w) z,
          t • κ.symm (tmulHom (isIdempotentElem_pairIdem hQ Lam μ g w).Corner
              (SourceModule C Q hQ Lam μ g D w₀ hg w) _ (b ⊗ₜ[k] y) z) =
            κ.symm (tmulHom (isIdempotentElem_pairIdem hQ Lam μ g w).Corner
              (SourceModule C Q hQ Lam μ g D w₀ hg w) _
              (b ⊗ₜ[k] (restCornerEquiv hQ Lam hν h₀ h₁ t • y)) z)) ∧
      κ (frontClass C Q D w₀ (Lam ∘ ⇑w⁻¹) ν 1) =
        tmulHom (isIdempotentElem_pairIdem hQ Lam μ g w).Corner
          (SourceModule C Q hQ Lam μ g D w₀ hg w) _
          (sourceGen C Q hQ Lam μ g D w₀ hg w) (pairStrip hQ Lam μ g) := by
  let := (cupBimodule C Q D w₀ (Lam ∘ ⇑w⁻¹) (0 : Fin (l + 1)) ν).isLeftModule
  let := (cupBimodule C Q D w₀ (Lam ∘ ⇑w⁻¹) (0 : Fin (l + 1)) ν).isRightModule
  exact (exists_addEquiv_induced_actions
    (hf := isIdempotentElem_pairIdem hQ Lam μ g w)
    (he := isIdempotentElem_wholeIdem hQ Lam μ g w)
    (j := firstBlock (finP hQ.toOther Lam) (endsWeight l g) (restWeight l μ))
    (exists_op_smul_sourceGen hQ Lam hg)
    (bridgeMap C Q hQ Lam μ g D w₀ hg h₀ h₁ hν).toAddMonoidHom
    ((frontClass_surjective hν (capContent_comp Lam g hg h₀) hQ hcap).comp
      (frontValue_surjective hQ Lam μ g hg h₀ h₁ hν))
    (bridgeMap_pairIdem_mul_mul hQ Lam hg h₀ h₁ hν)
    (fun c hc z => bridgeMap_eq_zero_of_smul hQ Lam hg h₀ h₁ hν c hc z)
    (inducedClass_eq_zero hQ Lam hg h₀ h₁ hν hcap) firstBlock_mul_orderIdem.1
    (fun t => belowAction C Q D w₀ (Lam ∘ ⇑w⁻¹) ν t)
    (fun t a => t = frontValue C Q hQ Lam μ g w₀ hg h₀ h₁ hν (cornerVal a))
    (fun t a ht r => ht ▸
      op_smul_bridgeMap hQ Lam hg h₀ h₁ hν r (cornerVal a) (mul_cornerVal a))
    (fun t m => t • m)
    (fun i : BoxQuotient C Q hQ Lam g D w₀ hg × RestStrip hQ Lam μ w => i.1 ⊗ₜ[k] i.2)
    (fun t i => i.1 ⊗ₜ[k] (restCornerEquiv hQ Lam hν h₀ h₁ t • i.2))
    (fun t i => exists_op_smul_smul hQ Lam hg h₀ h₁ hν t i.1 i.2)).imp fun κ hκ =>
    ⟨fun t a x ht => hκ.1 t a x (eq_frontValue hQ Lam hg h₀ h₁ hν h a ht),
      fun t b y z => hκ.2.1 t (b, y) z,
      (congrArg κ (bridgeMap_wholeIdem hQ Lam hg h₀ h₁ hν).symm).trans hκ.2.2⟩

omit [Fintype I] in
include h₀ in
/-- **The generator is homogeneous, of one degree for all orders.** -/
theorem frontClass_one_mem_deg :
    frontClass C Q D w₀ (Lam ∘ ⇑w⁻¹) ν 1 ∈
      (cupBimodule C Q D w₀ (Lam ∘ ⇑w⁻¹) (0 : Fin (l + 1)) ν).deg
        (-(D * boxShift C w₀ (Lam 0) : ℤ)) := by
  have h1 : (1 : TensorProductAlgebra Q (Lam ∘ ⇑w⁻¹)
      (ν + capContent C w₀ (Lam ∘ ⇑w⁻¹) (0 : Fin (l + 1)))) ∈
        grading C Q D (Lam ∘ ⇑w⁻¹) _ 0 := SetLike.GradedOne.one_mem
  have key := capClassOf_mem_deg (D := D) (sum_mem fun t (_ : t ∈ (Finset.univ :
      Finset (StendhalTriple ((Lam ∘ ⇑w⁻¹) ∘ gapSkip (0 : Fin (l + 1))) ν))) =>
    capTensor_mem_grading (D := D) (frontPlace t) h1)
  rw [zero_sub, show (Lam ∘ ⇑w⁻¹) (0 : Fin (l + 1)).castSucc = Lam 0 from
    congrArg Lam (inv_apply_zero h₀)] at key
  exact key

end FloerLinks.Webster.CupFirst

end
