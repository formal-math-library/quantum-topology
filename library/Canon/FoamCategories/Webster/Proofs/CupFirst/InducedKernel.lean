/-
The classes of a cup at the first place against the induced module.
-/
import Canon.FoamCategories.Webster.Proofs.CupFirst.InducedFrame

/-!
# The classes in front and the module induced from the box

The diagrams of all strands map onto the classes in front of a cup at the first place. They kill
what the induction from the box and the other strands kills, and nothing more.

## Main definitions

* `FloerLinks.Webster.CupFirst.InducedModule`: the induced module.
* `FloerLinks.Webster.CupFirst.bridgeMap`: the map onto the classes.

## Main statements

* `FloerLinks.Webster.CupFirst.bridgeMap_eq_zero_of_smul`: what the induction kills goes to
  zero.
* `FloerLinks.Webster.CupFirst.inducedClass_eq_zero`: what goes to zero is killed by it.
-/

noncomputable section

universe u v

open MulOpposite BalancedTensorProduct
open scoped TensorProduct Classical

namespace FloerLinks.Webster

attribute [local instance] tensorLeftModule tensorRightModule

variable {A R : Type u} [Ring A] [Ring R] {f : A} {e : R} {j : A →ₙ+* R}
  {hf : IsIdempotentElem f} {he : IsIdempotentElem e}
  {N : Type u} [AddCommGroup N] [Module hf.Cornerᵐᵒᵖ N] {m₀ : N}

/-- Elements with one value between the two idempotents have one class. -/
theorem inducedClass_congr {x y : R} (h : j f * x * e = j f * y * e) :
    inducedClass (hf := hf) (j := j) (he := he) m₀ x = inducedClass m₀ y :=
  congrArg (tmulHom _ _ _ m₀) (Strip.ext (by rw [val_stripBelow, val_stripBelow, h]))

/-- An element that kills the generator gives multiples with the class zero. -/
theorem inducedClass_mul_eq_zero {d : A} (hd : d * f = d)
    (h : op (toCorner hf (f * d) (by rw [← mul_assoc, hf.eq]) (by rw [mul_assoc, hd])) • m₀ = 0)
    (z : R) : inducedClass (hf := hf) (j := j) (he := he) m₀ (j d * z) = 0 := by
  have e₁ : stripBelow j hf he (j d * z) =
      toCorner hf (f * d) (by rw [← mul_assoc, hf.eq]) (by rw [mul_assoc, hd]) •
        stripBelow j hf he z :=
    Strip.ext (by
      rw [val_stripBelow, Strip.val_smul, val_stripBelow, cornerVal_toCorner, ← mul_assoc,
        ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, mul_assoc f d f, hd])
  show tmulHom _ _ _ m₀ (stripBelow j hf he (j d * z)) = 0
  rw [e₁, ← tmulHom_balanced, h, map_zero]
  rfl

/-- The corner below acts on the classes. -/
theorem inducedClass_mul_corner (z : R) (a : he.Corner) :
    inducedClass (hf := hf) (j := j) (he := he) m₀ (z * cornerVal a) =
      op a • inducedClass m₀ z := by
  show _ = tmulHom _ _ _ m₀ (op a • stripBelow j hf he z)
  refine congrArg (tmulHom _ _ _ m₀) (Strip.ext ?_)
  rw [val_stripBelow, Strip.val_op_smul, val_stripBelow, NonUnitalRingHom.id_apply, unop_op,
    mul_assoc _ e (cornerVal a), mul_cornerVal, ← mul_assoc, mul_assoc _ (cornerVal a) e,
    cornerVal_mul_self]

/-- The idempotent below has the class of the idempotent above. -/
theorem inducedClass_idem (hje : j f * e = j f) :
    inducedClass (hf := hf) (j := j) (he := he) m₀ e =
      tmulHom _ _ _ m₀ (Strip.mk (j f) (by rw [← map_mul, hf.eq]) hje) := by
  refine congrArg (tmulHom _ _ _ m₀) (Strip.ext ?_)
  rw [val_stripBelow, Strip.val_mk, mul_assoc, he.eq, hje]

/-- **The identification with the two actions.** Let the ring map onto a group as in
`exists_addEquiv_induced`, let `B` act on the group on the right as right multiplication by
elements of the corner below, and let `T` act on the group as `L` does on tensors with the
generator. Then the identification respects both and keeps the generator. -/
theorem exists_addEquiv_induced_actions (hcyc : ∀ m : N, ∃ a : hf.Corner, op a • m₀ = m)
    {M : Type*} [AddCommGroup M] (F : R →+ M) (hsurj : Function.Surjective F)
    (hF : ∀ z, F (j f * z * e) = F z)
    (hkill : ∀ a : hf.Corner, op a • m₀ = 0 → ∀ z, F (j (cornerVal a) * z) = 0)
    (hker : ∀ z, F z = 0 → inducedClass (hf := hf) (j := j) (he := he) m₀ z = 0)
    (hje : j f * e = j f) {B : Type*} (G : B → M → M) (V : B → he.Corner → Prop)
    (hG : ∀ b a, V b a → ∀ r, G b (F r) = F (r * cornerVal a))
    {T : Type*} (S : T → M → M) {ι : Type*} (n : ι → N) (L : T → ι → N)
    (hS : ∀ t i, ∃ c₁ c₂ : hf.Corner, n i = op c₁ • m₀ ∧ L t i = op c₂ • m₀ ∧
      ∀ X, S t (F (j (cornerVal c₁) * X)) = F (j (cornerVal c₂) * X)) :
    ∃ κ : M ≃+ BalancedTensorProduct hf.Corner N (Strip j hf (NonUnitalRingHom.id R) he),
      (∀ b a x, V b a → κ (G b x) = op a • κ x) ∧
      (∀ t i z, S t (κ.symm (tmulHom hf.Corner N _ (n i) z)) =
        κ.symm (tmulHom hf.Corner N _ (L t i) z)) ∧
      κ (F e) = tmulHom _ _ _ m₀ (Strip.mk (j f) (by rw [← map_mul, hf.eq]) hje) := by
  obtain ⟨κ, hκ, hκs⟩ := exists_addEquiv_induced (he := he) m₀ hcyc F hsurj hF hkill hker
  refine ⟨κ, fun b a x hba => ?_, fun t i z => ?_, (hκ e).trans (inducedClass_idem hje)⟩
  · obtain ⟨r, rfl⟩ := hsurj x
    rw [hG b a hba, hκ, hκ, inducedClass_mul_corner]
  · obtain ⟨c₁, c₂, h₁, h₂, hX⟩ := hS t i
    rw [h₁, h₂, hκs, hκs]
    exact hX z.val

end FloerLinks.Webster

namespace FloerLinks.Webster.CupFirst

open FoamCat.Webster KLR KLR.CupCap
open KLR.StendhalTriple
open Canon.Stendhal (finP RedAlgebra redUnit extParams Triple toSeq_mul_redUnit redUnit_mul_toSeq)
open FloerLinks.Webster.Stendhal (boxLabels)
open FloerLinks.Webster.RedKLR
open FloerLinks.Webster.RedCut (redColours orderList)

attribute [local instance high] instBEqOfDecidableEq
attribute [local instance] IsIdempotentElem.Corner.instModule IsIdempotentElem.Corner.instAlgebra
  tensorLeftModule tensorRightModule
attribute [local instance] instModuleAbove instIsScalarTowerAbove

/-- The colours of the strands are compared classically, as in a general set of colours. -/
local instance decEqColour {J : Type u} {m : ℕ} : DecidableEq (J ⊕ Fin m) := fun a b =>
  Classical.propDecidable (a = b)

variable {I : Type u} [Fintype I] {l : ℕ} {k : Type v} [Field k]
  (C : QuantumGroup.CartanDatum I) (Q : I → I → MvPolynomial (Fin 2) k)
  [Fact (IsParameterPolynomials C Q)] (hQ : IsParameterPolynomials C Q)
  (Lam : Fin (l + 2) → I → ℕ) (μ g : I →₀ ℕ) (D : ℕ) (w₀ : List I)
  (hg : Finsupp.toMultiset g = capContent C w₀ Lam (0 : Fin (l + 1)))
  (w : Equiv.Perm (Fin (l + 2)))

/-- The module of the box beside the corner of the other strands. -/
abbrev SourceModule : Type (max u v) :=
  BoxQuotient C Q hQ Lam g D w₀ hg ⊗[k] RestStrip hQ Lam μ w

/-- It is a module over the corner of the two blocks. -/
instance sourceModule : Module (isIdempotentElem_pairIdem hQ Lam μ g w).Cornerᵐᵒᵖ
    (SourceModule C Q hQ Lam μ g D w₀ hg w) :=
  twoBlockModule (hf₀ := isIdempotentElem_blockOrder (finP hQ.toOther Lam) (endsWeight l g)
      (redColours I (l + 2)) (endsOrder I l))
    (hf₁ := isIdempotentElem_restOrderIdem hQ Lam) (isIdempotentElem_pairIdem hQ Lam μ g w) _ _

/-- Its generator. -/
abbrev sourceGen : SourceModule C Q hQ Lam μ g D w₀ hg w :=
  boxGen C Q hQ Lam g D w₀ hg ⊗ₜ restGen hQ Lam μ w

/-- The module induced from the box and the corner of the other strands. -/
abbrev InducedModule : Type (max u v) :=
  BalancedTensorProduct (isIdempotentElem_pairIdem hQ Lam μ g w).Corner
    (SourceModule C Q hQ Lam μ g D w₀ hg w)
    (Strip (firstBlock (finP hQ.toOther Lam) (endsWeight l g) (restWeight l μ))
      (isIdempotentElem_pairIdem hQ Lam μ g w) (NonUnitalRingHom.id _)
      (isIdempotentElem_wholeIdem hQ Lam μ g w))

variable {C Q D w₀ w} {μ g}

omit [Fintype I] in
/-- An element of the corner of the ends on the generator of the box. -/
theorem op_smul_boxGen (a : (isIdempotentElem_blockOrder (finP hQ.toOther Lam) (endsWeight l g)
      (redColours I (l + 2)) (endsOrder I l)).Corner) :
    op a • boxGen C Q hQ Lam g D w₀ hg = Submodule.Quotient.mk a :=
  (Submodule.Quotient.mk_smul _ _ _).symm.trans (congrArg Submodule.Quotient.mk (one_mul a))

omit [Fact (IsParameterPolynomials C Q)] in
/-- An element of the corner of the other strands on their generator. -/
theorem val_op_smul_restGen (a : (isIdempotentElem_restOrderIdem hQ Lam (μ := μ) (w := w)).Corner) :
    (op a • restGen hQ Lam μ w).val = restCut hQ.toOther Lam μ (cornerVal a) := by
  rw [Strip.val_op_smul, restGen, Strip.val_mk, ← map_mul, unop_op, mul_cornerVal]

variable (C Q D w₀ g) in
/-- The diagrams of the ends onto the module of the box. -/
def boxQuotientClass : Canon.KLR.KLRAlgebra (finP hQ.toOther Lam) (endsWeight l g) →ₗ[k]
    BoxQuotient C Q hQ Lam g D w₀ hg :=
  LinearMap.applyₗ (boxGen C Q hQ Lam g D w₀ hg) ∘ₗ
    cornerAct (k := k) (isIdempotentElem_blockOrder (finP hQ.toOther Lam) (endsWeight l g)
      (redColours I (l + 2)) (endsOrder I l)) (BoxQuotient C Q hQ Lam g D w₀ hg)

omit [Fintype I] in
/-- Its value. -/
theorem boxQuotientClass_apply (a : Canon.KLR.KLRAlgebra (finP hQ.toOther Lam) (endsWeight l g)) :
    boxQuotientClass C Q hQ Lam g D w₀ hg a = Submodule.Quotient.mk (IsIdempotentElem.Corner.mk'
      (isIdempotentElem_blockOrder (finP hQ.toOther Lam) (endsWeight l g)
        (redColours I (l + 2)) (endsOrder I l)) a) :=
  op_smul_boxGen hQ Lam hg _

variable (μ w) in
/-- The diagrams of the other strands onto their corner in the cut quotient. -/
def restClass : Canon.KLR.SizeAlgebra (finP hQ.toOther Lam) (Canon.KLR.size (restWeight l μ))
    →ₗ[k] RestStrip hQ Lam μ w :=
  LinearMap.applyₗ (restGen hQ Lam μ w) ∘ₗ
    cornerAct (k := k) (isIdempotentElem_restOrderIdem hQ Lam (μ := μ) (w := w))
      (RestStrip hQ Lam μ w)

omit [Fact (IsParameterPolynomials C Q)] in
/-- Its value. -/
theorem val_restClass
    (a : Canon.KLR.SizeAlgebra (finP hQ.toOther Lam) (Canon.KLR.size (restWeight l μ))) :
    (restClass hQ Lam μ w a).val = restCut hQ.toOther Lam μ
      (restOrderIdem hQ Lam μ w * a * restOrderIdem hQ Lam μ w) :=
  (val_op_smul_restGen hQ Lam _).trans rfl

/-- A tensor of generators, acted on. -/
theorem op_smul_sourceGen (c : (isIdempotentElem_pairIdem hQ Lam μ g w).Corner) :
    op c • sourceGen C Q hQ Lam μ g D w₀ hg w =
      TensorProduct.map (boxQuotientClass C Q hQ Lam g D w₀ hg) (restClass hQ Lam μ w)
        (cornerVal c) := by
  show blockAct (k := k) (isIdempotentElem_blockOrder (finP hQ.toOther Lam) (endsWeight l g)
      (redColours I (l + 2)) (endsOrder I l)) (isIdempotentElem_restOrderIdem hQ Lam)
    (BoxQuotient C Q hQ Lam g D w₀ hg) (RestStrip hQ Lam μ w) (cornerVal c)
    (boxGen C Q hQ Lam g D w₀ hg ⊗ₜ[k] restGen hQ Lam μ w) = _
  generalize cornerVal c = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rfl
  | add a b ha hb => rw [map_add, LinearMap.add_apply, map_add, ha, hb]

/-- The generator generates. -/
theorem exists_op_smul_sourceGen (m : SourceModule C Q hQ Lam μ g D w₀ hg w) :
    ∃ c : (isIdempotentElem_pairIdem hQ Lam μ g w).Corner,
      op c • sourceGen C Q hQ Lam μ g D w₀ hg w = m := by
  induction m using TensorProduct.induction_on with
  | zero => exact ⟨0, by rw [op_smul_sourceGen, cornerVal_zero, map_zero]⟩
  | add m m' hm hm' =>
    obtain ⟨c, rfl⟩ := hm
    obtain ⟨c', rfl⟩ := hm'
    exact ⟨c + c', by simp only [op_smul_sourceGen, cornerVal_add, map_add]⟩
  | tmul b y =>
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    obtain ⟨r, hr⟩ := restCut_surjective y.val
    set e₁ := restOrderIdem hQ Lam μ w
    have he : e₁ * e₁ = e₁ := isIdempotentElem_restOrderIdem hQ Lam
    refine ⟨toCorner _ (cornerVal a ⊗ₜ[k] (e₁ * r * e₁))
      (by rw [Algebra.TensorProduct.tmul_mul_tmul, mul_cornerVal, ← mul_assoc, ← mul_assoc, he])
      (by rw [Algebra.TensorProduct.tmul_mul_tmul, cornerVal_mul_self, mul_assoc _ e₁ e₁, he]), ?_⟩
    rw [op_smul_sourceGen, cornerVal_toCorner, TensorProduct.map_tmul, boxQuotientClass_apply]
    refine congrArg₂ (· ⊗ₜ[k] ·) (congrArg Submodule.Quotient.mk
      (IsIdempotentElem.Corner.val_injective ?_)) (Strip.ext ?_)
    · rw [IsIdempotentElem.Corner.val_mk']
      exact (congrArg (· * _) (mul_cornerVal a)).trans (cornerVal_mul_self a)
    rw [val_restClass]
    show restCut hQ.toOther Lam μ (e₁ * (e₁ * r * e₁) * e₁) = y.val
    rw [← mul_assoc, ← mul_assoc, he, mul_assoc _ e₁ e₁, he, map_mul, map_mul, hr]
    exact (congrArg (· * _) y.left_val).trans y.val_right

variable {ν : Multiset I} (h₀ : w 0 = 0) (h₁ : w 1 = 1) (hν : Finsupp.toMultiset μ = ν)

variable (C Q D w₀ μ g) in
/-- The map onto the classes in front. -/
def bridgeMap : WholeAlgebra hQ Lam μ g →ₗ[k]
    (TensorProductAlgebra Q ((Lam ∘ ⇑w⁻¹) ∘ gapSkip (0 : Fin (l + 1))) ν ⊗[k]
      TensorProductAlgebra Q (Lam ∘ ⇑w⁻¹)
        (ν + capContent C w₀ (Lam ∘ ⇑w⁻¹) (0 : Fin (l + 1)))) ⧸
      capRelations C Q D w₀ (Lam ∘ ⇑w⁻¹) 0 ν :=
  frontClass C Q D w₀ (Lam ∘ ⇑w⁻¹) ν ∘ₗ frontValue C Q hQ Lam μ g w₀ hg h₀ h₁ hν

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- A product of two blocks, read in the row. -/
theorem fullColours_firstBlock (a : Canon.KLR.KLRAlgebra (finP hQ.toOther Lam) (endsWeight l g))
    (b : Canon.KLR.SizeAlgebra (finP hQ.toOther Lam) (Canon.KLR.size (restWeight l μ))) :
    fullColours h₀ h₁ μ g hQ.toOther Lam
        (firstBlock _ _ _ (a ⊗ₜ[k] b) (wholeSize μ g)) =
      boxJoin 0 (Lam ∘ ⇑w⁻¹) hQ.toOther μ g
        (boxColours h₀ h₁ g hQ.toOther Lam a ⊗ₜ
          restColours h₀ h₁ μ hQ.toOther Lam (b (restSize μ))) := by
  rw [firstBlock_apply_tmul, Pi.single_eq_same, fullColours_juxtapose]

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- The idempotent of the two blocks, read in the row. -/
theorem fullColours_pairIdem :
    fullColours h₀ h₁ μ g hQ.toOther Lam
        (firstBlock _ _ _ (pairIdem hQ Lam μ g w) (wholeSize μ g)) =
      boxJoin 0 (Lam ∘ ⇑w⁻¹) hQ.toOther μ g
        (redUnit hQ.toOther _ g ⊗ₜ redUnit hQ.toOther _ μ) := by
  rw [fullColours_firstBlock, restColours_restOrderIdem]
  exact congrArg (fun x => boxJoin 0 (Lam ∘ ⇑w⁻¹) hQ.toOther μ g (x ⊗ₜ _))
    (boxColours_orderIdem h₀ h₁ g hQ.toOther Lam)

omit [Fintype I] in
/-- The idempotents beside and below keep the classes. -/
theorem bridgeMap_pairIdem_mul_mul (z : WholeAlgebra hQ Lam μ g) :
    bridgeMap C Q hQ Lam μ g D w₀ hg h₀ h₁ hν
        (firstBlock _ _ _ (pairIdem hQ Lam μ g w) * z * wholeIdem hQ Lam μ g w) =
      bridgeMap C Q hQ Lam μ g D w₀ hg h₀ h₁ hν z := by
  rw [bridgeMap, LinearMap.comp_apply, LinearMap.comp_apply, frontValue_apply, frontValue_apply,
    Pi.mul_apply, Pi.mul_apply, map_mul (fullColours h₀ h₁ μ g hQ.toOther Lam),
    map_mul (fullColours h₀ h₁ μ g hQ.toOther Lam), fullColours_pairIdem, fullColours_wholeIdem,
    mul_assoc, frontClass_boxJoin_redUnit_mul]
  congr 1
  rw [belowValue, LinearMap.comp_apply, LinearMap.comp_apply]
  refine congrArg _ ?_
  set U := redUnit hQ.toOther (Lam ∘ ⇑w⁻¹) (μ + g)
  set X := fullColours h₀ h₁ μ g hQ.toOther Lam (z (wholeSize μ g))
  rw [show X * U = X * U * U by
    rw [mul_assoc, (Canon.Stendhal.isIdempotentElem_redUnit _ _ _).eq], cornerValue_mul,
    cornerValue_redUnit, mul_one]

omit [Fintype I] in
/-- What is killed in the box, beside the other strands, goes to zero above any diagram. -/
theorem frontClass_boxJoin_killed {lamPlus : Fin (l + 2) → I → ℕ}
    (hg' : Finsupp.toMultiset g = capContent C w₀ lamPlus (0 : Fin (l + 1)))
    {A : RedAlgebra hQ.toOther (boxLabels lamPlus (0 : Fin (l + 1))) g}
    (hA : A ∈ boxKilledColours hQ.toOther lamPlus 0 g (boxSubmodule C Q D w₀ lamPlus hg' hQ))
    (hAu : A * redUnit hQ.toOther _ g = A)
    (B : RedAlgebra hQ.toOther (lamPlus ∘ gapSkip (0 : Fin (l + 1))) μ)
    (Z : RedAlgebra hQ.toOther lamPlus (μ + g)) :
    frontClass C Q D w₀ lamPlus ν (belowValue C Q w₀ lamPlus hν hg' hQ
      (boxJoin 0 lamPlus hQ.toOther μ g
        (A ⊗ₜ (redUnit hQ.toOther _ μ * B * redUnit hQ.toOther _ μ)) * Z)) = 0 := by
  rw [show redUnit hQ.toOther (lamPlus ∘ gapSkip (0 : Fin (l + 1))) μ * B *
      redUnit hQ.toOther (lamPlus ∘ gapSkip (0 : Fin (l + 1))) μ =
        ∑ z : Triple μ l, redUnit hQ.toOther _ μ *
          (B * Canon.KLR.e (extParams hQ.toOther _) z.toSeq) by
      rw [← Finset.mul_sum, ← Finset.mul_sum, mul_assoc]; rfl,
    TensorProduct.tmul_sum, map_sum, Finset.sum_mul, map_sum, map_sum]
  refine Finset.sum_eq_zero fun z _ => ?_
  obtain ⟨t, rfl⟩ :=
    (tripleEquiv (lam := lamPlus ∘ gapSkip (0 : Fin (l + 1))) hν).surjective z
  exact frontClass_boxJoin_mul_eq_zero hν hg' hQ t hAu
    (by rw [tripleEquiv_apply, mul_assoc, Canon.KLR.e_mul_self]) (Or.inl hA) Z

omit [Fintype I] in
/-- What has the value zero beside the box goes to zero above any diagram. -/
theorem frontClass_boxJoin_topValue {lamPlus : Fin (l + 2) → I → ℕ}
    (hg' : Finsupp.toMultiset g = capContent C w₀ lamPlus (0 : Fin (l + 1)))
    (A : RedAlgebra hQ.toOther (boxLabels lamPlus (0 : Fin (l + 1))) g)
    {B : RedAlgebra hQ.toOther (lamPlus ∘ gapSkip (0 : Fin (l + 1))) μ}
    (hB : topValue Q lamPlus hν hQ B = 0) (Z : RedAlgebra hQ.toOther lamPlus (μ + g)) :
    frontClass C Q D w₀ lamPlus ν (belowValue C Q w₀ lamPlus hν hg' hQ
      (boxJoin 0 lamPlus hQ.toOther μ g
        (A ⊗ₜ (redUnit hQ.toOther _ μ * B * redUnit hQ.toOther _ μ)) * Z)) = 0 := by
  set u' := redUnit hQ.toOther (lamPlus ∘ gapSkip (0 : Fin (l + 1))) μ
  have huu : u' * u' = u' := (Canon.Stendhal.isIdempotentElem_redUnit _ _ μ).eq
  rw [show A ⊗ₜ[k] (u' * B * u') = (1 * A) ⊗ₜ[k] (u' * B * u' * u') by
      rw [one_mul, mul_assoc _ u' u', huu],
    boxJoin_mul_tmul, mul_assoc, frontClass_restTop_mul, hB]
  exact zero_smul _ _

omit [Fintype I] in
/-- A product of two blocks above a diagram, below the cup. -/
theorem bridgeMap_firstBlock_mul
    (a : Canon.KLR.KLRAlgebra (finP hQ.toOther Lam) (endsWeight l g))
    (b : Canon.KLR.SizeAlgebra (finP hQ.toOther Lam) (Canon.KLR.size (restWeight l μ)))
    (z : WholeAlgebra hQ Lam μ g) :
    bridgeMap C Q hQ Lam μ g D w₀ hg h₀ h₁ hν
        (firstBlock _ _ _ (pairIdem hQ Lam μ g w * (a ⊗ₜ[k] b) * pairIdem hQ Lam μ g w) * z) =
      frontClass C Q D w₀ (Lam ∘ ⇑w⁻¹) ν
        (belowValue C Q w₀ (Lam ∘ ⇑w⁻¹) hν (capContent_comp Lam g hg h₀) hQ
          (boxJoin 0 (Lam ∘ ⇑w⁻¹) hQ.toOther μ g
            (boxColours h₀ h₁ g hQ.toOther Lam
              (blockOrder (finP hQ.toOther Lam) (endsWeight l g) (redColours I (l + 2))
                (endsOrder I l) * (a * blockOrder (finP hQ.toOther Lam) (endsWeight l g)
                  (redColours I (l + 2)) (endsOrder I l))) ⊗ₜ
              (redUnit hQ.toOther _ μ * (restColours h₀ h₁ μ hQ.toOther Lam (b (restSize μ)) *
                redUnit hQ.toOther _ μ))) *
            fullColours h₀ h₁ μ g hQ.toOther Lam (z (wholeSize μ g)))) := by
  rw [bridgeMap, LinearMap.comp_apply, frontValue_apply, Pi.mul_apply,
    map_mul (fullColours h₀ h₁ μ g hQ.toOther Lam),
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    fullColours_firstBlock, Pi.mul_apply, Pi.mul_apply,
    map_mul (restColours h₀ h₁ μ hQ.toOther Lam), map_mul (restColours h₀ h₁ μ hQ.toOther Lam),
    restColours_restOrderIdem, mul_assoc _ a,
    mul_assoc _ (restColours h₀ h₁ μ hQ.toOther Lam (b (restSize μ)))]

/-- **What the induction kills goes to zero.** -/
theorem bridgeMap_eq_zero_of_smul (c : (isIdempotentElem_pairIdem hQ Lam μ g w).Corner)
    (hc : op c • sourceGen C Q hQ Lam μ g D w₀ hg w = 0) (z : WholeAlgebra hQ Lam μ g) :
    bridgeMap C Q hQ Lam μ g D w₀ hg h₀ h₁ hν
      (firstBlock _ _ _ (cornerVal c) * z) = 0 := by
  set f₀ := blockOrder (finP hQ.toOther Lam) (endsWeight l g) (redColours I (l + 2))
    (endsOrder I l) with hf₀
  set bc := boxColours h₀ h₁ g hQ.toOther Lam
  set rc := restColours h₀ h₁ μ hQ.toOther Lam
  set u' := redUnit hQ.toOther ((Lam ∘ ⇑w⁻¹) ∘ gapSkip (0 : Fin (l + 1))) μ
  let P₀ := bc.toLinearMap ∘ₗ LinearMap.mulLeft k f₀ ∘ₗ LinearMap.mulRight k f₀
  let Q₀ := LinearMap.mulLeft k u' ∘ₗ LinearMap.mulRight k u' ∘ₗ rc.toLinearMap ∘ₗ
    LinearMap.proj (φ := fun W : Canon.KLR.SizeWeight (I ⊕ Fin (l + 2))
      (Canon.KLR.size (restWeight l μ)) => Canon.KLR.KLRAlgebra (finP hQ.toOther Lam) W.1)
      (restSize μ)
  let H := frontClass C Q D w₀ (Lam ∘ ⇑w⁻¹) ν ∘ₗ
    belowValue C Q w₀ (Lam ∘ ⇑w⁻¹) hν (capContent_comp Lam g hg h₀) hQ ∘ₗ
      LinearMap.mulRight k (fullColours h₀ h₁ μ g hQ.toOther Lam (z (wholeSize μ g))) ∘ₗ
        (boxJoin 0 (Lam ∘ ⇑w⁻¹) hQ.toOther μ g : _ →ₗ[k] _) ∘ₗ TensorProduct.map P₀ Q₀
  have htmul : ∀ a b, H (a ⊗ₜ b) = frontClass C Q D w₀ (Lam ∘ ⇑w⁻¹) ν
      (belowValue C Q w₀ (Lam ∘ ⇑w⁻¹) hν (capContent_comp Lam g hg h₀) hQ
        (boxJoin 0 (Lam ∘ ⇑w⁻¹) hQ.toOther μ g
          (bc (f₀ * (a * f₀)) ⊗ₜ (u' * (rc (b (restSize μ)) * u'))) *
            fullColours h₀ h₁ μ g hQ.toOther Lam (z (wholeSize μ g)))) := fun a b => rfl
  have hH : ∀ d, H d = bridgeMap C Q hQ Lam μ g D w₀ hg h₀ h₁ hν
      (firstBlock _ _ _ (pairIdem hQ Lam μ g w * d * pairIdem hQ Lam μ g w) * z) := fun d => by
    induction d using TensorProduct.induction_on with
    | zero => rw [map_zero, mul_zero, zero_mul, map_zero, zero_mul, map_zero]
    | add a b ha hb => rw [map_add, ha, hb, mul_add, add_mul, map_add, add_mul, map_add]
    | tmul a b => rw [bridgeMap_firstBlock_mul, htmul]
  have hu : bc f₀ = redUnit hQ.toOther _ g := boxColours_orderIdem h₀ h₁ g hQ.toOther Lam
  rw [← cornerVal_mul_self c, ← mul_cornerVal c, ← hH]
  rw [op_smul_sourceGen] at hc
  refine eq_zero_of_map_eq_zero _ _ H (fun a b ha => ?_) (fun a b hb => ?_) hc
  · rw [boxQuotientClass_apply, Submodule.Quotient.mk_eq_zero,
      mem_boxKilledBlock_iff hQ Lam g hg h₀ h₁] at ha
    change bc (f₀ * a * f₀) ∈ _ at ha
    rw [mul_assoc] at ha
    rw [htmul, ← mul_assoc u']
    refine frontClass_boxJoin_killed hQ hν _ ha ?_ _ _
    rw [map_mul bc, map_mul bc, hu, mul_assoc, mul_assoc,
      (Canon.Stendhal.isIdempotentElem_redUnit _ _ g).eq]
  · have hb' := congrArg Strip.val hb
    rw [val_restClass, Strip.val_zero] at hb'
    have hB : topValue Q (Lam ∘ ⇑w⁻¹) hν hQ (rc (b (restSize μ))) = 0 :=
      (restColourValue_eq_zero_iff hQ Lam hν h₀ h₁ b).2 hb'
    rw [htmul, ← mul_assoc u']
    exact frontClass_boxJoin_topValue hQ hν (capContent_comp Lam g hg h₀) _ hB _

/-! ### What goes to zero is killed -/

variable (C Q D w₀ μ g) in
/-- The class in the induced module of a diagram of the row. -/
def classAt : RedAlgebra hQ.toOther (Lam ∘ ⇑w⁻¹) (μ + g) →+
    InducedModule C Q hQ Lam μ g D w₀ hg w :=
  (inducedClass (hf := isIdempotentElem_pairIdem hQ Lam μ g w)
    (j := firstBlock (finP hQ.toOther Lam) (endsWeight l g) (restWeight l μ))
    (he := isIdempotentElem_wholeIdem hQ Lam μ g w) (sourceGen C Q hQ Lam μ g D w₀ hg w)).comp
    ((AddMonoidHom.single (fun W : Canon.KLR.SizeWeight (I ⊕ Fin (l + 2))
        (Canon.KLR.size (endsWeight l g + restWeight l μ)) =>
          Canon.KLR.KLRAlgebra (finP hQ.toOther Lam) W.1) (wholeSize μ g)).comp
      (fullColours h₀ h₁ μ g hQ.toOther Lam).symm.toAddEquiv.toAddMonoidHom)

/-- It is that of the diagram. -/
theorem classAt_fullColours (z : WholeAlgebra hQ Lam μ g) :
    classAt C Q hQ Lam μ g D w₀ hg h₀ h₁
        (fullColours h₀ h₁ μ g hQ.toOther Lam (z (wholeSize μ g))) =
      inducedClass (hf := isIdempotentElem_pairIdem hQ Lam μ g w)
        (j := firstBlock (finP hQ.toOther Lam) (endsWeight l g) (restWeight l μ))
        (he := isIdempotentElem_wholeIdem hQ Lam μ g w) (sourceGen C Q hQ Lam μ g D w₀ hg w) z := by
  refine inducedClass_congr (congrArg (· * _) ?_)
  show _ * (Pi.single (wholeSize μ g) ((fullColours h₀ h₁ μ g hQ.toOther Lam).symm _) :
    WholeAlgebra hQ Lam μ g) = _
  rw [AlgEquiv.symm_apply_apply, ← single_firstBlock_apply, single_mul_apply, single_mul_apply,
    Pi.single_eq_same]

/-- The idempotent of triples below keeps the class. -/
theorem classAt_mul_redUnit (X : RedAlgebra hQ.toOther (Lam ∘ ⇑w⁻¹) (μ + g)) :
    classAt C Q hQ Lam μ g D w₀ hg h₀ h₁ (X * redUnit hQ.toOther _ (μ + g)) =
      classAt C Q hQ Lam μ g D w₀ hg h₀ h₁ X := by
  refine inducedClass_congr ?_
  show _ * (Pi.single (wholeSize μ g) ((fullColours h₀ h₁ μ g hQ.toOther Lam).symm _) :
    WholeAlgebra hQ Lam μ g) * _ =
    _ * (Pi.single (wholeSize μ g) ((fullColours h₀ h₁ μ g hQ.toOther Lam).symm X) :
    WholeAlgebra hQ Lam μ g) * _
  rw [map_mul (fullColours h₀ h₁ μ g hQ.toOther Lam).symm,
    ← fullColours_wholeIdem hQ Lam μ g h₀ h₁, AlgEquiv.symm_apply_apply, ← single_mul_apply,
    ← mul_assoc, mul_assoc _ (wholeIdem hQ Lam μ g w), (isIdempotentElem_wholeIdem hQ Lam μ g w).eq]

/-- The units of the two parts above keep the class. -/
theorem classAt_boxJoin_redUnit_mul (X : RedAlgebra hQ.toOther (Lam ∘ ⇑w⁻¹) (μ + g)) :
    classAt C Q hQ Lam μ g D w₀ hg h₀ h₁ (boxJoin 0 (Lam ∘ ⇑w⁻¹) hQ.toOther μ g
        (redUnit hQ.toOther _ g ⊗ₜ redUnit hQ.toOther _ μ) * X) =
      classAt C Q hQ Lam μ g D w₀ hg h₀ h₁ X := by
  refine inducedClass_congr ?_
  show _ * (Pi.single (wholeSize μ g) ((fullColours h₀ h₁ μ g hQ.toOther Lam).symm _) :
    WholeAlgebra hQ Lam μ g) * _ =
    _ * (Pi.single (wholeSize μ g) ((fullColours h₀ h₁ μ g hQ.toOther Lam).symm X) :
    WholeAlgebra hQ Lam μ g) * _
  rw [map_mul (fullColours h₀ h₁ μ g hQ.toOther Lam).symm,
    ← fullColours_pairIdem hQ Lam h₀ h₁, AlgEquiv.symm_apply_apply, ← mul_single_apply,
    ← mul_assoc, ← map_mul, (isIdempotentElem_pairIdem hQ Lam μ g w).eq]

include hν in
/-- A juxtaposition killed in one part has the class zero above any diagram. -/
theorem classAt_boxJoin_mul_eq_zero
    {A : RedAlgebra hQ.toOther (boxLabels (Lam ∘ ⇑w⁻¹) (0 : Fin (l + 1))) g}
    {B : RedAlgebra hQ.toOther ((Lam ∘ ⇑w⁻¹) ∘ gapSkip (0 : Fin (l + 1))) μ}
    (hA : A * redUnit hQ.toOther _ g = A) (hB : B * redUnit hQ.toOther _ μ = B)
    (hAB : A ∈ boxKilledColours hQ.toOther (Lam ∘ ⇑w⁻¹) 0 g
        (boxSubmodule C Q D w₀ _ (capContent_comp Lam g hg h₀) hQ) ∨
      B ∈ restKilled hQ.toOther (Lam ∘ ⇑w⁻¹) 0 μ)
    (R : RedAlgebra hQ.toOther (Lam ∘ ⇑w⁻¹) (μ + g)) :
    classAt C Q hQ Lam μ g D w₀ hg h₀ h₁
      (boxJoin 0 (Lam ∘ ⇑w⁻¹) hQ.toOther μ g (A ⊗ₜ B) * R) = 0 := by
  set f₀ := blockOrder (finP hQ.toOther Lam) (endsWeight l g) (redColours I (l + 2))
    (endsOrder I l)
  set e₁ := restOrderIdem hQ Lam μ w
  set f := pairIdem hQ Lam μ g w
  set bc := boxColours h₀ h₁ g hQ.toOther Lam
  set rc := restColours h₀ h₁ μ hQ.toOther Lam
  set fc := fullColours h₀ h₁ μ g hQ.toOther Lam
  have hu : bc f₀ = redUnit hQ.toOther _ g := boxColours_orderIdem h₀ h₁ g hQ.toOther Lam
  have hu' : rc (e₁ (restSize μ)) = redUnit hQ.toOther _ μ :=
    restColours_restOrderIdem hQ Lam h₀ h₁
  set A₀ := bc.symm A with hA₀
  set B₀ : Canon.KLR.SizeAlgebra (finP hQ.toOther Lam) (Canon.KLR.size (restWeight l μ)) :=
    Pi.single (restSize μ) (rc.symm B) with hB₀
  have hd : A₀ ⊗ₜ[k] B₀ * f = A₀ ⊗ₜ B₀ := by
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    refine congrArg₂ (· ⊗ₜ[k] ·) (bc.injective ?_) ?_
    · rw [map_mul, hA₀, AlgEquiv.apply_symm_apply, hu, hA]
    · rw [hB₀, single_mul_apply]
      refine congrArg _ (rc.injective ?_)
      rw [map_mul, AlgEquiv.apply_symm_apply, hu', hB]
  have hX : fc.symm (boxJoin 0 (Lam ∘ ⇑w⁻¹) hQ.toOther μ g (A ⊗ₜ B) * R) =
      firstBlock (finP hQ.toOther Lam) _ _ (A₀ ⊗ₜ[k] B₀) (wholeSize μ g) * fc.symm R := by
    refine (AlgEquiv.symm_apply_eq _).2 ?_
    rw [map_mul, fullColours_firstBlock, hB₀, Pi.single_eq_same, hA₀, AlgEquiv.apply_symm_apply,
      AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
  show inducedClass (hf := isIdempotentElem_pairIdem hQ Lam μ g w)
    (j := firstBlock (finP hQ.toOther Lam) (endsWeight l g) (restWeight l μ))
    (he := isIdempotentElem_wholeIdem hQ Lam μ g w) (sourceGen C Q hQ Lam μ g D w₀ hg w)
    (Pi.single (wholeSize μ g) (fc.symm _)) = 0
  rw [hX, ← mul_single_apply]
  refine inducedClass_mul_eq_zero hd ?_ _
  rw [op_smul_sourceGen, cornerVal_toCorner, Algebra.TensorProduct.tmul_mul_tmul,
    TensorProduct.map_tmul]
  rcases hAB with hA' | hB'
  · refine (congrArg (· ⊗ₜ[k] _) ?_).trans (TensorProduct.zero_tmul _ _)
    rw [boxQuotientClass_apply,
      Submodule.Quotient.mk_eq_zero, mem_boxKilledBlock_iff hQ Lam g hg h₀ h₁]
    show bc (f₀ * (f₀ * A₀) * f₀) ∈ _
    rw [map_mul, map_mul, map_mul, hu, hA₀, AlgEquiv.apply_symm_apply, ← mul_assoc,
      (Canon.Stendhal.isIdempotentElem_redUnit _ _ g).eq, mul_assoc, hA, mem_boxKilledColours]
    intro b
    rw [mul_assoc, cornerValue_redUnit_mul]
    exact mem_boxKilledColours.1 hA' b
  · refine (congrArg (_ ⊗ₜ[k] ·) (Strip.ext ?_)).trans (TensorProduct.tmul_zero _ _)
    rw [val_restClass, Strip.val_zero]
    show restCut hQ.toOther Lam μ (e₁ * (e₁ * B₀) * e₁) = 0
    rw [← mul_assoc, show e₁ * e₁ = e₁ from isIdempotentElem_restOrderIdem hQ Lam]
    refine (restColourValue_eq_zero_iff hQ Lam hν h₀ h₁ B₀).1 ?_
    show topValue Q (Lam ∘ ⇑w⁻¹) hν hQ (rc (B₀ (restSize μ))) = 0
    rw [hB₀, Pi.single_eq_same, AlgEquiv.apply_symm_apply]
    obtain ⟨p, hp, p', hp', rfl⟩ := Submodule.mem_sup.1 hB'
    show (TensorProductAlgebra.otherEquiv hQ _ hν).symm
      (Canon.Stendhal.cornerMap hQ.toOther _ μ (p + p')) = 0
    rw [map_add, Canon.Stendhal.cornerMap_eq_zero_of_mem_blackFirst hp,
      Canon.Stendhal.cornerMap_eq_zero_of_mem_redIdeal hp', add_zero, map_zero]

omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- A map that kills the juxtapositions killed in one part kills what is killed. -/
theorem map_killed_eq_zero {lamPlus : Fin (l + 2) → I → ℕ}
    {R : Submodule k (Canon.StendhalAlgebra hQ.toOther
      (boxLabels lamPlus (0 : Fin (l + 1))) g)}
    {M : Type*} [AddCommGroup M] (ψ : RedAlgebra hQ.toOther lamPlus (μ + g) →+ M)
    (hψ : ∀ A B, A * redUnit hQ.toOther _ g = A → B * redUnit hQ.toOther _ μ = B →
      A ∈ boxKilledColours hQ.toOther lamPlus 0 g R ∨ B ∈ restKilled hQ.toOther lamPlus 0 μ →
        ∀ X, ψ (boxJoin 0 lamPlus hQ.toOther μ g (A ⊗ₜ B) * X) = 0)
    {S : Triple (μ + g) (l + 2)}
    {s : Canon.KLR.Seq (embedContent (boxColour (0 : Fin (l + 1))) g 2 +
      embedContent (restColour (0 : Fin (l + 1))) μ l)} (hs : s.1 = S.toSeq.1)
    {q : Canon.KLR.KLRAlgebra (extParams hQ.toOther lamPlus)
      (embedContent (boxColour (0 : Fin (l + 1))) g 2 +
        embedContent (restColour (0 : Fin (l + 1))) μ l)}
    (hq : q ∈ juxtaposedKilled hQ.toOther lamPlus 0 μ g R) :
    ∀ r, ψ (Canon.KLR.weightCast _ (embedContent_add (0 : Fin (l + 1)) μ g)
      (q * r * Canon.KLR.e _ s)) = 0 := by
  set φ := Canon.KLR.weightCast (extParams hQ.toOther lamPlus)
    (embedContent_add (0 : Fin (l + 1)) μ g)
  set σ := embedIso hQ.toOther g (redValue_boxColour (0 : Fin (l + 1)) lamPlus) with hσ
  set ρ := embedIso hQ.toOther μ (redValue_restColour (0 : Fin (l + 1)) lamPlus) with hρ
  have hpair : ∀ x y, x ∈ boxKilledColours hQ.toOther lamPlus 0 g R ∨
      y ∈ restKilled hQ.toOther lamPlus 0 μ → ∀ r,
      ψ (φ (Canon.KLR.juxtapose _ _ _ (σ x ⊗ₜ ρ y) * r * Canon.KLR.e _ s)) = 0 := by
    intro x y hxy r
    obtain ⟨d, hd⟩ := Canon.KLR.exists_shuffle_sum (P := extParams hQ.toOther lamPlus)
      (ν := embedContent (boxColour (0 : Fin (l + 1))) g 2)
      (ν' := embedContent (restColour (0 : Fin (l + 1))) μ l) s r
    rw [← Canon.KLR.juxtapose_mul_concatUnit (σ x ⊗ₜ ρ y), mul_assoc _ _ r, mul_assoc _ _
      (Canon.KLR.e _ s), hd, Finset.mul_sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun f _ => ?_
    obtain ⟨zl, hzl⟩ := exists_embedSeq_eq (strictMono_boxColour (j := (0 : Fin (l + 1))))
      f.leftSeq (pairwise_getRight_of_sublist S (hs ▸ leftPart_sublist f.1 s.1))
    obtain ⟨zr, hzr⟩ := exists_embedSeq_eq (strictMono_restColour (j := (0 : Fin (l + 1))))
      f.rightSeq (pairwise_getRight_of_sublist S (hs ▸ rightPart_sublist f.1 s.1))
    generalize d f = c
    rw [← mul_assoc, ← map_mul]
    induction c using TensorProduct.induction_on with
    | zero => simp
    | add c c' hc hc' => simp only [add_mul, mul_add, map_add, hc, hc', add_zero]
    | tmul a b =>
      obtain ⟨a, rfl⟩ := σ.surjective a
      obtain ⟨b, rfl⟩ := ρ.surjective b
      rw [← hzl, ← hzr, embedSeq, embedSeq,
        ← embedIso_e hQ.toOther g (redValue_boxColour 0 lamPlus),
        ← embedIso_e hQ.toOther μ (redValue_restColour 0 lamPlus), ← hσ, ← hρ,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, ← map_mul σ,
        ← map_mul σ, ← map_mul ρ, ← map_mul ρ, map_mul φ, hσ, hρ, ← boxJoin_tmul]
      refine hψ _ _ (by rw [← mul_assoc, mul_assoc, toSeq_mul_redUnit])
        (by rw [← mul_assoc, mul_assoc, toSeq_mul_redUnit]) ?_ _
      rcases hxy with hx | hy
      · exact Or.inl (mul_mem_boxKilledColours hx _)
      · refine Or.inr ?_
        have h' := mul_mul_mem_restKilled hy 1 (b * Canon.KLR.e _ zr.toSeq)
        rwa [one_mul] at h'
  induction hq using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨c, r', hc, rfl⟩ := hq
    intro r
    rw [← LinearMap.mem_ker, TensorProduct.map_ker (LinearMap.exact_subtype_mkQ _)
      (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _)
      (Submodule.mkQ_surjective _)] at hc
    obtain ⟨c₁, ⟨a₁, rfl⟩, c₂, ⟨a₂, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hc
    clear hc
    rw [mul_assoc (Canon.KLR.juxtapose _ _ _ _) r' r]
    generalize r' * r = r''
    rw [map_add, add_mul, add_mul, map_add, map_add]
    refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero 0)
    · induction a₁ using TensorProduct.induction_on with
      | zero => simp
      | add a a' ha ha' => simp only [map_add, add_mul, ha, ha', add_zero]
      | tmul x y =>
        obtain ⟨x, rfl⟩ := σ.surjective x
        obtain ⟨_, y, hy, rfl⟩ := y
        exact hpair x y (Or.inr hy) r''
    · induction a₂ using TensorProduct.induction_on with
      | zero => simp
      | add a a' ha ha' => simp only [map_add, add_mul, ha, ha', add_zero]
      | tmul x y =>
        obtain ⟨y, rfl⟩ := ρ.surjective y
        obtain ⟨_, x, hx, rfl⟩ := x
        exact hpair x y (Or.inl hx) r''
  | zero => intro r; simp
  | add a a' _ _ ha ha' =>
    intro r
    rw [add_mul, add_mul, map_add, map_add, ha r, ha' r, add_zero]
  | smul c a _ ha =>
    intro r
    rw [smul_mul_assoc, ← mul_smul_comm c a r]
    exact ha (c • r)

omit [Fintype I] in
include hν in
/-- What goes to zero in front, with the other strands' triples above, is killed. -/
theorem restTop_mul_mem_killed {lamPlus : Fin (l + 2) → I → ℕ}
    (hg' : Finsupp.toMultiset g = capContent C w₀ lamPlus (0 : Fin (l + 1)))
    (hcap : HasCapModules C Q D w₀ lamPlus 0 ν) {Z : RedAlgebra hQ.toOther lamPlus (μ + g)}
    (hZ : frontClass C Q D w₀ lamPlus ν (belowValue C Q w₀ lamPlus hν hg' hQ Z) = 0)
    {S : Triple (μ + g) (l + 2)}
    {s : Canon.KLR.Seq (embedContent (boxColour (0 : Fin (l + 1))) g 2 +
      embedContent (restColour (0 : Fin (l + 1))) μ l)} (hs : s.1 = S.toSeq.1) :
    restTop lamPlus μ g hQ *
        (Canon.KLR.weightCast (extParams hQ.toOther lamPlus)
          (embedContent_add (0 : Fin (l + 1)) μ g)).symm Z * Canon.KLR.e _ s ∈
      juxtaposedKilled hQ.toOther lamPlus 0 μ g (boxSubmodule C Q D w₀ lamPlus hg' hQ) := by
  set φ := Canon.KLR.weightCast (extParams hQ.toOther lamPlus)
    (embedContent_add (0 : Fin (l + 1)) μ g)
  set u' := redUnit hQ.toOther (lamPlus ∘ gapSkip (0 : Fin (l + 1))) μ
  have huu' : u' * u' = u' := (Canon.Stendhal.isIdempotentElem_redUnit _ _ _).eq
  have hφs : φ (Canon.KLR.e _ s) = Canon.KLR.e _ S.toSeq :=
    (Canon.KLR.weightCast_e _ _ _).trans (congrArg _ (Canon.KLR.Seq.ext hs))
  refine (frontClass_eq_zero_iff hν hg' hQ hcap hs (φ.symm Z)).1 ?_
  rw [map_mul φ, map_mul φ, hφs, AlgEquiv.apply_symm_apply, mul_assoc,
    show φ (restTop lamPlus μ g hQ) = boxJoin 0 lamPlus hQ.toOther μ g (1 ⊗ₜ (u' * u' * u')) by
      rw [boxJoin_tmul, map_one, huu', huu'],
    frontClass_restTop_mul, belowValue_mul_e, ← belowAction_frontClass, hZ, map_zero, smul_zero]

/-- The class above a triple of what goes to zero. -/
theorem classAt_mul_e_eq_zero (hcap : HasCapModules C Q D w₀ (Lam ∘ ⇑w⁻¹) 0 ν)
    {Z : RedAlgebra hQ.toOther (Lam ∘ ⇑w⁻¹) (μ + g)}
    (hZ : frontClass C Q D w₀ (Lam ∘ ⇑w⁻¹) ν
      (belowValue C Q w₀ (Lam ∘ ⇑w⁻¹) hν (capContent_comp Lam g hg h₀) hQ Z) = 0)
    (S : Triple (μ + g) (l + 2)) :
    classAt C Q hQ Lam μ g D w₀ hg h₀ h₁
      (Z * Canon.KLR.e (extParams hQ.toOther (Lam ∘ ⇑w⁻¹)) S.toSeq) = 0 := by
  set φ := Canon.KLR.weightCast (extParams hQ.toOther (Lam ∘ ⇑w⁻¹))
    (embedContent_add (0 : Fin (l + 1)) μ g)
  let s : Canon.KLR.Seq (embedContent (boxColour (0 : Fin (l + 1))) g 2 +
      embedContent (restColour (0 : Fin (l + 1))) μ l) :=
    ⟨S.toSeq.1, S.toSeq.2.trans (congrArg _ (embedContent_add (0 : Fin (l + 1)) μ g).symm)⟩
  have hs : φ (Canon.KLR.e _ s) = Canon.KLR.e _ S.toSeq := Canon.KLR.weightCast_e _ _ _
  set u' := redUnit hQ.toOther ((Lam ∘ ⇑w⁻¹) ∘ gapSkip (0 : Fin (l + 1))) μ
  have huu' : u' * u' = u' := (Canon.Stendhal.isIdempotentElem_redUnit _ _ _).eq
  have hK := restTop_mul_mem_killed hQ hν (capContent_comp Lam g hg h₀) hcap hZ (s := s) (S := S)
    rfl
  set q := restTop (Lam ∘ ⇑w⁻¹) μ g hQ * φ.symm Z * Canon.KLR.e _ s
  have hφq : φ q = boxJoin 0 (Lam ∘ ⇑w⁻¹) hQ.toOther μ g (1 ⊗ₜ u') *
      (Z * Canon.KLR.e _ S.toSeq) := by
    rw [map_mul φ, map_mul φ, hs, AlgEquiv.apply_symm_apply, mul_assoc, boxJoin_tmul, map_one]
  have h0 := map_killed_eq_zero hQ (classAt C Q hQ Lam μ g D w₀ hg h₀ h₁)
    (fun A B hA hB hAB => classAt_boxJoin_mul_eq_zero hQ Lam hg h₀ h₁ hν hA hB hAB)
    (s := s) (S := S) rfl hK 1
  have hss : φ (q * 1 * Canon.KLR.e _ s) = φ q := by
    rw [mul_one, mul_assoc, Canon.KLR.e_mul_self]
  rw [hss, hφq, ← classAt_boxJoin_redUnit_mul, ← mul_assoc, ← boxJoin_mul_tmul, mul_one, huu',
    classAt_boxJoin_redUnit_mul] at h0
  exact h0

/-- **What goes to zero is killed by the induction.** -/
theorem inducedClass_eq_zero (hcap : HasCapModules C Q D w₀ (Lam ∘ ⇑w⁻¹) 0 ν)
    (z : WholeAlgebra hQ Lam μ g)
    (hz : bridgeMap C Q hQ Lam μ g D w₀ hg h₀ h₁ hν z = 0) :
    inducedClass (hf := isIdempotentElem_pairIdem hQ Lam μ g w)
      (j := firstBlock (finP hQ.toOther Lam) (endsWeight l g) (restWeight l μ))
      (he := isIdempotentElem_wholeIdem hQ Lam μ g w) (sourceGen C Q hQ Lam μ g D w₀ hg w) z =
        0 := by
  rw [← classAt_fullColours hQ Lam hg h₀ h₁, ← classAt_mul_redUnit, redUnit, Finset.mul_sum,
    map_sum]
  exact Finset.sum_eq_zero fun S _ => classAt_mul_e_eq_zero hQ Lam hg h₀ h₁ hν hcap hz S

end FloerLinks.Webster.CupFirst

end
