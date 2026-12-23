/-
The cup form on the classes which are exact on both halves.
-/
import Canon.Lemmas.BordismPresentation.Signature.Wall.Classes
import Canon.Lemmas.BordismPresentation.Signature.Wall.Duality

/-!
# Classes exact on both halves

Let a chain `z` of degree four, with boundary in `S`, be the sum of a chain in `A` and a chain in
`B`, and let a class be `δα` on `A` and `δβ` on `B`.  Its square is the value of `(α - β) ⌣ α` on
a cycle in `S ∩ A ∩ B` which bounds in `S ∩ A`.  Hence, when each one-cocycle of `A ∩ B` has, on
the cycles of `S ∩ A ∩ B`, the values of a cocycle of `S ∩ A`, the cup form vanishes on these
classes.

## Main results

* `BordismPresentation.SignatureLayer.exists_split_boundary`.
* `BordismPresentation.SignatureLayer.linearCombination_cup_eq_of_periods`.
* `BordismPresentation.SignatureLayer.cupForm_self_eq_neg`.
* `BordismPresentation.SignatureLayer.cupForm_self_eq_zero_of_extend`.
* `BordismPresentation.SignatureLayer.sigPos_sub_sigNeg_exactClasses_eq_zero`.
-/

open Set Module AlgebraicTopology

noncomputable section

namespace BordismPresentation.SignatureLayer

/-- The boundary of the part in `A` of a chain with boundary in `S` is the sum of a chain in
`S ∩ A` and a chain in `A ∩ B`, which have opposite boundaries in `S ∩ A ∩ B`. -/
theorem exists_split_boundary {X : Type} [TopologicalSpace X] {S A B : Set X} {n : ℕ}
    {z a b : singularChain X n}
    (hz : singularChainBoundary X n z ∈ singularChainsIn X S (n - 1)) (hab : z = a + b)
    (ha : a ∈ singularChainsIn X A n) (hb : b ∈ singularChainsIn X B n) :
    ∃ s ∈ singularChainsIn X (S ∩ A) (n - 1), ∃ c ∈ singularChainsIn X (A ∩ B) (n - 1),
      singularChainBoundary X n a = s + c ∧
        singularChainBoundary X (n - 1) c = -singularChainBoundary X (n - 1) s ∧
        singularChainBoundary X (n - 1) c ∈ singularChainsIn X (S ∩ A ∩ B) (n - 1 - 1) := by
  have hdaA := singularChainBoundary_mem_singularChainsIn ha
  obtain ⟨s, hs, c, hc, hsc⟩ := Submodule.mem_sup.1 (mem_sup_inter_of_eq_add hdaA hz
    (Submodule.neg_mem _ (singularChainBoundary_mem_singularChainsIn hb))
    (show singularChainBoundary X n a =
      singularChainBoundary X n z + -singularChainBoundary X n b by rw [hab, map_add]; abel))
  rw [inter_comm A S] at hs
  have hσs := congrArg (singularChainBoundary X (n - 1)) hsc
  rw [map_add, singularChainBoundary_pred_singularChainBoundary] at hσs
  refine ⟨s, hs, c, hc, hsc.symm, eq_neg_of_add_eq_zero_right hσs,
    singularChainsIn_mono (inter_subset_inter subset_rfl inter_subset_right) _
      (mem_singularChainsIn_inter (S := S ∩ A) (T := A ∩ B) ?_
        (singularChainBoundary_mem_singularChainsIn hc))⟩
  rw [eq_neg_of_add_eq_zero_right hσs]
  exact Submodule.neg_mem _ (singularChainBoundary_mem_singularChainsIn hs)

/-- On a cycle in `T` the value of a product of one-cochains, the second closed on `T`, depends
on the first only through its values on the cycles of `T`. -/
theorem linearCombination_cup_eq_of_periods {X : Type} [TopologicalSpace X] {T : Set X}
    {θ θ' ω : singularCochain X ℝ 1}
    (h : ∀ d ∈ singularChainsIn X T 1, singularChainBoundary X 1 d = 0 →
      Finsupp.linearCombination ℤ θ d = Finsupp.linearCombination ℤ θ' d)
    (hω : IsVanishingOn (singularCoboundary ℝ X ℝ 1 ω) T) {σ : singularChain X (1 + 1)}
    (hσ : σ ∈ singularChainsIn X T (1 + 1))
    (hσ0 : singularChainBoundary X (1 + 1) σ = 0) :
    Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℝ ℝ) 1 1 (1 + 1) θ ω) σ =
      Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℝ ℝ) 1 1 (1 + 1) θ' ω) σ := by
  obtain ⟨η, hη⟩ := exists_isVanishingOn_sub_coboundary (A := T) (φ := θ - θ')
    fun d hd hdd => by rw [linearCombination_sub_cochain, h d hd hdd, sub_self]
  let m := LinearMap.mul ℝ ℝ
  have h3 := (hη.cochainCupAux_left m 1 (1 + 1) ω).linearCombination_eq_zero hσ
  rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, linearCombination_sub_cochain,
    linearCombination_sub_cochain] at h3
  have h4 := linearCombination_cochainCupAux_boundary (R := ℝ) m
    (show (1 + 1 : ℕ) = 0 + 1 + 1 from rfl) η ω σ
  rw [((hω.cochainCupAux_right m 0 _ η)).linearCombination_eq_zero hσ, smul_zero, add_zero, hσ0,
    map_zero] at h4
  rw [← h4, sub_zero, sub_eq_zero] at h3
  exact h3

variable {X : Type} [TopologicalSpace X] {S A B : Set X}
  {z a b : singularChain X (1 + 1 + (1 + 1))}
  (hz : singularChainBoundary X (1 + 1 + (1 + 1)) z ∈
    singularChainsIn X S (1 + 1 + (1 + 1) - 1))

include hz

/-- The square of a class which is `δα` on `A` and `δβ` on `B` is minus the value of
`(α - β) ⌣ α` on the boundary of the part `c` in `A ∩ B` of the boundary of the chain in `A`. -/
theorem cupForm_self_eq_neg (hab : z = a + b)
    (ha : a ∈ singularChainsIn X A (1 + 1 + (1 + 1)))
    (hb : b ∈ singularChainsIn X B (1 + 1 + (1 + 1)))
    {s c : singularChain X (1 + 1 + (1 + 1) - 1)}
    (hs : s ∈ singularChainsIn X (S ∩ A) (1 + 1 + (1 + 1) - 1))
    (hc : c ∈ singularChainsIn X (A ∩ B) (1 + 1 + (1 + 1) - 1))
    (hsc : singularChainBoundary X (1 + 1 + (1 + 1)) a = s + c)
    {φ : relativeCocycles ℝ X ℝ S (1 + 1)} {α β : singularCochain X ℝ 1}
    (hα : IsVanishingOn (φ.1 - singularCoboundary ℝ X ℝ 1 α) A)
    (hβ : IsVanishingOn (φ.1 - singularCoboundary ℝ X ℝ 1 β) B) :
    cupForm hz (Submodule.Quotient.mk φ) (Submodule.Quotient.mk φ) =
      -Finsupp.linearCombination ℤ
          (cochainCupAux (LinearMap.mul ℝ ℝ) 1 1 (1 + 1 + (1 + 1) - 1 - 1) (α - β) α)
        (singularChainBoundary X (1 + 1 + (1 + 1) - 1) c) := by
  have hφd : singularCoboundary ℝ X ℝ (1 + 1) φ.1 = 0 := φ.2.2
  have hφS : IsVanishingOn φ.1 S := mem_relativeCochains_iff_forall.1 φ.2.1
  let m := LinearMap.mul ℝ ℝ
  let γ := α - β
  have hγ : IsVanishingOn (singularCoboundary ℝ X ℝ 1 γ) (A ∩ B) := by
    rw [show singularCoboundary ℝ X ℝ 1 γ = (φ.1 - singularCoboundary ℝ X ℝ 1 β) -
      (φ.1 - singularCoboundary ℝ X ℝ 1 α) by rw [map_sub]; abel]
    exact (hβ.mono inter_subset_right).sub (hα.mono inter_subset_left)
  -- the square of a cocycle which is a coboundary on a chain
  have hsq : ∀ (T : Set X) (θ : singularCochain X ℝ 1) (d : singularChain X (1 + 1 + (1 + 1))),
      IsVanishingOn (φ.1 - singularCoboundary ℝ X ℝ 1 θ) T → d ∈ singularChainsIn X T _ →
        Finsupp.linearCombination ℤ (cochainCupAux m (1 + 1) (1 + 1) _ φ.1 φ.1) d =
          Finsupp.linearCombination ℤ (cochainCupAux m 1 (1 + 1) (1 + 1 + (1 + 1) - 1) θ φ.1)
            (singularChainBoundary X (1 + 1 + (1 + 1)) d) := by
    intro T θ d hθ hd
    have h1 := (hθ.cochainCupAux_left m (1 + 1) (1 + 1 + (1 + 1)) φ.1).linearCombination_eq_zero hd
    rw [map_sub, LinearMap.sub_apply, linearCombination_sub_cochain, sub_eq_zero] at h1
    rw [h1, linearCombination_cochainCupAux_boundary (R := ℝ) m
      (show (1 + 1 + (1 + 1) : ℕ) = 1 + (1 + 1) + 1 by norm_num) θ φ.1 d, hφd, map_zero,
      linearCombination_zero_cochain, smul_zero, add_zero]
  rw [cupForm_mk, hab, map_add, hsq A α a hα ha, hsq B β b hβ hb,
    show singularChainBoundary X (1 + 1 + (1 + 1)) b =
      singularChainBoundary X (1 + 1 + (1 + 1)) z -
        singularChainBoundary X (1 + 1 + (1 + 1)) a by rw [hab, map_add]; abel,
    map_sub, (hφS.cochainCupAux_right m 1 _ β).linearCombination_eq_zero hz, zero_sub,
    ← sub_eq_add_neg, ← linearCombination_sub_cochain, ← LinearMap.sub_apply, ← map_sub,
    hsc, map_add,
    (hφS.cochainCupAux_right m 1 _ γ).linearCombination_eq_zero
      (singularChainsIn_mono inter_subset_left _ hs), zero_add]
  have h1 := (hα.cochainCupAux_right m 1 (1 + 1 + (1 + 1) - 1) γ).linearCombination_eq_zero
    (singularChainsIn_mono inter_subset_left _ hc)
  rw [map_sub, linearCombination_sub_cochain, sub_eq_zero] at h1
  have h2 := linearCombination_cochainCupAux_boundary (R := ℝ) m
    (show (1 + 1 + (1 + 1) - 1 : ℕ) = 1 + 1 + 1 from rfl) γ α c
  rw [(hγ.cochainCupAux_left m 1 _ α).linearCombination_eq_zero hc, zero_add, pow_one,
    neg_smul, one_zsmul] at h2
  rw [h2, neg_neg]
  exact h1

/-- **The square of a class exact on both halves vanishes** when the cocycles of the seam extend
over `S ∩ A`. -/
theorem cupForm_self_eq_zero_of_extend (hab : z = a + b)
    (ha : a ∈ singularChainsIn X A (1 + 1 + (1 + 1)))
    (hb : b ∈ singularChainsIn X B (1 + 1 + (1 + 1)))
    (hext : ∀ γ : singularCochain X ℝ 1,
      IsVanishingOn (singularCoboundary ℝ X ℝ 1 γ) (A ∩ B) →
        ∃ γ' : singularCochain X ℝ 1, IsVanishingOn (singularCoboundary ℝ X ℝ 1 γ') (S ∩ A) ∧
          ∀ c ∈ singularChainsIn X (S ∩ A ∩ B) 1, singularChainBoundary X 1 c = 0 →
            Finsupp.linearCombination ℤ γ' c = Finsupp.linearCombination ℤ γ c)
    {x : relativeCohomology ℝ X ℝ S (1 + 1)} (hxA : x ∈ exactClasses S A 1)
    (hxB : x ∈ exactClasses S B 1) : cupForm hz x x = 0 := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨α, hα⟩ := mem_exactClasses_iff.1 hxA
  obtain ⟨β, hβ⟩ := mem_exactClasses_iff.1 hxB
  have hφd : singularCoboundary ℝ X ℝ (1 + 1) φ.1 = 0 := φ.2.2
  have hφS : IsVanishingOn φ.1 S := mem_relativeCochains_iff_forall.1 φ.2.1
  let m := LinearMap.mul ℝ ℝ
  let γ := α - β
  have hαS : ∀ T ⊆ S ∩ A, IsVanishingOn (singularCoboundary ℝ X ℝ 1 α) T := fun T hT => by
    rw [show singularCoboundary ℝ X ℝ 1 α = φ.1 - (φ.1 - singularCoboundary ℝ X ℝ 1 α) by abel]
    exact (hφS.mono fun y hy => (hT hy).1).sub (hα.mono fun y hy => (hT hy).2)
  have hγ : IsVanishingOn (singularCoboundary ℝ X ℝ 1 γ) (A ∩ B) := by
    rw [show singularCoboundary ℝ X ℝ 1 γ = (φ.1 - singularCoboundary ℝ X ℝ 1 β) -
      (φ.1 - singularCoboundary ℝ X ℝ 1 α) by rw [map_sub]; abel]
    exact (hβ.mono inter_subset_right).sub (hα.mono inter_subset_left)
  obtain ⟨s, hs, c, hc, hsc, hσs, hσT⟩ := exists_split_boundary hz hab ha hb
  rw [cupForm_self_eq_neg hz hab ha hb hs hc hsc hα hβ, neg_eq_zero]
  -- move to a cocycle which extends
  obtain ⟨γ', hγ'd, hγ'⟩ := hext γ hγ
  have h3 := linearCombination_cup_eq_of_periods (θ := γ') (θ' := γ) (ω := α) hγ'
    (hαS _ inter_subset_left) hσT (singularChainBoundary_pred_singularChainBoundary _ c)
  rw [← h3, hσs, map_neg, neg_eq_zero, linearCombination_cochainCupAux_boundary (R := ℝ) m
      (show (1 + 1 + (1 + 1) - 1 : ℕ) = 1 + 1 + 1 from rfl) γ' α s,
    (hγ'd.cochainCupAux_left m 1 _ α).linearCombination_eq_zero hs,
    (((hαS _ subset_rfl).cochainCupAux_right m 1 _ γ')).linearCombination_eq_zero hs, smul_zero,
    add_zero]

/-- The classes exact on both halves contribute nothing to the signature when the cocycles of
the seam extend over `S ∩ A`. -/
theorem sigPos_sub_sigNeg_exactClasses_eq_zero (hab : z = a + b)
    (ha : a ∈ singularChainsIn X A (1 + 1 + (1 + 1)))
    (hb : b ∈ singularChainsIn X B (1 + 1 + (1 + 1)))
    (hext : ∀ γ : singularCochain X ℝ 1,
      IsVanishingOn (singularCoboundary ℝ X ℝ 1 γ) (A ∩ B) →
        ∃ γ' : singularCochain X ℝ 1, IsVanishingOn (singularCoboundary ℝ X ℝ 1 γ') (S ∩ A) ∧
          ∀ c ∈ singularChainsIn X (S ∩ A ∩ B) 1, singularChainBoundary X 1 c = 0 →
            Finsupp.linearCombination ℤ γ' c = Finsupp.linearCombination ℤ γ c) :
    (sigPos ((cupForm hz).toQuadraticMap.restrict
        (exactClasses S A 1 ⊓ exactClasses S B 1)) : ℤ) -
      sigNeg ((cupForm hz).toQuadraticMap.restrict
        (exactClasses S A 1 ⊓ exactClasses S B 1)) = 0 := by
  have h0 : (cupForm hz).toQuadraticMap.restrict
      (exactClasses S A 1 ⊓ exactClasses S B 1) = 0 :=
    QuadraticMap.ext fun x => cupForm_self_eq_zero_of_extend hz hab ha hb hext x.2.1 x.2.2
  rw [h0, QuadraticForm.sigPos_zero, QuadraticForm.sigNeg_zero, sub_self]

end BordismPresentation.SignatureLayer
