/-
The cup form on the classes which are exact on both halves, when the cocycles of the seam split.
-/
import Canon.Lemmas.BordismPresentation.Signature.Wall.Vanishing

/-!
# Split cocycles of the seam

Let a chain with boundary in `S` be cut into a part in `A` and a part in `B`.  A cocycle of the
seam splits when on the cycles of `S ∩ A ∩ B` it is a cocycle of `S ∩ A` minus a cocycle of the
seam which has there the values of a cocycle of `S ∩ B`.
If the cocycles of the seam which are differences of cocycles of the two outer halves split, the
cup form vanishes on the classes exact on both halves.

## Main definitions

* `BordismPresentation.SignatureLayer.SplitsOnSeam S A B`.

## Main results

* `BordismPresentation.SignatureLayer.cupForm_self_eq_zero_of_split`,
  `BordismPresentation.SignatureLayer.sigPos_sub_sigNeg_exactClasses_eq_zero_of_split`.
-/

open Set Module AlgebraicTopology

noncomputable section

namespace BordismPresentation.SignatureLayer

variable {X : Type} [TopologicalSpace X] {S A B : Set X}
  {z a b : singularChain X (1 + 1 + (1 + 1))}

/-- A cocycle of the seam `A ∩ B` which is the difference of cocycles of `S ∩ A` and of `S ∩ B`
splits: on the cycles of `S ∩ A ∩ B` it is a cocycle of `S ∩ A` minus a cocycle of the seam which
has there the values of a cocycle of `S ∩ B`. -/
def SplitsOnSeam (S A B : Set X) : Prop :=
  ∀ α β : singularCochain X ℝ 1, IsVanishingOn (singularCoboundary ℝ X ℝ 1 α) (S ∩ A) →
    IsVanishingOn (singularCoboundary ℝ X ℝ 1 β) (S ∩ B) →
    IsVanishingOn (singularCoboundary ℝ X ℝ 1 (α - β)) (A ∩ B) →
    ∃ μ π ν : singularCochain X ℝ 1,
      IsVanishingOn (singularCoboundary ℝ X ℝ 1 μ) (S ∩ A) ∧
      IsVanishingOn (singularCoboundary ℝ X ℝ 1 π) (A ∩ B) ∧
      IsVanishingOn (singularCoboundary ℝ X ℝ 1 ν) (S ∩ B) ∧
      ∀ d ∈ singularChainsIn X (S ∩ A ∩ B) 1, singularChainBoundary X 1 d = 0 →
        Finsupp.linearCombination ℤ (α - β) d = Finsupp.linearCombination ℤ (μ - π) d ∧
          Finsupp.linearCombination ℤ π d = Finsupp.linearCombination ℤ ν d

variable (hz : singularChainBoundary X (1 + 1 + (1 + 1)) z ∈
  singularChainsIn X S (1 + 1 + (1 + 1) - 1))

/-- The product of two cocycles of a set vanishes on the boundaries of its chains. -/
theorem linearCombination_cup_boundary_eq_zero {T : Set X} {θ ω : singularCochain X ℝ 1}
    (hθ : IsVanishingOn (singularCoboundary ℝ X ℝ 1 θ) T)
    (hω : IsVanishingOn (singularCoboundary ℝ X ℝ 1 ω) T) {d : singularChain X (1 + 1 + 1)}
    (hd : d ∈ singularChainsIn X T (1 + 1 + 1)) :
    Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℝ ℝ) 1 1 (1 + 1) θ ω)
      (singularChainBoundary X (1 + 1 + 1) d) = 0 := by
  rw [linearCombination_cochainCupAux_boundary (R := ℝ) (LinearMap.mul ℝ ℝ)
      (show (1 + 1 + 1 : ℕ) = 1 + 1 + 1 from rfl) θ ω d,
    (hθ.cochainCupAux_left (LinearMap.mul ℝ ℝ) 1 _ ω).linearCombination_eq_zero hd,
    (hω.cochainCupAux_right (LinearMap.mul ℝ ℝ) 1 _ θ).linearCombination_eq_zero hd, smul_zero,
    add_zero]

/-- **The square of a class exact on both halves vanishes** when the cocycles of the seam
split. -/
theorem cupForm_self_eq_zero_of_split (hab : z = a + b)
    (ha : a ∈ singularChainsIn X A (1 + 1 + (1 + 1)))
    (hb : b ∈ singularChainsIn X B (1 + 1 + (1 + 1))) (hsplit : SplitsOnSeam S A B)
    {x : relativeCohomology ℝ X ℝ S (1 + 1)} (hxA : x ∈ exactClasses S A 1)
    (hxB : x ∈ exactClasses S B 1) : cupForm hz x x = 0 := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨α, hα⟩ := mem_exactClasses_iff.1 hxA
  obtain ⟨β, hβ⟩ := mem_exactClasses_iff.1 hxB
  have hφS : IsVanishingOn φ.1 S := mem_relativeCochains_iff_forall.1 φ.2.1
  have hclosed : ∀ {T : Set X} (θ : singularCochain X ℝ 1),
      IsVanishingOn (φ.1 - singularCoboundary ℝ X ℝ 1 θ) T →
        IsVanishingOn (singularCoboundary ℝ X ℝ 1 θ) (S ∩ T) := fun θ hθ => by
    rw [show singularCoboundary ℝ X ℝ 1 θ = φ.1 - (φ.1 - singularCoboundary ℝ X ℝ 1 θ) by abel]
    exact (hφS.mono inter_subset_left).sub (hθ.mono inter_subset_right)
  have hαS := hclosed α hα
  have hβS := hclosed β hβ
  have hγ : IsVanishingOn (singularCoboundary ℝ X ℝ 1 (α - β)) (A ∩ B) := by
    rw [show singularCoboundary ℝ X ℝ 1 (α - β) = (φ.1 - singularCoboundary ℝ X ℝ 1 β) -
      (φ.1 - singularCoboundary ℝ X ℝ 1 α) by rw [map_sub]; abel]
    exact (hβ.mono inter_subset_right).sub (hα.mono inter_subset_left)
  obtain ⟨s, hs, c, hc, hsc, hσs, hσT⟩ := exists_split_boundary hz hab ha hb
  rw [cupForm_self_eq_neg hz hab ha hb hs hc hsc hα hβ, neg_eq_zero]
  obtain ⟨μ, π, ν, hμ, hπ, hν, hper⟩ := hsplit α β hαS hβS hγ
  -- the part of the boundary over the second half
  obtain ⟨t, ht⟩ : ∃ t, t = singularChainBoundary X (1 + 1 + (1 + 1)) z - s := ⟨_, rfl⟩
  have htS : t ∈ singularChainsIn X (S ∩ B) (1 + 1 + (1 + 1) - 1) := by
    refine mem_singularChainsIn_inter
      (ht ▸ Submodule.sub_mem _ hz (singularChainsIn_mono inter_subset_left _ hs)) ?_
    rw [show t = singularChainBoundary X (1 + 1 + (1 + 1)) b + c by
      rw [ht, hab, map_add, hsc]; abel]
    exact Submodule.add_mem _ (singularChainBoundary_mem_singularChainsIn hb)
      (singularChainsIn_mono inter_subset_right _ hc)
  have hσt : singularChainBoundary X (1 + 1 + (1 + 1) - 1) c =
      singularChainBoundary X (1 + 1 + (1 + 1) - 1) t := by
    rw [ht, map_sub, singularChainBoundary_pred_singularChainBoundary, zero_sub, ← hσs]
  have hσ0 := singularChainBoundary_pred_singularChainBoundary (X := X)
    (1 + 1 + (1 + 1) - 1) c
  have hT₁ : S ∩ A ∩ B ⊆ S ∩ A := inter_subset_left
  have hT₂ : S ∩ A ∩ B ⊆ S ∩ B := fun y hy => ⟨hy.1.1, hy.2⟩
  let V := fun θ ω : singularCochain X ℝ 1 => Finsupp.linearCombination ℤ
    (cochainCupAux (LinearMap.mul ℝ ℝ) 1 1 (1 + 1) θ ω)
    (singularChainBoundary X (1 + 1 + (1 + 1) - 1) c)
  have hVsub : ∀ θ θ' ω, V (θ - θ') ω = V θ ω - V θ' ω := fun θ θ' ω => by
    simp only [V, map_sub, LinearMap.sub_apply, linearCombination_sub_cochain]
  have hVsub' : ∀ θ ω ω', V θ (ω - ω') = V θ ω - V θ ω' := fun θ ω ω' => by
    simp only [V, map_sub, linearCombination_sub_cochain]
  show V (α - β) α = 0
  have e₁ : V (α - β) α = V μ α - V π α := (linearCombination_cup_eq_of_periods
    (θ := α - β) (θ' := μ - π) (ω := α) (fun d hd hd0 => (hper d hd hd0).1) (hαS.mono hT₁)
    hσT hσ0).trans (hVsub μ π α)
  have e₂ : V μ α = 0 := by
    simp only [V]
    rw [hσs, map_neg, linearCombination_cup_boundary_eq_zero hμ hαS hs, neg_zero]
  have e₃ : V π (α - β) = 0 := linearCombination_cup_boundary_eq_zero hπ hγ hc
  have e₄ : V π β = 0 := by
    refine (linearCombination_cup_eq_of_periods (θ := π) (θ' := ν) (ω := β)
      (fun d hd hd0 => (hper d hd hd0).2) (hβS.mono hT₂) hσT hσ0).trans ?_
    rw [hσt]
    exact linearCombination_cup_boundary_eq_zero hν hβS htS
  rw [hVsub', e₄, sub_zero] at e₃
  rw [e₁, e₂, e₃, sub_zero]

/-- The classes exact on both halves contribute nothing to the signature when the cocycles of
the seam split. -/
theorem sigPos_sub_sigNeg_exactClasses_eq_zero_of_split (hab : z = a + b)
    (ha : a ∈ singularChainsIn X A (1 + 1 + (1 + 1)))
    (hb : b ∈ singularChainsIn X B (1 + 1 + (1 + 1))) (hsplit : SplitsOnSeam S A B) :
    (sigPos ((cupForm hz).toQuadraticMap.restrict
        (exactClasses S A 1 ⊓ exactClasses S B 1)) : ℤ) -
      sigNeg ((cupForm hz).toQuadraticMap.restrict
        (exactClasses S A 1 ⊓ exactClasses S B 1)) = 0 := by
  rw [show (cupForm hz).toQuadraticMap.restrict (exactClasses S A 1 ⊓ exactClasses S B 1) = 0 from
    QuadraticMap.ext fun x => cupForm_self_eq_zero_of_split hz hab ha hb hsplit x.2.1 x.2.2,
    QuadraticForm.sigPos_zero, QuadraticForm.sigNeg_zero, sub_self]

end BordismPresentation.SignatureLayer
