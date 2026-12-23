import Canon.FoamCategories.Webster.Proofs.CupMiddle.Span
import Canon.FoamCategories.Webster.Proofs.CupSlide.BlockSlide

/-!
# The box of a cup at a gap with a red strand on one side

When the content on one side of the box has a red strand of its own, the diagrams of the box in
the middle are, above the unit of that split, those of the box with the strand next to it, and so
is what is killed. Above the arrangements between the red ends the split is no condition if the
strand is next to the box at the maximum.

## Main statements

* `FloerLinks.Webster.CupMiddle.gapMap_inMiddle_mul_slideTop`,
  `FloerLinks.Webster.CupMiddle.gapMap_inMiddle_mul_slideBottom`: the two sides.
* `FloerLinks.Webster.CupMiddle.slideTop_mul_mem`,
  `FloerLinks.Webster.CupMiddle.slideBottom_mul_mem`: what is killed.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

universe u v

namespace FloerLinks.Webster.RedKLR

open Canon.KLR
open scoped TensorProduct

variable {J : Type u} {D : Canon.CartanDatum J} {k : Type v} [Field k]
  {P : Canon.KLRParameters D k} {ν₁ β ν₃ : J →₀ ℕ} {c : J}

/-- Identifications of weights compose. -/
theorem weightCast_trans {μ ν ρ : J →₀ ℕ} (h : μ = ν) (h' : ν = ρ) (r : KLRAlgebra P μ) :
    weightCast P h' (weightCast P h r) = weightCast P (h.trans h') r := by
  subst h
  subst h'
  rfl

/-- An identification of the weight of a left part. -/
theorem juxtapose_weightCast_left {μ ν ν' : J →₀ ℕ} (h : μ = ν) (a : KLRAlgebra P μ)
    (b : KLRAlgebra P ν') :
    juxtapose P ν ν' (weightCast P h a ⊗ₜ b) =
      weightCast P (congrArg (· + ν') h) (juxtapose P μ ν' (a ⊗ₜ b)) := by
  subst h
  rfl

/-- An identification of the weight of a right part. -/
theorem juxtapose_weightCast_right {μ ν ν' : J →₀ ℕ} (h : μ = ν) (a : KLRAlgebra P ν')
    (b : KLRAlgebra P μ) :
    juxtapose P ν' ν (a ⊗ₜ weightCast P h b) =
      weightCast P (congrArg (ν' + ·) h) (juxtapose P ν' μ (a ⊗ₜ b)) := by
  subst h
  rfl

variable (ν₁ β ν₃ c) in
/-- A strand on the right of a part may count as one beyond it. -/
theorem split_right :
    ν₁ + (β + (Finsupp.single c 1 + ν₃)) = ν₁ + ((β + Finsupp.single c 1) + ν₃) := by
  rw [add_assoc β]

variable (ν₁ β ν₃ c) in
/-- A strand on the left of a part may count as one before it. -/
theorem split_left :
    (ν₁ + Finsupp.single c 1) + (β + ν₃) = ν₁ + ((β + Finsupp.single c 1) + ν₃) := by
  abel

/-- A part with a strand on its right, between two others. -/
theorem juxtapose_juxtapose_right (u₁ : KLRAlgebra P ν₁) (a : KLRAlgebra P β)
    (b : KLRAlgebra P (Finsupp.single c 1)) (u₃ : KLRAlgebra P ν₃) :
    juxtapose P ν₁ _ (u₁ ⊗ₜ juxtapose P _ ν₃ (juxtapose P β _ (a ⊗ₜ b) ⊗ₜ u₃)) =
      weightCast P (split_right ν₁ β ν₃ c) (juxtapose P ν₁ _
        (u₁ ⊗ₜ juxtapose P β _ (a ⊗ₜ juxtapose P _ ν₃ (b ⊗ₜ u₃)))) := by
  rw [juxtapose_assoc, juxtapose_weightCast_right]

/-- A part with a strand on its left, between two others. -/
theorem juxtapose_besideStrand (u₁ : KLRAlgebra P ν₁) (a : KLRAlgebra P β)
    (u₃ : KLRAlgebra P ν₃) :
    juxtapose P ν₁ _ (u₁ ⊗ₜ juxtapose P _ ν₃ (besideStrand c a ⊗ₜ u₃)) =
      weightCast P (split_left ν₁ β ν₃ c) (juxtapose P _ _
        (juxtapose P ν₁ (Finsupp.single c 1) (u₁ ⊗ₜ 1) ⊗ₜ juxtapose P β ν₃ (a ⊗ₜ u₃))) := by
  rw [besideStrand, juxtapose_weightCast_left, juxtapose_assoc P (Finsupp.single c 1),
    juxtapose_assoc P ν₁, weightCast_trans, weightCast_trans, juxtapose_weightCast_right]

end FloerLinks.Webster.RedKLR

namespace FloerLinks.Webster.CupMiddle

open FoamCat.Webster KLR KLR.CupCap QuantumGroup
open Canon.Stendhal (extParams redContent)
open FloerLinks.Webster.Stendhal (boxLabels)
open Canon.KLR (weightCast juxtapose)
open FloerLinks.Webster.RedKLR FloerLinks.Webster.RedStrip
open scoped TensorProduct

variable {I : Type u} {l : ℕ} {lam lam' : Fin (l + 2) → I → ℕ} {π : Equiv.Perm (Fin (l + 2))}
  {j : Fin (l + 1)} {ν : Multiset I} {g N : I →₀ ℕ}

section Middle

variable {k : Type v} [Field k] {D : Canon.CartanDatum I} {P : Canon.KLRParameters D k}
  {c : Multiset I} (x : CapPlace lam' j ν) (hg : Finsupp.toMultiset g = c)
  (hN : Finsupp.toMultiset N = ν + c) {β : I ⊕ ℕ →₀ ℕ}
  (hβ : embedContent (pairColour π j) g 2 = β) {rc : Fin (l + 2)}

/-- The two maps to the block differ by identifications of the weights. -/
theorem gapMap_eq_slideMap {ν₁ ν₃ : I ⊕ ℕ →₀ ℕ}
    (hsplit : ν₁ + ((β + Finsupp.single (Sum.inr (rc : ℕ)) 1) + ν₃) = redContent N (l + 2))
    (he : gapLeft π x + (embedContent (pairColour π j) g 2 + gapRight π x) =
      ν₁ + ((β + Finsupp.single (Sum.inr (rc : ℕ)) 1) + ν₃))
    (y : Canon.KLR.KLRAlgebra (extParams P lam)
      (gapLeft π x + (embedContent (pairColour π j) g 2 + gapRight π x))) :
    gapMap lam π P x hg hN y =
      slideMap P lam rc hsplit (weightCast (extParams P lam) he y) := by
  rw [gapMap_apply, slideMap, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, weightCast_trans]
  rfl

include hβ in
/-- The weights with the strand on the right. -/
theorem split_gap_right {ν₃ : I ⊕ ℕ →₀ ℕ}
    (hc : gapRight π x = Finsupp.single (Sum.inr (rc : ℕ)) 1 + ν₃) :
    gapLeft π x + (embedContent (pairColour π j) g 2 + gapRight π x) =
      gapLeft π x + ((β + Finsupp.single (Sum.inr (rc : ℕ)) 1) + ν₃) := by
  rw [hβ, hc, add_assoc β]

include hβ in
/-- The weights with the strand on the left. -/
theorem split_gap_left {ν₁ : I ⊕ ℕ →₀ ℕ}
    (hc : gapLeft π x = ν₁ + Finsupp.single (Sum.inr (rc : ℕ)) 1) :
    gapLeft π x + (embedContent (pairColour π j) g 2 + gapRight π x) =
      ν₁ + ((β + Finsupp.single (Sum.inr (rc : ℕ)) 1) + gapRight π x) := by
  rw [hβ, hc]
  abel

/-- **A diagram in the middle is, above the split on the right, one with the strand there.** -/
theorem gapMap_inMiddle_mul_slideTop {ν₃ : I ⊕ ℕ →₀ ℕ}
    (hc : gapRight π x = Finsupp.single (Sum.inr (rc : ℕ)) 1 + ν₃)
    (hsplit : gapLeft π x + ((β + Finsupp.single (Sum.inr (rc : ℕ)) 1) + ν₃) =
      redContent N (l + 2))
    (a : Canon.KLR.KLRAlgebra (extParams P lam) (embedContent (pairColour π j) g 2)) :
    gapMap lam π P x hg hN (inMiddle (gapLeft π x) (gapRight π x) a) *
        slideTop P lam rc hsplit 1 =
      slideTop P lam rc hsplit (weightCast (extParams P lam) hβ a) ∧
    slideTop P lam rc hsplit 1 * gapMap lam π P x hg hN (inMiddle (gapLeft π x) (gapRight π x) a) =
      slideTop P lam rc hsplit (weightCast (extParams P lam) hβ a) := by
  rw [gapMap_eq_slideMap x hg hN hsplit (split_gap_right x hβ hc)]
  generalize (split_gap_right x hβ hc) = he
  generalize gapRight π x = ν' at hc he ⊢
  subst hc
  subst hβ
  simp only [slideTop, inMiddle, Canon.KLR.weightCast_rfl, juxtapose_juxtapose_right, ← map_mul,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, and_self]

/-- **A diagram in the middle is, above the split on the left, one with the strand there.** -/
theorem gapMap_inMiddle_mul_slideBottom {ν₁ : I ⊕ ℕ →₀ ℕ}
    (hc : gapLeft π x = ν₁ + Finsupp.single (Sum.inr (rc : ℕ)) 1)
    (hsplit : ν₁ + ((β + Finsupp.single (Sum.inr (rc : ℕ)) 1) + gapRight π x) =
      redContent N (l + 2))
    (a : Canon.KLR.KLRAlgebra (extParams P lam) (embedContent (pairColour π j) g 2)) :
    gapMap lam π P x hg hN (inMiddle (gapLeft π x) (gapRight π x) a) *
        slideBottom P lam rc hsplit 1 =
      slideBottom P lam rc hsplit (weightCast (extParams P lam) hβ a) ∧
    slideBottom P lam rc hsplit 1 *
        gapMap lam π P x hg hN (inMiddle (gapLeft π x) (gapRight π x) a) =
      slideBottom P lam rc hsplit (weightCast (extParams P lam) hβ a) := by
  rw [gapMap_eq_slideMap x hg hN hsplit (split_gap_left x hβ hc)]
  generalize (split_gap_left x hβ hc) = he
  generalize gapLeft π x = ν' at hc he ⊢
  subst hc
  subst hβ
  simp only [slideBottom, inMiddle, Canon.KLR.weightCast_rfl, juxtapose_besideStrand, ← map_mul,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, and_self]

include hβ in
/-- Above the split a placed diagram of the box does not change, if the strand follows the box. -/
theorem placedBox_mul_slideTop {ν₃ : I ⊕ ℕ →₀ ℕ}
    (hc : gapRight π x = Finsupp.single (Sum.inr (rc : ℕ)) 1 + ν₃)
    (hsplit : gapLeft π x + ((β + Finsupp.single (Sum.inr (rc : ℕ)) 1) + ν₃) =
      redContent N (l + 2))
    {T : List (I ⊕ ℕ)} (hR : (rightColours π x).1 = Sum.inr (rc : ℕ) :: T)
    (a : Canon.KLR.KLRAlgebra (extParams P lam) (embedContent (pairColour π j) g 2)) :
    placedBox P lam π x hg hN a * slideTop P lam rc hsplit 1 = placedBox P lam π x hg hN a ∧
    slideTop P lam rc hsplit 1 * placedBox P lam π x hg hN a = placedBox P lam π x hg hN a := by
  classical
  rw [placedBox_apply, gapMap_eq_slideMap x hg hN hsplit (split_gap_right x hβ hc)]
  generalize rightColours π x = R at hR ⊢
  generalize leftColours π x = S
  generalize (split_gap_right x hβ hc) = he
  generalize gapRight π x = ν' at R hR hc he ⊢
  subst hc
  subst hβ
  obtain ⟨S₃, hS₃⟩ : ∃ S₃ : Canon.KLR.Seq ν₃, S₃.1 = T := ⟨⟨T, by
    have h := R.2
    rw [hR, map_add, Finsupp.toMultiset_single, one_smul, Multiset.singleton_add,
      ← Multiset.cons_coe] at h
    exact (Multiset.cons_inj_right _).1 h⟩, rfl⟩
  obtain rfl : R = (Canon.KLR.Seq.const (Sum.inr (rc : ℕ)) 1).append S₃ :=
    Canon.KLR.Seq.ext (by
      rw [hR, Canon.KLR.Seq.append_val, Canon.KLR.Seq.const_val, hS₃]
      rfl)
  simp only [slideTop, inMiddle, juxtapose_juxtapose_right, ← map_mul,
    ← Canon.KLR.juxtapose_e (extParams P lam) _ _ _ S₃, Canon.KLR.e_const,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, and_self]

include hβ in
/-- Above the split a placed diagram of the box does not change, if the strand precedes the box. -/
theorem placedBox_mul_slideBottom {ν₁ : I ⊕ ℕ →₀ ℕ}
    (hc : gapLeft π x = ν₁ + Finsupp.single (Sum.inr (rc : ℕ)) 1)
    (hsplit : ν₁ + ((β + Finsupp.single (Sum.inr (rc : ℕ)) 1) + gapRight π x) =
      redContent N (l + 2))
    {T : List (I ⊕ ℕ)} (hL : (leftColours π x).1 = T ++ [Sum.inr (rc : ℕ)])
    (a : Canon.KLR.KLRAlgebra (extParams P lam) (embedContent (pairColour π j) g 2)) :
    placedBox P lam π x hg hN a * slideBottom P lam rc hsplit 1 = placedBox P lam π x hg hN a ∧
    slideBottom P lam rc hsplit 1 * placedBox P lam π x hg hN a =
      placedBox P lam π x hg hN a := by
  classical
  rw [placedBox_apply, gapMap_eq_slideMap x hg hN hsplit (split_gap_left x hβ hc)]
  generalize leftColours π x = S at hL ⊢
  generalize rightColours π x = R
  generalize (split_gap_left x hβ hc) = he
  generalize gapLeft π x = ν' at S hL hc he ⊢
  subst hc
  subst hβ
  obtain ⟨S₁, hS₁⟩ : ∃ S₁ : Canon.KLR.Seq ν₁, S₁.1 = T := ⟨⟨T, by
    have h := S.2
    rw [hL, map_add, Finsupp.toMultiset_single, one_smul, ← Multiset.coe_add,
      Multiset.coe_singleton] at h
    exact add_right_cancel h⟩, rfl⟩
  obtain rfl : S = S₁.append (Canon.KLR.Seq.const (Sum.inr (rc : ℕ)) 1) :=
    Canon.KLR.Seq.ext (by
      rw [hL, Canon.KLR.Seq.append_val, Canon.KLR.Seq.const_val, hS₁]
      rfl)
  simp only [slideBottom, inMiddle, juxtapose_besideStrand, ← map_mul,
    ← Canon.KLR.juxtapose_e (extParams P lam) _ _ S₁, Canon.KLR.e_const,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, and_self]

variable {X : Submodule k
  (Canon.KLR.KLRAlgebra (extParams P lam) (embedContent (pairColour π j) g 2))}

/-- **What is killed with the strand on the right is killed in the middle.** -/
theorem topKilled_le_map_middleKilled {ν₃ : I ⊕ ℕ →₀ ℕ}
    (hc : gapRight π x = Finsupp.single (Sum.inr (rc : ℕ)) 1 + ν₃)
    (hsplit : gapLeft π x + ((β + Finsupp.single (Sum.inr (rc : ℕ)) 1) + ν₃) =
      redContent N (l + 2)) :
    topKilled rc hsplit (X.map (weightCast (extParams P lam) hβ).toLinearMap) ≤
      (middleKilled (gapLeft π x) (gapRight π x) X).map (gapMap lam π P x hg hN).toLinearMap := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨_, ⟨a, ha, rfl⟩, q, rfl⟩
  obtain ⟨r, hr⟩ := gapMap_surjective π x hg hN (slideTop P lam rc hsplit 1 * q)
  refine ⟨inMiddle _ _ a * r, mul_mem_middleKilled (inMiddle_mem_middleKilled ha) r, ?_⟩
  rw [AlgHom.toLinearMap_apply, AlgEquiv.toLinearMap_apply, map_mul, hr, ← mul_assoc,
    (gapMap_inMiddle_mul_slideTop x hg hN hβ hc hsplit a).1]

/-- **What is killed in the middle is, above the split, killed with the strand on the right.** -/
theorem slideTop_mul_mem {ν₃ : I ⊕ ℕ →₀ ℕ}
    (hc : gapRight π x = Finsupp.single (Sum.inr (rc : ℕ)) 1 + ν₃)
    (hsplit : gapLeft π x + ((β + Finsupp.single (Sum.inr (rc : ℕ)) 1) + ν₃) =
      redContent N (l + 2)) {q : CutBlock P lam N}
    (hq : q ∈ (middleKilled (gapLeft π x) (gapRight π x) X).map
      (gapMap lam π P x hg hN).toLinearMap) :
    slideTop P lam rc hsplit 1 * q ∈
      topKilled rc hsplit (X.map (weightCast (extParams P lam) hβ).toLinearMap) := by
  obtain ⟨y, hy, rfl⟩ := hq
  refine (show middleKilled (gapLeft π x) (gapRight π x) X ≤ (topKilled rc hsplit _).comap
    ((LinearMap.mulLeft k (slideTop P lam rc hsplit 1)).comp
      (gapMap lam π P x hg hN).toLinearMap) from middleKilled_le fun a ha r => ?_) hy
  rw [Submodule.mem_comap, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    LinearMap.mulLeft_apply, map_mul, ← mul_assoc,
    (gapMap_inMiddle_mul_slideTop x hg hN hβ hc hsplit a).2]
  exact Submodule.subset_span ⟨_, Submodule.mem_map_of_mem ha, _, rfl⟩

/-- **What is killed with the strand on the left is killed in the middle.** -/
theorem bottomKilled_le_map_middleKilled {ν₁ : I ⊕ ℕ →₀ ℕ}
    (hc : gapLeft π x = ν₁ + Finsupp.single (Sum.inr (rc : ℕ)) 1)
    (hsplit : ν₁ + ((β + Finsupp.single (Sum.inr (rc : ℕ)) 1) + gapRight π x) =
      redContent N (l + 2)) :
    bottomKilled rc hsplit (X.map (weightCast (extParams P lam) hβ).toLinearMap) ≤
      (middleKilled (gapLeft π x) (gapRight π x) X).map (gapMap lam π P x hg hN).toLinearMap := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨_, ⟨a, ha, rfl⟩, q, rfl⟩
  obtain ⟨r, hr⟩ := gapMap_surjective π x hg hN (slideBottom P lam rc hsplit 1 * q)
  refine ⟨inMiddle _ _ a * r, mul_mem_middleKilled (inMiddle_mem_middleKilled ha) r, ?_⟩
  rw [AlgHom.toLinearMap_apply, AlgEquiv.toLinearMap_apply, map_mul, hr, ← mul_assoc,
    (gapMap_inMiddle_mul_slideBottom x hg hN hβ hc hsplit a).1]

/-- **What is killed in the middle is, above the split, killed with the strand on the left.** -/
theorem slideBottom_mul_mem {ν₁ : I ⊕ ℕ →₀ ℕ}
    (hc : gapLeft π x = ν₁ + Finsupp.single (Sum.inr (rc : ℕ)) 1)
    (hsplit : ν₁ + ((β + Finsupp.single (Sum.inr (rc : ℕ)) 1) + gapRight π x) =
      redContent N (l + 2)) {q : CutBlock P lam N}
    (hq : q ∈ (middleKilled (gapLeft π x) (gapRight π x) X).map
      (gapMap lam π P x hg hN).toLinearMap) :
    slideBottom P lam rc hsplit 1 * q ∈
      bottomKilled rc hsplit (X.map (weightCast (extParams P lam) hβ).toLinearMap) := by
  obtain ⟨y, hy, rfl⟩ := hq
  refine (show middleKilled (gapLeft π x) (gapRight π x) X ≤ (bottomKilled rc hsplit _).comap
    ((LinearMap.mulLeft k (slideBottom P lam rc hsplit 1)).comp
      (gapMap lam π P x hg hN).toLinearMap) from middleKilled_le fun a ha r => ?_) hy
  rw [Submodule.mem_comap, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    LinearMap.mulLeft_apply, map_mul, ← mul_assoc,
    (gapMap_inMiddle_mul_slideBottom x hg hN hβ hc hsplit a).2]
  exact Submodule.subset_span ⟨_, Submodule.mem_map_of_mem ha, _, rfl⟩

end Middle

section Box

variable [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {D : ℕ} {w : List I}
  (hg : Finsupp.toMultiset g = capContent C w lam' j)
  (hN : Finsupp.toMultiset N = ν + capContent C w lam' j)
  (hQ : IsParameterPolynomials C Q) (h : lam' = lam ∘ ⇑π⁻¹) {β : I ⊕ ℕ →₀ ℕ}
  (hβ : embedContent (pairColour π j) g 2 = β)

omit [Fintype I] [DecidableEq I] in
/-- What the box kills stays a right ideal when its content is identified. -/
theorem mul_mem_castKilled {a : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam) β}
    (ha : a ∈ (pairKilled C Q D w lam π hg hQ h).map
      (weightCast (extParams hQ.toOther lam) hβ).toLinearMap)
    (b : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam) β) :
    a * b ∈ (pairKilled C Q D w lam π hg hQ h).map
      (weightCast (extParams hQ.toOther lam) hβ).toLinearMap := by
  subst hβ
  obtain ⟨a, ha, rfl⟩ := ha
  exact ⟨a * b, mul_mem_pairKilled hg hQ h ha b, rfl⟩

omit [Fintype I] [DecidableEq I] in
/-- It contains what begins with a black strand. -/
theorem mul_e_mem_castKilled_of_head (t : Canon.KLR.Seq β) (i : I) (L : List (I ⊕ ℕ))
    (ht : t.1 = Sum.inl i :: L) (u : Canon.KLR.KLRAlgebra (extParams hQ.toOther lam) β) :
    u * Canon.KLR.e _ t ∈ (pairKilled C Q D w lam π hg hQ h).map
      (weightCast (extParams hQ.toOther lam) hβ).toLinearMap := by
  subst hβ
  exact ⟨u * Canon.KLR.e _ t, mul_e_mem_pairKilled_of_head hg hQ h u ht, rfl⟩

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
include hg hβ in
/-- The arrangements between the red ends are above the split on the right. -/
theorem val_capIdem_mul_slideTop (x : CapPlace lam' j ν) {rc : Fin (l + 2)} {ν₃ : I ⊕ ℕ →₀ ℕ}
    (hc : gapRight π x = Finsupp.single (Sum.inr (rc : ℕ)) 1 + ν₃)
    (hsplit : gapLeft π x + ((β + Finsupp.single (Sum.inr (rc : ℕ)) 1) + ν₃) =
      redContent N (l + 2))
    {T : List (I ⊕ ℕ)} (hR : (rightColours π x).1 = Sum.inr (rc : ℕ) :: T) :
    (algebraValue hQ lam hN π h (capIdem C Q w x)).val * slideTop hQ.toOther lam rc hsplit 1 =
      (algebraValue hQ lam hN π h (capIdem C Q w x)).val ∧
    slideTop hQ.toOther lam rc hsplit 1 * (algebraValue hQ lam hN π h (capIdem C Q w x)).val =
      (algebraValue hQ lam hN π h (capIdem C Q w x)).val := by
  rw [val_algebraValue_capIdem hg hN hQ h x]
  exact placedBox_mul_slideTop x hg hN hβ hc hsplit hR _

omit [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] in
include hg hβ in
/-- The arrangements between the red ends are above the split on the left. -/
theorem val_capIdem_mul_slideBottom (x : CapPlace lam' j ν) {rc : Fin (l + 2)}
    {ν₁ : I ⊕ ℕ →₀ ℕ} (hc : gapLeft π x = ν₁ + Finsupp.single (Sum.inr (rc : ℕ)) 1)
    (hsplit : ν₁ + ((β + Finsupp.single (Sum.inr (rc : ℕ)) 1) + gapRight π x) =
      redContent N (l + 2))
    {T : List (I ⊕ ℕ)} (hL : (leftColours π x).1 = T ++ [Sum.inr (rc : ℕ)]) :
    (algebraValue hQ lam hN π h (capIdem C Q w x)).val * slideBottom hQ.toOther lam rc hsplit 1 =
      (algebraValue hQ lam hN π h (capIdem C Q w x)).val ∧
    slideBottom hQ.toOther lam rc hsplit 1 * (algebraValue hQ lam hN π h (capIdem C Q w x)).val =
      (algebraValue hQ lam hN π h (capIdem C Q w x)).val := by
  rw [val_algebraValue_capIdem hg hN hQ h x]
  exact placedBox_mul_slideBottom x hg hN hβ hc hsplit hL _

end Box

end FloerLinks.Webster.CupMiddle

end
