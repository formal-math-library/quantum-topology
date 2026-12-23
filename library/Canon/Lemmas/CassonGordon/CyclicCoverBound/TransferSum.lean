/-
The transfer of a cocycle along a composite of two coverings of open sets.
-/
import Canon.Lemmas.AlgebraicTopology.ChainPush
import Canon.Lemmas.CassonGordon.CyclicCoverBound.LiftSum
import Canon.Lemmas.Duality.CupPairingInvariance

/-!
# Transfers in a tower

Let `L → X` and `X → E` be regular coverings of open sets whose composite is one too.  The transfer
to `E` of a cocycle of `L` with compact support takes on the image of a cycle of `X` the sum of the
values of the transfer to `X` on the translates of the cycle.

## Main results

* `CassonGordon.liftSum_comp`: the sums over the lifts of a simplex.
* `CassonGordon.linearCombination_transfer_comp`: the values on cycles.
-/

open AlgebraicTopology CategoryTheory Opposite Set Simplicial Topology

noncomputable section

namespace CassonGordon

variable {L X E : Type} [TopologicalSpace L] [TopologicalSpace X] [TopologicalSpace E] [T2Space X]
  {G₁ G₂ G₃ : Type*} [AddGroup G₁] [AddAction G₁ L] [AddGroup G₂] [AddAction G₂ X]
  [AddGroup G₃] [AddAction G₃ L] {U₁ : Set X} {U₂ U₃ : Set E} {p₁ : L → ↥U₁} {p₂ : X → ↥U₂}
  {p₃ : L → ↥U₃} (h₁ : IsAddQuotientCoveringMap p₁ G₁) (h₂ : IsAddQuotientCoveringMap p₂ G₂)
  (h₃ : IsAddQuotientCoveringMap p₃ G₃)

omit [T2Space X] in
/-- Two simplices with the same image in the base, at a point of which they differ by an element of
the group, differ by it everywhere. -/
theorem singularSimplexMap_translate_eq {n : ℕ}
    {σ τ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌}
    (h : singularSimplexMap n (coverProj h₂) σ = singularSimplexMap n (coverProj h₂) τ)
    {t : stdSimplex ℝ (Fin (n + 1))} {g : G₂}
    (hg : g +ᵥ SingularSimplex.toMap σ t = SingularSimplex.toMap τ t) :
    singularSimplexMap n (translate h₂ g) σ = τ := by
  refine lift_simplex_unique h₂ (Eq.trans (SingularSimplex.ext_toMap fun s => ?_) h) (t₀ := t) ?_
  · exact coverProj_vadd h₂ g _
  · exact hg

variable (hc : (coverProj h₂).comp (coverProj h₁) = coverProj h₃) {R : Type*} [CommRing R] {n : ℕ}
  {K : Set L}

include hc

omit [T2Space X] in
/-- A simplex over the base of a tower lies in the image of the top or misses it. -/
theorem forall_mem_or_forall_notMem {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌}
    (hσ : ∀ t, coverProj h₂ (SingularSimplex.toMap σ t) ∈ U₃) :
    (∀ t, SingularSimplex.toMap σ t ∈ U₁) ∨ ∀ t, SingularSimplex.toMap σ t ∉ U₁ := by
  refine or_iff_not_imp_right.2 fun h => ?_
  push Not at h
  obtain ⟨t₀, ht₀⟩ := h
  obtain ⟨l, hl⟩ := h₁.surjective ⟨_, ht₀⟩
  have hl' : coverProj h₁ l = SingularSimplex.toMap σ t₀ := congrArg Subtype.val hl
  obtain ⟨σ', hσ', hσ't⟩ := exists_lift_simplex h₃ (singularSimplexMap n (coverProj h₂) σ)
    (fun t => hσ t) t₀ l ((DFunLike.congr_fun hc l).symm.trans (congrArg (coverProj h₂) hl'))
  have he : singularSimplexMap n (coverProj h₁) σ' = σ := by
    refine lift_simplex_unique h₂ (Eq.trans (SingularSimplex.ext_toMap fun s => ?_) hσ') (t₀ := t₀)
      ?_
    · exact DFunLike.congr_fun hc _
    · exact (congrArg (coverProj h₁) hσ't).trans hl'
  exact fun t => he ▸ coverProj_mem h₁ _

/-- **The sums over lifts in a tower.** -/
theorem liftSum_comp (hK : IsCompact K) (φ : singularCochain L R n)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (S : Finset G₂)
    (hS : ∀ g ∉ S, ∀ t, g +ᵥ SingularSimplex.toMap σ t ∉ coverProj h₁ '' K) :
    liftSum h₃ K φ (singularSimplexMap n (coverProj h₂) σ) =
      ∑ g ∈ S, liftSum h₁ K φ (singularSimplexMap n (translate h₂ g) σ) := by
  have hU : liftsMeeting h₃ K (singularSimplexMap n (coverProj h₂) σ) =
      ⋃ g ∈ (S : Set G₂), liftsMeeting h₁ K (singularSimplexMap n (translate h₂ g) σ) := by
    ext σ'
    simp only [mem_iUnion, exists_prop]
    have h3 : singularSimplexMap n (coverProj h₃) σ' =
        singularSimplexMap n (coverProj h₂) (singularSimplexMap n (coverProj h₁) σ') :=
      SingularSimplex.ext_toMap fun t => (DFunLike.congr_fun hc _).symm
    constructor
    · rintro ⟨hσ', t, ht⟩
      have h4 := h3.symm.trans hσ'
      obtain ⟨g, hg⟩ := h₂.apply_eq_iff_mem_orbit.1
        (Subtype.ext (congrArg (fun τ => SingularSimplex.toMap τ t) h4))
      refine ⟨g, by_contra fun h => hS g h t ⟨_, ht, hg.symm⟩,
        (singularSimplexMap_translate_eq h₂ h4.symm hg).symm, t, ht⟩
    · rintro ⟨g, -, hσ', t, ht⟩
      refine ⟨h3.trans ?_, t, ht⟩
      rw [hσ']
      exact SingularSimplex.ext_toMap fun s => coverProj_vadd h₂ g _
  rw [liftSum, hU, finsum_mem_biUnion ?_ S.finite_toSet fun g _ => finite_liftsMeeting h₁ hK _]
  · exact finsum_mem_coe_finset _ S
  · intro g _ g' _ hgg
    refine disjoint_left.2 fun σ' ⟨h, _⟩ ⟨h', _⟩ => hgg ?_
    have := h₂.isCancelVAdd
    exact IsCancelVAdd.right_cancel _ _ _ (congrArg
      (fun τ => SingularSimplex.toMap τ (stdSimplex.vertex 0)) (h.symm.trans h'))

/-- **Transfers in a tower.**  The value of the transfer to the base on the image of a cycle is the
sum of the values of the transfer to the middle on its translates. -/
theorem linearCombination_transfer_comp [T2Space E] (hU₃ : IsOpen U₃) (hK : IsCompact K)
    {φ : singularCochain L R (n + 1)} {Ψ : singularCochain X R (n + 1)}
    (hΨ : singularCoboundary R X R (n + 1) Ψ = 0) (hΨK : IsVanishingOn Ψ (coverProj h₁ '' K)ᶜ)
    (hΨφ : ∀ σ, (∀ t, SingularSimplex.toMap σ t ∈ U₁) → Ψ σ = liftSum h₁ K φ σ)
    {Φ : singularCochain E R (n + 1)} (hΦ : singularCoboundary R E R (n + 1) Φ = 0)
    (hΦK : IsVanishingOn Φ (coverProj h₃ '' K)ᶜ)
    (hΦφ : ∀ σ, (∀ t, SingularSimplex.toMap σ t ∈ U₃) → Φ σ = liftSum h₃ K φ σ)
    {w : singularChain X (n + 1)} (hw : singularChainBoundary X (n + 1) w = 0) :
    (Function.support fun g : G₂ => Finsupp.linearCombination ℤ Ψ
        (singularChainPush (n + 1) (translate h₂ g) w)).Finite ∧
      Finsupp.linearCombination ℤ Φ (singularChainPush (n + 1) (coverProj h₂) w) =
        ∑ᶠ g : G₂, Finsupp.linearCombination ℤ Ψ
          (singularChainPush (n + 1) (translate h₂ g) w) := by
  classical
  -- the cycle lives on a compact set
  obtain ⟨A, hA, hwA⟩ : ∃ A : Set X, IsCompact A ∧ w ∈ singularChainsIn X A (n + 1) :=
    ⟨⋃ σ ∈ w.support, range (SingularSimplex.toMap σ), w.support.isCompact_biUnion fun σ _ =>
      isCompact_range (SingularSimplex.toMap σ).continuous,
      (mem_singularChainsIn_iff w).2 fun σ hσ t => mem_iUnion₂.2 ⟨σ, hσ, mem_range_self t⟩⟩
  have hfin := finite_setOf_vadd_mem h₂ (hA.union (hK.image (coverProj h₁).continuous))
  have hS : ∀ g ∉ hfin.toFinset, ∀ x ∈ A, g +ᵥ x ∉ coverProj h₁ '' K := fun g hg x hx h =>
    hg (hfin.mem_toFinset.2 ⟨x, Or.inl hx, Or.inr h⟩)
  have hsupp : (Function.support fun g : G₂ => Finsupp.linearCombination ℤ Ψ
      (singularChainPush (n + 1) (translate h₂ g) w)) ⊆ hfin.toFinset := fun g hg =>
    by_contra fun h => hg (hΨK.linearCombination_eq_zero
      (singularChainPush_mem_singularChainsIn (n + 1) _ (S := A) (fun x hx => hS g h x hx) hwA))
  refine ⟨hfin.toFinset.finite_toSet.subset hsupp, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  -- the difference on this set
  let j : C(↥A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨w₀, rfl⟩ := exists_singularChainPush_eq_of_isEmbedding (f := j) IsEmbedding.subtypeVal
    (singularChainsIn_mono (Subtype.range_coe (s := A)).ge (n + 1) hwA)
  have hw₀ : singularChainBoundary ↥A (n + 1) w₀ = 0 :=
    singularChainPush_injective n (f := j) Subtype.val_injective
      (((singularChainBoundary_singularChainPush (n + 1) j w₀).symm.trans hw).trans
        (map_zero _).symm)
  let f : singularCochain ↥A R (n + 1) := singularCochainMap R R (n + 1) j
    (singularCochainMap R R (n + 1) (coverProj h₂) Φ -
      ∑ g ∈ hfin.toFinset, singularCochainMap R R (n + 1) (translate h₂ g) Ψ)
  have hf : singularCoboundary R ↥A R (n + 1) f = 0 := by
    simp [f, map_sub, map_sum, ← singularCochainMap_singularCoboundary, hΦ, hΨ]
  have hfσ : ∀ σ, f σ = Φ (singularSimplexMap (n + 1) (coverProj h₂)
      (singularSimplexMap (n + 1) j σ)) - ∑ g ∈ hfin.toFinset, Ψ
        (singularSimplexMap (n + 1) (translate h₂ g) (singularSimplexMap (n + 1) j σ)) :=
    fun σ => by simp only [f, singularCochainMap_apply, Pi.sub_apply, Finset.sum_apply]
  let V : Set ↥A := {x | coverProj h₂ (x : X) ∉ coverProj h₃ '' K}
  let V' : Set ↥A := {x | coverProj h₂ (x : X) ∈ U₃}
  have hKV : ∀ (g : G₂) (x : ↥A), x ∈ V → g +ᵥ (x : X) ∉ coverProj h₁ '' K := by
    rintro g x hx ⟨l, hl, hlx⟩
    refine hx ⟨l, hl, ?_⟩
    rw [← hc]
    exact (congrArg (coverProj h₂) hlx).trans (coverProj_vadd h₂ g _)
  have hfV : IsVanishingOn f V := fun σ hσ => by
    have h0 : Φ (singularSimplexMap (n + 1) (coverProj h₂) (singularSimplexMap (n + 1) j σ)) = 0 :=
      hΦK _ fun t => hσ t
    rw [hfσ, h0, zero_sub, neg_eq_zero]
    exact Finset.sum_eq_zero fun g _ => hΨK _ fun t => hKV g _ (hσ t)
  have hfV' : IsVanishingOn f V' := fun σ hσ => by
    have h0 : Φ (singularSimplexMap (n + 1) (coverProj h₂) (singularSimplexMap (n + 1) j σ)) = _ :=
      hΦφ _ fun t => hσ t
    rw [hfσ, h0, liftSum_comp h₁ h₂ h₃ hc hK φ (singularSimplexMap (n + 1) j σ) hfin.toFinset
      fun g hg t => hS g hg _ (SingularSimplex.toMap σ t).2, sub_eq_zero]
    refine Finset.sum_congr rfl fun g _ => ?_
    rcases forall_mem_or_forall_notMem h₁ h₂ h₃ hc
      (σ := singularSimplexMap (n + 1) (translate h₂ g) (singularSimplexMap (n + 1) j σ))
      fun t => (coverProj_vadd h₂ g _).symm ▸ hσ t with h | h
    · exact (hΨφ _ h).symm
    · have h' : ∀ t, SingularSimplex.toMap (singularSimplexMap (n + 1) (translate h₂ g)
          (singularSimplexMap (n + 1) j σ)) t ∉ coverProj h₁ '' K := fun t ht =>
        h t (image_subset_iff.2 (fun e _ => coverProj_mem h₁ e) ht)
      rw [hΨK _ h', isVanishingOn_liftSum h₁ K φ _ h']
  have hV : IsOpen V := ((hK.image (coverProj h₃).continuous).isClosed.preimage
    ((coverProj h₂).continuous.comp continuous_subtype_val)).isOpen_compl
  have hV' : IsOpen V' := hU₃.preimage ((coverProj h₂).continuous.comp continuous_subtype_val)
  obtain ⟨ζ, -, -, hζ⟩ := exists_isVanishingOn_sub_coboundary_union (R := R) hV hV' f hfV hfV'
    fun σ _ => congrFun hf σ
  have h0 : Finsupp.linearCombination ℤ f w₀ = 0 := by
    have h1 := hζ.linearCombination_eq_zero (c := w₀) ((mem_singularChainsIn_iff _).2
      fun σ _ t => ?_)
    · rw [linearCombination_sub_cochain, linearCombination_singularCoboundary_eq, hw₀, map_zero,
        sub_zero] at h1
      exact h1
    · by_cases h : coverProj h₂ (SingularSimplex.toMap σ t : X) ∈ coverProj h₃ '' K
      exacts [Or.inr (image_subset_iff.2 (fun e _ => coverProj_mem h₃ e) h), Or.inl h]
  rw [linearCombination_singularCochainMap_eq (R := R), linearCombination_sub_cochain, sub_eq_zero,
    linearCombination_singularCochainMap_eq (R := R)] at h0
  have hsum : ∀ (S : Finset G₂) (Θ : G₂ → singularCochain X R (n + 1)) c,
      Finsupp.linearCombination ℤ (∑ g ∈ S, Θ g) c =
        ∑ g ∈ S, Finsupp.linearCombination ℤ (Θ g) c := fun S Θ c => by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Finset.smul_sum]
    exact Finset.sum_comm
  rw [h0, hsum]
  exact Finset.sum_congr rfl fun g _ => linearCombination_singularCochainMap_eq (R := R) _ _ _ _

end CassonGordon
