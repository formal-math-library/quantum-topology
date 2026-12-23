/-
Lemmas only: curves that lie partly in an open subset and are rigid outside.
-/
import Canon.Lemmas.BareCurves.Value.AreaClass
import Canon.Lemmas.BareCurves.Value.Confined
import Canon.Lemmas.BareCurves.Value.CurveSum
import Canon.Lemmas.BareCurves.Value.Local
import Canon.Lemmas.BareCurves.Value.OpenValue
import Canon.Lemmas.FurtherProofs.SkeinCount.ConstantPerturbation

/-!
# Curves with rigid parts

A curve for structures near a given one has a part in an open subset and a holomorphic part outside.
If the holomorphic curves of its area are rigid outside the open subset, then so is this part.

## Main results

* `BareCurves.exists_isHolomorphic_of_isWithin`: holomorphic curves in place of near ones.
* `BareCurves.exists_isIsomorphic_of_isWithin`: **the part outside is rigid**.
-/

open AlgebraicTopology Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {o : Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}

section Rigid

variable [FiniteDimensional ℝ E]

/-- **Holomorphic curves in place of near ones**: if a curve for a structure near `J` and a
holomorphic curve have the area `a` together, then there is a holomorphic curve with the area of the
first one. -/
theorem exists_isHolomorphic_of_isWithin (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J)
    (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i)) {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {ι : X → V}
    (hι : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ ι)
    (hA : ∀ u v : BareMap (range i), ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun →
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ v.toFun → ∀ A, HasClass (range i) u.toFun A →
        HasClass (range i) v.toFun A → area u σ = area v σ) {C : Set X} (hC : IsCompact C) (n : ℤ)
    (a : ℝ) : ∃ ε > 0, ∀ (u w : BareMap (range i)) (J' : u.carrier → EndoField E X),
      (∀ p, IsWithin σ J ε (u.toFun p) (J' p (u.toFun p)) (J (u.toFun p))) → u.IsHolomorphic J' →
      (∀ p, u.toFun p ∈ C) → w.IsHolomorphic (fun _ => J) → (∀ p, w.toFun p ∈ C) →
      n ≤ eulerCharacteristic u.carrier + eulerCharacteristic w.carrier →
      area u σ + area w σ = a → ∃ v : BareMap (range i), v.IsHolomorphic (fun _ => J) ∧
        (∀ p, v.toFun p ∈ C) ∧ area v σ = area u σ := by
  obtain ⟨ε₁, hε₁, D, hD⟩ := exists_forall_isTameMap σ hJ hσ hι.contMDiff hC
  obtain ⟨ħ, hħ, hħD⟩ := exists_forall_mul_card_le hι hi hc hC D
  obtain ⟨ε₂, hε₂, h'⟩ :=
    exists_forall_mem_of_curves hJ hσ hi hc hι hC isOpen_empty (n - ⌈a / ħ⌉) a
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun u w J' h1 h2 h3 h4 h5 h6 h7 => ?_⟩
  have h8 := hħD u (hD u J' (fun p => isWithin_mono hσ (lt_min hε₁ hε₂).le (min_le_left _ _) (h1 p))
    h2 h3) h3
  have h9 := hħD w (hD w _ (fun p => isWithin_self hσ _ _ _) h4 h5) h5
  have h10 (v : BareMap (range i)) : (0 : ℝ) ≤ ħ * Nat.card (ConnectedComponents v.carrier) := by
    positivity
  have h11 : eulerCharacteristic w.carrier ≤ ⌈a / ħ⌉ := by
    refine Int.cast_le.1 (((le_div_iff₀ hħ).2 ?_).trans (Int.le_ceil (a / ħ)))
    linarith [h9.1, h8.2, h10 u, mul_comm ħ (eulerCharacteristic w.carrier : ℝ)]
  by_contra! hno
  have h12 (p : u.carrier) : False := by
    obtain ⟨A, hA', -⟩ := existsUnique_hasClass u.continuous_toFun u.mapsTo_boundary
    refine h' u J' (fun p => isWithin_mono hσ (lt_min hε₁ hε₂).le (min_le_right _ _) (h1 p)) h2 h3
      (by linarith) (by linarith [h9.2, h10 w]) A hA' (fun v h13 h14 _ h15 => ?_) p
    exact (hno v h13 h14 (hA v u h13.1 h2.1 A h15 hA')).elim
  exact hno u ⟨h2.1, fun p => (h12 p).elim⟩ h3 rfl

/-- **The part outside is rigid**: if a curve in `U'` for a structure near `J` and a holomorphic
curve outside `U'` have the area `a` together, then this one is a `v q`. -/
theorem exists_isIsomorphic_of_isWithin (h : IsAdmissiblePath closes σ (fun _ => J) i)
    (hX : IsSmoothRetract 𝓘(ℝ, E) X) (hM : IsSmoothRetract (𝓡 3) M) {U U' K : Set X}
    (hU : IsCompact (closure U)) (hU' : U' ⊆ U) (hK : K ⊆ U') {a : ℝ} {m : ℕ}
    {v : Fin m → BareMap (range i)}
    (hcurves : ∀ u : BareMap (range i), u.IsHolomorphic (fun _ => J) →
      (∀ p, u.toFun p ∈ closure U) → area u σ = a →
        ∀ p, u.toFun p ∈ K ∨ ∃ q, u.toFun p ∈ range (v q).toFun)
    (hv : ∀ u w : BareMap (range i), ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun → (∀ p, u.toFun p ∈ U') →
      w.IsHolomorphic (fun _ => J) → (∀ p, ∃ q, w.toFun p ∈ range (v q).toFun) →
        area u σ + area w σ = a → ∃ q, w.IsIsomorphic (v q)) (n : ℤ) :
    ∃ ε > 0, ∀ (u w : BareMap (range i)) (J' : u.carrier → EndoField E X),
      (∀ p, IsWithin σ J ε (u.toFun p) (J' p (u.toFun p)) (J (u.toFun p))) → u.IsHolomorphic J' →
      (∀ p, u.toFun p ∈ U') → w.IsHolomorphic (fun _ => J) → (∀ p, w.toFun p ∈ U \ U') →
      n ≤ eulerCharacteristic u.carrier + eulerCharacteristic w.carrier →
      area u σ + area w σ = a → ∃ q, w.IsIsomorphic (v q) := by
  obtain ⟨W, _, _, _, ι, hι⟩ := h.exists_isSmoothEmbedding
  obtain ⟨ε, hε, h'⟩ := exists_isHolomorphic_of_isWithin
    (h.isSmoothFamily 0).isAlmostComplexStructure (h.isTamed 0) h.isLagrangianEmbedding
      h.isClosed_range hι (fun u v hu hv A h1 h2 =>
        area_eq_of_hasClass hX hM h.isLagrangianEmbedding hu hv h1 h2) hU n a
  refine ⟨ε, hε, fun u w J' h1 h2 h3 h4 h5 h6 h7 => hv u w h2.1 h3 h4 (fun p => ?_) h7⟩
  have h8 (p) : w.toFun p ∈ closure U := subset_closure (h5 p).1
  obtain ⟨v', h9, h10, h11⟩ := h' u w J' h1 h2
    (fun p => subset_closure (hU' (h3 p))) h4 h8 h6 h7
  exact (hcurves (v'.sum w) (isHolomorphic_sum h9 h4) (by rintro (p | p); exacts [h10 p, h8 p])
    ((area_sum h9.1 h4.1 σ).trans (h11 ▸ h7)) (.inr p)).resolve_left fun h12 => (h5 p).2 (hK h12)

end Rigid

end BareCurves
