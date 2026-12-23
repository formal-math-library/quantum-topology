/-
Lemmas only: the value of the curves in two disjoint open sets.
-/
import Canon.Lemmas.BareCurves.Value.IteratedValue
import Canon.Lemmas.BareCurves.Value.OpenFactor
import Canon.Lemmas.BareCurves.Value.OpenSets

/-!
# Curves in two disjoint open sets

The value of a function of the curves in the union of two disjoint open sets is a sum of iterated
values.

## Main result

* `BareCurves.IsValueIn.eq_sum`: the value is a sum of iterated values.
-/

open AlgebraicTopology Filter Function Manifold Set SkeinCount Topology TopologicalSpace
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}
  {closes : C(Circle, OrientedFrameBundle o) → Prop} {σ : SymplecticForm 𝓘(ℝ, E) X}
  {J : EndoField E X} {i : M → X} {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- **The curves in two disjoint open sets**: let the curves of area `a` in the union consist of a
curve in the first set, whose area is one of finitely many numbers `b k`, and of one in the second
set.  Then the value of a function of the curves of area `a` is a sum over `k`: first take the
values for the curves in the second set, and then the value `y k` of these values for the curves in
the first set.  Here `P` is a property of all curves that are holomorphic for structures near
`J`. -/
theorem IsValueIn.eq_sum (h : IsAdmissiblePath closes σ (fun _ => J) i)
    (hX : IsSmoothRetract 𝓘(ℝ, E) X) (hM : IsSmoothRetract (𝓡 3) M) {U₁ U₂ : Set X}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hU' : IsCompact (closure (U₁ ∪ U₂)))
    (hU : Disjoint U₁ U₂) {κ : Type*} [Fintype κ] [Nonempty κ] {a : ℝ} {b : κ → ℝ}
    (hb : Injective b) {n n' : ℤ} {ε : ℝ} (hε : 0 < ε) {P : BareMap (range i) → Prop}
    (hP : ∀ (u : BareMap (range i)) (J' : u.carrier → EndoField E X),
      (∀ p, IsWithin σ J ε (u.toFun p) (J' p (u.toFun p)) (J (u.toFun p))) →
        u.IsHolomorphic J' → (∀ p, u.toFun p ∈ U₁ ∪ U₂) → P u)
    (hχ : ∀ u v, P u → P v → (∀ p, u.toFun p ∈ U₁) → (∀ p, v.toFun p ∈ U₂) →
      area u σ + area v σ = a →
        n ≤ eulerCharacteristic u.carrier + eulerCharacteristic v.carrier →
          ∃ k, area u σ = b k ∧ n' ≤ eulerCharacteristic u.carrier ∧
            n' ≤ eulerCharacteristic v.carrier) {f : BareMap (range i) → V}
    (hf : ∀ u : BareMap (range i), eulerCharacteristic u.carrier < n → f u = 0)
    {f₂ : κ → BareMap (range i) → BareMap (range i) → V} {f₁ : κ → BareMap (range i) → V}
    (hf₂ : ∀ k u v, P (u.sum v) → IsClean E (u.sum v) → IsEdgeHolomorphic J (u.sum v).toFun →
      (∀ p, u.toFun p ∈ U₁) → (∀ p, v.toFun p ∈ U₂) → area u σ = b k → area v σ = a - b k →
        f (u.sum v) = f₂ k u v) {x : V} {y : κ → V}
    (hx : IsValueIn closes σ J i (U₁ ∪ U₂) a n f x)
    (h₂ : ∀ k u, ∀ᶠ m in atBot, IsValueIn closes σ J i U₂ (a - b k) m (f₂ k u) (f₁ k u))
    (h₁ : ∀ k, IsValueIn closes σ J i U₁ (b k) n' (f₁ k) (y k)) : x = ∑ k, y k := by
  have hJ := (h.isSmoothFamily 0).isAlmostComplexStructure
  have hσ := h.isTamed 0
  have hA (u v : BareMap (range i)) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun)
      (hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ v.toFun) A (h3 : HasClass (range i) u.toFun A)
      (h4 : HasClass (range i) v.toFun A) : area u σ = area v σ :=
    area_eq_of_hasClass hX hM h.isLagrangianEmbedding hu hv h3 h4
  -- the three open parts
  obtain ⟨X', _, _, _, M', _, _, _, o', closes', σ', J', i', φ, ψ, hr, h'⟩ :=
    exists_isOpenPart_of_isOpen h (hU₁.union hU₂)
  obtain ⟨X₁, _, _, _, M₁, _, _, _, o₁, closes₁, σ₁, J₁, i₁, φ₁, ψ₁, hr₁, g₁⟩ :=
    exists_isOpenPart_of_isOpen h hU₁
  obtain ⟨X₂, _, _, _, M₂, _, _, _, o₂, closes₂, σ₂, J₂, i₂, φ₂, ψ₂, hr₂, g₂⟩ :=
    exists_isOpenPart_of_isOpen h hU₂
  replace h' := h' 0
  replace g₁ := g₁ 0
  replace g₂ := g₂ 0
  obtain ⟨χ₁, ω₁, rfl, rfl⟩ := g₁.exists_factor h'
    (hr₁.trans_subset (subset_union_left.trans_eq hr.symm))
  obtain ⟨χ₂, ω₂, rfl, rfl⟩ := g₂.exists_factor h'
    (hr₂.trans_subset (subset_union_right.trans_eq hr.symm))
  have k₁ := g₁.of_comp h' rfl rfl
  have k₂ := g₂.of_comp h' rfl rfl
  have hφ := h'.isOpenEmbedding
  have hr₁' : range χ₁ = φ ⁻¹' U₁ := by rw [← hr₁, range_comp, preimage_image_eq _ h'.injective]
  have hr₂' : range χ₂ = φ ⁻¹' U₂ := by rw [← hr₂, range_comp, preimage_image_eq _ h'.injective]
  have hc : IsCompl (range χ₁) (range χ₂) := by
    rw [hr₁', hr₂']
    exact ⟨hU.preimage φ, codisjoint_iff_le_sup.2 fun x _ => hr.subset (mem_range_self x)⟩
  obtain ⟨W, _, _, _, w, hw⟩ := h.exists_isSmoothEmbedding
  have : MetrizableSpace X' := (hw.isEmbedding.comp hφ.isEmbedding).metrizableSpace
  have : T4Space X' := inferInstance
  have hi : IsClosedEmbedding i' := by
    have h3 : φ ∘ i' = i ∘ ψ := funext h'.comm
    have h4 : IsEmbedding (φ ∘ i') :=
      h3 ▸ h.isLagrangianEmbedding.1.isEmbedding.comp h'.isEmbedding
    refine ⟨.of_comp (hφ.isInducing.continuous_iff.2 h4.continuous) hφ.continuous h4, ?_⟩
    have h5 : range i' = φ ⁻¹' range i := ext fun x => (h'.mem_range_iff x).symm
    exact h5 ▸ h.isClosed_range.preimage hφ.continuous
  have hJ' : IsAlmostComplexStructure (J' 0) := funext h'.eq_pullField_structure ▸
    isAlmostComplexStructure_pullField h'.isLocalDiffeomorph hJ
  -- the holomorphic curves for near structures
  obtain ⟨ε₀, hε₀, h3⟩ := exists_isNearlyHolomorphic_of_isWithin hJ hσ (range i) hU'
  have hε' : 0 < min ε ε₀ := lt_min hε hε₀
  have hmem (u : BareMap (range i')) (p) : (h'.push u).toFun p ∈ U₁ ∪ U₂ :=
    hr.subset (mem_range_self _)
  have harea {u : BareMap (range i')} (hu : IsNearlyHolomorphic σ J (h'.push u)) :
      area (h'.push u) σ = area u σ' := h'.area_push (h'.isNearlyHolomorphic_push_iff.1 hu).1
  refine IsValue.eq_sum_of_isCompl hJ' (h'.isTamed hσ) hi (fun u v hu hv A => h'.area_eq hA hu hv)
    k₁ k₂ hc (a := a) hb (n := n) (n' := n') (ε := min (min ε ε₀ / 4) (1 / 2)) (by positivity)
    (P := fun u => P (h'.push u) ∧ IsNearlyHolomorphic σ J (h'.push u)) (fun u J'' h6 h7 => ?_)
    (fun u hu => h'.isNearlyHolomorphic_push_iff.1 hu.2) (fun u v hu hv hu' hv' h6 h7 => ?_)
    (f := fun u => f (h'.push u)) (fun u hu => hf (h'.push u) hu)
    (f₂ := fun k u v => f₂ k (h'.push u) (h'.push v)) (f₁ := fun k u => f₁ k (h'.push u))
    (fun k u v h6 h7 h8 hu hv hu' hv' => ?_) (hx h' hr)
    (fun k u => (h₂ k (h'.push u)).mono fun m h6 => h6 g₂ hr₂) fun k => h₁ k g₁ hr₁
  · obtain ⟨J₂, -, h8, h9⟩ :=
      h'.exists_isHolomorphic_push hJ hσ (by positivity) (min_le_right _ _) h6 h7
    have h10 (p) := isWithin_mono hσ (by positivity)
      (show 4 * min (min ε ε₀ / 4) (1 / 2) ≤ min ε ε₀ by
        linarith [min_le_left (min ε ε₀ / 4) (1 / 2)]) (h8 p)
    exact ⟨hP _ J₂ (fun p => isWithin_mono hσ hε'.le (min_le_left _ _) (h10 p)) h9 (hmem u),
      h3 _ J₂ (fun p => isWithin_mono hσ hε'.le (min_le_right _ _) (h10 p)) h9
        fun p => subset_closure (hmem u p)⟩
  · obtain ⟨k, h8, h9⟩ := hχ _ _ hu.1 hv.1 (fun q => hr₁'.subset (hu' q))
      (fun q => hr₂'.subset (hv' q)) (by rw [harea hu.2, harea hv.2, h6]) h7
    exact ⟨k, (harea hu.2).symm.trans h8, h9⟩
  · have h9 := h'.push_sum u v
    have h10 := (h'.isNearlyHolomorphic_push_iff.1 h6.2).1
    have h11 (w : BareMap (range i')) (hw : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ w.toFun) := h'.area_push hw
    exact (congrArg f h9).trans (hf₂ k _ _ (h9 ▸ h6.1) (h9 ▸ h'.isClean_push h7)
      (h9 ▸ h'.isEdgeHolomorphic_comp h8) (fun q => hr₁'.subset (hu q))
      (fun q => hr₂'.subset (hv q)) ((h11 u (h10.comp ContMDiff.inl)).trans hu')
      ((h11 v (h10.comp ContMDiff.inr)).trans hv'))

end BareCurves
