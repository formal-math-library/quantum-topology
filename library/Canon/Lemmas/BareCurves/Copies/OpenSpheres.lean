/-
Lemmas only: the number of disjoint unions of spheres in an open subset.
-/
import Canon.Lemmas.BareCurves.Copies.Powers
import Canon.Lemmas.BareCurves.Value.OpenSets
import Canon.Lemmas.BareCurves.Value.OpenValue

/-!
# Disjoint unions of spheres in an open subset

Let the curves with boundary on a threefold that lie in a bounded open set `U` off the threefold
have areas that are multiples of `α`.  Those of area `D α` with the greatest Euler characteristic
`2 D` consist of `D` spheres.  Their number is determined by that for `D = 1`.

## Main results

* `BareCurves.IsValue.eventually_exists_isListFor`: values in an open part as sums over curves in
  the whole manifold.
* `BareCurves.exists_sphereNumbers`: the numbers.
-/

open AlgebraicTopology Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}
  {closes : C(Circle, OrientedFrameBundle o) → Prop} {i : M → X} {σ : SymplecticForm 𝓘(ℝ, E) X}
  {J : EndoField E X}

section Open

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {X' : Type} [TopologicalSpace X']
  [ChartedSpace E' X'] [IsManifold 𝓘(ℝ, E') ∞ X'] {M' : Type} [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M'] {o' : Orientation (𝓡 3) M'}
  {closes' : C(Circle, OrientedFrameBundle o') → Prop} {σ' : SymplecticForm 𝓘(ℝ, E') X'}
  {J' : EndoField E' X'} {i' : M' → X'} {φ : X' → X} {ψ : M' → M} {V : Type*} [AddCommGroup V]
  [Module ℚ V]

omit [FiniteDimensional ℝ E] in
/-- **A value in an open part** is a sum over the solutions there of perturbations of the whole
manifold, if these solutions are regular. -/
theorem IsValue.eventually_exists_isListFor [CompleteSpace E']
    (h : IsOpenPart closes' σ' J' i' closes σ J i φ ψ)
    (hA : ∀ u v : BareMap (range i), ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun →
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ v.toFun → ∀ A, HasClass (range i) u.toFun A →
        HasClass (range i) v.toFun A → area u σ = area v σ) {a : ℝ} {n : ℤ}
    {f : BareMap (range i) → V} {y : V}
    (hy : IsValue closes' (areaClass σ' a) n σ' J' (fun u => f (h.push u)) y) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ Λ : StaticFamily σ J (range i), Λ.IsSmall ε →
      (∀ u : BareMap (range i), (∃ k, u.IsHolomorphic (Λ.branch () u k)) →
        n ≤ eulerCharacteristic u.carrier → area u σ = a → (∀ p, u.toFun p ∈ range φ) →
          IsClean E u ∧ ∃ w, HasWeight closes Λ () u w) →
      ∃ (m : ℕ) (u : Fin m → BareMap (range i)) (w : Fin m → ℚ),
        IsListFor {u : BareMap (range i) | (∃ k, u.IsHolomorphic (Λ.branch () u k)) ∧
          n ≤ eulerCharacteristic u.carrier ∧ area u σ = a ∧ ∀ p, u.toFun p ∈ range φ} u ∧
        (∀ k, HasWeight closes Λ () (u k) (w k)) ∧ ∑ k, w k • f (u k) = y := by
  filter_upwards [hy] with ε hε Λ hΛ hr
  obtain ⟨Λ', hΛ', hu⟩ := h.exists_family Λ
  have h1 (u : BareMap (range i')) : u ∈ Λ'.solutions (areaClass σ' a) n () ↔
      (∃ k, (h.push u).IsHolomorphic (Λ.branch () (h.push u) k)) ∧
        n ≤ eulerCharacteristic (h.push u).carrier ∧ area (h.push u) σ = a := by
    constructor
    · rintro ⟨h4, h5, h6⟩
      have h7 := (hu u).1.1 h4
      exact ⟨h7, h5, (exists_mem_areaClass_iff hA a h7.choose_spec.1).1
        ((h.exists_mem_areaClass_iff hA a h4.choose_spec.1).1 h6)⟩
    · rintro ⟨h4, h5, h6⟩
      have h7 := (hu u).1.2 h4
      exact ⟨h7, h5, (h.exists_mem_areaClass_iff hA a h7.choose_spec.1).2
        ((exists_mem_areaClass_iff hA a h4.choose_spec.1).2 h6)⟩
  have h2 (u : BareMap (range i')) (hu' : u ∈ Λ'.solutions (areaClass σ' a) n ()) :=
    hr (h.push u) ((h1 u).1 hu').1 ((h1 u).1 hu').2.1 ((h1 u).1 hu').2.2 fun p => ⟨_, rfl⟩
  obtain ⟨⟨m, u, hS⟩, h3⟩ := hε.2 Λ' (hΛ' ε hΛ) fun u hu' =>
    ⟨h.isClean_of_push (h2 u hu').1, (h2 u hu').2.imp fun w hw => (hu u).2 w hw⟩
  choose w hw using fun k => (h2 (u k) (hS.1 k)).2
  refine ⟨m, fun k => h.push (u k), w, ⟨fun k => ⟨((h1 _).1 (hS.1 k)).1, ((h1 _).1 (hS.1 k)).2.1,
    ((h1 _).1 (hS.1 k)).2.2, fun p => ⟨_, rfl⟩⟩, fun v ⟨hv1, hv2, hv3, hv4⟩ => ?_⟩, hw,
      h3 m u w hS fun k => (hu _).2 _ (hw k)⟩
  obtain ⟨v, rfl⟩ := h.exists_push_eq hv4
  simpa only [h.isIsomorphic_push_iff] using hS.2 v ((h1 v).2 ⟨hv1, hv2, hv3⟩)

end Open

/-- **Disjoint unions of spheres in an open subset** `U`: for small regular perturbations the
numbers `x D` of the curves in `U` of area `D α` and Euler characteristic at least `2 D` do not
depend on the perturbation, and they are `x 1 ^ D / D!` if `x 1` is not zero. -/
theorem exists_sphereNumbers (h : IsAdmissiblePath closes σ (fun _ => J) i) {U : Set X}
    (hU : IsOpen U) (hUn : U.Nonempty) (hUc : IsCompact (closure U)) (hUi : Disjoint U (range i))
    {α : ℝ} (hα : 0 < α) (harea : ∀ u : BareMap (range i), ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun →
      (∀ p, u.toFun p ∈ U) → ∃ k : ℤ, area u σ = k * α)
    (hconf : ∀ D : ℕ, ∃ K ⊆ U, IsCompact K ∧ ∃ ε > 0, ∀ (u : BareMap (range i))
      (J₁ : u.carrier → EndoField E X),
      (∀ p, IsWithin σ J ε (u.toFun p) (J₁ p (u.toFun p)) (J (u.toFun p))) → u.IsHolomorphic J₁ →
        (∀ p, u.toFun p ∈ U) → area u σ = D * α → ∀ p, u.toFun p ∈ K) :
    ∃ x : ℕ → ℚ, (x 1 ≠ 0 → ∀ D, x D = x 1 ^ D / D.factorial) ∧ ∀ D : ℕ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ Λ : StaticFamily σ J (range i), Λ.IsSmall ε →
        (∀ u : BareMap (range i), (∃ k, u.IsHolomorphic (Λ.branch () u k)) →
          2 * D ≤ eulerCharacteristic u.carrier → area u σ = D * α → (∀ p, u.toFun p ∈ U) →
            IsClean E u ∧ ∃ w, HasWeight closes Λ () u w) →
        ∃ (m : ℕ) (u : Fin m → BareMap (range i)) (w : Fin m → ℚ),
          IsListFor {u : BareMap (range i) | (∃ k, u.IsHolomorphic (Λ.branch () u k)) ∧
            2 * D ≤ eulerCharacteristic u.carrier ∧ area u σ = D * α ∧ ∀ p, u.toFun p ∈ U} u ∧
          (∀ k, eulerCharacteristic (u k).carrier = 2 * D ∧ HasWeight closes Λ () (u k) (w k)) ∧
            ∑ k, w k = x D := by
  have hJ := (h.isSmoothFamily 0).isAlmostComplexStructure
  have hσ := h.isTamed 0
  obtain ⟨X', _, _, _, M', _, _, _, o', closes', σ', J', i', φ, ψ, rfl, h'⟩ :=
    exists_isOpenPart_of_isOpen h hU
  have : IsEmpty M' := ⟨fun m => disjoint_left.1 hUi ⟨i' m, rfl⟩ ⟨ψ m, ((h' 0).comm m).symm⟩⟩
  have : Nonempty X' := range_nonempty_iff_nonempty.1 hUn
  have h₁ : IsAdmissiblePath closes' σ' (fun _ => J' 0) i' := h.of_isOpenPart fun _ => h' 0
  have hc : IsLocalCopy σ' (J' 0) σ J φ :=
    ⟨(h' 0).isLocalDiffeomorph, (h' 0).form_eq, (h' 0).structure_eq⟩
  obtain ⟨V, _, _, _, w, hw⟩ := h.exists_isSmoothEmbedding
  obtain ⟨V', _, _, _, w', hw'⟩ := h₁.exists_isSmoothEmbedding
  have : T2Space X' := hw'.isEmbedding.t2Space
  have hA (u v : BareMap (range i)) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun)
      (hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ v.toFun) (A) (h3 : HasClass (range i) u.toFun A)
      (h4 : HasClass (range i) v.toFun A) : area u σ = area v σ :=
    area_eq_of_isSmoothEmbedding hw h.isLagrangianEmbedding hu hv h3 h4
  have hA' (u v : BareMap (range i')) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun)
      (hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ v.toFun) (A) (h3 : HasClass (range i') u.toFun A)
      (h4 : HasClass (range i') v.toFun A) : area u σ' = area v σ' :=
    area_eq_of_isSmoothEmbedding hw' h₁.isLagrangianEmbedding hu hv h3 h4
  obtain ⟨ε₁, hε₁, hnear⟩ := exists_isNearlyHolomorphic_of_isWithin hJ hσ (range i) hUc
  obtain ⟨ε₂, hε₂, hcard⟩ := h.exists_card_le hUc hα harea
  have hε := lt_min hε₁ hε₂
  obtain ⟨x, hx, hx1⟩ := exists_sphereValues h₁ hα hε (fun u hu => by
      obtain ⟨k, hk⟩ := harea (hc.push u) (hc.contMDiff_push_iff.2 hu) fun p => mem_range_self _
      exact ⟨k, (hc.area_push hu).symm.trans hk⟩) (fun u J₁ h3 h4 => by
      obtain ⟨J₂, h5, h6⟩ := hc.exists_isHolomorphic_push (i := i) h3 h4
      refine ⟨hc.isNearlyHolomorphic_push_iff.1 (hnear (hc.push (i := i) u) J₂ (fun p =>
        isWithin_mono hσ hε.le (min_le_left _ _) (h5 p)) h6 fun p =>
          subset_closure (mem_range_self _)), fun k hk => ?_⟩
      exact hcard (hc.push (i := i) u) J₂ (fun p => isWithin_mono hσ hε.le (min_le_right _ _)
        (h5 p)) h6 (fun p => mem_range_self _) k ((hc.area_push h4.1).trans hk)) fun D n => by
      obtain ⟨K, hKU, hK, ε, hε, h3⟩ := hconf D
      refine ⟨φ ⁻¹' K, D * α, ε,
        ((h' 0).isOpenEmbedding.isInducing.isCompact_preimage_iff hKU).2 hK, hε,
        fun u J₁ h4 h5 _ h6 => ?_⟩
      have h7 := (exists_mem_areaClass_iff hA' _ h5.1).1 h6
      obtain ⟨J₂, h8, h9⟩ := hc.exists_isHolomorphic_push (i := i) h4 h5
      exact ⟨h3 (hc.push (i := i) u) J₂ h8 h9 (fun p => mem_range_self _)
        ((hc.area_push h5.1).trans h7), h7.le⟩
  refine ⟨x, hx1, fun D => ?_⟩
  filter_upwards [IsValue.eventually_exists_isListFor (h' 0) hA (f := fun _ => (1 : ℚ)) (hx D),
    Ioc_mem_nhdsGT hε₂] with ε h3 h4 Λ hΛ hr
  obtain ⟨m, u, w, hu, hw, h5⟩ := h3 Λ hΛ hr
  refine ⟨m, u, w, hu, fun k => ⟨le_antisymm ?_ (hu.1 k).2.1, hw k⟩, by simpa using h5⟩
  obtain ⟨⟨l, hl⟩, -, h6, h7⟩ := hu.1 k
  have h8 := hcard (u k) _ (fun p => isWithin_mono hσ h4.1.le h4.2 (hΛ () (u k) l p _)) hl h7 D h6
  have h9 := (StatementNotions.CurveArea.eulerCharacteristic_le_two_mul_card (u k).carrier).2
  lia

end BareCurves
