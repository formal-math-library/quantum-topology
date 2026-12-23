/-
The value of a function of curves that are rigid outside an open part of the manifold.
-/
import Canon.Lemmas.BareCurves.Value.IteratedValue
import Canon.Lemmas.BareCurves.Value.OpenFactor
import Canon.Lemmas.BareCurves.Value.OpenSets
import Canon.Lemmas.BareCurves.Value.RigidCurves
import Canon.Lemmas.BareCurves.Value.RigidPart

/-!
# Values with rigid curves outside an open part

If the holomorphic curves outside an open part are finitely many rigid ones, then the value of a
function of curves is a sum of values for the curves in this part.

## Main result

* `BareCurves.IsValueIn.eq_sum_of_rigid`
-/

open AlgebraicTopology Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {o : Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X} {V : Type*} [AddCommGroup V] [Module ℚ V]
  {E₁ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {X₁ : Type} [TopologicalSpace X₁]
  [ChartedSpace E₁ X₁] [IsManifold 𝓘(ℝ, E₁) ∞ X₁] {M₁ : Type} [TopologicalSpace M₁]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁] [IsManifold (𝓡 3) ∞ M₁] {o₁ : Orientation (𝓡 3) M₁}
  {closes₁ : C(Circle, OrientedFrameBundle o₁) → Prop} {σ₁ : SymplecticForm 𝓘(ℝ, E₁) X₁}
  {J₁ : EndoField E₁ X₁} {i₁ : M₁ → X₁} {φ₁ : X₁ → X} {ψ₁ : M₁ → M}

/-- **The value with rigid curves outside an open part**: if the holomorphic curves outside are
rigid, then the value is a sum of values for the curves in the open part. -/
theorem IsValueIn.eq_sum_of_rigid [CompleteSpace E₁] (h : IsAdmissiblePath closes σ (fun _ => J) i)
    (hX : IsSmoothRetract 𝓘(ℝ, E) X) (hM : IsSmoothRetract (𝓡 3) M)
    (g : IsOpenPart closes₁ σ₁ J₁ i₁ closes σ J i φ₁ ψ₁) {U K : Set X} (hU : IsOpen U)
    (hU' : IsCompact (closure U)) (hgU : range φ₁ ⊆ U) (hK : K ⊆ range φ₁) {a b : ℝ} {n n₁ : ℤ}
    {m : ℕ} {v : Fin m → BareMap (range i)} {δ : Fin m → ℤˣ}
    (hv : ∀ q, (v q).IsHolomorphic (fun _ => J) ∧ IsClean E (v q) ∧
      HasSignFor J i closes (v q).toFun (δ q) ∧ area (v q) σ = b ∧
        ∀ p, (v q).toFun p ∈ U \ closure (range φ₁))
    (hne : ∀ q q', (v q).IsIsomorphic (v q') → q = q')
    (hcurves : ∀ u : BareMap (range i), u.IsHolomorphic (fun _ => J) →
      (∀ p, u.toFun p ∈ closure U) → area u σ = a + b →
        ∀ p, u.toFun p ∈ K ∨ ∃ q, u.toFun p ∈ range (v q).toFun)
    (hrigid : ∀ u w : BareMap (range i), ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun →
      (∀ p, u.toFun p ∈ range φ₁) → w.IsHolomorphic (fun _ => J) →
        (∀ p, ∃ q, w.toFun p ∈ range (v q).toFun) → area u σ + area w σ = a + b →
          ∃ q, w.IsIsomorphic (v q)) {K₁ : Set X₁} (hK₁ : IsCompact K₁) {a₁ ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (hconf : IsConfined σ₁ J₁ (areaClass (L := range i₁) σ₁ a) n₁ K₁ a₁ ε₁)
    (hreg : ∀ ε > 0, ∃ Λ : StaticFamily σ₁ J₁ (range i₁), Λ.IsSmall ε ∧
      IsRegularFor closes₁ (areaClass σ₁ a) n₁ Λ)
    (hn : ∀ q, n₁ + eulerCharacteristic (v q).carrier ≤ n) {f : BareMap (range i) → V} {x : V}
    {y : Fin m → V} (hx : IsValueIn closes σ J i (range φ₁ ∪ U \ closure (range φ₁)) (a + b) n f x)
    (hy : ∀ q, IsValue closes₁ (areaClass σ₁ a) (n - eulerCharacteristic (v q).carrier) σ₁ J₁
      (fun u => f ((g.push u).sum (v q))) (y q)) : x = ∑ q, ((δ q : ℤ) : ℚ) • y q := by
  have hJ := (h.isSmoothFamily 0).isAlmostComplexStructure
  have hσ := h.isTamed 0
  have hA (u v : BareMap (range i)) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun)
      (hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ v.toFun) A (h3 : HasClass (range i) u.toFun A)
      (h4 : HasClass (range i) v.toFun A) : area u σ = area v σ :=
    area_eq_of_hasClass hX hM h.isLagrangianEmbedding hu hv h3 h4
  obtain ⟨ε, hε, h1⟩ := exists_isIsomorphic_of_isWithin h hX hM hU' hgU hK hcurves hrigid n
  -- the union of the open part and of the exterior
  obtain ⟨X', _, _, _, M', _, _, _, o', closes', σ', J', i', φ, ψ, hr, h'⟩ :=
    exists_isOpenPart_of_isOpen h
      (g.isOpenEmbedding.isOpen_range.union (hU.sdiff (isClosed_closure (s := range φ₁))))
  replace h' := h' 0
  obtain ⟨χ, ψ₂, rfl, rfl⟩ := g.exists_factor h' (subset_union_left.trans_eq hr.symm)
  have g' := g.of_comp h' rfl rfl
  have hW : range χ = φ ⁻¹' closure (range (φ ∘ χ)) := by
    refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨x, rfl⟩
      exact subset_closure ⟨x, rfl⟩
    · obtain ⟨y, hy⟩ | h2 := hr.subset (mem_range_self x)
      exacts [⟨y, h'.injective hy⟩, (h2.2 hx).elim]
  have hW' : IsClopen (range χ) :=
    ⟨hW ▸ isClosed_closure.preimage h'.isOpenEmbedding.continuous, g'.isOpenEmbedding.isOpen_range⟩
  have hJ' : IsAlmostComplexStructure (J' 0) := funext h'.eq_pullField_structure ▸
    isAlmostComplexStructure_pullField h'.isLocalDiffeomorph hJ
  choose v' hv' using fun q => h'.exists_push_eq (u := v q) fun p =>
    hr.symm.subset (.inr ((hv q).2.2.2.2 p))
  obtain rfl : (fun q => h'.push (v' q)) = v := funext hv'
  have hJφ : J' 0 = pullField φ J := funext h'.eq_pullField_structure
  have hA' (u : BareMap (range i')) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun) :=
    exists_mem_areaClass_iff (fun _ _ hu hv _ => h'.area_eq hA hu hv) (a + b) hu
  refine IsValue.eq_sum_of_isClopen hJ' (h'.isTamed hσ) hW' (a := a + b) hA' (v := v')
    (δ := δ) (fun q => ⟨?_, h'.isClean_of_push (hv q).2.1,
      (h'.hasSignFor_comp_iff hJ' hJ h'.structure_eq).1 (hv q).2.2.1,
      fun p hp => ((hv q).2.2.2.2 p).2 (hW.subset hp)⟩)
    (fun q q' hq => hne q q' (h'.isIsomorphic_push_iff.2 hq))
    (ε := min (ε / 4) (1 / 2)) (by positivity)
    (fun u J'' h2 h3 h4 h5 (h6 : (partIn u hW'.compl).IsHolomorphic _) => ?_) (hx h' hr)
    (hK₁.image g'.isOpenEmbedding.continuous) ?_
  · rw [hJφ]
    exact h'.isHolomorphic_push_iff.1 (hv q).1
  · rw [hJφ] at h6
    obtain ⟨h7, h8⟩ := invariants_eq_of_isIsomorphic (isIsomorphic_sum_partIn u hW')
    have h9 := ((isHolomorphic_partIn_iff u hW').1 h3).1
    obtain ⟨J₂, -, h10, h11⟩ := h'.exists_isHolomorphic_push hJ hσ (u := partIn u hW')
      (by positivity) (min_le_right _ _) (fun p => h2 p.1) h9
    refine (h1 (h'.push (partIn u hW')) (h'.push (partIn u hW'.compl)) J₂
      (fun p => isWithin_mono hσ (by positivity) (by linarith [min_le_left (ε / 4) (1 / 2)])
        (h10 p)) h11 (fun p => ?_) (h'.isHolomorphic_push_iff.2 h6) (fun p => ?_) ?_ ?_).imp
          fun q hq => h'.isIsomorphic_push_iff.1 hq
    · obtain ⟨x, hx⟩ := p.2
      exact ⟨x, congrArg φ hx⟩
    · obtain ⟨x, hx⟩ | h12 := hr.subset (mem_range_self (u.toFun p.1))
      exacts [(p.2 ⟨x, h'.injective hx⟩).elim, ⟨h12.1, fun h13 => h12.2 (subset_closure h13)⟩]
    · exact (h7.trans (eulerCharacteristic_sum _ _)) ▸ h4
    · rw [h'.area_push h9.1, h'.area_push h6.1, ← area_sum h9.1 h6.1]
      exact (hA' _ (h9.1.sumElim h6.1)).1
        (((hA' u h3.1).2 h5).imp fun A hA => ⟨hA.1, (h8 A).1 hA.2⟩)
  · filter_upwards [eventually_all.2 hy, Ioo_mem_nhdsGT hε₁] with ε₂ h2 hε₂
    obtain ⟨Λ, hΛ, h3⟩ := hreg ε₂ hε₂.1
    refine ⟨g'.extendFamily hW'.isClosed hJ' (h'.isTamed hσ) Λ, g'.isSmall_extendFamily hΛ,
      fun q => ?_⟩
    have h4 : IsRegularFor closes₁ (areaClass σ₁ a)
        (n - eulerCharacteristic (h'.push (v' q)).carrier) Λ := fun u hu =>
      h3 u ⟨hu.1, (by linarith [hn q, hu.2.1]), hu.2.2⟩
    obtain ⟨⟨l, u, hu⟩, h5⟩ := (h2 q).2 Λ hΛ h4
    choose w hw using fun k => (h4 _ (hu.1 k)).2
    have h6 : area (v' q) σ' = b :=
      (h'.area_push (h'.isClean_of_push (hv q).2.1).1).symm.trans (hv q).2.2.2.1
    refine ⟨l, fun k => g'.push (u k), w, ?_, fun k => ⟨fun p => ?_,
      g'.isClean_push (h4 _ (hu.1 k)).1, ?_⟩, .trans ?_ (h5 l u w hu hw)⟩
    · rw [h6, add_sub_cancel_right]
      exact g'.isListFor_extendFamily (fun _ _ hu hv _ => h'.area_eq hA hu hv) hu
    · obtain ⟨⟨j, hj⟩, h7, h8⟩ := hu.1 k
      exact ⟨_, (hconf (u k) _ (fun p => isWithin_mono (g.isTamed hσ) hε₂.1.le hε₂.2.le
        (hΛ () (u k) j p _)) hj (by linarith [hn q, h7]) h8).1 p, rfl⟩
    · have h7 (p) : (g'.push (u k)).toFun p ∈ range χ := ⟨_, rfl⟩
      exact g'.hasWeight_extendFamily h7 ((g'.pull_push h7).symm ▸ hw k)
    · exact Finset.sum_congr rfl fun k _ => congrArg (w k • f ·) (h'.push_sum _ _)

end BareCurves
