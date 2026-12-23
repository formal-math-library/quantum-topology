/-
Lemmas only: the value of the curves in a smaller open subset.
-/
import Canon.Lemmas.BareCurves.Value.AreaClass
import Canon.Lemmas.BareCurves.Value.Confined
import Canon.Lemmas.BareCurves.Value.OpenFactor
import Canon.Lemmas.BareCurves.Value.OpenSets

/-!
# Values in smaller open subsets

The curves near the holomorphic ones of a given area lie in each open subset that contains these.
So the value of the curves in an open subset can be computed in such a smaller one.

## Main results

* `BareCurves.IsCurveValueIn.mono`: the relations at the nodes in a smaller open subset.
* `BareCurves.IsValueIn.eq_of_subset`: **the values agree**.
-/

open AlgebraicTopology Manifold Set SkeinCount
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}
  {closes : C(Circle, OrientedFrameBundle o) → Prop} {σ : SymplecticForm 𝓘(ℝ, E) X} {i : M → X}
  {V : Type*} [AddCommGroup V] {U O : Set X}

/-- **The relations at the nodes** hold in each smaller open subset. -/
theorem IsCurveValueIn.mono {J : ℝ → EndoField E X} {T : ℝ × BareMap (range i) → V}
    (hT : IsCurveValueIn closes σ J i U T) (h : IsAdmissiblePath closes σ J i) (hU : IsOpen U)
    (hOU : O ⊆ U) : IsCurveValueIn closes σ J i O T := by
  intro E' _ _ _ X' _ _ _ M' _ _ _ o' closes' σ' J' i' φ ψ h' hφ
  obtain ⟨X₁, _, _, _, M₁, _, _, _, o₁, closes₁, σ₁, J₁, i₁, φ₁, ψ₁, hφ₁, h₁⟩ :=
    exists_isOpenPart_of_isOpen h hU
  obtain ⟨φ₂, ψ₂, rfl, rfl⟩ :=
    (h' 0).exists_factor (h₁ 0) (hφ.trans_subset (hOU.trans_eq hφ₁.symm))
  exact (hT h₁ hφ₁).comp_push fun t => (h' t).of_comp (h₁ t) rfl rfl

/-- **The value in a smaller open subset** that contains the holomorphic curves is the same. -/
theorem IsValueIn.eq_of_subset [Module ℚ V] {J : EndoField E X} {a : ℝ} {n : ℤ}
    {f : BareMap (range i) → V} {x y : V} (hx : IsValueIn closes σ J i U a n f x)
    (hy : IsValueIn closes σ J i O a n f y) (h : IsAdmissiblePath closes σ (fun _ => J) i)
    (hX : IsSmoothRetract 𝓘(ℝ, E) X) (hM : IsSmoothRetract (𝓡 3) M) (hU : IsOpen U)
    (hU' : IsCompact (closure U)) (hO : IsOpen O) (hOU : O ⊆ U)
    (hcurves : ∀ u : BareMap (range i), u.IsHolomorphic (fun _ => J) →
      (∀ p, u.toFun p ∈ closure U) → n ≤ eulerCharacteristic u.carrier → area u σ = a →
        ∀ p, u.toFun p ∈ O) : x = y := by
  have hJ := (h.isSmoothFamily 0).isAlmostComplexStructure
  have hσ := h.isTamed 0
  have hA (u v : BareMap (range i)) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun)
      (hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ v.toFun) A (h3 : HasClass (range i) u.toFun A)
      (h4 : HasClass (range i) v.toFun A) : area u σ = area v σ :=
    area_eq_of_hasClass hX hM h.isLagrangianEmbedding hu hv h3 h4
  obtain ⟨W, _, _, _, w, hw⟩ := h.exists_isSmoothEmbedding
  obtain ⟨ε, hε, h'⟩ := exists_forall_mem_of_curves hJ hσ h.isLagrangianEmbedding
    h.isClosed_range hw hU' hO n a
  obtain ⟨X₁, _, _, _, M₁, _, _, _, o₁, closes₁, σ₁, J₁, i₁, φ₁, ψ₁, hφ₁, h₁⟩ :=
    exists_isOpenPart_of_isOpen h hU
  obtain ⟨X₂, _, _, _, M₂, _, _, _, o₂, closes₂, σ₂, J₂, i₂, φ₂, ψ₂, hφ₂, h₂⟩ :=
    exists_isOpenPart_of_isOpen h hO
  replace h₁ := h₁ 0
  replace h₂ := h₂ 0
  obtain ⟨φ₃, ψ₃, rfl, rfl⟩ := h₂.exists_factor h₁ (hφ₂.trans_subset (hOU.trans_eq hφ₁.symm))
  have h₃ := h₂.of_comp h₁ rfl rfl
  refine IsValue.eq_of_forall_mem (ε := min (ε / 4) (1 / 2)) (h₁.isTamed hσ) h₃ (by positivity)
    (fun u J' h3 h4 h5 ⟨A, hA', h6⟩ _ _ p => ?_)
    (fun u hu => h₃.exists_mem_areaClass_iff (fun _ _ hu hv _ => h₁.area_eq hA hu hv) a hu)
    (fun _ _ => rfl) (hx h₁ hφ₁) (hy h₂ hφ₂)
  obtain ⟨J'', -, h7, h8⟩ :=
    h₁.exists_isHolomorphic_push hJ hσ (by positivity) (min_le_right _ _) h3 h4
  obtain ⟨B, h9⟩ := h₁.exists_hasClass_push h6
  have h10 : area (h₁.push u) σ = a := (h₁.area_push h4.1).trans (hA' u h4.1 h6)
  have h11 := h' (h₁.push u) J'' (fun p => isWithin_mono hσ (by positivity)
    (by linarith [min_le_left (ε / 4) (1 / 2)]) (h7 p)) h8
      (fun p => subset_closure (hφ₁ ▸ ⟨_, rfl⟩)) h5 h10.le B h9 (fun v h11 h12 h13 h14 =>
        hcurves v h11 h12 h13 ((hA v _ h11.1 h8.1 B h14 h9).trans h10)) p
  rw [← hφ₂] at h11
  obtain ⟨y, hy⟩ := h11
  exact ⟨y, h₁.injective hy⟩

end BareCurves
