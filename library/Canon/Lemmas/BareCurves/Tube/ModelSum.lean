/-
The value of a function of curves in the model, as a sum over the simple curves.
-/
import Canon.Lemmas.BareCurves.Tube.CountValue
import Canon.Lemmas.BareCurves.Tube.ModelBox
import Canon.Lemmas.BareCurves.Tube.ModelPath
import Canon.Lemmas.BareCurves.Tube.RegularFamily
import Canon.Lemmas.BareCurves.Tube.SimpleCurves
import Canon.Lemmas.BareCurves.Value.Character
import Canon.Lemmas.BareCurves.Value.LocalValue
import Canon.Lemmas.BareCurves.Value.Retracts
import Canon.Lemmas.BareCurves.Value.RigidOutside
import Canon.Lemmas.BareCurves.Value.SmallerSet

/-!
# Values in the model as sums over the simple curves

## Main result

* `BareCurves.IsTubeCount.eventually_eq_sum`
-/

open AlgebraicTopology Filter Manifold Set SkeinCount Topology
open Homfly hiding thickening
open scoped ContDiff LaurentSeries PowerSeries

noncomputable section

namespace BareCurves

/-- **The value in the model as a sum over the simple curves**: the curves consist of a curve in the
tube and of a simple curve. -/
theorem IsTubeCount.eventually_eq_sum {t : ℝ} (ht : t = 0 ∨ t = 1) {m : ℕ} {x : Fin m → ℝ}
    (hx : Function.Injective x) (hx' : range x = modelPoints t)
    {σ : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) modelSpace}
    (hσ : IsProductForm (2 * Real.pi * Real.log 2)⁻¹ (√2 / (4 * Real.pi)) σ)
    {closes : C(Circle, OrientedFrameBundle (thickeningOrientation modelRegion)) → Prop}
    (hcl : IsSpinTest closes) {v : Fin m → BareMap (range modelBrane)} {δ : Fin m → ℤˣ}
    (hv : ∀ q, (v q).IsHolomorphic (fun _ => modelStructure t) ∧ IsClean (Fin 3 → ℂ) (v q) ∧
      HasSignFor (modelStructure t) modelBrane closes (v q).toFun (δ q) ∧
      range (v q).toFun = modelPiece (x q) (modelSlope t (x q)) ∧ area (v q) σ = √2 ∧
      ∀ w : BareMap (range modelBrane), w.IsHolomorphic (fun _ => modelStructure t) →
        (∀ p, w.toFun p ∈ modelPiece (x q) (modelSlope t (x q))) → area w σ = √2 →
          w.IsIsomorphic (v q))
    {closes' : C(Circle, OrientedFrameBundle (thickeningOrientation tubeRegion)) → Prop}
    (hcl' : IsSpinTest closes') {Ψ : YoungDiagram → YoungDiagram → ℚ⸨X⸩}
    (hΨ : IsTubeCount closes' Ψ) {σ' : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) tube} {c' : ℝ}
    (hσ' : IsProductForm (2 * Real.pi * Real.log 2)⁻¹ c' σ')
    {ψ : thickening tubeRegion → thickening modelRegion}
    (h : IsOpenPart closes' σ' (productStructure 1 1) tubeBrane closes σ (modelStructure t)
      modelBrane (modelTube (modelSlope t 2)) ψ) {μ ν : YoungDiagram} (hν : ν.card = μ.card)
    {f : BareMap (range modelBrane) → ℚ⸨X⸩} (hf : IsCurveValue (fun _ => modelStructure t)
      modelBrane (thickeningOrientation modelRegion) fun q => f q.2) {N : ℤ}
    (hN : ∀ u, ∀ m < N - eulerCharacteristic u.carrier, (f u).coeff m = 0) {c : Fin m → ℚ⸨X⸩}
    (hf' : ∀ q (u : BareMap (range tubeBrane)) (β β' : Braid.BraidGroup μ.card),
      IsClean (Fin 3 → ℂ) u → IsEdgeHolomorphic (productStructure 1 1) u.toFun → HasBraids u β β' →
        ∀ χ, IsBraidCharacter μ.card χ → f ((h.push u).sum (v q)) =
          c q * (HahnSeries.single (-eulerCharacteristic u.carrier) (1 : ℚ) *
            ((χ β μ * χ β' ν : ℚ⟦X⟧) : ℚ⸨X⸩))) (j : ℤ) :
    ∀ᶠ n in atBot, ∀ y, IsValueIn closes σ (modelStructure t) modelBrane modelBox (μ.card + √2) n
      (fun u => (f u).coeff j) y → y = ((∑ q, ((δ q : ℤ) : ℚ⸨X⸩) * c q) * Ψ μ ν).coeff j := by
  obtain ⟨χ, hχ⟩ := exists_character μ.card
  replace hχ : IsBraidCharacter μ.card χ := hχ
  have hρ := modelSlope_pos t 2
  have hadm := isAdmissiblePath_model hσ hcl (τ := fun _ => t) contDiff_const
  obtain ⟨m₀, -⟩ := mem_range_modelBrane (z := ⟨![1, 0, 0], by simp [modelSpace]⟩).2
    (.inl (by simp))
  have : Nonempty (thickening modelRegion) := ⟨m₀⟩
  have : Nonempty modelSpace := ⟨modelBrane m₀⟩
  have hX : IsSmoothRetract 𝓘(ℝ, Fin 3 → ℂ) modelSpace :=
    isSmoothRetract_of_isSmoothEmbedding (.of_opens modelSpace)
  have hM : IsSmoothRetract (𝓡 3) (thickening modelRegion) :=
    isSmoothRetract_of_isLagrangianEmbedding (.of_opens modelSpace) hadm.isLagrangianEmbedding
  -- the holomorphic curves
  set φ := modelTube (modelSlope t 2) with hφ
  have hcore (u : BareMap (range modelBrane)) (hu : u.IsHolomorphic fun _ => modelStructure t)
      (p : u.carrier) : u.toFun p ∈ modelCore ∨ ∃ q, u.toFun p ∈ range (v q).toFun := by
    obtain h3 | ⟨y, hy, h3⟩ := mem_modelPiece_of_isHolomorphic ht hu p
    · exact .inl ⟨h3.2.2, h3.1, h3.2.1⟩
    · obtain ⟨q, rfl⟩ := hx'.ge hy
      exact .inr ⟨q, (hv q).2.2.2.1.ge h3⟩
  have hvφ (q p) : (v q).toFun p ∉ closure (range φ) :=
    notMem_closure_range_modelTube ht (hx'.le ⟨q, rfl⟩) ((hv q).2.2.2.1.le ⟨p, rfl⟩)
  have hvbox (q p) : (v q).toFun p ∈ modelBox := by
    obtain ⟨h3, h4, h5⟩ := norm_le_of_isHolomorphic_model (hv q).1 p
    exact ⟨⟨by linarith [h3.1], by linarith [h3.2]⟩, by linarith, by linarith⟩
  have hφbox : closure (range φ) ⊆ modelBox :=
    closure_range_modelTube_subset hρ (modelSlope_le_one _ _)
  have hφO : IsOpen (range φ) := h.isOpenEmbedding.isOpen_range
  have h1 (q) := hΨ.eventually_eq hχ rfl hν one_pos hσ' (c q)
    (fun u β β' hu hu' hβ => hf' q u β β' hu hu' hβ χ hχ) j
  obtain ⟨B, hB⟩ := (finite_range fun q => eulerCharacteristic (v q).carrier).bddAbove
  have h2 (q) : Tendsto (fun n : ℤ => n - eulerCharacteristic (v q).carrier) atBot atBot :=
    tendsto_atBot_add_const_right _ _ tendsto_id
  have hφ0 : (range φ).Nonempty := ⟨⟨![1, 0, 0], by simp [modelSpace]⟩,
    modelCore_subset_range_modelTube hρ.ne' (by simp [modelCore])⟩
  have h3 : IsCompact (closure (range φ)) :=
    isCompact_closure_modelBox.of_isClosed_subset isClosed_closure (hφbox.trans subset_closure)
  have h4 : (μ.card : ℝ) * (2 * Real.pi * Real.log 2 * (2 * Real.pi * Real.log 2)⁻¹) = μ.card := by
    rw [mul_inv_cancel₀ (by positivity), mul_one]
  filter_upwards [eventually_all.2 fun q => (h2 q).eventually (h1 q), eventually_le_atBot (N - j)]
    with n hn hnN y hy
  have h5 (u : BareMap (range modelBrane)) (hu : eulerCharacteristic u.carrier < n) :
      (f u).coeff j = 0 := hN u j (by omega)
  have hfj := hf.map (HahnSeries.coeff.addMonoidHom j)
  -- the value off the boundary of the tube
  have hO : IsOpen (range φ ∪ modelBox \ closure (range φ)) :=
    hφO.union (isOpen_modelBox.sdiff isClosed_closure)
  have hObox : range φ ∪ modelBox \ closure (range φ) ⊆ modelBox :=
    union_subset (subset_closure.trans hφbox) sdiff_subset
  have hcoreO : modelCore ∪ ⋃ q, range (v q).toFun ⊆ range φ ∪ modelBox \ closure (range φ) :=
    union_subset_union (modelCore_subset_range_modelTube hρ.ne')
      (iUnion_subset fun q => range_subset_iff.2 fun p => ⟨hvbox q p, hvφ q p⟩)
  have hcore' (u : BareMap (range modelBrane)) (hu : u.IsHolomorphic fun _ => modelStructure t)
      (p : u.carrier) : u.toFun p ∈ modelCore ∪ ⋃ q, range (v q).toFun :=
    (hcore u hu p).imp_right mem_iUnion.2
  obtain ⟨y₀, hy₀⟩ := exists_isValueIn (a := μ.card + √2) (n := n) hadm hX hM hO
    (hφ0.mono subset_union_left)
    (isCompact_closure_modelBox.of_isClosed_subset isClosed_closure (closure_mono hObox))
    (isCompact_modelCore.union (isCompact_iUnion fun q => isCompact_range (v q).continuous_toFun))
    hcoreO (fun _ _ u hu _ _ _ => hcore' u hu) (T := fun q => (f q.2).coeff j)
    (fun _ _ => hfj.isCurveValueIn _) fun q hq => h5 q.2 hq
  have h6 : y = y₀ := IsValueIn.eq_of_subset (a := μ.card + √2) (n := n)
    (f := fun u => (f u).coeff j) hy (hy₀ 0 ⟨le_rfl, zero_le_one⟩) hadm hX hM isOpen_modelBox
    isCompact_closure_modelBox hO hObox fun u hu _ _ _ p => hcoreO (hcore' u hu p)
  -- the values in the tube
  have h7 (q) : ∃ y, IsValue closes' (areaClass σ' μ.card)
      (n - eulerCharacteristic (v q).carrier) σ' (productStructure 1 1)
      (fun u => (f ((h.push u).sum (v q))).coeff j) y := by
    obtain ⟨y, hy⟩ := exists_isValueIn (a := μ.card) (n := n - eulerCharacteristic (v q).carrier)
      hadm hX hM hφO hφ0 h3 isCompact_modelCore
      (modelCore_subset_range_modelTube hρ.ne') (fun _ _ u hu hu' _ _ p =>
        (hcore u hu p).resolve_right fun ⟨q', p', h'⟩ => hvφ q' p' (h' ▸ hu' p))
      (T := fun q' => (f (q'.2.sum (v q))).coeff j) (fun _ _ => hfj.isCurveValueIn_sum (hv q).2.1
        (fun _ => ⟨(hv q).1.1, fun p _ => (hv q).1.2 p⟩) fun p hp => hvφ q p (subset_closure hp))
      fun q' hq' => h5 _ (by
        rw [eulerCharacteristic_sum]
        omega)
    exact ⟨y, hy 0 ⟨le_rfl, zero_le_one⟩ h rfl⟩
  choose y' hy' using h7
  obtain ⟨K₁, hK₁, a₁, ε₁, hε₁, hconf⟩ := exists_isConfined_tube (l := fun _ => 1) contDiff_const
    (fun _ => one_pos) continuous_const continuous_const (fun _ => hσ') μ.card (n - B)
  replace hconf := hconf 0 ⟨le_rfl, zero_le_one⟩
  rw [Int.cast_natCast, h4] at hconf
  have h8 : y = ∑ q, ((δ q : ℤ) : ℚ) • y' q := by
    refine IsValueIn.eq_sum_of_rigid (a := μ.card) (b := √2) (n := n) (n₁ := n - B) (v := v) hadm
      hX hM h isOpen_modelBox isCompact_closure_modelBox (subset_closure.trans hφbox)
      (modelCore_subset_range_modelTube hρ.ne') (fun q => ⟨(hv q).1, (hv q).2.1, (hv q).2.2.1,
        (hv q).2.2.2.2.1, fun p => ⟨hvbox q p, hvφ q p⟩⟩) (fun q q' hq => ?_)
      (fun u hu _ _ p => hcore u hu p) (fun u w hu hu' hw hw' ha => ?_) hK₁ hε₁ hconf
      (fun ε hε => ?_) (fun q => ?_) (f := fun u => (f u).coeff j) ?_ hy'
    · obtain ⟨p⟩ : Nonempty (v q).carrier := by
        by_contra! h8
        have h9 := (hv q).2.2.2.2.1
        rw [area_of_isEmpty] at h9
        exact absurd h9.symm (by positivity)
      obtain ⟨e, -, he⟩ := hq
      have h8 := ((hv q).2.2.2.1.le ⟨p, rfl⟩).1
      rw [← he] at h8
      exact hx (Complex.ofReal_injective (h8.symm.trans ((hv q').2.2.2.1.le ⟨e p, rfl⟩).1))
    · obtain ⟨k, hk⟩ := exists_area_eq_intCast hσ hu hu'
      obtain ⟨d, hd, hd'⟩ := exists_area_eq_mul hσ hw fun p =>
        let ⟨q, hq⟩ := hw' p
        ⟨x q, hx'.le ⟨q, rfl⟩, (hv q).2.2.2.1.le hq⟩
      have h8 : d = 1 := by
        by_contra h8
        refine irrational_sqrt_two ⟨(μ.card - k) / (d - 1), ?_⟩
        have h9 : (d : ℝ) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast h8)
        push_cast
        rw [div_eq_iff h9]
        linarith
      obtain ⟨y, hy, h9⟩ := hd' h8
      obtain ⟨q, rfl⟩ := hx'.ge hy
      exact ⟨q, (hv q).2.2.2.2.2 w hw h9 (by rw [hd, h8, Nat.cast_one, one_mul])⟩
    · obtain ⟨Λ, h8, h9, -⟩ := exists_family_hasBraids hcl' one_pos hσ' μ.card (n - B) hε
      rw [h4] at h9
      exact ⟨Λ, h8, h9⟩
    · linarith [hB ⟨q, rfl⟩]
    · rw [h6]
      exact hy₀ 0 ⟨le_rfl, zero_le_one⟩
  rw [h8, Finset.sum_mul, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hn q (y' q) (h4.symm ▸ hy' q), mul_assoc, ← zsmul_eq_mul, HahnSeries.coeff_smul]
  simp

end BareCurves
