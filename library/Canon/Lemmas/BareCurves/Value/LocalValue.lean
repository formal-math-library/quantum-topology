/-
The curves in an open subset have a value.
-/
import Canon.Lemmas.BareCurves.Tube.BoundaryFunctions
import Canon.Lemmas.BareCurves.Value.AreaClass
import Canon.Lemmas.BareCurves.Value.BraneUnique
import Canon.Lemmas.BareCurves.Value.Confined
import Canon.Lemmas.BareCurves.Value.Existence
import Canon.Lemmas.BareCurves.Value.MapValue
import Canon.Lemmas.BareCurves.Value.OpenConfined
import Canon.Lemmas.BareCurves.Value.OpenFactor
import Canon.Lemmas.BareCurves.Value.OpenSets
import Canon.Lemmas.BareCurves.Value.Series

/-!
# Values of the curves in an open subset

If the holomorphic curves of a given area cannot leave an open subset, then the functions of curves
that satisfy the relations at the nodes have a value there.  It does not change along a path of
almost complex structures.

## Main results

* `BareCurves.exists_isValueIn`: the value exists.
* `BareCurves.exists_isSeriesValueIn`: the same for functions with Laurent series as values.
-/

open AlgebraicTopology Filter Manifold Set SkeinCount Topology
open HahnSeries (truncLT truncLTLinearMap)
open scoped ContDiff LaurentSeries

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}
  {closes : C(Circle, OrientedFrameBundle o) → Prop} {σ : SymplecticForm 𝓘(ℝ, E) X}
  {J : ℝ → EndoField E X} {i : M → X} {V : Type*} [AddCommGroup V] [Module ℚ V] {K U : Set X}
  {a : ℝ} {n : ℤ}

omit [FiniteDimensional ℝ E] in
/-- A constant form is a continuous family. -/
theorem isContinuousFamily_const (hσ : ∀ t, σ.IsTamed (J t)) :
    IsContinuousFamily (fun _ : ℝ => σ) J := fun t K _ ε hε => .of_forall fun s x _ v w => by
  have h (v : TangentSpace 𝓘(ℝ, E) x) : 0 ≤ σ.toFun x ![v, J t x v] := by
    rcases eq_or_ne v 0 with rfl | hv
    · exact (σ.toFun x).map_coord_zero (m := ![0, _]) 0 rfl |>.ge
    · exact (hσ t x v hv).le
  rw [sub_self, abs_zero]
  exact mul_nonneg hε.le (add_nonneg (h v) (h w))

/-- The structure at one time of a path. -/
theorem IsAdmissiblePath.const (h : IsAdmissiblePath closes σ J i) (t : ℝ) :
    IsAdmissiblePath closes σ (fun _ => J t) i :=
  have hJ := (h.isSmoothFamily t).isAlmostComplexStructure
  { h with
    isSmoothFamily := fun _ =>
      ⟨univ, univ_mem, fun _ _ => hJ, (hJ.contMDiff.comp contMDiff_snd).contMDiffOn⟩
    isTamed := fun _ => h.isTamed t
    exists_isRealVolumeForm := fun _ => h.exists_isRealVolumeForm t }

section Part

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {X' : Type} [TopologicalSpace X']
  [ChartedSpace E' X'] [IsManifold 𝓘(ℝ, E') ∞ X'] {M' : Type} [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M'] {o' : Orientation (𝓡 3) M'}
  {closes' : C(Circle, OrientedFrameBundle o') → Prop} {σ' : SymplecticForm 𝓘(ℝ, E') X'}
  {J' : ℝ → EndoField E' X'} {i' : M' → X'} {φ : X' → X} {ψ : M' → M}

/-- An open part has the same dimension. -/
theorem IsOpenPart.finiteDimensional {J : EndoField E X} {J' : EndoField E' X'}
    (h : IsOpenPart closes' σ' J' i' closes σ J i φ ψ) (x : X') : FiniteDimensional ℝ E' := by
  have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) (φ x)) := ‹FiniteDimensional ℝ E›
  exact (h.isLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp)
    x).toLinearEquiv.symm.finiteDimensional

/-- The curves in an open part have a value. -/
theorem IsAdmissiblePath.exists_isValue [Nonempty X'] (h : IsAdmissiblePath closes σ J i)
    (hX : IsSmoothRetract 𝓘(ℝ, E) X) (hM : IsSmoothRetract (𝓡 3) M)
    (h' : ∀ t, IsOpenPart closes' σ' (J' t) i' closes σ (J t) i φ ψ)
    (hφ : IsCompact (closure (range φ))) (hK : IsCompact K) (hKφ : K ⊆ range φ)
    (hcurves : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u : BareMap (range i), u.IsHolomorphic (fun _ => J t) →
      (∀ p, u.toFun p ∈ closure (range φ)) → n ≤ eulerCharacteristic u.carrier → area u σ = a →
        ∀ p, u.toFun p ∈ K) {T : ℝ × BareMap (range i') → V} (hT : ∀ τ : ℝ → ℝ, ContDiff ℝ ∞ τ →
      IsCurveValue (fun s => J' (τ s)) i' o' fun q => T (τ q.1, q.2))
    (hT0 : ∀ q, eulerCharacteristic q.2.carrier < n → T q = 0) : ∃ x, ∀ t ∈ Icc (0 : ℝ) 1,
      IsValue closes' (areaClass σ' a) n σ' (J' t) (fun u => T (t, u)) x := by
  have := (h' 0).finiteDimensional (Classical.arbitrary X')
  have h₁ := h.of_isOpenPart h'
  obtain ⟨W, _, _, _, w, hw⟩ := h.exists_isSmoothEmbedding
  obtain ⟨W', _, _, _, w', hw'⟩ := h₁.exists_isSmoothEmbedding
  have := hw'.isEmbedding.t2Space
  have := hw'.isEmbedding.secondCountableTopology
  obtain ⟨K', hK', ε, hε, hA⟩ := exists_isConfined_path (fun t => h' t) h.isSmoothFamily h.isTamed
    (isContinuousFamily_const h.isTamed) (fun _ => h.isLagrangianEmbedding) h.isClosed_range hw hφ
    hK hKφ (𝒜 := areaClass σ' a) (n := n) (a := a)
    (fun _ _ u hu ⟨A, hA, hu'⟩ => (hA u hu hu').le)
    fun t ht u v hu hu' hn hv ⟨B, hB, hv'⟩ ⟨A, hA, hA'⟩ => hcurves t ht u hu hu' hn <|
      (area_eq_of_hasClass hX hM h.isLagrangianEmbedding hu.1
        ((h' t).isLocalDiffeomorph.contMDiff.comp hv) hA hA').trans
          (((h' t).area_push hv).trans (hB v hv hv'))
  choose Ω hΩ using h₁.exists_isRealVolumeForm
  obtain ⟨d, hd⟩ := h₁.exists_isLocalDiffeomorph
  exact BareCurves.exists_isValue h₁.isSpinTest h₁.isSmoothFamily h₁.isTamed
    (isContinuousFamily_const h₁.isTamed) (fun _ => h₁.isLagrangianEmbedding) h₁.isClosed_range hd
    hΩ hw' hK' hε hA hT hT0

/-- **The value in an open part** that contains the holomorphic curves is the value in the whole
manifold. -/
theorem IsValue.comp_push [Nonempty X'] {J : EndoField E X} {J' : EndoField E' X'}
    (h : IsAdmissiblePath closes σ (fun _ => J) i) (hX : IsSmoothRetract 𝓘(ℝ, E) X)
    (hM : IsSmoothRetract (𝓡 3) M) (h' : IsOpenPart closes' σ' J' i' closes σ J i φ ψ)
    {K₀ : Set X} (hK₀ : IsCompact K₀) {b ε : ℝ} (hε : 0 < ε)
    (hA : IsConfined (L := range i) σ J (areaClass σ a) n K₀ b ε) (hK : IsCompact K)
    (hKφ : K ⊆ range φ)
    (hcurves : ∀ u : BareMap (range i), u.IsHolomorphic (fun _ => J) →
      n ≤ eulerCharacteristic u.carrier → area u σ = a → ∀ p, u.toFun p ∈ K)
    {f : BareMap (range i) → V} (hf : IsCurveValue (fun _ => J) i o fun q => f q.2)
    (hf0 : ∀ u, eulerCharacteristic u.carrier < n → f u = 0) {x : V}
    (hx : IsValue closes (areaClass σ a) n σ J f x) :
    IsValue closes' (areaClass σ' a) n σ' J' (fun u => f (h'.push u)) x := by
  have hclass (u v : BareMap (range i)) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun)
      (hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ v.toFun) (A) (huA : HasClass (range i) u.toFun A)
      (hvA : HasClass (range i) v.toFun A) : area u σ = area v σ :=
    area_eq_of_hasClass hX hM h.isLagrangianEmbedding hu hv huA hvA
  have hJ := (h.isSmoothFamily 0).isAlmostComplexStructure
  have := h'.finiteDimensional (Classical.arbitrary X')
  have h₁ := h.of_isOpenPart (J' := fun _ => J') fun _ => h'
  obtain ⟨W, _, _, _, w, hw⟩ := h.exists_isSmoothEmbedding
  obtain ⟨W', _, _, _, w', hw'⟩ := h₁.exists_isSmoothEmbedding
  have := hw.isEmbedding.t2Space
  have := hw'.isEmbedding.t2Space
  have := hw'.isEmbedding.secondCountableTopology
  have := Manifold.locallyCompact_of_finiteDimensional (M := X) 𝓘(ℝ, E)
  -- the curves near the holomorphic ones
  obtain ⟨O, hO, hKO, hOφ, hO'⟩ := exists_open_between_and_isCompact_closure hK
    h'.isOpenEmbedding.isOpen_range hKφ
  obtain ⟨ε', hε', h1⟩ := hA.exists_forall_mem hJ (h.isTamed 0) h.isLagrangianEmbedding
    h.isClosed_range hw hK₀ hε hO fun u hu hn ⟨A, hA, huA⟩ p =>
      hKO (hcurves u hu hn (hA u hu.1 huA) p)
  have h2 : IsConfined σ J (areaClass σ a) n (closure O) b ε' := fun u J₁ h3 h4 h5 h6 =>
    (h1 u J₁ h3 h4 h5 h6).imp_left fun h7 p => subset_closure (h7 p).2
  have h3 := h'.isConfined_preimage hJ (h.isTamed 0) hε' h2 (𝒜' := areaClass σ' a) fun u hu =>
    (h'.exists_mem_areaClass_iff hclass a hu).1
  have h4 : IsCurveValue (fun _ => J') i' o' fun q => f (h'.push q.2) := hf.comp_push fun _ => h'
  choose Ω hΩ using h₁.exists_isRealVolumeForm
  obtain ⟨d, hd⟩ := h₁.exists_isLocalDiffeomorph
  obtain ⟨x', hx'⟩ := BareCurves.exists_isValue h₁.isSpinTest h₁.isSmoothFamily h₁.isTamed
    (isContinuousFamily_const h₁.isTamed) (fun _ => h₁.isLagrangianEmbedding) h₁.isClosed_range hd
    hΩ hw' ((h'.isOpenEmbedding.isInducing.isCompact_preimage_iff hOφ).2 hO')
    (ε₀ := min (ε' / 4) (1 / 2)) (by positivity) (fun _ _ => h3)
    (T := fun q => f (h'.push q.2)) (fun _ _ => h4) fun q hq => hf0 (h'.push q.2) hq
  have h5 := IsValue.eq_of_forall_mem (h.isTamed 0) h' hε'
    (fun u J₁ h3 h4 h5 h6 _ _ p => hOφ ((h2 u J₁ h3 h4 h5 h6).1 p))
    (fun u hu => h'.exists_mem_areaClass_iff hclass a hu) (fun _ _ => rfl) hx
    (hx' 0 ⟨le_rfl, zero_le_one⟩)
  exact h5 ▸ hx' 0 ⟨le_rfl, zero_le_one⟩

end Part

/-- **The curves in an open subset have a value**, which is the same for all times. -/
theorem exists_isValueIn (h : IsAdmissiblePath closes σ J i) (hX : IsSmoothRetract 𝓘(ℝ, E) X)
    (hM : IsSmoothRetract (𝓡 3) M) (hU : IsOpen U) (hU0 : U.Nonempty) (hU' : IsCompact (closure U))
    (hK : IsCompact K) (hKU : K ⊆ U) (hcurves : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u : BareMap (range i),
      u.IsHolomorphic (fun _ => J t) → (∀ p, u.toFun p ∈ closure U) →
      n ≤ eulerCharacteristic u.carrier → area u σ = a → ∀ p, u.toFun p ∈ K)
    {T : ℝ × BareMap (range i) → V} (hT : ∀ τ : ℝ → ℝ, ContDiff ℝ ∞ τ →
      IsCurveValueIn closes σ (fun s => J (τ s)) i U fun q => T (τ q.1, q.2))
    (hT0 : ∀ q, eulerCharacteristic q.2.carrier < n → T q = 0) : ∃ x, ∀ t ∈ Icc (0 : ℝ) 1,
      IsValueIn closes σ (J t) i U a n (fun u => T (t, u)) x := by
  obtain ⟨X₁, _, _, _, M₁, _, _, _, o₁, closes₁, σ₁, J₁, i₁, φ₁, ψ₁, rfl, h₁⟩ :=
    exists_isOpenPart_of_isOpen h hU
  have : Nonempty X₁ := range_nonempty_iff_nonempty.1 hU0
  have hA (u v : BareMap (range i)) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun)
      (hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ v.toFun) (A) (huA : HasClass (range i) u.toFun A)
      (hvA : HasClass (range i) v.toFun A) : area u σ = area v σ :=
    area_eq_of_hasClass hX hM h.isLagrangianEmbedding hu hv huA hvA
  obtain ⟨x, hx⟩ := h.exists_isValue hX hM h₁ hU' hK hKU hcurves
    (T := fun q => T (q.1, (h₁ q.1).push q.2)) (fun τ hτ => hT τ hτ (fun s => h₁ (τ s)) rfl)
    fun q hq => hT0 (q.1, (h₁ q.1).push q.2) hq
  refine ⟨x, fun t ht E' _ _ _ X' _ _ _ M' _ _ _ o' closes' σ' J' i' φ ψ h' hφ => ?_⟩
  have : Nonempty X' := range_nonempty_iff_nonempty.1 (hφ ▸ hU0)
  have hp (s : ℝ) : IsOpenPart closes' σ' (pullField φ (J s)) i' closes σ (J s) i φ ψ :=
    { h' with structure_eq := fun x v => mfderiv_pullField h'.isLocalDiffeomorph _ _ _ }
  obtain ⟨x', hx'⟩ := h.exists_isValue hX hM hp (hφ ▸ hU') hK (hφ ▸ hKU) (hφ ▸ hcurves)
    (T := fun q => T (q.1, (hp q.1).push q.2)) (fun τ hτ => hT τ hτ (fun s => hp (τ s)) hφ)
    fun q hq => hT0 (q.1, (hp q.1).push q.2) hq
  have := h'.finiteDimensional (Classical.arbitrary X')
  have h2 := hx' t ht
  rw [← funext h'.eq_pullField_structure] at h2
  obtain ⟨φ₂, ψ₂, rfl, rfl⟩ := h'.exists_factor (h₁ t) hφ.le
  have h3 := h'.of_comp (h₁ t) rfl rfl
  have h4 : x = x' := IsValue.eq_of_forall_mem ((h₁ t).isTamed (h.isTamed t)) h3 one_pos
    (fun u _ _ _ _ _ _ _ p => by
      obtain ⟨y, hy⟩ := hφ.ge (mem_range_self (u.toFun p))
      exact ⟨y, (h₁ t).injective hy⟩)
    (fun u hu => h3.exists_mem_areaClass_iff (fun _ _ hu hv _ => (h₁ t).area_eq hA hu hv) a hu)
    (fun _ _ => rfl) (hx t ht) h2
  exact h4 ▸ h2

omit [FiniteDimensional ℝ E] [Module ℚ V] in
/-- The image of a function of the curves in an open subset under an additive map. -/
theorem IsCurveValueIn.map {V' : Type*} [AddCommGroup V'] {T : ℝ × BareMap (range i) → V}
    (hT : IsCurveValueIn closes σ J i U T) (π : V →+ V') :
    IsCurveValueIn closes σ J i U fun q => π (T q) := by
  intro E' _ _ _ X' _ _ _ M' _ _ _ o' closes' σ' J' i' φ ψ h hφ
  exact (hT h hφ).map π

/-- **The curves in an open subset have a series as their value** if the orders of the function grow
with minus the Euler characteristic. -/
theorem exists_isSeriesValueIn (h : IsAdmissiblePath closes σ J i) (hX : IsSmoothRetract 𝓘(ℝ, E) X)
    (hM : IsSmoothRetract (𝓡 3) M) (hU : IsOpen U) (hU0 : U.Nonempty) (hU' : IsCompact (closure U))
    (hcurves : ∀ n : ℤ, ∃ K ⊆ U, IsCompact K ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ u : BareMap (range i),
      u.IsHolomorphic (fun _ => J t) → (∀ p, u.toFun p ∈ closure U) →
      n ≤ eulerCharacteristic u.carrier → area u σ = a → ∀ p, u.toFun p ∈ K)
    {F : ℝ × BareMap (range i) → ℚ⸨X⸩} (hF : ∀ τ : ℝ → ℝ, ContDiff ℝ ∞ τ →
      IsCurveValueIn closes σ (fun s => J (τ s)) i U fun q => F (τ q.1, q.2)) {N : ℤ}
    (hN : ∀ q, ∀ m < N - eulerCharacteristic q.2.carrier, (F q).coeff m = 0) :
    ∃ x, ∀ t ∈ Icc (0 : ℝ) 1, IsSeriesValueIn closes σ (J t) i U a (fun u => F (t, u)) x := by
  -- the values up to a power of `z`
  have h0 (n : ℤ) (q) (hq : eulerCharacteristic q.2.carrier < N + n) :
      truncLTLinearMap ℚ (1 - n) (F q) = 0 := by
    ext m
    rw [HahnSeries.coe_truncLTLinearMap, HahnSeries.coeff_truncLT]
    split_ifs with hm
    · exact hN q m (by omega)
    · rfl
  have h1 (n : ℤ) : ∃ y, ∀ t ∈ Icc (0 : ℝ) 1, IsValueIn closes σ (J t) i U a (N + n)
      (fun u => truncLTLinearMap ℚ (1 - n) (F (t, u))) y := by
    obtain ⟨K, hKU, hK, hc⟩ := hcurves (N + n)
    exact exists_isValueIn h hX hM hU hU0 hU' hK hKU hc
      (fun τ hτ => IsCurveValueIn.map (@hF τ hτ) (truncLTLinearMap ℚ (1 - n)).toAddMonoidHom) (h0 n)
  choose y hy using h1
  obtain ⟨X₁, _, _, _, M₁, _, _, _, o₁, closes₁, σ₁, J₁, i₁, φ₁, ψ₁, hφ₁, h₁⟩ :=
    exists_isOpenPart_of_isOpen h hU
  have htr (m n : ℤ) (hmn : m ≤ n) (x : ℚ⸨X⸩) : truncLT m (truncLT n x) = truncLT m x := by
    ext j
    simp only [HahnSeries.coeff_truncLT]
    split_ifs <;> first | rfl | omega
  obtain ⟨Y, hY⟩ := exists_truncLT_eq (y := y) fun n n' hn => by
    have h2 := (hy n' 0 (by simp) (h₁ 0) hφ₁).map (truncLTLinearMap ℚ (1 - n))
    refine h2.eq_of_le ((hy n 0 (by simp) (h₁ 0) hφ₁).congr fun u _ _ _ => ?_) (by omega)
      fun u hu => ?_
    · exact (htr _ _ (by omega) _).symm
    · exact (htr _ _ (by omega) _).trans (h0 n (0, (h₁ 0).push u) hu)
  refine ⟨Y, fun t ht m => ?_⟩
  filter_upwards [eventually_le_atBot (N + (1 - m))] with n hn
  have h2 (x : ℚ⸨X⸩) : (seriesTail m).mkQ (truncLT (1 - (n - N)) x) = (seriesTail m).mkQ x := by
    refine (Submodule.Quotient.eq _).2 fun j hj => ?_
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_truncLT, if_pos (by omega), sub_self]
  intro E' _ _ _ X' _ _ _ M' _ _ _ o' closes' σ' J' i' φ ψ h' hφ
  have h3 := (hy (n - N) t ht h' hφ).map (seriesTail m).mkQ
  rw [← hY, h2, add_sub_cancel] at h3
  exact h3.congr fun u _ _ _ => h2 _

end BareCurves
