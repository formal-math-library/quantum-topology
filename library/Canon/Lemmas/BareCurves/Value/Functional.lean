/-
Lemmas only: functionals of the skein of the solid torus and the curves in an open subset.
-/
import Canon.Lemmas.BareCurves.Value.AreaQuanta
import Canon.Lemmas.BareCurves.Value.Classes
import Canon.Lemmas.BareCurves.Value.EmptyCurve
import Canon.Lemmas.BareCurves.Value.LocalValue
import Canon.Lemmas.BareCurves.Value.SeriesValue
import Canon.Lemmas.BareCurves.Value.SplitPower

/-!
# Functionals as functions of curves

The curves in an open subset have values in the skein of the solid torus.  So the functionals of the
skein have values at these curves, and they depend linearly on the functional.

## Main results

* `BareCurves.IsSeriesValueIn.mem_seriesTail`: the order of a value.
* `BareCurves.exists_functional`: the values of functionals.
-/

open Homfly hiding thickening
open AlgebraicTopology Filter Manifold Set SkeinCount Topology
open scoped ContDiff LaurentSeries

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {o : Orientation (𝓡 3) M}
  {closes : C(Circle, OrientedFrameBundle o) → Prop} {σ : SymplecticForm 𝓘(ℝ, E) X}
  {J : EndoField E X} {i : M → X} {U : Set X} {α : ℝ}

/-- **The order of a value**, if the orders of the function grow with minus the Euler characteristic
and the areas are multiples of `α`. -/
theorem IsSeriesValueIn.mem_seriesTail (h : IsAdmissiblePath closes σ (fun _ => J) i)
    (hU : IsOpen U) (hU' : IsCompact (closure U)) (hα : 0 < α)
    (harea : ∀ u : BareMap (range i), ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun →
      (∀ q, u.toFun q ∈ U) → ∃ k : ℤ, area u σ = k * α) {k : ℕ} {F : BareMap (range i) → ℚ⸨X⸩}
    {N : ℤ} (hN : ∀ u, F u ∈ seriesTail (N - eulerCharacteristic u.carrier)) {x : ℚ⸨X⸩}
    (hx : IsSeriesValueIn closes σ J i U (k * α) F x) : x ∈ seriesTail (N - 2 * k) := by
  obtain ⟨X', _, _, _, M', _, _, _, o', closes', σ', J', i', φ, ψ, hφ, hp⟩ :=
    exists_isOpenPart_of_isOpen h hU
  replace hp := hp 0
  have hJ := (h.isSmoothFamily 0).isAlmostComplexStructure
  have hσ := h.isTamed 0
  obtain ⟨ε, hε, h1⟩ := h.exists_eulerCharacteristic_le hU' hα harea
  obtain ⟨n, hn⟩ := (hx (N - 2 * k)).exists
  have h2 := hn hp hφ
  refine (Submodule.Quotient.mk_eq_zero _).1 (h2.eq_of_frequently
    (h2.map (0 : _ →ₗ[ℚ] ℚ⸨X⸩ ⧸ seriesTail (N - 2 * k))) fun δ hδ => ?_)
  have h0 : 0 < min δ (min (ε / 4) (1 / 2)) := by positivity
  obtain ⟨δ', ⟨⟨Λ, h3, h4⟩, -⟩, h5, h6⟩ := (h2.and (Ioo_mem_nhdsGT h0)).exists
  have hle {c : ℝ} (hc : min δ (min (ε / 4) (1 / 2)) ≤ c) : δ' ≤ c := h6.le.trans hc
  refine ⟨Λ, fun t u k p x => isWithin_mono (hp.isTamed hσ) h5.le (hle (min_le_left _ _))
    (h3 t u k p x), h4, fun u ⟨⟨l, hl⟩, _, A, hA, huA⟩ => (Submodule.Quotient.mk_eq_zero _).2 ?_⟩
  obtain ⟨J₂, -, h7, h8⟩ := hp.exists_isHolomorphic_push hJ hσ h5.le
    (hle ((min_le_right _ _).trans (min_le_right _ _))) (fun p => h3 () u l p _) hl
  have h9 := h1 (hp.push u) J₂ (fun q => isWithin_mono hσ (by positivity)
    (by linarith [hle ((min_le_right _ _).trans (min_le_left _ _))]) (h7 q)) h8
      (fun q => hφ.subset (mem_range_self _)) k ((hp.area_push hl.1).trans (hA u hl.1 huA))
  exact fun j hj => hN _ j (by linarith)

/-- **The values of functionals** at the curves in an open subset: they are linear, and bounded
functionals have bounded values. -/
theorem exists_functional (h : IsAdmissiblePath closes σ (fun _ => J) i)
    (hX : IsSmoothRetract 𝓘(ℝ, E) X) (hM : IsSmoothRetract (𝓡 3) M) (hU : IsOpen U)
    (hU0 : U.Nonempty) (hU' : IsCompact (closure U)) (hα : 0 < α)
    (harea : ∀ u : BareMap (range i), ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun →
      (∀ q, u.toFun q ∈ U) → ∃ k : ℤ, area u σ = k * α) {K : Set X} (hK : IsCompact K)
    (hKU : K ⊆ U) {k₀ : ℕ} (hcurves : ∀ q ≤ k₀, ∀ u : BareMap (range i),
      u.IsHolomorphic (fun _ => J) → (∀ p, u.toFun p ∈ closure U) → area u σ = q * α →
        ∀ p, u.toFun p ∈ K) {a : ℚ⸨X⸩ˣ} {v : BareMap (range i) → RingSkein a}
    (hv : IsCurveValue (fun _ => J) i o fun q => v q.2)
    (hv' : ∀ (g : RingSkein a →ₗ[ℚ⸨X⸩] ℚ⸨X⸩) (P : ℤ),
      (∀ D, ∀ m < P, (g (ClosedSkein.mk 1 a⁻¹ _ D)).coeff m = 0) →
        ∀ u, g (v u) ∈ seriesTail (P - eulerCharacteristic u.carrier))
    (hv0 : ∀ u, IsEmpty u.carrier → v u = ClosedSkein.mk 1 a⁻¹ _ (ClosedLink.empty _)) :
    ∃ Y : ℕ → (RingSkein a →ₗ[ℚ⸨X⸩] ℚ⸨X⸩) → ℚ⸨X⸩,
      (∀ g, IsBounded g → Y 0 g = g (ClosedSkein.mk 1 a⁻¹ _ (ClosedLink.empty _))) ∧
      (∀ q ≤ k₀, ∀ g, IsBounded g →
        IsSeriesValueIn closes σ J i U (q * α) (fun u => g (v u)) (Y q g)) ∧
      ∀ g, IsBounded g → ∃ f : ℕ → RingSkein a →ₗ[ℚ⸨X⸩] ℚ⸨X⸩,
        ∀ q ≤ k₀, IsBounded (f q) ∧ ∀ x, f q x = Y q (g ∘ₗ Annulus.mul 1 a⁻¹ _ x) := by
  have h1 (q : ℕ) (g : RingSkein a →ₗ[ℚ⸨X⸩] ℚ⸨X⸩) : ∃ x, q ≤ k₀ → IsBounded g →
      IsSeriesValueIn closes σ J i U (q * α) (fun u => g (v u)) x := by
    by_cases hq : q ≤ k₀ ∧ IsBounded g
    · obtain ⟨P, hP⟩ := hq.2
      obtain ⟨x, hx⟩ := exists_isSeriesValueIn h hX hM hU hU0 hU' (a := q * α)
        (fun n => ⟨K, hKU, hK, fun t _ u h1 h2 _ h3 => hcurves q hq.1 u h1 h2 h3⟩)
        (F := fun p => g (v p.2)) (fun τ _ => by
          intro E' _ _ _ X' _ _ _ M' _ _ _ o' closes' σ' J' i' φ ψ h' _
          exact (hv.map g.toAddMonoidHom).comp_push h') (fun p => hv' g P hP p.2)
      exact ⟨x, fun _ _ => hx 0 ⟨le_rfl, zero_le_one⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hq⟩
  choose Y hY using h1
  refine ⟨Y, fun g hg => ?_, fun q hq g hg => hY q g hq hg, fun g hg => ?_⟩
  · have h1 := hY 0 g (Nat.zero_le _) hg
    rw [Nat.cast_zero, zero_mul] at h1
    exact h1.eq_of_isEmpty h hX hM hU fun u hu => congrArg g (hv0 u hu)
  have h2 (q : ℕ) (x : RingSkein a) (hq : q ≤ k₀) := hY q _ hq (hg.comp_mul x)
  let f (q : ℕ) (hq : q ≤ k₀) : RingSkein a →ₗ[ℚ⸨X⸩] ℚ⸨X⸩ :=
    { toFun := fun x => Y q (g ∘ₗ Annulus.mul 1 a⁻¹ _ x)
      map_add' := fun x y => (h2 q (x + y) hq).unique h hU (by
        simpa using (h2 q x hq).add (h2 q y hq))
      map_smul' := fun c x => (h2 q (c • x) hq).unique h hU (by
        simpa using (h2 q x hq).const_mul c) }
  refine ⟨fun q => if hq : q ≤ k₀ then f q hq else 0, fun q hq => ?_⟩
  beta_reduce
  rw [dif_pos hq]
  obtain ⟨P, hP⟩ := hg
  refine ⟨⟨P - 2 * q, fun D => (h2 q _ hq).mem_seriesTail h hU hU' hα harea (N := P)
    fun u => hv' _ P (fun D' m hm => ?_) u⟩, fun x => rfl⟩
  rw [LinearMap.comp_apply, Annulus.mul_mk]
  exact hP _ m hm

end BareCurves
