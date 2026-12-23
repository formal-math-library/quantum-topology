/-
The Thom class of a complex vector bundle along a section written in a frame.
-/
import Canon.Lemmas.ComparisonTheorems.FramingNumber.TrivialThom
import Canon.FurtherNotions.IntegralChernClass

/-!
# The Thom class along a section written in a frame

Let `V` be a complex vector bundle of rank `n` over `B` with a Thom class `u`, and let `t₁, …, tₙ`
be continuous families of vectors of the fibres `V (g y)` that form a basis for each `y`.  The
pull-back of `u` along the family `y ↦ ∑ fᵢ y • tᵢ y` is the pull-back along `f = (f₁, …, fₙ)` of
the class of the complex orientation of `ℂⁿ`.

## Main results

* `ComparisonTheorems.FramingNumber.continuous_sum_smul`: combinations of continuous families.
* `ComparisonTheorems.FramingNumber.IsThomClass.map_eq`: the pull-back.
-/

open AlgebraicTopology Bundle Module Set

namespace ComparisonTheorems.FramingNumber

variable {B : Type} [TopologicalSpace B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {V : B → Type} [∀ b, AddCommGroup (V b)] [∀ b, Module ℂ (V b)] [∀ b, TopologicalSpace (V b)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℂ F V]
  {Y : Type} [TopologicalSpace Y]

/-- Combinations of families of vectors are continuous at a point if the families and the
coefficients are. -/
theorem continuousAt_sum_smul {ι : Type*} [Fintype ι] {g : Y → B} {y₀ : Y} (hg : ContinuousAt g y₀)
    {c : ι → Y → ℂ} {v : ι → ∀ y, V (g y)} (hc : ∀ i, ContinuousAt (c i) y₀)
    (hv : ∀ i, ContinuousAt (fun y => (⟨g y, v i y⟩ : TotalSpace F V)) y₀) :
    ContinuousAt (fun y => (⟨g y, ∑ i, c i y • v i y⟩ : TotalSpace F V)) y₀ := by
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨hg, ?_⟩
  set e := trivializationAt F V (g y₀)
  have hmem : ∀ᶠ y in nhds y₀, g y ∈ e.baseSet :=
    hg.eventually (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V (g y₀)))
  have hsum : ContinuousAt (fun y => ∑ i, c i y • (e ⟨g y, v i y⟩).2) y₀ :=
    tendsto_finsetSum _ fun i _ => (hc i).smul
      ((FiberBundle.continuousAt_totalSpace F _).1 (hv i)).2
  refine hsum.congr (hmem.mono fun y hy => ?_)
  have h := map_sum (IsLinearMap.mk' _ (e.linear ℂ hy)) (fun i => c i y • v i y) Finset.univ
  exact (h.trans (Finset.sum_congr rfl fun i _ => (e.linear ℂ hy).map_smul _ _)).symm

/-- **Combinations of continuous families of vectors** with continuous coefficients are
continuous. -/
theorem continuous_sum_smul {ι : Type*} [Fintype ι] {g : Y → B} (hg : Continuous g) {c : ι → Y → ℂ}
    {v : ι → ∀ y, V (g y)} (hc : ∀ i, Continuous (c i))
    (hv : ∀ i, Continuous fun y => (⟨g y, v i y⟩ : TotalSpace F V)) :
    Continuous fun y => (⟨g y, ∑ i, c i y • v i y⟩ : TotalSpace F V) :=
  continuous_iff_continuousAt.2 fun _ => continuousAt_sum_smul hg.continuousAt
    (fun i => (hc i).continuousAt) fun i => (hv i).continuousAt

/-- A basis of a fibre is a linear identification of `ℂⁿ` with the fibre. -/
theorem exists_continuousLinearEquiv {n : ℕ} (hF : finrank ℂ F = n) [FiniteDimensional ℂ F] {b : B}
    {w : Fin n → V b} (hw : LinearIndependent ℂ w) :
    ∃ φ : (Fin n → ℂ) ≃L[ℂ] V b, ∀ z, φ z = ∑ i, z i • w i := by
  let e : V b ≃L[ℂ] F := (trivializationAt F V b).continuousLinearEquivAt ℂ b
    (mem_baseSet_trivializationAt F V b)
  have hw' : LinearIndependent ℂ fun i => e (w i) :=
    hw.map' e.toLinearEquiv.toLinearMap (LinearEquiv.ker _)
  let β := basisOfLinearIndependentOfCardEqFinrank' _ hw' ((Fintype.card_fin n).trans hF.symm)
  refine ⟨β.equivFun.symm.toContinuousLinearEquiv.trans e.symm, fun z => ?_⟩
  change e.symm (β.equivFun.symm z) = _
  rw [β.equivFun_symm_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, coe_basisOfLinearIndependentOfCardEqFinrank', e.symm_apply_apply]

/-- **The Thom class along a section written in a frame** is the class of the complex orientation
along the coefficients. -/
theorem IsThomClass.map_eq [FiniteDimensional ℂ F] {m : ℕ} (hF : finrank ℂ F = m + 1)
    {u : relativeCohomology ℤ (TotalSpace F V) ℤ (nonzeroVectors F V) (2 * (m + 1))}
    (hu : IsThomClass F V (m + 1) u) {g : Y → B} (hg : Continuous g)
    {t : Fin (m + 1) → ∀ y, V (g y)}
    (ht : ∀ i, Continuous fun y => (⟨g y, t i y⟩ : TotalSpace F V))
    (hli : ∀ y, LinearIndependent ℂ fun i => t i y) (f : C(Y, Fin (m + 1) → ℂ))
    {S : Set Y} (hf : MapsTo f S {0}ᶜ) (s : C(Y, TotalSpace F V))
    (hs : ∀ y, s y = ⟨g y, ∑ i, f y i • t i y⟩) (hsS : MapsTo s S (nonzeroVectors F V)) :
    relativeCohomology.map ℤ ℤ (2 * (m + 1)) s hsS u =
      relativeCohomology.map ℤ ℤ (2 * (m + 1)) f hf
        (relativeCohomology.complexGenerator (m + 1)) := by
  let Φ : C(Y × (Fin (m + 1) → ℂ), TotalSpace F V) :=
    ⟨fun p => ⟨g p.1, ∑ i, p.2 i • t i p.1⟩,
      continuous_sum_smul (Y := Y × (Fin (m + 1) → ℂ)) (g := fun p => g p.1)
        (c := fun i p => p.2 i) (v := fun i p => t i p.1) (hg.comp continuous_fst)
        (fun i => by fun_prop) fun i => (ht i).comp continuous_fst⟩
  have hΦ : MapsTo Φ (OpenCochains.offZeroSection Y m) (nonzeroVectors F V) := by
    rintro ⟨y, z⟩ hz h0
    refine hz (funext fun i => ?_)
    exact Fintype.linearIndependent_iff.1 (hli y) z h0 i
  refine map_eq_map_complexGenerator u Φ hΦ (fun y => ?_) f hf s hs hsS
  obtain ⟨φ, hφ⟩ := exists_continuousLinearEquiv hF (hli y)
  rw [← hu (g y) φ]
  refine LinearMap.congr_fun (relativeCohomology.map_congr ℤ ℤ _ _ _ ?_) u
  ext1 z
  exact congrArg (TotalSpace.mk (g y)) (hφ z).symm

end ComparisonTheorems.FramingNumber
