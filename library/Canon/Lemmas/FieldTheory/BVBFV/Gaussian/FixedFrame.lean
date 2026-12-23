/-
Adapted bases with a fixed frame of the fibre.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.AdaptedBasis
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.Bases
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.FibreExponent
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# A fixed frame of the fibre

The vectors `e` and `f` of an adapted basis serve for every basis of the source, so the fibre
integral of `T exp S`, `S` quadratic, is in all bases a number times the exponential of one
exponent.

## Main results

* `BVBFV.IsAdapted.exists_change_source`
* `BVBFV.IsOddSymplectic.exists_fixed_frame`
* `BVBFV.IsPushforward.exists_eq_smul_exp_fibreExponent`
-/

open Module

noncomputable section

namespace BVBFV

variable {V V₀ : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  [∀ g, AddCommGroup (V₀ g)] [∀ g, Module ℝ (V₀ g)]
  {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {Φ : ∀ g, V₀ g →ₗ[ℝ] V g}
  {L : ∀ g, Submodule ℝ (V g)} {m : ℕ} {u : GradedBasis V₀} {e f : Fin m → Σ g, V g}
  {v : GradedBasis V}

/-- An adapted basis stays adapted after a change of the basis of the source. -/
theorem IsAdapted.exists_change_source (hsymm : ∀ g h x y, b g h x y = b h g y x)
    (hiso : ∀ g h, ∀ x ∈ L g, ∀ y ∈ L h, b g h x y = 0)
    (horth : ∀ g, ∀ x ∈ L g, ∀ h z, b g h x (Φ h z) = 0)
    (hΦ : ∀ g, Function.Injective (Φ g)) (h : IsAdapted b Φ L u e f v) (u' : GradedBasis V₀) :
    ∃ v' : GradedBasis V, IsAdapted b Φ L u' e f v' := by
  have hspan : ∀ k, ⊤ ≤ Submodule.span ℝ (Set.range (adaptedFamily Φ u' e f k)) := fun k => by
    rw [← (v k).span_eq, ← h.range_adaptedFamily k, Submodule.span_le]
    rintro _ ⟨i | j, rfl⟩
    · have hi : Φ k (u k i) ∈ Submodule.map (Φ k) (Submodule.span ℝ (Set.range (u' k))) := by
        rw [(u' k).span_eq]; exact ⟨u k i, trivial, rfl⟩
      rw [Submodule.map_span, ← Set.range_comp] at hi
      exact Submodule.span_mono (by rintro _ ⟨l, rfl⟩; exact ⟨Sum.inl l, rfl⟩) hi
    · rcases j with j | j
      · exact Submodule.subset_span ⟨Sum.inr (Sum.inl j), rfl⟩
      · exact Submodule.subset_span ⟨Sum.inr (Sum.inr j), rfl⟩
  choose π hπ using fun k => h.exists_reindex hsymm hiso horth hΦ k
  have hcard : ∀ k, Fintype.card (Fin (finrank ℝ (V₀ k)) ⊕
      ({r // (e r).1 = k} ⊕ {r // (f r).1 = k})) = finrank ℝ (V k) := fun k => by
    rw [← Fintype.card_congr (π k), Fintype.card_fin]
  refine ⟨fun k => (basisOfTopLeSpanOfCardEqFinrank _ (hspan k) (hcard k)).reindex (π k).symm,
    h.mem, h.span_eq, h.orth, h.dual, fun k x => ?_⟩
  rw [← mem_range_adaptedFamily, Basis.coe_reindex, EquivLike.range_comp,
    coe_basisOfTopLeSpanOfCardEqFinrank]

/-- **One frame of the fibre serves for every basis of the source.** -/
theorem IsOddSymplectic.exists_fixed_frame (hb : IsOddSymplectic b)
    {b₀ : ∀ g h, V₀ g →ₗ[ℝ] V₀ h →ₗ[ℝ] ℝ} (hb₀ : IsOddSymplectic b₀)
    (hΦ : ∀ g h x y, b g h (Φ g x) (Φ h y) = b₀ g h x y)
    (hL : IsLagrangianIn b L (orthogonal b fun k => LinearMap.range (Φ k))) :
    ∃ (m : ℕ) (e f : Fin m → Σ g, V g),
      ∀ u : GradedBasis V₀, ∃ v : GradedBasis V, IsAdapted b Φ L u e f v := by
  have := fun g => hb₀.1 g
  obtain ⟨m, e, f, v, h⟩ := hb.exists_adapted_basis hb₀ hΦ hL (fun g => finBasis ℝ (V₀ g))
  have hmem : ∀ g, ∀ x ∈ L g, x ∈ orthogonal b L g ∧
      x ∈ orthogonal b (fun k => LinearMap.range (Φ k)) g := fun g x hx => by
    rw [← (hL g).2] at hx
    exact Submodule.mem_inf.1 hx
  exact ⟨m, e, f, fun u => h.exists_change_source hb.2.2.2.1
    (fun g k x hx y hy => mem_orthogonal_iff.1 (hmem g x hx).1 k y hy)
    (fun g x hx k z => mem_orthogonal_iff.1 (hmem g x hx).2 k _ ⟨z, rfl⟩)
    (IsOddSymplectic.injective_of_preserves hb₀ hΦ) u⟩

variable {B : GradedSpace.{0}}

/-- **The fibre integral of `T exp S`** is in all bases a multiple of the exponential of one
exponent. -/
theorem IsPushforward.exists_eq_smul_exp_fibreExponent
    {Q : ∀ g h, V g → V h → ℝ} {ħ : ℝ} (hħ : ħ ≠ 0)
    {S : List ((GradedSpace.ofDegrees V).prod B).Point → ℂ} (hS : S ∈ formalFunctionals _ ℂ)
    (hSdeg : HasDegree 0 S) (h2 : ∀ l, l.length ≠ 2 → S l = 0)
    (hQS : ∀ g h, ∀ x ∈ L g, ∀ y ∈ L h,
      S [leftPoint B x, leftPoint B y] = Complex.I / ħ * (Q g h x y : ℂ))
    (hnd : ∀ g, ∀ x ∈ L g, (∀ h, ∀ w ∈ L h, Q g h x w = 0) → x = 0)
    {Ψ : GradedBasis V → List ((GradedSpace.ofDegrees V).prod B).Point → ℂ}
    (T : GradedBasis V → ℂ) (hΨT : ∀ v, Ψ v = T v • exp S)
    {Ψ₀ : GradedBasis V₀ → List ((GradedSpace.ofDegrees V₀).prod B).Point → ℂ}
    (h : IsPushforward b Φ L Q ħ Ψ Ψ₀) :
    ∃ (m : ℕ) (e f : Fin m → Σ g, V g),
      ∀ u : GradedBasis V₀, ∃ v : GradedBasis V, IsAdapted b Φ L u e f v ∧
        Ψ₀ u = (gaussianNormalisation (fun r => (e r).1)
            (fun r s => Q (e r).1 (e s).1 (e r).2 (e s).2) ħ * T v) •
          exp (fibreExponent S Φ e (fun r s => Q (e r).1 (e s).1 (e r).2 (e s).2) ħ) := by
  obtain ⟨m, e, f, hef⟩ := h.1.exists_fixed_frame h.2.1 (fun _ _ _ _ => rfl) h.2.2.1
  refine ⟨m, e, f, fun u => ?_⟩
  obtain ⟨v, hv⟩ := hef u
  exact ⟨v, hv, h.apply_exp_fibreExponent hħ hS hSdeg h2 hQS hnd T hΨT hv⟩

end BVBFV
