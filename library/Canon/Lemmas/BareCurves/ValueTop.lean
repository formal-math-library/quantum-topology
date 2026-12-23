/-
Lemmas only: the value of curves satisfies the relations at the nodes.
-/
import Canon.Lemmas.BareCurves.ChainComp
import Canon.Lemmas.BareCurves.ValueBand
import Canon.Lemmas.BareCurves.ValueClean
import Canon.Lemmas.BareCurves.ValueHole

/-!
# The relations at the nodes

The value of a curve with boundary on a threefold, in any function with the relations of the framed
skein, is constant near clean curves and changes at a node by the value of the smoothings.

## Main results

* `BareCurves.ChainSystem.isCurveValue`: the relations.
* `BareCurves.ChainSystem.isCurveValue_comp`: the relations for other parameters of the path.
-/

open Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {F : Set ℂ} {ι : Type} {part : R3 → ι} {J J₀ : ℝ → EndoField E X}
  {i : thickening F → X} (C : ChainSystem part J i)

/-- The same chains for almost complex structures that agree on the threefold. -/
def ChainSystem.congr (h : ∀ t m, J₀ t (i m) = J t (i m)) : ChainSystem part J₀ i :=
  { C with
    isCore := fun t k => by
      simp only [normalMap, h]
      exact C.isCore t k
    isWall := fun k t η hη => by
      simp only [normalMap, h]
      exact C.isWall k t η hη }

variable [FiniteDimensional ℝ E] [T2Space X] [IsManifold 𝓘(ℝ, E) ∞ X] [Fintype ι] {R V : Type*}
  [CommRing R] [AddCommGroup V] [Module R V] {a : ι → Rˣ} {z : Rˣ} {b : BareMap (∅ : Set X) → R}
  {Φ : Homfly.ClosedLink F → V}

/-- **The value of curves satisfies the relations at the nodes.** -/
theorem ChainSystem.isCurveValue (hi : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i)
    (hpart : ∀ p ∈ Homfly.thickening F, ∀ᶠ q in 𝓝 p, part q = part p)
    (hΦ : IsSkeinValue part a (z : R) Φ) (hb : IsHomotopyInvariant b) :
    IsCurveValue J i (thickeningOrientation F) (C.value a z b Φ) := by
  have hE {J₁ : ℝ → EndoField E X} (hJ₁ : ∀ t m, J₁ t (i m) = J t (i m)) {t₀ : ℝ}
      {u : BareMap (range i)} {w : ℝ → u.carrier → X} (hw : IsEdgeMotion J t₀ u w) :
      IsEdgeMotion J₁ t₀ u w := by
    simpa only [IsEdgeMotion, isEdgeHolomorphic_congr hJ₁] using hw
  have hC {J₁ : ℝ → EndoField E X} (hJ₁ : ∀ t m, J₁ t (i m) = J t (i m)) :
      (C.congr hJ₁).value a z b Φ = C.value a z b Φ := rfl
  refine ⟨fun _ _ hu hu' _ hl he h => C.eventually_value_eq hi hpart hΦ hb hu hu' hl he h,
    fun t₀ u w c hw h hc => ?_, fun t₀ u w c hw h hc => ?_⟩
  · obtain ⟨y, hy⟩ := hw.exists_forall (T := C.value a z b Φ) (c := c)
      (B := Σ J₁ : {J₁ : ℝ → EndoField E X // ∀ t m, J₁ t (i m) = J t (i m)}, Band J₁.1 i t₀ u)
      (P := fun B x => ∀ᶠ r in 𝓝[>] 0, C.value a z b Φ (B.2.time r, B.2.curve r) = x) fun B => by
        simpa only [isEdgeHolomorphic_congr B.1.2, hC] using
          (C.congr B.1.2).exists_value_band hi hpart hΦ hb (hE B.1.2 hw) h hc B.2
    exact ⟨y, fun J₁ hJ₁ B => hy ⟨⟨J₁, hJ₁⟩, B⟩⟩
  · obtain ⟨y, hy⟩ := hw.exists_forall (T := C.value a z b Φ) (c := c)
      (B := Σ J₁ : {J₁ : ℝ → EndoField E X // ∀ t m, J₁ t (i m) = J t (i m)}, Hole J₁.1 i t₀ u)
      (P := fun B x => ∀ᶠ r in 𝓝[>] 0, C.value a z b Φ (B.2.time r, B.2.curve r) = x) fun B => by
        have h1 : HasHoleSign (B.1.1 t₀) i (thickeningOrientation F) t₀ u w c := by
          simpa only [HasHoleSign, B.1.2] using hc
        simpa only [isEdgeHolomorphic_congr B.1.2, hC] using
          (C.congr B.1.2).exists_value_hole hi hpart hΦ hb (hE B.1.2 hw) h h1 B.2
    exact ⟨y, fun J₁ hJ₁ B => hy ⟨⟨J₁, hJ₁⟩, B⟩⟩

/-- The value of curves satisfies the relations for the path with any smooth parameter. -/
theorem ChainSystem.isCurveValue_comp (hi : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i)
    (hpart : ∀ p ∈ Homfly.thickening F, ∀ᶠ q in 𝓝 p, part q = part p)
    (hΦ : IsSkeinValue part a (z : R) Φ) (hb : IsHomotopyInvariant b) {τ : ℝ → ℝ}
    (hτ : ContDiff ℝ ∞ τ) : IsCurveValue (fun t => J (τ t)) i (thickeningOrientation F)
      fun q => C.value a z b Φ (τ q.1, q.2) := by
  have h : (C.comp hτ).value a z b Φ = fun q => C.value a z b Φ (τ q.1, q.2) :=
    funext fun _ => rfl
  exact h ▸ (C.comp hτ).isCurveValue hi hpart hΦ hb

end BareCurves
