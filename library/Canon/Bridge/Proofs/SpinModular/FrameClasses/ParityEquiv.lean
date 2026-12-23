/-
Spin structures of a presentation as parities.
-/
import Canon.Bridge.Proofs.SpinModular.FrameClasses.StatementMeridians

/-!
# Spin structures as solutions of the linking equations

## Main results

* `WRT.exists_equiv_parities`
-/

open scoped Manifold ContDiff
open Metric Module Canon _root_.SpinModular

namespace WRT

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- On a presentation the spin structures correspond by their values on the meridians to the
solutions of the linking equations. -/
theorem exists_equiv_parities {m : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {T : Knot.Tube L.toLink} {g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    (h : Kirby.IsSurgeryExterior L T M o g) (p₀ : Manifold.OrientedFrameBundle o) :
    ∃ e : Manifold.SpinStructureB o p₀ ≃ {d : Fin m → ℤˣ // ∀ i,
        ∏ j, d j ^ L.toLink.linkingMatrix L.framing i j =
          (-1 : ℤˣ) ^ L.toLink.linkingMatrix L.framing i i},
      ∀ σ i, Manifold.GeneralisedSpinStructure.IsMeridianValue (c := (-1 : ℤˣ)) σ g T i
        ((e σ).1 i) := by
  choose d hd huniq using fun σ : Manifold.SpinStructureB o p₀ =>
    SpinModular.existsUnique_meridianValues (c := (-1 : ℤˣ)) h (by decide) σ
  refine ⟨Equiv.ofBijective (fun σ => ⟨d σ, SpinModular.prod_zpow_meridianValues h (by decide) σ
    (hd σ)⟩) ⟨fun σ σ' he => ?_, fun d' => ?_⟩, hd⟩
  · exact (SpinModular.existsUnique_structure_meridianValues (p₀ := p₀) h (by decide) (d σ)
      (SpinModular.prod_zpow_meridianValues h (by decide) σ (hd σ))).unique (hd σ)
      ((show d σ' = d σ from (congrArg Subtype.val he).symm) ▸ hd σ')
  · obtain ⟨σ, hσ, -⟩ := SpinModular.existsUnique_structure_meridianValues (p₀ := p₀)
      (c := (-1 : ℤˣ)) h (by decide) d'.1 d'.2
    exact ⟨σ, Subtype.ext (huniq σ d'.1 hσ).symm⟩

end WRT
