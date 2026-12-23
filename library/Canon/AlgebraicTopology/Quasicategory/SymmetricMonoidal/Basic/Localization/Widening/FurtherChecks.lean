import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic.Localization

universe u

namespace SSet

open CategoryTheory Simplicial

/-- The total space `C[W⁻¹]^⊗` of a Dwyer–Kan localization is a quasi-category: it lies over
the quasi-category `N(Fin∗)` by an inner fibration.
Catalogue: ht-def-dwyer-kan-localization. -/
theorem SymmetricMonoidalLocalization.quasicategory_total {O : SSet.{u}}
    {p : O ⟶ finPointedNerve.{u}} {W : (underlyingCategory p) _⦋1⦌ → Prop}
    (L : SymmetricMonoidalLocalization p W) : L.total.Quasicategory := by
  have : InnerFibration L.proj := ⟨L.isIsofibration.1⟩
  have : IsStrictSegal finPointedNerve.{u} := by
    refine ⟨fun n => ⟨fun a b h => ?_, fun p => ?_⟩⟩
    · refine ULift.ext a b ((IsStrictSegal.segal (X := nerve FinPointed) n).1
        (Truncated.Path.ext ?_ ?_))
      · funext i
        exact congrArg ULift.down (congrArg (fun q => Truncated.Path.vertex q i) h)
      · funext i
        exact congrArg ULift.down (congrArg (fun q => Truncated.Path.arrow q i) h)
    · obtain ⟨Δ, hΔ⟩ := (IsStrictSegal.segal (X := nerve FinPointed) n).2
        (Truncated.Path₁.mk (fun i => ULift.down (p.vertex i)) (fun i => ULift.down (p.arrow i))
          (fun i => congrArg ULift.down (p.arrow_src i))
          (fun i => congrArg ULift.down (p.arrow_tgt i)))
      refine ⟨ULift.up Δ, Truncated.Path.ext ?_ ?_⟩
      · funext i
        exact ULift.ext _ _ (congrArg (fun q => Truncated.Path.vertex q i) hΔ)
      · funext i
        exact ULift.ext _ _ (congrArg (fun q => Truncated.Path.arrow q i) hΔ)
  exact quasicategory_of_innerFibration L.proj

end SSet
