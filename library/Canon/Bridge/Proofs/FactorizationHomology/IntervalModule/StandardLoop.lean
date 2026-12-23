/-
The empty surface in the standard gauge.
-/
import Canon.Bridge.Proofs.FactorizationHomology.IntervalModule.StandardMap

/-!
# The object of the empty surface

* `sendsEmptyTo_standardMap`: the map sends the empty surface in any surface to its point object.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite InfinityCat OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

namespace FamPseudo

variable {k : Type w} [CommRing k] {P : Surface.{w + 1} false → Prop}
  {V : FamPseudo k (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false) P}
  {A M : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier] (Γ : V.PlaneMul A) (ι : V.InertIso)
  {S : Surface.{w + 1} false} (hM : V.HasValue S M) {c : Surface.plane.{w + 1} false ⟶ S}
  (hc : Surface.IsProperAtEnd c) (hP : ∀ T, P T)

theorem standardGauge_reads_point {T : Surface.{w + 1} false} {N : Pr.{w, w, w+1} k}
    (hN : V.HasValue T N) :
    (standardGauge Γ ι hM hc).readingAt (emptyFrame V) (Frame.one hN) (point Γ hN).hom =
      point Γ hN :=
  Gauge.readingAt_ofReadings _ _ (Or.inr ⟨⟨T, hN.mem⟩, by
    obtain ⟨m, rfl⟩ := hN
    rfl⟩)

/-- In the standard gauge the empty surface in a surface goes to the point object. -/
theorem sendsEmptyTo_standardMap {T : Surface.{w + 1} false} {N : Pr.{w, w, w+1} k}
    (hN : V.HasValue T N) :
    SendsEmptyTo (standardMap Γ ι hM hc hP) T N (pointObj Γ hN) := by
  refine Eq.trans ?_ (congrArg PrOp.edge (read_point Γ hN))
  exact (standardGauge Γ ι hM hc).toMap_edge (𝟙 _) (fun _ _ => hP _) _ (point Γ hN)
    (standardGauge_reads_point Γ ι hM hc hN)
    (congrArg OperadicNerve.edge (hom_point Γ hN)).symm

end FamPseudo

end FactorizationHomology.Bridge

end
