import Canon.Lemmas.BordismPresentation.StringNet.Marked.LoopProjector

/-!
# Loops in isomorphic colours round a marked point

The linear map that adds a small loop round a marked point depends on the colour of the loop only
up to isomorphism.

## Main results

* `BordismPresentation.StringNets.AddsCrossLoop.of_iso`: a map that adds loops in a colour adds
  loops in every isomorphic colour.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory TensorCat Set
open _root_.BordismPresentation.StringNet
open _root_.StringNet (loopAt loopAt_of_eq loopAt_of_ne extendedLoops_congr_iso)
open scoped Manifold

universe w s v u t

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o : _root_.StringNet.Orientation M}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Y : F → Option (Center C)}
  (Δ : CellDecomposition σ M base)

include o in
/-- **The map that adds small loops round a marked point depends on the colour of the loops only up
to isomorphism.** -/
theorem AddsCrossLoop.of_iso
    (hΦ : Function.Injective fun f : {f | (Y f).isSome} => M.vert (base.1 f))
    (hC : IsUnitCentral C) {f : {f | (Y f).isSome}} {A A' : C} (e : A ≅ A') {T}
    (hT : AddsCrossLoop k Δ f A T) : AddsCrossLoop k Δ f A' T := by
  obtain ⟨T', hT', h⟩ := exists_addsCrossLoop (k := k) (o := o) Δ hΦ hC f A'
  suffices T = T' from this ▸ hT'
  refine LinearMap.ext fun y => ?_
  obtain ⟨x, rfl⟩ := markedFill_surjective (k := k) (o := o) Δ hΦ y
  rw [hT.apply_markedFill Δ hΦ hC, h, extendedLoops_congr_iso o base.1 Y _ _ fun v => ?_]
  by_cases hv : v = M.vert (base.1 f)
  · exact ⟨eqToIso (loopAt_of_eq hv A) ≪≫ e ≪≫ eqToIso (loopAt_of_eq hv A').symm⟩
  · exact ⟨eqToIso ((loopAt_of_ne hv A).trans (loopAt_of_ne hv A').symm)⟩

end BordismPresentation.StringNets
