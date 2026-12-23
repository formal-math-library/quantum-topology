import Canon.DefectTQFT.AGS.MappingClassAction
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy

/-!
# Products and homotopy invariance of lifts

A product of lifts of two homeomorphisms for a fat graph lifts their composite, the path of the
composite being the image of the path of the inner one followed by that of the outer one.

## Main results

* `DefectTQFT.AGS.IsLiftAlong.mul`
* `DefectTQFT.AGS.IsLiftAlong.of_homotopy`: homotopic homeomorphisms have the same lifts.
* `DefectTQFT.AGS.IsLiftAlong.diffeoGroup_mul`: the same for diffeomorphisms.
-/

open scoped Manifold ContDiff
open FundamentalGroup Path.Homotopic

noncomputable section

namespace DefectTQFT.AGS

variable {S : Type*} [TopologicalSpace S] {g : ℕ}
  {e : C(GluingPattern.Carrier.{0} (standardPattern g), S)}

/-- A product of lifts lifts the composite. -/
theorem IsLiftAlong.mul {f f' : S ≃ₜ S} {ρ ρ' : MulAut (FreeGroup (Fin (2 * g)))}
    (h : IsLiftAlong g e f ρ) (h' : IsLiftAlong g e f' ρ') :
    IsLiftAlong g e (f'.trans f) (ρ * ρ') := by
  obtain ⟨hR, γ, hγ⟩ := h
  obtain ⟨hR', γ', hγ'⟩ := h'
  refine ⟨by rw [MulAut.mul_apply, hR', hR], (γ'.map f.continuous).trans γ, fun a => ?_⟩
  rw [MulAut.mul_apply, hγ, hγ']
  generalize Concat.map e rfl (graphClassHom (standardPattern g) a) = y
  induction y using MulOpposite.rec' with | _ y =>
  induction y using Path.Homotopic.Quotient.ind with | mk l => ?_
  have hmap : ∀ (φ : C(S, S)) {x : S} (q : Path x x),
      Concat.map φ rfl (Concat.mk q) = Concat.mk (q.map φ.continuous) := fun φ x q => by
    apply MulOpposite.unop_injective
    exact FundamentalGroup.mapOfEq_apply φ rfl _
  have hbc : ∀ {x z : S} (q : Path x z) (p : Path x x),
      Concat.basepointChange q (Concat.mk p) = Concat.mk (q.symm.trans (p.trans q)) := fun q p => by
    apply MulOpposite.unop_injective
    rfl
  change Concat.basepointChange γ (Concat.map (f : C(S, S)) rfl (Concat.basepointChange γ'
      (Concat.map (f' : C(S, S)) rfl (Concat.mk l)))) =
    Concat.basepointChange ((γ'.map f.continuous).trans γ)
      (Concat.map ((f'.trans f : S ≃ₜ S) : C(S, S)) rfl (Concat.mk l))
  rw [hmap, hbc, hmap, hbc, hmap]
  refine Eq.trans ?_ (hbc _ _).symm
  refine congrArg MulOpposite.op (congrArg FundamentalGroup.fromPath ?_)
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm, Path.trans_symm]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
  rfl

/-- Homotopic homeomorphisms have the same lifts. -/
theorem IsLiftAlong.of_homotopy {f f' : S ≃ₜ S} (H : (f : C(S, S)).Homotopy (f' : C(S, S)))
    {ρ : MulAut (FreeGroup (Fin (2 * g)))} (h : IsLiftAlong g e f' ρ) : IsLiftAlong g e f ρ := by
  obtain ⟨hR, γ, hγ⟩ := h
  refine ⟨hR, (H.evalAt (e (basePoint (standardPattern g)))).trans γ, fun a => ?_⟩
  rw [hγ]
  generalize Concat.map e rfl (graphClassHom (standardPattern g) a) = y
  induction y using MulOpposite.rec' with | _ y =>
  induction y using Path.Homotopic.Quotient.ind with | mk l => ?_
  have h1 := map_eq_mulEquivOfPath_evalAt H _ (fromPath (Path.Homotopic.Quotient.mk l))
  apply MulOpposite.unop_injective
  show fundamentalGroupMulEquivOfPath γ (mapOfEq (f' : C(S, S)) rfl _) =
    fundamentalGroupMulEquivOfPath _ (mapOfEq (f : C(S, S)) rfl _)
  rw [mapOfEq_rfl_apply, mapOfEq_rfl_apply, fundamentalGroupMulEquivOfPath_trans]
  exact congrArg _ h1

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  {o : Manifold.Orientation (𝓡 2) S}

/-- A product of lifts lifts the product of two diffeomorphisms. -/
theorem IsLiftAlong.diffeoGroup_mul {f f' : Surface.diffeoGroup o (∅ : Set S)}
    {ρ ρ' : MulAut (FreeGroup (Fin (2 * g)))} (h : IsLiftAlong g e (f : S ≃ₜ S) ρ)
    (h' : IsLiftAlong g e (f' : S ≃ₜ S) ρ') :
    IsLiftAlong g e ((f * f' : Surface.diffeoGroup o (∅ : Set S)) : S ≃ₜ S) (ρ * ρ') :=
  h.mul h'

end DefectTQFT.AGS
