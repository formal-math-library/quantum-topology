import Canon.Lemmas.InfinityCat.CoCartesianEdgeComp
import Canon.Lemmas.InfinityCat.CoCartesianFibreProduct
import Canon.Lemmas.InfinityCat.LeftModuleConservative
import Canon.Lemmas.InfinityCat.LinearTransform.ModuleFibration
import Canon.Lemmas.InfinityCat.NerveInnerFibration

/-!
# CoCartesian edges of a fibre product along a constant direction

Let the coCartesian edges of `a : X ⟶ N(Δᵒᵖ)` be constant over `A`.  Then in a fibre product of `X`
with an isofibration `N ⟶ A` the coCartesian edges are those of `X` with an invertible edge of `N`.

## Main results

* `ComplementaryLemmas.InducedAction.isCoCartesianFibration_fibreProduct_of_constant`
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits InfinityCat

namespace ComplementaryLemmas.InducedAction

variable {X N A P : SSet.{u}} {ρ : X ⟶ A} {l : N ⟶ A} {a : X ⟶ NDelta.{u} 1} {t : P ⟶ X}
  {w : P ⟶ N}

/-- An edge of the base lifts to an edge of the fibre product with a coCartesian component in `X`
and an invertible one in `N`. -/
theorem exists_isCoCartesianEdge_of_constant (sq : IsPullback w t l ρ)
    (hl : InfinityCat.IsIsofibration l) (ha : IsCoCartesianFibration a)
    (hρ : ∀ e, IsCoCartesianEdge a e → A.IsInvertibleEdge (ρ.app _ e)) (x : P _⦋0⦌)
    (f : (NDelta.{u} 1) _⦋1⦌) (hf : (NDelta.{u} 1).δ 1 f = (t ≫ a).app _ x) :
    ∃ e, P.δ 1 e = x ∧ (t ≫ a).app _ e = f ∧ IsCoCartesianEdge (t ≫ a) e ∧
      IsCoCartesianEdge a (t.app _ e) ∧ N.IsInvertibleEdge (w.app _ e) := by
  obtain ⟨hN, hA, hli, hlift⟩ := hl
  obtain ⟨d, hd₁, hdf, hd⟩ := ha.2 (t.app _ x) f hf
  have hs : A.δ 1 (ρ.app _ d) = l.app _ (w.app _ x) := by
    rw [← δ_naturality_apply, hd₁]
    exact congrArg (fun φ => φ.app _ x) sq.w.symm
  let i : Edge (l.app _ (w.app _ x)) (A.δ 0 (ρ.app _ d)) := Edge.mk (ρ.app _ d) hs rfl
  obtain ⟨y, j, ⟨J⟩, hji⟩ := hlift _ _ i (by
    obtain ⟨I⟩ := hρ d hd
    exact ⟨I.ofEq rfl⟩)
  have hj : N.IsInvertibleEdge j.edge := ⟨J.ofEq rfl⟩
  obtain ⟨e, hew, het⟩ := exists_app_of_isPullback sq j.edge d hji
  have hje : IsCoCartesianEdge l (w.app _ e) := by
    rw [hew]
    exact isCoCartesianEdge_of_isInvertibleEdge hli j hj
  refine ⟨e, app_ext_of_isPullback sq ?_ ?_, (congrArg (a.app _) het).trans hdf,
    (IsCoCartesianEdge.of_isPullback sq hje).comp_of_app (het.symm ▸ hd), het.symm ▸ hd, ?_⟩
  · rw [δ_naturality_apply, hew, j.src_eq]
  · rw [δ_naturality_apply, het, hd₁]
  · rwa [hew]

/-- **CoCartesian edges along a constant direction.**  The fibre product is a coCartesian fibration,
and a coCartesian edge has a coCartesian component in `X` and an invertible one in `N`. -/
theorem isCoCartesianFibration_fibreProduct_of_constant (sq : IsPullback w t l ρ)
    (hl : InfinityCat.IsIsofibration l) (ha : IsCoCartesianFibration a)
    (hρ : ∀ e, IsCoCartesianEdge a e → A.IsInvertibleEdge (ρ.app _ e)) :
    IsCoCartesianFibration (t ≫ a) ∧ ∀ e, IsCoCartesianEdge (t ≫ a) e →
      IsCoCartesianEdge a (t.app _ e) ∧ N.IsInvertibleEdge (w.app _ e) := by
  have := quasicategory_nDelta_one.{u}
  have hlift := exists_isCoCartesianEdge_of_constant sq hl ha hρ
  obtain ⟨hN, hA, hli, -⟩ := hl
  have := ha.1
  have hi : InnerFibration (t ≫ a) :=
    ⟨MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isPullback sq hli.mem) InnerFibration.mem⟩
  refine ⟨⟨hi, fun x f hf => ?_⟩, fun e he => ⟨?_, ?_⟩⟩
  · obtain ⟨e, h₁, h₂, h₃, -⟩ := hlift x f hf
    exact ⟨e, h₁, h₂, h₃⟩
  · refine isCoCartesianEdge_map_of_exists_lift hi ha.1 t (fun x f hf => ?_) he
    obtain ⟨e, h₁, h₂, h₃, h₄, -⟩ := hlift x f hf
    exact ⟨e, h₁, h₂, h₃, h₄⟩
  · let k : N ⟶ NDelta.{u} 1 := SSet.const (NDelta.pt fun _ => ⦋0⦌)
    have hk : InnerFibration k := innerFibration_of_quasicategory_nerve k
    have h : IsCoCartesianEdge k (w.app _ e) := by
      refine isCoCartesianEdge_map_of_exists_lift hi hk w (fun x f hf => ?_) he
      obtain ⟨e, h₁, h₂, h₃, -, h₅⟩ := hlift x f hf
      exact ⟨e, h₁, h₂, h₃, isCoCartesianEdge_of_invStruct k h₅⟩
    exact h.invStruct_of_degenerate (const_app_one _ _)

end ComplementaryLemmas.InducedAction
