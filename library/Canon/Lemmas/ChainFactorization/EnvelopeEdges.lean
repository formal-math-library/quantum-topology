import Canon.InfinityCat.InfinityOperad
import Canon.Lemmas.ChainFactorization.ActiveArrows
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CoCartesianEdgeComp
import Canon.Lemmas.InfinityCat.CoCartesianSameSource
import Canon.Lemmas.InfinityCat.NerveInnerFibration

/-!
# CoCartesian edges of the symmetric monoidal envelope

The symmetric monoidal envelope of an ∞-operad `O` is the fibre product of `O` with the active
arrows of pointed finite sets, over the sources of the arrows, with the targets of the arrows as its
map to pointed finite sets.  An edge of it is coCartesian exactly when its edge of `O` is inert
(Lurie, *Higher algebra*, 2.2.4.4).

## Main results

* `ChainFactorization.isCoCartesianEdge_envelope_iff`.
-/

universe u

open CategoryTheory Limits InfinityCat Simplicial SSet

noncomputable section

namespace ChainFactorization

instance : Quasicategory NFin.{u} :=
  inferInstanceAs (Quasicategory (nerve FinPtd.{u}))

namespace ActiveArrow

/-- The sources of active arrows, on nerves. -/
def sourceMap : nerve ActiveArrow.{u} ⟶ NFin.{u} :=
  nerveMap source

/-- The targets of active arrows, on nerves. -/
def targetMap : nerve ActiveArrow.{u} ⟶ NFin.{u} :=
  nerveMap target

/-- The identities among the active arrows, on nerves. -/
def identityMap : NFin.{u} ⟶ nerve ActiveArrow.{u} :=
  nerveMap identity

/-- An edge of active arrows is coCartesian over the targets if its edge of sources is inert. -/
theorem isCoCartesianEdge_targetMap_iff (e : (nerve ActiveArrow.{u}) _⦋1⦌) :
    IsCoCartesianEdge targetMap e ↔ NFin.IsInertEdge (sourceMap.app _ e) := by
  obtain ⟨f, g, φ, rfl⟩ := ComposableArrows.mk₁_surjective e
  exact (isCoCartesianEdge_iff_isInert φ).trans
    (congrArg NFin.IsInertEdge (nerveMap_app_mk₁ source φ)).symm.to_iff

/-- The targets of active arrows form an inner fibration. -/
theorem innerFibration_targetMap : InnerFibration targetMap.{u} :=
  innerFibration_of_quasicategory_nerve (targetMap.{u} : _ ⟶ nerve FinPtd.{u})

end ActiveArrow

open ActiveArrow

variable {O E : SSet.{u}} {p : O ⟶ NFin.{u}} {s : E ⟶ O} {t : E ⟶ nerve ActiveArrow.{u}}
  (sq : IsPullback s t p sourceMap)
include sq

/-- An edge of the envelope is coCartesian if its edge of the ∞-operad is inert. -/
theorem isCoCartesianEdge_of_isInertEdgeOver {e : E _⦋1⦌} (he : IsInertEdgeOver p (s.app _ e)) :
    IsCoCartesianEdge (t ≫ targetMap) e := by
  refine (IsCoCartesianEdge.of_isPullback sq he.2).comp_of_app
    ((isCoCartesianEdge_targetMap_iff _).2 ?_)
  exact (congrArg (fun f => NFin.IsInertEdge (f.app _ e)) sq.w).mp he.1

/-- Every edge of pointed finite sets out of the image of an object of the envelope lifts to an edge
of the envelope whose edge of the ∞-operad is inert. -/
theorem exists_isInertEdgeOver_envelope (hp : IsInfinityOperad p) (x : E _⦋0⦌) (f : NFin.{u} _⦋1⦌)
    (hf : NFin.δ 1 f = (t ≫ targetMap).app _ x) :
    ∃ e : E _⦋1⦌, E.δ 1 e = x ∧ (t ≫ targetMap).app _ e = f ∧ IsInertEdgeOver p (s.app _ e) := by
  obtain ⟨X, hX⟩ := ComposableArrows.mk₀_surjective (t.app _ x)
  obtain ⟨a, b, r, rfl⟩ := ComposableArrows.mk₁_surjective f
  obtain rfl : a = target.obj X :=
    congrArg (fun v : ComposableArrows FinPtd.{u} 0 => v.obj 0)
      (hf.trans (congrArg (targetMap.app _) hX))
  obtain ⟨c, n, hn, φ, hφ, rfl⟩ := exists_hom_of_target X r
  have hφ₀ : (nerve ActiveArrow.{u}).δ 1 (ComposableArrows.mk₁ φ) = t.app _ x :=
    (nerve.edgeMk φ).src_eq.trans hX.symm
  have hsx : p.app _ (s.app _ x) = sourceMap.app _ (t.app _ x) :=
    congrArg (fun f => f.app _ x) sq.w
  have hi : NFin.IsInertEdge (sourceMap.app _ (ComposableArrows.mk₁ φ)) :=
    (congrArg NFin.IsInertEdge (nerveMap_app_mk₁ source φ)).mpr hφ
  obtain ⟨e₁, he₁, hpe, hc⟩ := hp.2.1 (s.app _ x) _ hi
    ((δ_naturality_apply sourceMap 1 _).symm.trans
      ((congrArg (sourceMap.app _) hφ₀).trans hsx.symm))
  obtain ⟨e, hs, ht⟩ := exists_app_of_isPullback sq e₁ (ComposableArrows.mk₁ φ) hpe
  refine ⟨e, app_ext_of_isPullback sq ?_ ?_, ?_, ?_⟩
  · rw [δ_naturality_apply, hs, he₁]
  · rw [δ_naturality_apply, ht, hφ₀]
  · exact (congrArg (targetMap.app _) ht).trans (nerveMap_app_mk₁ target φ)
  · rw [hs]
    exact ⟨(congrArg NFin.IsInertEdge hpe).mpr hi, hc⟩

/-- The envelope is an ∞-category over pointed finite sets. -/
theorem innerFibration_envelope (hp : InnerFibration p) : InnerFibration (t ≫ targetMap) :=
  ⟨innerFibrations.comp_mem _ _ (MorphismProperty.of_isPullback sq hp.mem)
    innerFibration_targetMap.mem⟩

/-- **CoCartesian edges of the envelope** are the edges whose edge of the ∞-operad is inert. -/
theorem isCoCartesianEdge_envelope_iff (hp : IsInfinityOperad p) (e : E _⦋1⦌) :
    IsCoCartesianEdge (t ≫ targetMap) e ↔ IsInertEdgeOver p (s.app _ e) := by
  refine ⟨fun he => ?_, isCoCartesianEdge_of_isInertEdgeOver sq⟩
  have := hp.1
  have hp' : InnerFibration p := innerFibration_of_quasicategory_nerve (p : O ⟶ nerve FinPtd.{u})
  obtain ⟨w, hw₁, hw, hi⟩ := exists_isInertEdgeOver_envelope sq hp (E.δ 1 e) _
    (δ_naturality_apply (t ≫ targetMap) 1 e).symm
  have key : ∀ {Y : SSet.{u}} {r : Y ⟶ NFin.{u}} (F : E ⟶ Y), InnerFibration r →
      IsCoCartesianEdge r (F.app _ w) → IsCoCartesianEdge r (F.app _ e) := fun F hr =>
    he.app_of_same_source (innerFibration_envelope sq hp') hr F
      (isCoCartesianEdge_of_isInertEdgeOver sq hi) hw₁.symm hw
  refine ⟨?_, key s hp' hi.2⟩
  refine (congrArg (fun f => NFin.IsInertEdge (f.app _ e)) sq.w).mpr
    ((isCoCartesianEdge_targetMap_iff _).1 (key t innerFibration_targetMap
      ((isCoCartesianEdge_targetMap_iff _).2 ?_)))
  exact (congrArg (fun f => NFin.IsInertEdge (f.app _ w)) sq.w).mp hi.1

end ChainFactorization

end
