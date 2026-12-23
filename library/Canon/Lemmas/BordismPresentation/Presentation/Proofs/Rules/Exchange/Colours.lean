/-
Colourings of the ends of a reversed handle followed by a handle.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Linking

/-!
# Colours

A colouring of the components of the two ends of a handle of index two followed by one of index
one, agreeing along the middle surface, extends over the composite, so it is constant on linked
points.

## Main results

* `BordismPresentation.Surgery.IsBelt.iff_of_linked_reverse_comp`: linked points have one colour.
-/

open scoped Manifold ContDiff unitInterval Topology
open Set Function Metric Topology CategoryTheory BordismB
open Manifold (halfLineMk)
open BordismPresentation.Generation BordismPresentation.Handle

noncomputable section

namespace BordismPresentation.Surgery

variable {K L M : ClosedOrientedManifold 2} {A : L ⟶ K} {B : L ⟶ M} {c : C(Circle, K.carrier)}
  {γ : C(Circle, M.carrier)}

/-- A predicate which depends only on the component is continuous. -/
theorem continuous_decide_of_component {P : L.carrier → Prop} [∀ y, Decidable (P y)]
    (hP : ∀ y, ∀ y' ∈ connectedComponent y, P y' ↔ P y) :
    Continuous fun y => decide (P y) := by
  have : LocallyConnectedSpace L.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) L.carrier
  exact continuous_iff_continuousAt.2 fun y => (continuousAt_const (y := decide (P y))).congr
    (Filter.eventually_of_mem (isOpen_connectedComponent.mem_nhds mem_connectedComponent)
      fun y' hy' => by simp [hP y y' hy'])

/-- **Colours separate.**  When colours of the components of the two ends agree along the middle
surface, linked points of the composite have one colour. -/
theorem IsBelt.iff_of_linked_reverse_comp (hA : IsBelt A c) (hB : IsBelt B γ)
    {U : K.carrier → Prop} {V : M.carrier → Prop}
    (hU : ∀ y, ∀ y' ∈ connectedComponent y, U y' ↔ U y)
    (hV : ∀ y, ∀ y' ∈ connectedComponent y, V y' ↔ V y)
    (hmid : ∀ ⦃w k m⦄, Linked A w k → Linked B w m → (U k ↔ V m)) {k : K.carrier} {m : M.carrier}
    (h : Linked ((Hom.reverse A : K ⟶ L) ≫ B) k m) : U k ↔ V m := by
  classical
  obtain ⟨W₁, e₁⟩ := Hom.exists_rep A
  obtain ⟨W₂, e₂⟩ := Hom.exists_rep B
  subst e₁ e₂
  obtain ⟨U₁, hU₁⟩ := hA.separated W₁ rfl
  obtain ⟨U₂, hU₂⟩ := hB.separated W₂ rfl
  obtain ⟨X, hX'⟩ := Hom.exists_rep (CategoryStruct.comp (X := K) (Y := L) (Z := M)
    (Hom.mk W₁.reverse) (Hom.mk W₂))
  obtain ⟨j₁, j₂, hX⟩ := Hom.mk_comp_mk_eq_mk_iff.1 hX'.symm
  have cU := continuous_decide_of_component hU
  have cV := continuous_decide_of_component hV
  obtain ⟨R, hR₁, hR₂⟩ := exists_glue_map hX
    ((⟨cU.connectedComponentsLift, cU.connectedComponentsLift_continuous⟩ :
      C(ConnectedComponents K.carrier, Bool)).comp U₁)
    ((⟨cV.connectedComponentsLift, cV.connectedComponentsLift_continuous⟩ :
      C(ConnectedComponents M.carrier, Bool)).comp U₂)
    (ContinuousMap.ext fun z => by
      obtain ⟨y, hy⟩ := hA.exists_linked z
      obtain ⟨n, hn⟩ := hB.exists_linked z
      show cU.connectedComponentsLift (U₁ (W₁.inEnd z)) =
        cV.connectedComponentsLift (U₂ (W₂.inEnd z))
      rw [apply_eq_of_mem_connectedComponent U₁ (hy.mem_rep rfl), hU₁,
        apply_eq_of_mem_connectedComponent U₂ (hn.mem_rep rfl), hU₂,
        cU.connectedComponentsLift_apply_coe, cV.connectedComponentsLift_apply_coe]
      exact decide_eq_decide.2 (hmid hy hn))
  have h0 : Manifold.halfLineCoord (halfLineMk 0) = 0 :=
    Manifold.halfLineCoord_mk_of_nonneg le_rfl
  have hin : j₁ (W₁.reverse.inEnd k) = X.inEnd k := by
    obtain ⟨ε, hε, he⟩ := hX.exists_inCollar
    exact he (halfLineMk 0, k) (h0.trans_lt hε)
  have hout : j₂ (W₂.outEnd m) = X.outEnd m := by
    obtain ⟨ε, hε, he⟩ := hX.exists_outCollar
    exact he (halfLineMk 0, m) (h0.trans_lt hε)
  have e := apply_eq_of_mem_connectedComponent R (h.mem_rep
    ((congrArg (fun w : K ⟶ L => w ≫ (Hom.mk W₂ : L ⟶ M)) (Hom.reverse_mk W₁)).trans hX'.symm))
  rw [← hin, ← hout, hR₁, hR₂] at e
  change cU.connectedComponentsLift (U₁ (W₁.outEnd k)) =
    cV.connectedComponentsLift (U₂ (W₂.outEnd m)) at e
  rw [hU₁, hU₂, cU.connectedComponentsLift_apply_coe, cV.connectedComponentsLift_apply_coe,
    decide_eq_decide] at e
  exact e

/-- A component as a colour. -/
theorem mem_connectedComponent_congr (p : L.carrier) :
    ∀ y, ∀ y' ∈ connectedComponent y, y' ∈ connectedComponent p ↔ y ∈ connectedComponent p :=
  fun _ _ hy' => ⟨fun h => mem_connectedComponent_trans h (mem_connectedComponent_symm hy'),
    fun h => mem_connectedComponent_trans h hy'⟩

/-- A component which is alone over its image is found from it. -/
theorem IsBelt.mem_iff_of_linked (hA : IsBelt A c) {z w : L.carrier} {a k : K.carrier}
    (hz : ¬Linked A z (c 1)) (ha : Linked A z a) (hk : Linked A w k) :
    k ∈ connectedComponent a ↔ w ∈ connectedComponent z :=
  ⟨fun h => hA.mem_of_linked ha
      (hk.congr mem_connectedComponent (mem_connectedComponent_symm h)) hz,
    fun h => ha.mem hA.separated (hk.congr (mem_connectedComponent_symm h) mem_connectedComponent)⟩

end BordismPresentation.Surgery
