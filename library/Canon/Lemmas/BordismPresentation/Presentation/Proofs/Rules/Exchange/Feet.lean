/-
The feet of the second handle of a side.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Translation

/-!
# Feet of second handles

When two sides pass each other read backwards, the feet of the second handle of one lie over
those of the first handle of the other.  When the first belt of a side is null-homotopic and the
second handle joins its component to another, the second circle is null-homotopic or the first.

## Main results

* `BordismPresentation.Surgery.Side.exists_linked_of_linked_snd`: the feet in a square.
* `BordismPresentation.Surgery.Side.nullhomotopic_or_sameCircle`: null first belts.
-/

open scoped Manifold ContDiff unitInterval Topology
open Set Function Metric Topology CategoryTheory BordismB
open Manifold (halfLineMk)
open BordismPresentation.Generation BordismPresentation.Handle

noncomputable section

namespace BordismPresentation.Surgery

variable {K M : ClosedOrientedManifold 2}

namespace Side

variable {X : K ⟶ M} {a b : C(Circle, M.carrier)}

/-- The second handle links the first belt to the second circle. -/
theorem linked_belt₁ (Q : Side X a b) : Linked Q.snd (Q.belt₁ 1) (b 1) :=
  Q.carried.linked

/-- **The feet of a second handle in a square.**  When two sides pass each other read backwards,
the second handle of one has its feet on the images of the points on which the other stands. -/
theorem exists_linked_of_linked_snd (A : Side X a b) (B : Side X b a)
    (h : A.snd ≫ (Hom.reverse B.snd : M ⟶ B.middle) = (Hom.reverse A.fst : A.middle ⟶ K) ≫ B.fst)
    {r : Bool → K.carrier} (hr : StandsOn B.fst B.belt₁ r) {l : A.middle.carrier}
    (hl : Linked A.snd l (A.belt₂ 1)) : ∃ i, Linked A.fst (r i) l := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨l', hl'⟩ := A.isBelt_fst.exists_linked (r false)
  have hne : l' ∉ connectedComponent l := fun hm =>
    hno false (hl'.congr mem_connectedComponent (mem_connectedComponent_symm hm))
  -- both are linked to the point of the first belt of the other side
  have hu : a 1 ∈ connectedComponent (A.belt₂ 1) :=
    mem_connectedComponent_of_sameCircle A.sameCircle.symm
  have hla : Linked A.snd l (a 1) := hl.congr mem_connectedComponent hu
  have hra : Linked X (r false) (a 1) := B.comp_eq ▸ (hr.linked false).comp B.linked_belt₁
  have hl'a : Linked A.snd l' (a 1) :=
    Linked.of_comp A.isBelt_fst.separated hl' (A.comp_eq.symm ▸ hra)
  have key : ∀ {y}, Linked A.snd y (a 1) →
      Linked ((Hom.reverse A.fst : A.middle ⟶ K) ≫ B.fst) y (B.belt₁ 1) := fun hy =>
    h ▸ hy.comp B.linked_belt₁.reverse
  -- a map which separates them
  obtain ⟨W₁, e₁⟩ := Hom.exists_rep A.fst
  obtain ⟨W₂, e₂⟩ := Hom.exists_rep B.fst
  obtain ⟨U₁, hU₁⟩ := A.isBelt_fst.separated W₁ e₁.symm
  obtain ⟨U₂, hU₂⟩ := B.isBelt_fst.separated W₂ e₂.symm
  have hlc : ∀ {N : ClosedOrientedManifold 2} (s : N.carrier → Prop),
      (∀ y, ∀ y' ∈ connectedComponent y, s y' ↔ s y) →
      Continuous fun y => decide (s y) := fun {N} s hs => by
    have : LocallyConnectedSpace N.carrier :=
      ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) N.carrier
    exact continuous_iff_continuousAt.2 fun y => (continuousAt_const (y := decide (s y))).congr
      (Filter.eventually_of_mem (isOpen_connectedComponent.mem_nhds mem_connectedComponent)
        fun y' hy' => by simp [hs y y' hy'])
  have cA := hlc (N := A.middle) (fun y => y ∈ connectedComponent l) fun y y' hy' =>
    ⟨fun h' => mem_connectedComponent_trans h' (mem_connectedComponent_symm hy'),
      fun h' => mem_connectedComponent_trans h' hy'⟩
  have cB := hlc (N := B.middle) (fun y => ∃ z, Linked A.fst z l ∧ Linked B.fst z y)
    fun y y' hy' => ⟨fun ⟨z, h₁, h₂⟩ => ⟨z, h₁,
      h₂.congr mem_connectedComponent (mem_connectedComponent_symm hy')⟩,
      fun ⟨z, h₁, h₂⟩ => ⟨z, h₁, h₂.congr mem_connectedComponent hy'⟩⟩
  obtain ⟨V, hV⟩ := Hom.exists_rep (CategoryStruct.comp (X := A.middle) (Y := K) (Z := B.middle)
    (Hom.mk W₁.reverse) (Hom.mk W₂))
  obtain ⟨j₁, j₂, hX⟩ := Hom.mk_comp_mk_eq_mk_iff.1 hV.symm
  obtain ⟨R, hR₁, hR₂⟩ := exists_glue_map hX
    ((⟨cA.connectedComponentsLift, cA.connectedComponentsLift_continuous⟩ :
      C(ConnectedComponents A.middle.carrier, Bool)).comp U₁)
    ((⟨cB.connectedComponentsLift, cB.connectedComponentsLift_continuous⟩ :
      C(ConnectedComponents B.middle.carrier, Bool)).comp U₂)
    (ContinuousMap.ext fun z => by
      obtain ⟨y, hy⟩ := A.isBelt_fst.exists_linked z
      obtain ⟨n, hn⟩ := B.isBelt_fst.exists_linked z
      show cA.connectedComponentsLift (U₁ (W₁.inEnd z)) =
        cB.connectedComponentsLift (U₂ (W₂.inEnd z))
      rw [apply_eq_of_mem_connectedComponent U₁ (hy.mem_rep e₁.symm), hU₁,
        apply_eq_of_mem_connectedComponent U₂ (hn.mem_rep e₂.symm), hU₂,
        cA.connectedComponentsLift_apply_coe, cB.connectedComponentsLift_apply_coe]
      refine decide_eq_decide.2 ⟨fun hm => ⟨z, hy.congr mem_connectedComponent
        (mem_connectedComponent_symm hm), hn⟩, fun ⟨z', hz', hz'n⟩ => ?_⟩
      have hzz : z ∈ connectedComponent z' := by
        refine B.isBelt_fst.mem_of_linked hz'n hn fun hb => ?_
        obtain ⟨i, hi⟩ := (hr z').1 hb
        exact hno i (hz'.congr (mem_connectedComponent_symm hi) mem_connectedComponent)
      exact (hz'.congr hzz mem_connectedComponent).mem A.isBelt_fst.separated hy)
  have h0 : Manifold.halfLineCoord (halfLineMk 0) = 0 :=
    Manifold.halfLineCoord_mk_of_nonneg le_rfl
  have hin : ∀ y, R (V.inEnd y) = decide (y ∈ connectedComponent l) := fun y => by
    obtain ⟨ε, hε, he⟩ := hX.exists_inCollar
    rw [← show j₁ (W₁.reverse.inEnd y) = V.inEnd y from he (halfLineMk 0, y) (h0.trans_lt hε),
      hR₁]
    show cA.connectedComponentsLift (U₁ (W₁.outEnd y)) = _
    rw [hU₁]
    exact cA.connectedComponentsLift_apply_coe y
  have hrep : ∀ {y}, Linked A.snd y (a 1) →
      R (V.inEnd y) = R (V.outEnd (B.belt₁ 1)) := fun hy =>
    apply_eq_of_mem_connectedComponent R ((key hy).mem_rep (by
      rw [← e₁, ← e₂]
      exact (congrArg (fun w : A.middle ⟶ K => w ≫ (Hom.mk W₂ : K ⟶ B.middle))
        (Hom.reverse_mk W₁)).trans hV.symm))
  have e := (hrep hla).trans (hrep hl'a).symm
  rw [hin, hin, decide_eq_decide] at e
  exact hne (e.1 mem_connectedComponent)

/-- **Null first belts.**  When the first belt is null-homotopic and the second handle joins its
component to another, the second circle is null-homotopic or the same as the first. -/
theorem nullhomotopic_or_sameCircle (Q : Side X a b) (hab : Apart (some a) (some b))
    (hc : Q.belt₁.Nullhomotopic) (hl : Linked Q.snd (Q.belt₁ 1) (Q.belt₂ 1))
    {l : Bool → Q.middle.carrier} (hfeet : StandsOn Q.snd Q.belt₂ l)
    (hne : l true ∉ connectedComponent (l false)) : b.Nullhomotopic ∨ SameCircle b a := by
  obtain ⟨W, d, e, h, eW, H, hγ, hd⟩ := Q.isBelt_snd.exists_feet_standsOn
  obtain ⟨a₁, a₂, ha₁, ha₁off, ha₁c, ha₂, ha₂b⟩ := exists_lifted_circle H hγ
    (Q.carried.sameCircle eW) (hab.symm.congr (SameCircle.refl b) Q.sameCircle)
  obtain ⟨j, hj⟩ := (hd (a₁ 1)).1
    (hl.congr (mem_connectedComponent_of_sameCircle ha₁c) mem_connectedComponent)
  have hno : d (!j) 0 ∉ connectedComponent (a₁ 1) := fun hm => hne <| by
    -- then both feet lie in one component
    have hall : ∀ i, d i 0 ∈ connectedComponent (a₁ 1) := fun i => by
      obtain rfl | rfl : i = j ∨ i = !j := by cases i <;> cases j <;> simp
      exacts [mem_connectedComponent_symm hj, hm]
    have key : ∀ i, l i ∈ connectedComponent (a₁ 1) := fun i => by
      obtain ⟨k, hk⟩ := (hd (l i)).1 (hfeet.linked i)
      exact mem_connectedComponent_trans (hall k) hk
    exact mem_connectedComponent_trans (mem_connectedComponent_symm (key false)) (key true)
  rcases H.nullhomotopic_or_sameCircle ha₁ (SameCircle.nullhomotopic ha₁c hc) ha₁off
    (mem_connectedComponent_symm hj) hno hγ ha₂ with h' | h'
  · exact .inl (SameCircle.nullhomotopic ha₂b.symm h')
  · exact .inr ((ha₂b.trans h').trans Q.sameCircle.symm)

end Side

end BordismPresentation.Surgery
