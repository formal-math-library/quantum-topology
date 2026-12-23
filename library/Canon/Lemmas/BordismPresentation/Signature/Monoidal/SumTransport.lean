/-
Regroupings of disjoint unions of representatives transport the weights.
-/
import Canon.Lemmas.Bordism.Oriented.SumCores
import Canon.Lemmas.BordismPresentation.Signature.Laws.Neutral
import Canon.Lemmas.BordismPresentation.Signature.Laws.PieceMap
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.ClassSum

/-!
# Regrouped disjoint unions of representatives

The regrouping and the exchange of disjoint unions of representatives transport the weights and
are piece maps over those of the surfaces, and so is the inclusion of a summand when the other
summand has signature zero and no points in its bordism.

## Main results

* `transports_sumAssoc`, `transports_sumComm`, `transports_inr`, `transports_inl`.
* `exists_sumAssoc_piece`, `exists_sumComm_piece`.
-/

open scoped Manifold ContDiff
open Set Function TopologicalSpace Manifold

noncomputable section

namespace BordismPresentation.Signature

open BordismB BordismB.CSig

section Bordism

variable {m : ℕ} {M N M' N' : ClosedOrientedManifold m} {S T : BordismB M N}
  {S' T' : BordismB M' N'}

end Bordism

variable {A B A' B' A'' B'' : Obj} {f g : Hom A B} {f' g' : Hom A' B'} {f'' g'' : Hom A'' B''}

/-- The inclusion of the second summand transports the weights when the first has signature
zero. -/
theorem transports_inr (x₀ : TwoHom f g) (x : TwoHom f' g')
    (h : x₀.bounding.HasZeroSignature) :
    Transports x (x₀.sum x) Sum.inr Sum.inr :=
  transports_of_add continuous_inr continuous_inl (fun _ => rfl) h
    fun U hU _ _ h₁ h₂ s t _ hs ht hu =>
      (x₀.sum x).bounding.isSignature_restrictOpens_unique U hU hu
        ((Bounding.isSignature_sum_iff finrank_closedModel hU h₂ h₁ (s + t)).2
          ⟨t, s, add_comm s t, ht, hs⟩)

/-- The inclusion of the first summand transports the weights when the second has signature
zero. -/
theorem transports_inl (x : TwoHom f g) (x₀ : TwoHom f' g')
    (h : x₀.bounding.HasZeroSignature) :
    Transports x (x.sum x₀) Sum.inl Sum.inl :=
  transports_of_add continuous_inl continuous_inr (fun _ => rfl) h
    fun U hU _ _ h₁ h₂ s t _ hs ht hu =>
      (x.sum x₀).bounding.isSignature_restrictOpens_unique U hU hu
        ((Bounding.isSignature_sum_iff finrank_closedModel hU h₁ h₂ (s + t)).2
          ⟨s, t, rfl, hs, ht⟩)

/-- The exchange of two summands transports the weights. -/
theorem transports_sumComm (x : TwoHom f g) (y : TwoHom f' g') :
    Transports (x.sum y) (y.sum x) Sum.swap Sum.swap := by
  refine ⟨continuous_sum_swap, fun p => by rcases p with p | p <;> rfl,
    fun U U₁ hU h₁ s => ?_⟩
  have hU₁ : IsClosed (U₁ : Set (x.sum y).bounding.carrier) :=
    (show (U₁ : Set (x.sum y).bounding.carrier) =
      Sum.swap ⁻¹' (U : Set (y.sum x).bounding.carrier) from Set.ext h₁) ▸
      hU.preimage continuous_sum_swap
  obtain ⟨V, V', -, e, e'⟩ :=
    Bounding.exists_sum_parts (W := y.bounding) (W' := x.bounding) hU
  exact (Bounding.isSignature_sum_iff finrank_closedModel hU e e' s).trans
    (Iff.trans ⟨fun ⟨a, b, h, ha, hb⟩ => ⟨b, a, h.trans (add_comm a b), hb, ha⟩,
        fun ⟨a, b, h, ha, hb⟩ => ⟨b, a, h.trans (add_comm a b), hb, ha⟩⟩
      (Bounding.isSignature_sum_iff finrank_closedModel hU₁
        (fun w => (e' w).trans (h₁ (Sum.inl w)).symm)
        (fun w => (e w).trans (h₁ (Sum.inr w)).symm) s).symm)

/-- The regrouping of three summands transports the weights. -/
theorem transports_sumAssoc (x : TwoHom f g) (y : TwoHom f' g') (v : TwoHom f'' g'') :
    Transports ((x.sum y).sum v) (x.sum (y.sum v))
      (Equiv.sumAssoc x.bordism.carrier y.bordism.carrier v.bordism.carrier)
      (Equiv.sumAssoc x.bounding.carrier y.bounding.carrier v.bounding.carrier) := by
  have hc : Continuous (Equiv.sumAssoc x.bounding.carrier y.bounding.carrier v.bounding.carrier) :=
    (Homeomorph.sumAssoc x.bounding.carrier y.bounding.carrier v.bounding.carrier).continuous
  refine ⟨hc, fun p => by rcases p with (p | p) | p <;> rfl, fun U U₁ hU h₁ s => ?_⟩
  have hU₁ : IsClosed (U₁ : Set ((x.sum y).sum v).bounding.carrier) :=
    (show (U₁ : Set ((x.sum y).sum v).bounding.carrier) =
      (Equiv.sumAssoc x.bounding.carrier y.bounding.carrier v.bounding.carrier) ⁻¹'
        (U : Set (x.sum (y.sum v)).bounding.carrier) from Set.ext h₁) ▸
      hU.preimage hc
  obtain ⟨Vx, Vr, ⟨-, hVr⟩, ex, er⟩ :=
    Bounding.exists_sum_parts (W := x.bounding) (W' := (y.sum v).bounding) hU
  obtain ⟨Vy, Vv, -, ey, ev⟩ :=
    Bounding.exists_sum_parts (W := y.bounding) (W' := v.bounding) hVr
  obtain ⟨Vl, Vv', ⟨hVl, -⟩, el, ev'⟩ :=
    Bounding.exists_sum_parts (W := (x.sum y).bounding) (W' := v.bounding) hU₁
  have key : ∀ s, Manifold.IsSignature 1 ((x.sum y).bounding.orientation.restrictOpens Vl) s ↔
      ∃ a b, s = a + b ∧ Manifold.IsSignature 1 (x.bounding.orientation.restrictOpens Vx) a ∧
        Manifold.IsSignature 1 (y.bounding.orientation.restrictOpens Vy) b :=
    Bounding.isSignature_sum_iff finrank_closedModel hVl
      (fun w => (ex w).trans ((h₁ (Sum.inl (Sum.inl w))).symm.trans (el (Sum.inl w)).symm))
      fun w => (ey w).trans ((er (Sum.inl w)).trans
        ((h₁ (Sum.inl (Sum.inr w))).symm.trans (el (Sum.inr w)).symm))
  refine ((Bounding.isSignature_sum_iff finrank_closedModel hU ex er s).trans ?_).trans
    (Bounding.isSignature_sum_iff finrank_closedModel hU₁ el
      (fun w => (ev w).trans ((er (Sum.inr w)).trans (h₁ (Sum.inr w)).symm)) s).symm
  constructor
  · rintro ⟨a, r, rfl, ha, hr⟩
    obtain ⟨b, c, rfl, hb, hc⟩ :=
      (Bounding.isSignature_sum_iff finrank_closedModel hVr ey ev r).1 hr
    exact ⟨a + b, c, (add_assoc a b c).symm, (key _).2 ⟨a, b, rfl, ha, hb⟩, hc⟩
  · rintro ⟨l, c, rfl, hl, hc⟩
    obtain ⟨a, b, rfl, ha, hb⟩ := (key l).1 hl
    exact ⟨a, b + c, add_assoc a b c, ha,
      (Bounding.isSignature_sum_iff finrank_closedModel hVr ey ev _).2 ⟨b, c, rfl, hb, hc⟩⟩

/-- The regrouping of three summands of representatives is a piece map over the regroupings of
the surfaces which transports the weights. -/
theorem exists_sumAssoc_piece (x : TwoHom f g) (y : TwoHom f' g') (v : TwoHom f'' g'') :
    ∃ j i, Transports ((x.sum y).sum v) (x.sum (y.sum v)) j i ∧
      IsPieceMap ((x.sum y).sum v).bordism (x.sum (y.sum v)).bordism
        (sumAssocBordism f.bordism f'.bordism f''.bordism)
        (sumAssocBordism g.bordism g'.bordism g''.bordism) j := by
  let e := Diffeomorph.sumAssoc ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) x.bordism.carrier ∞ y.bordism.carrier
    v.bordism.carrier
  refine ⟨_, _, transports_sumAssoc x y v,
    { continuous := e.continuous
      injective := (Equiv.sumAssoc _ _ _).injective
      interior := fun w _ =>
        ⟨e.isLocalDiffeomorph w, Manifold.Orientation.preserves_sumAssoc _ _ _ w⟩
      source := fun s => ?_
      target := fun t => ?_
      cover := fun z => ⟨(Equiv.sumAssoc _ _ _).symm z, ?_⟩ }⟩
  · rcases s with (s | s) | s <;> exact mem_connectedComponent
  · rcases t with (t | t) | t <;> exact mem_connectedComponent
  · exact ((Equiv.sumAssoc _ _ _).apply_symm_apply z).symm ▸ mem_connectedComponent

/-- The exchange of two summands of representatives is a piece map over the exchanges of the
surfaces which transports the weights. -/
theorem exists_sumComm_piece (x : TwoHom f g) (y : TwoHom f' g') :
    ∃ j i, Transports (x.sum y) (y.sum x) j i ∧
      IsPieceMap (x.sum y).bordism (y.sum x).bordism
        (sumCommBordism f.bordism f'.bordism) (sumCommBordism g.bordism g'.bordism) j := by
  let e := Diffeomorph.sumComm ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) x.bordism.carrier ∞ y.bordism.carrier
  refine ⟨_, _, transports_sumComm x y,
    { continuous := continuous_sum_swap
      injective := Sum.swap_leftInverse.injective
      interior := fun w _ =>
        ⟨e.isLocalDiffeomorph w, Manifold.Orientation.preserves_sumSwap _ _ w⟩
      source := fun s => ?_
      target := fun t => ?_
      cover := fun z => ⟨Sum.swap z, ?_⟩ }⟩
  · rcases s with s | s <;> exact mem_connectedComponent
  · rcases t with t | t <;> exact mem_connectedComponent
  · rcases z with z | z <;> exact mem_connectedComponent

end BordismPresentation.Signature

end
