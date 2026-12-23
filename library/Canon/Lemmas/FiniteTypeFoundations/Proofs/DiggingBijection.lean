/-
Digging is a bijection between bottom-top tangles and cobordisms.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.Presentation.Retube
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.TangleUnique
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.Brackets
import Canon.Lemmas.FiniteTypeFoundations.Topology.AttachHandles
import Canon.Lemmas.FiniteTypeFoundations.Topology.Dig
import Canon.Lemmas.FiniteTypeFoundations.Topology.Filling.Exchange

/-!
# Digging is a bijection

The relation `BottomTopTangle.Presents` is the graph of the bijection `D` from bottom-top tangles
of type `(g, f)` to cobordisms from `F_g` to `F_f`, both up to homeomorphism, of Cheptea, Habiro
and Massuyeau, *A functorial LMO invariant for Lagrangian cobordisms*, Theorem 2.10.

## Main results

* `FiniteTypeFoundations.BottomTopTangle.presents_graph_of_bijection`.
-/

open Set Topology

noncomputable section

namespace FiniteTypeFoundations.BottomTopTangle

variable {g f : ℕ}

/-- **Digging is a bijection on morphisms**: a tangle presents the members of exactly one class of
cobordisms, every cobordism is presented by a tangle, and two tangles present the same cobordism
just if an orientation-preserving homeomorphism carries the parametrised boundary and the framed
arcs (the parametrised tubes of radius one) of the first to those of the second. -/
theorem presents_graph_of_bijection :
    (∀ T : BottomTopTangle g f, ∃! c : CobordismClass g f, ∀ M, T.Presents M ↔
      CobordismClass.mk M = c) ∧
    (∀ M : Cobordism g f, ∃ T : BottomTopTangle g f, T.Presents M) ∧
    ∀ (T T' : BottomTopTangle g f) (M : Cobordism g f), T.Presents M → (T'.Presents M ↔
      ∃ F : T.carrier ≃ₜ T'.carrier, (∀ q, F (T.param q) = T'.param q) ∧
        T.orientation.PreservesOn T'.orientation F univ ∧
        ∀ a p, ‖((p : TubeDomain).2 : ℂ)‖ ≤ 1 → F (T.tube a p) = T'.tube a p) := by
  refine ⟨fun T => ?_, Cobordism.exists_presents, fun T T' M hM => ⟨fun hM' => ?_, ?_⟩⟩
  · obtain ⟨M, hM⟩ := T.exists_presents
    refine ⟨CobordismClass.mk M, fun N => ⟨fun hN => Quot.sound (hN.cobordism_equivalent hM),
      fun e => hM.of_equivalent (Cobordism.equivalent_of_mk_eq e.symm)⟩, fun c hc => ?_⟩
    exact ((hc M).1 hM).symm
  · exact exists_homeomorph_of_presents (Cobordism.equivalent_of_mk_eq rfl) hM hM'
  · rintro ⟨F, hF, -, ht⟩
    let c : ArcIndex g f → C(TubeDomain, T.carrier) := fun a =>
      (F.symm : C(T'.carrier, T.carrier)).comp (T'.tube a)
    have hc : ∀ a p, ‖(p.2 : ℂ)‖ ≤ 1 → c a p = T.tube a p := fun a p hp =>
      (F.symm_apply_eq).2 (ht a p hp).symm
    have hc0 : ∀ q, F.symm (T'.param q) = T.param q := fun q => (F.symm_apply_eq).2 (hF q).symm
    have h := hM.retube c (F.symm.isEmbedding.comp T'.isEmbedding_tube)
      (fun a w => (congrArg F.symm (T'.tube_zero a w)).trans (hc0 _))
      (fun a w => (congrArg F.symm (T'.tube_one a w)).trans (hc0 _))
      (fun a t w h0 h1 hm => by
        refine T'.tube_notMem a t w h0 h1 ?_
        rw [← T.range_param] at hm
        rw [← T'.range_param]
        obtain ⟨q, e⟩ := hm
        exact ⟨q, by rw [← hF q, e]; exact F.apply_symm_apply _⟩)
      (fun a => image_congr fun p hp => hc a p (le_of_lt hp)) fun a p hp => hc a p hp.le
    exact h.of_homeomorph F hF fun a p => F.apply_symm_apply _

end FiniteTypeFoundations.BottomTopTangle

end
