/-
Framed links with the negative framing.
-/
import Canon.Lasagna.SphereProduct.Proofs.CapCup.TurnedFraming

/-!
# Negated framings

A framed link and the link with the negative of its framing have isomorphic homologies, and the
isomorphism carries dots to dots: a cylinder whose framing makes a full turn on its way out is cut
where half of the turn is made.

## Main result

* `StatementNotions.exists_negatedFraming`: the isomorphism.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function Module
open Lasagna

noncomputable section

namespace StatementNotions

attribute [local instance] optionOrder

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- **Negated framings.**  A framed link and the link with the negative of its framing have
isomorphic homologies, and the isomorphism carries dots to dots. -/
theorem exists_negatedFraming {k : Type} [Field k] [CharZero k] {A : Theory.{0} k 2}
    (hA : A.IsKhRTwo) (K : SphereLink) : ∃ K' : SphereLink, K'.tangents = K.tangents ∧
      (∀ v : TangentBundle (𝓡 3) S3,
        v ∈ K'.framing ↔ (⟨v.proj, -v.2⟩ : TangentBundle (𝓡 3) S3) ∈ K.framing) ∧
      ∃ e : (⨁ p, A.space K p) ≃ₗ[k] ⨁ p, A.space K' p,
        ∀ q ∈ K.carrier, ∀ {s s' : ℝ}, s ∈ Ioo (0 : ℝ) 1 → s' ∈ Ioo (0 : ℝ) 1 →
          ∀ {C : Diagram (fun _ : Unit => K) K} {C' : Diagram (fun _ : Unit => K') K'},
          (∀ p ∈ closedBall (0 : E4) 1, (C.ball ()).toFun p = s • p) →
          (∀ p ∈ closedBall (0 : E4) 1, (C'.ball ()).toFun p = s' • p) →
          C.surface.carrier = K.cone s → C'.surface.carrier = K'.cone s' →
          ∀ {F : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K) K}
            {F' : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K') K'},
          C.IsDottedOn F → C'.IsDottedOn F' →
          (∃ t : ℝ, 0 < t ∧ (F.ball none).toFun 0 = t • (q : E4)) →
          (∃ t : ℝ, 0 < t ∧ (F'.ball none).toFun 0 = t • (q : E4)) →
          ∀ {p : ℤ × ℤ}, Even p.1 → ∀ (x : A.space roundUnknot p) v,
            e (A.dotMap F x v) = A.dotMap F' x (e v) := by
  obtain ⟨K', ht, hf⟩ := exists_negatedLink K
  have hcar : K'.carrier = K.carrier := by rw [OrientedFramedLink.carrier, ht]; rfl
  obtain ⟨D, hD, hb, hc⟩ := exists_halfTurn A (hA.ignoresFraming K) ht hf
  obtain ⟨D', hD', -⟩ := exists_halfTurn A (hA.ignoresFraming K') ht.symm fun v => by
    rw [hf]
    exact iff_of_eq (congrArg (· ∈ K.framing)
      (Bundle.TotalSpace.ext rfl (heq_of_eq (neg_neg v.2).symm)))
  have := hA.finiteDimensional_space K
  have := hA.finiteDimensional_space K'
  refine ⟨K', ht, hf, LinearEquiv.ofBijective (A.totalMap D) ⟨hD, ?_⟩, ?_⟩
  · exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      ((LinearMap.finrank_le_finrank_of_injective hD).antisymm
        (LinearMap.finrank_le_finrank_of_injective hD'))).1 hD
  · intro q hq s s' hs hs' C C' hbC hbC' hcC hcC' F F' hF hF' h0 h0' p hp x v
    exact LinearMap.congr_fun (totalMap_comp_dotMap_cone (hA.ignoresFraming K)
      (hA.ignoresFraming K') hcar (by norm_num) hb hc hq hs hs' hbC hbC' hcC hcC' hF hF' h0 h0'
      hp x) v

end StatementNotions

end
