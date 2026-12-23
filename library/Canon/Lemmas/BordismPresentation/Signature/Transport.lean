/-
Transport of signature weights between representatives over different surfaces.
-/
import Canon.Lemmas.BordismPresentation.Signature.Relation

/-!
# Transport of weights

A map of representatives, possibly between other pairs of 1-morphisms, transports the weights
when every open and closed part of the second bounding 4-manifold has the signature of its
preimage in the first.  Such maps compose; two representatives to which one is transported have
one class when a diffeomorphism of their bordisms matches the two maps up to components.

## Main definitions

* `BordismPresentation.Signature.Transports x z j i`.

## Main results

* `BordismPresentation.Signature.Transports.trans`, `Transports.of_equiv`.
* `BordismPresentation.Signature.Transports.mk_eq_mk`.
* `BordismPresentation.Signature.mem_connectedComponent_of_eq_id_off_collar`: a twist supported
  in a collar keeps every component.
-/

open scoped Manifold ContDiff
open Set Function TopologicalSpace

noncomputable section

namespace BordismPresentation.Signature

open BordismB BordismB.CSig

variable {A B A' B' A'' B'' : Obj}

/-- The maps `j` of bordisms and `i` of bounding 4-manifolds carry the weights of `x` to those of
`z`: they commute with the inclusions of the bordisms and every open and closed part of the
bounding 4-manifold of `z` has the signature of its preimage. -/
def Transports {f g : Hom A B} {f' g' : Hom A' B'} (x : TwoHom f g) (z : TwoHom f' g')
    (j : x.bordism.carrier → z.bordism.carrier)
    (i : x.bounding.carrier → z.bounding.carrier) : Prop :=
  Continuous i ∧
    (∀ p, z.boundaryIncl (z.inclBordism (j p)) = i (x.boundaryIncl (x.inclBordism p))) ∧
    ∀ (U : Opens z.bounding.carrier) (U₁ : Opens x.bounding.carrier),
      IsClosed (U : Set z.bounding.carrier) → (∀ w, w ∈ U₁ ↔ i w ∈ U) →
      ∀ s, Manifold.IsSignature 1 (z.bounding.orientation.restrictOpens U) s ↔
        Manifold.IsSignature 1 (x.bounding.orientation.restrictOpens U₁) s

/-- The identity transports the weights. -/
theorem Transports.refl {f g : Hom A B} (x : TwoHom f g) : Transports x x id id := by
  refine ⟨continuous_id, fun _ => rfl, fun U U₁ _ h s => ?_⟩
  obtain rfl : U₁ = U := Opens.ext (Set.ext h)
  rfl

/-- Maps which transport the weights compose. -/
theorem Transports.trans {f g : Hom A B} {f' g' : Hom A' B'} {f'' g'' : Hom A'' B''}
    {x : TwoHom f g} {y : TwoHom f' g'} {z : TwoHom f'' g''}
    {j : x.bordism.carrier → y.bordism.carrier} {i : x.bounding.carrier → y.bounding.carrier}
    {j' : y.bordism.carrier → z.bordism.carrier} {i' : y.bounding.carrier → z.bounding.carrier}
    (h : Transports x y j i) (h' : Transports y z j' i') : Transports x z (j' ∘ j) (i' ∘ i) := by
  obtain ⟨hi, he, hs⟩ := h
  obtain ⟨hi', he', hs'⟩ := h'
  refine ⟨hi'.comp hi, fun p => (he' (j p)).trans (congrArg i' (he p)), fun U U₁ hU hU₁ s => ?_⟩
  let V : Opens y.bounding.carrier := ⟨i' ⁻¹' U, U.2.preimage hi'⟩
  exact (hs' U V hU (fun _ => Iff.rfl) s).trans
    (hs V U₁ (hU.preimage hi') hU₁ s)

/-- Two representatives to which one is transported have one class when a diffeomorphism of
their bordisms which respects the collars matches the two maps up to components, provided signatures
determine the classes. -/
theorem Transports.mk_eq_mk (hdet : WeightsDetermine A' B') {f g : Hom A B} {f' g' : Hom A' B'}
    {x : TwoHom f g} {z z' : TwoHom f' g'} {j : x.bordism.carrier → z.bordism.carrier}
    {i : x.bounding.carrier → z.bounding.carrier} {j' : x.bordism.carrier → z'.bordism.carrier}
    {i' : x.bounding.carrier → z'.bounding.carrier}
    (h : Transports x z j i) (h' : Transports x z' j' i')
    (ψ : z.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      z'.bordism.carrier)
    (hψ : z.bordism.orientation.Preserves z'.bordism.orientation ψ) {ε : ℝ} (hε : 0 < ε)
    (hsrc : ∀ p : EuclideanHalfSpace 1 × f'.bordism.carrier, p.1.1 0 < ε →
      ψ (z.bordism.sourceCollar p) = z'.bordism.sourceCollar p)
    (htgt : ∀ p : EuclideanHalfSpace 1 × g'.bordism.carrier, p.1.1 0 < ε →
      ψ (z.bordism.targetCollar p) = z'.bordism.targetCollar p)
    (hin : ∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder A'.manifold).carrier, p.1.1 0 < ε →
      ψ (z.bordism.inCollar p) = z'.bordism.inCollar p)
    (hout : ∀ p : EuclideanHalfSpace 1 × (BordismB.cylinder B'.manifold).carrier, p.1.1 0 < ε →
      ψ (z.bordism.outCollar p) = z'.bordism.outCollar p)
    (hψj : ∀ p, ψ (j p) ∈ connectedComponent (j' p)) : TwoClass.mk z = TwoClass.mk z' := by
  refine IsRelated.mk_eq_mk hdet ⟨ψ, ⟨hψ, ε, hε, hsrc, htgt, hin, hout⟩,
    fun U U' hU hU' hUU' s => ?_⟩
  obtain ⟨hi, he, hs⟩ := h
  obtain ⟨hi', he', hs'⟩ := h'
  let U₁ : Opens x.bounding.carrier := ⟨i ⁻¹' U, U.2.preimage hi⟩
  let U₁' : Opens x.bounding.carrier := ⟨i' ⁻¹' U', U'.2.preimage hi'⟩
  have hc' : Continuous fun p => z'.boundaryIncl (z'.inclBordism p) :=
    (z'.bounding.isLocalDiffeomorph_collar.contMDiff.continuous.comp
      (continuous_const.prodMk continuous_id)).comp z'.continuous_incl_and_cover.1.2.2.1
  have e : U₁ = U₁' := eq_of_inclBordism_mem_iff x (hU.preimage hi) (hU'.preimage hi') fun p => by
    show i _ ∈ U ↔ i' _ ∈ U'
    rw [← he p, ← he' p]
    exact (hUU' (j p)).trans (mem_iff_of_mem_connectedComponent hU'
      (mem_connectedComponent_map hc' (hψj p)))
  exact (hs U U₁ hU (fun _ => Iff.rfl) s).trans
    (e ▸ (hs' U' U₁' hU' (fun _ => Iff.rfl) s).symm)

/-- A homeomorphism which is the identity outside the part of a collar below some level carries
every point into its own component. -/
theorem mem_connectedComponent_of_eq_id_off_collar {X C : Type*} [TopologicalSpace X]
    [TopologicalSpace C] {c : EuclideanHalfSpace 1 × C → X} (hc : Continuous c)
    (hci : Injective c) {a : X → X} (ha : Continuous a) {r : ℝ}
    (hoff : ∀ y, y ∉ c '' {q | Manifold.halfLineCoord q.1 ≤ r} → a y = y) (y : X) :
    a y ∈ connectedComponent y := by
  by_cases hy : y ∈ c '' {q | Manifold.halfLineCoord q.1 ≤ r}
  · obtain ⟨⟨t, u⟩, -, rfl⟩ := hy
    have hline : Continuous fun s : ℝ => c (Manifold.halfLineMk s, u) :=
      hc.comp (Manifold.continuous_halfLineMk.prodMk continuous_const)
    set w := c (Manifold.halfLineMk (max r 0 + 1), u) with hw
    have hwy : c (t, u) ∈ connectedComponent w := by
      have h1 := mem_connectedComponent_map hline
        (a := Manifold.halfLineCoord t) (b := max r 0 + 1)
        (PreconnectedSpace.connectedComponent_eq_univ (max r 0 + 1 : ℝ) ▸ mem_univ _)
      rwa [Manifold.halfLineMk_coord] at h1
    have haw : a w = w := hoff w fun ⟨q, hq, hqw⟩ => by
      obtain rfl := hci hqw
      rw [mem_ofPred_eq, Manifold.halfLineCoord_mk_of_nonneg (by positivity)] at hq
      linarith [le_max_left r 0]
    have h2 := mem_connectedComponent_map ha hwy
    rw [haw] at h2
    exact (connectedComponent_eq hwy) ▸ h2
  · rw [hoff y hy]
    exact mem_connectedComponent

end BordismPresentation.Signature

end
