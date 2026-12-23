/-
Stacked gluings of representatives of equal classes have equal classes.
-/
import Canon.Lemmas.BordismPresentation.Signature.Relation
import Canon.Lemmas.BordismPresentation.Signature.Stacked

/-!
# Vertical composition does not depend on the representatives

Two stacked gluings of related pairs of representatives have diffeomorphic bordisms.  The
signature of a glued part depends only on the boundary data and on the signatures of the two
pieces (`BordismPresentation.Signature.StackedLocality`), so the two gluings are related, and
where signatures determine the classes their classes are equal.

## Main definitions

* `BordismPresentation.Signature.StackedLocality A B`.

## Main results

* `BordismPresentation.Signature.mk_eq_mk_of_isStackedGluing`.
-/

open scoped Manifold ContDiff
open Set Function TopologicalSpace

noncomputable section

namespace BordismPresentation.Signature

open BordismB BordismB.CSig

variable {A B : Obj}

/-- The diffeomorphism `φ` of closed-up 3-manifolds extends the map `ψ` of bordisms by the identity
on the four other pieces and preserves orientation. -/
def ExtendsMap {f g : Hom A B} (x y : TwoHom f g) (ψ : x.bordism.carrier → y.bordism.carrier)
    (φ : x.closed.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      y.closed.carrier) : Prop :=
  x.closed.orientation.Preserves y.closed.orientation φ ∧
    (∀ p, φ (x.inclBordism p) = y.inclBordism (ψ p)) ∧
    (∀ p, φ (x.inclSource p) = y.inclSource p) ∧ (∀ p, φ (x.inclIn p) = y.inclIn p) ∧
    (∀ p, φ (x.inclOut p) = y.inclOut p) ∧ ∀ p, φ (x.inclTarget p) = y.inclTarget p

/-- Locality of the signature in stacked gluings: if two stacked gluings have the same boundary
data, corresponding parts of them have equal signatures as soon as their traces in the two
pieces have. -/
def StackedLocality (A B : Obj) : Prop :=
  ∀ {f g h : Hom A B} {x x' : TwoHom f g} {y y' : TwoHom g h} {z z' : TwoHom f h}
    {j₁ : x.bordism.carrier → z.bordism.carrier} {j₂ : y.bordism.carrier → z.bordism.carrier}
    {i₁ : x.bounding.carrier → z.bounding.carrier} {i₂ : y.bounding.carrier → z.bounding.carrier}
    {j₁' : x'.bordism.carrier → z'.bordism.carrier}
    {j₂' : y'.bordism.carrier → z'.bordism.carrier}
    {i₁' : x'.bounding.carrier → z'.bounding.carrier}
    {i₂' : y'.bounding.carrier → z'.bounding.carrier}
    {ψ₁ : x.bordism.carrier → x'.bordism.carrier} {ψ₂ : y.bordism.carrier → y'.bordism.carrier}
    {ψ : z.bordism.carrier → z'.bordism.carrier}
    {φ₁ : x.closed.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      x'.closed.carrier}
    {φ₂ : y.closed.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      y'.closed.carrier}
    {φ : z.closed.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      z'.closed.carrier},
    IsStackedGluing x y z j₁ j₂ i₁ i₂ → IsStackedGluing x' y' z' j₁' j₂' i₁' i₂' →
    ExtendsMap x x' ψ₁ φ₁ → ExtendsMap y y' ψ₂ φ₂ → ExtendsMap z z' ψ φ →
    (∀ p, ψ (j₁ p) = j₁' (ψ₁ p)) → (∀ p, ψ (j₂ p) = j₂' (ψ₂ p)) →
    ∀ (U : Opens z.bounding.carrier) (U' : Opens z'.bounding.carrier),
      IsClosed (U : Set z.bounding.carrier) → IsClosed (U' : Set z'.bounding.carrier) →
      (∀ p, z.boundaryIncl p ∈ U ↔ z'.boundaryIncl (φ p) ∈ U') →
      ∀ (U₁ : Opens x.bounding.carrier) (U₁' : Opens x'.bounding.carrier)
        (U₂ : Opens y.bounding.carrier) (U₂' : Opens y'.bounding.carrier),
        (∀ w, w ∈ U₁ ↔ i₁ w ∈ U) → (∀ w, w ∈ U₁' ↔ i₁' w ∈ U') →
        (∀ w, w ∈ U₂ ↔ i₂ w ∈ U) → (∀ w, w ∈ U₂' ↔ i₂' w ∈ U') →
        (∀ s, Manifold.IsSignature 1 (x.bounding.orientation.restrictOpens U₁) s ↔
          Manifold.IsSignature 1 (x'.bounding.orientation.restrictOpens U₁') s) →
        (∀ s, Manifold.IsSignature 1 (y.bounding.orientation.restrictOpens U₂) s ↔
          Manifold.IsSignature 1 (y'.bounding.orientation.restrictOpens U₂') s) →
        ∀ s, Manifold.IsSignature 1 (z.bounding.orientation.restrictOpens U) s ↔
          Manifold.IsSignature 1 (z'.bounding.orientation.restrictOpens U') s

variable {f g h : Hom A B}

/-- Stacked gluings of related representatives are related. -/
theorem IsRelated.of_isStackedGluing (hloc : StackedLocality A B) {x x' : TwoHom f g}
    {y y' : TwoHom g h} {z z' : TwoHom f h} {j₁ : x.bordism.carrier → z.bordism.carrier}
    {j₂ : y.bordism.carrier → z.bordism.carrier}
    {i₁ : x.bounding.carrier → z.bounding.carrier} {i₂ : y.bounding.carrier → z.bounding.carrier}
    {j₁' : x'.bordism.carrier → z'.bordism.carrier}
    {j₂' : y'.bordism.carrier → z'.bordism.carrier}
    {i₁' : x'.bounding.carrier → z'.bounding.carrier}
    {i₂' : y'.bounding.carrier → z'.bounding.carrier}
    (hx : IsRelated x x') (hy : IsRelated y y') (hz : IsStackedGluing x y z j₁ j₂ i₁ i₂)
    (hz' : IsStackedGluing x' y' z' j₁' j₂' i₁' i₂') : IsRelated z z' := by
  obtain ⟨ψ₁, ⟨hψ₁, ε₁, hε₁, hs₁, ht₁, hin₁, hout₁⟩, hsig₁⟩ := hx
  obtain ⟨ψ₂, ⟨hψ₂, ε₂, hε₂, hs₂, ht₂, hin₂, hout₂⟩, hsig₂⟩ := hy
  have he : ∀ {r : ℝ}, r < min ε₁ ε₂ → r < ε₁ ∧ r < ε₂ := fun hr => lt_min_iff.1 hr
  obtain ⟨ψ, hψ, hj₁, hj₂, δ, hδ, hS, hU, hM, hN⟩ := exists_diffeomorph_of_isVGluing_stack
    hz.1 hz.2.1 hz'.1 hz'.2.1 ψ₁ ψ₂ hψ₁ hψ₂ (lt_min hε₁ hε₂)
    (fun p hp => hs₁ p (he hp).1) (fun p hp => ht₁ p (he hp).1) (fun p hp => hs₂ p (he hp).2)
    (fun p hp => ht₂ p (he hp).2) (fun p hp => hin₁ p (he hp).1) (fun p hp => hin₂ p (he hp).2)
    (fun p hp => hout₁ p (he hp).1) (fun p hp => hout₂ p (he hp).2)
  obtain ⟨φ, hφ⟩ := z.isClosedUp.exists_diffeomorph z'.isClosedUp ψ hψ hδ hS hU hM hN
  obtain ⟨φ₁, hφ₁⟩ :=
    x.isClosedUp.exists_diffeomorph x'.isClosedUp ψ₁ hψ₁ hε₁ hs₁ ht₁ hin₁ hout₁
  obtain ⟨φ₂, hφ₂⟩ :=
    y.isClosedUp.exists_diffeomorph y'.isClosedUp ψ₂ hψ₂ hε₂ hs₂ ht₂ hin₂ hout₂
  refine ⟨ψ, ⟨hψ, δ, hδ, hS, hU, hM, hN⟩, fun U U' hUc hU'c hUU' s => ?_⟩
  obtain ⟨-, -, hP, -, -, e₁, e₂, -⟩ := id hz
  obtain ⟨-, -, hP', -, -, e₁', e₂', -⟩ := id hz'
  have hbd : ∀ p, z.boundaryIncl p ∈ U ↔ z'.boundaryIncl (φ p) ∈ U' := by
    obtain ⟨V, hV, hUV⟩ := exists_part_of_closed_map φ.toHomeomorph U hUc
    obtain rfl : V = U' := eq_of_inclBordism_mem_iff z' hV hU'c fun q => by
      obtain ⟨p, rfl⟩ := ψ.surjective q
      refine Iff.trans ?_ (hUU' p)
      rw [hUV (z.inclBordism p)]
      exact iff_of_eq (congrArg (fun r => z'.boundaryIncl r ∈ V) (hφ.2.1 p).symm)
    exact hUV
  let U₁ : Opens x.bounding.carrier := ⟨i₁ ⁻¹' U, U.2.preimage hP.1.1⟩
  let U₁' : Opens x'.bounding.carrier := ⟨i₁' ⁻¹' U', U'.2.preimage hP'.1.1⟩
  let U₂ : Opens y.bounding.carrier := ⟨i₂ ⁻¹' U, U.2.preimage hP.1.2⟩
  let U₂' : Opens y'.bounding.carrier := ⟨i₂' ⁻¹' U', U'.2.preimage hP'.1.2⟩
  refine hloc hz hz' (ψ₁ := ψ₁) (ψ₂ := ψ₂) (ψ := ψ) (φ₁ := φ₁) (φ₂ := φ₂) (φ := φ) hφ₁ hφ₂ hφ
    hj₁ hj₂ U U' hUc hU'c hbd U₁ U₁' U₂ U₂' (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    (hsig₁ U₁ U₁' (hUc.preimage hP.1.1) (hU'c.preimage hP'.1.1) fun p => ?_)
    (hsig₂ U₂ U₂' (hUc.preimage hP.1.2) (hU'c.preimage hP'.1.2) fun p => ?_) s
  · show i₁ _ ∈ U ↔ i₁' _ ∈ U'
    rw [← e₁ p, ← e₁' (ψ₁ p), ← hj₁ p]
    exact hUU' _
  · show i₂ _ ∈ U ↔ i₂' _ ∈ U'
    rw [← e₂ p, ← e₂' (ψ₂ p), ← hj₂ p]
    exact hUU' _

/-- Stacked gluings of representatives of equal classes are of one class. -/
theorem mk_eq_mk_of_isStackedGluing (hdet : WeightsDetermine A B) (hloc : StackedLocality A B)
    {x x' : TwoHom f g} {y y' : TwoHom g h} {z z' : TwoHom f h}
    {j₁ : x.bordism.carrier → z.bordism.carrier} {j₂ : y.bordism.carrier → z.bordism.carrier}
    {i₁ : x.bounding.carrier → z.bounding.carrier} {i₂ : y.bounding.carrier → z.bounding.carrier}
    {j₁' : x'.bordism.carrier → z'.bordism.carrier}
    {j₂' : y'.bordism.carrier → z'.bordism.carrier}
    {i₁' : x'.bounding.carrier → z'.bounding.carrier}
    {i₂' : y'.bounding.carrier → z'.bounding.carrier}
    (hx : TwoClass.mk x = TwoClass.mk x') (hy : TwoClass.mk y = TwoClass.mk y')
    (hz : IsStackedGluing x y z j₁ j₂ i₁ i₂) (hz' : IsStackedGluing x' y' z' j₁' j₂' i₁' i₂') :
    TwoClass.mk z = TwoClass.mk z' :=
  (IsRelated.of_isStackedGluing hloc (isRelated_of_mk_eq_mk hx) (isRelated_of_mk_eq_mk hy)
    hz hz').mk_eq_mk hdet

end BordismPresentation.Signature

end
