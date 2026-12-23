/-
Horizontal gluings beside products over diffeomorphisms transport the weights.
-/
import Canon.Lemmas.BordismPresentation.Signature.Laws.Horizontal
import Canon.Lemmas.BordismPresentation.Signature.Laws.Neutral
import Canon.Lemmas.BordismPresentation.Signature.Wall.Additive
import Canon.Lemmas.BordismPresentation.Signature.Wall.ThickeningPieces

/-!
# Horizontal gluings beside companions

A representative of weight zero of the mapping cylinder of the identity of a product over a map
`Φ` of bounding surfaces is glued horizontally to another one.  Its closed-up 3-manifold
retracts onto the middle cylinder, so the weights add, and the inclusion of the other piece
transports them.

## Main results

* `IsCollaredHGluing.transports_right_of_isProductOver`,
  `IsCollaredHGluing.transports_left_of_isProductOver`.
-/

open scoped Manifold ContDiff
open Set Function TopologicalSpace

noncomputable section

namespace BordismPresentation.Signature

open BordismB BordismB.CSig

variable {A B C : Obj}

/-- The edge of a piece of the boundary lies in the closure of the outside of the piece. -/
theorem mapsTo_closure_compl_range {f g : Hom A B} (x : TwoHom f g) {F : Type} [TopologicalSpace F]
    {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
    [ChartedSpace H' F] {J : ModelWithCorners ℝ E' H'} {e : F → x.closed.carrier}
    (he : IsRetractiblePiece J ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) e) :
    MapsTo e (J.boundary F) (closure (range e)ᶜ) := fun y hy => by
  have h := (he.frontier_range x.bounding).ge ⟨y, hy, rfl⟩
  rw [frontier_eq_closure_inter_closure] at h
  exact h.2

/-- Gluing to the right of a product of weight zero over a surjective map transports the
weights. -/
theorem IsCollaredHGluing.transports_right_of_isProductOver {e : Hom A B} {g g' : Hom B C}
    {h h' : Hom A C}
    {a₁ : e.bordism.carrier → h.bordism.carrier} {a₂ : g.bordism.carrier → h.bordism.carrier}
    {b₁ : e.bordism.carrier → h'.bordism.carrier} {b₂ : g'.bordism.carrier → h'.bordism.carrier}
    {k₁ : e.bounding.carrier → h.bounding.carrier} {k₂ : g.bounding.carrier → h.bounding.carrier}
    {l₁ : e.bounding.carrier → h'.bounding.carrier}
    {l₂ : g'.bounding.carrier → h'.bounding.carrier}
    {x : TwoHom e e} {y : TwoHom g g'} {z : TwoHom h h'}
    {j : x.bordism.carrier → z.bordism.carrier} {j' : y.bordism.carrier → z.bordism.carrier}
    {i : x.bounding.carrier → z.bounding.carrier} {i' : y.bounding.carrier → z.bounding.carrier}
    (hz : IsCollaredHGluing a₁ a₂ b₁ b₂ k₁ k₂ l₁ l₂ x y z j j' i i')
    {Φ : A.bounding.carrier → B.bounding.carrier} (he : e.IsProductOver Φ) (hΦ : Continuous Φ)
    (hΦ' : Surjective Φ) (hx : (TwoBordism.Class.mk x.bordism).IsMappingCylinder id)
    (hx₀ : x.bounding.HasZeroSignature) : Transports y z j' i' := by
  obtain ⟨ρ, -, hρ⟩ := exists_retraction_of_isProductOver he x hx
  let r : C(↥(closure (range x.inclOut)ᶜ), (TwoBordism.cylinder B.bounding).carrier) :=
    ⟨fun v => ((ρ v.1).1, Φ (ρ v.1).2),
      (continuous_fst.comp (ρ.continuous.comp continuous_subtype_val)).prodMk
        (hΦ.comp (continuous_snd.comp (ρ.continuous.comp continuous_subtype_val)))⟩
  have hr : ∀ p (hp : x.inclOut p ∈ closure (range x.inclOut)ᶜ), r ⟨x.inclOut p, hp⟩ = p := by
    rintro ⟨u, q⟩ hp
    obtain ⟨p, rfl⟩ := hΦ' q
    show ((ρ (x.inclOut (u, Φ p))).1, Φ (ρ (x.inclOut (u, Φ p))).2) = (u, Φ p)
    rw [hρ]
  refine transports_of_add hz.bounding.1.2 hz.bounding.1.1 hz.bordism_right hx₀
    fun U hU U₁ U₂ h₁ h₂ s t u hs ht hu => ?_
  obtain rfl : U₂ = ⟨i ⁻¹' U, U.2.preimage hz.bounding.1.1⟩ := Opens.ext (Set.ext h₂)
  obtain rfl : U₁ = ⟨i' ⁻¹' U, U.2.preimage hz.bounding.1.2⟩ := Opens.ext (Set.ext h₁)
  rw [add_comm s t]
  exact z.bounding.isSignature_restrictOpens_unique U hU hu
    (hz.bounding.isSignature_add_of_retraction (W := x.bounding) (Y := y.bounding)
      (Z := z.bounding) (F := (TwoBordism.cylinder B.bounding).carrier) (e := x.inclOut)
      (e' := y.inclIn) finrank_closedModel
      x.isRetractiblePiece_inclOut y.isRetractiblePiece_inclIn
      (mapsTo_closure_compl_range x (F := (TwoBordism.cylinder B.bounding).carrier)
        x.isRetractiblePiece_inclOut) r (fun p hp => hr p _) U hU
      ht hs)

/-- Gluing to the left of a product of weight zero transports the weights. -/
theorem IsCollaredHGluing.transports_left_of_isProductOver {e : Hom B C} {f f' : Hom A B}
    {h h' : Hom A C}
    {a₁ : f.bordism.carrier → h.bordism.carrier} {a₂ : e.bordism.carrier → h.bordism.carrier}
    {b₁ : f'.bordism.carrier → h'.bordism.carrier} {b₂ : e.bordism.carrier → h'.bordism.carrier}
    {k₁ : f.bounding.carrier → h.bounding.carrier} {k₂ : e.bounding.carrier → h.bounding.carrier}
    {l₁ : f'.bounding.carrier → h'.bounding.carrier}
    {l₂ : e.bounding.carrier → h'.bounding.carrier}
    {x : TwoHom f f'} {y : TwoHom e e} {z : TwoHom h h'}
    {j : x.bordism.carrier → z.bordism.carrier} {j' : y.bordism.carrier → z.bordism.carrier}
    {i : x.bounding.carrier → z.bounding.carrier} {i' : y.bounding.carrier → z.bounding.carrier}
    (hz : IsCollaredHGluing a₁ a₂ b₁ b₂ k₁ k₂ l₁ l₂ x y z j j' i i')
    {Φ : B.bounding.carrier → C.bounding.carrier} (he : e.IsProductOver Φ)
    (hy : (TwoBordism.Class.mk y.bordism).IsMappingCylinder id)
    (hy₀ : y.bounding.HasZeroSignature) : Transports x z j i := by
  obtain ⟨ρ, hρ, -⟩ := exists_retraction_of_isProductOver he y hy
  let r : C(↥(closure (range y.inclIn)ᶜ), (TwoBordism.cylinder B.bounding).carrier) :=
    ⟨fun v => ρ v.1, ρ.continuous.comp continuous_subtype_val⟩
  refine transports_of_add hz.bounding.1.1 hz.bounding.1.2 hz.bordism_left hy₀
    fun U hU U₁ U₂ h₁ h₂ s t u hs ht hu => ?_
  obtain rfl : U₁ = ⟨i ⁻¹' U, U.2.preimage hz.bounding.1.1⟩ := Opens.ext (Set.ext h₁)
  obtain rfl : U₂ = ⟨i' ⁻¹' U, U.2.preimage hz.bounding.1.2⟩ := Opens.ext (Set.ext h₂)
  rw [add_comm s t]
  exact z.bounding.isSignature_restrictOpens_unique U hU hu
    (hz.bounding.symm.isSignature_add_of_retraction (W := y.bounding) (Y := x.bounding)
      (Z := z.bounding) (F := (TwoBordism.cylinder B.bounding).carrier) (e := y.inclIn)
      (e' := x.inclOut) finrank_closedModel
      y.isRetractiblePiece_inclIn x.isRetractiblePiece_inclOut
      (mapsTo_closure_compl_range y y.isRetractiblePiece_inclIn) r (fun p _ => hρ p) U hU
      ht hs)

end BordismPresentation.Signature

end
