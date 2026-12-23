import Canon.Bridge.Proofs.CGP.State.Recolour.Evaluation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.Ribbon
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.Recolour
import Canon.Other.Proofs.QuantumGroup.Unrolled.Ribbon
import Canon.Other.Proofs.TQFT.NonSemisimple.DecoratedCobordism

/-!
# Recoloured decorated cobordisms

A map of colours with an isomorphism from each colour to its image recolours decorated surfaces
and cobordisms: every coupon takes the morphism conjugate by the isomorphisms of its two rows.
Nothing else changes, and diffeomorphic cobordisms stay diffeomorphic.

## Main definitions

* `Canon.UnrolledWeightModule.Recolouring`;
* `Canon.DecoratedSurface.recolour`, `Canon.DecoratedCobordism.recolour`.

## Main results

* `Canon.UnrolledWeightModule.Recolouring.eval_mapColours`;
* `Canon.DecoratedCobordism.IsDiffeomorphic.recolour`.
-/

noncomputable section

open Set CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

namespace Canon

variable {r : ℕ} [r.AtLeastTwo]

namespace UnrolledWeightModule

/-- An isomorphic colour has the same degree. -/
lemma weightDegree_of_iso {X Y : UnrolledWeightModule r} (e : X ≅ Y)
    {g : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)} (h : weightDegree g X) : weightDegree g Y := by
  intro μ hμ
  obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).1 hμ
  refine h μ ((Submodule.ne_bot_iff _).2 ⟨linearMap e.inv y, ?_, fun h0 ↦ hy0 ?_⟩)
  · rw [UnrolledQuantumGroup.mem_weightSpace, ← linearMap_comm,
      UnrolledQuantumGroup.mem_weightSpace.1 hy, map_smul]
  · have he : linearMap e.hom (linearMap e.inv y) = y :=
      congrArg (fun f : Y ⟶ Y ↦ linearMap f y) e.inv_hom_id
    rw [← he, h0, map_zero]

variable (r) in
/-- A map of colours with an isomorphism from every colour to its image. -/
structure Recolouring where
  /-- The new colour. -/
  colour : UnrolledWeightModule r → UnrolledWeightModule r
  /-- The isomorphism from a colour to the new one. -/
  iso : ∀ X, X ≅ colour X

namespace Recolouring

variable (θ : Recolouring r)

/-- The isomorphism of a line of ends and the recoloured line. -/
def endsIso (s : List (TangleEnd (UnrolledWeightModule r))) :
    endsObject id s ≅ endsObject id (s.map (Prod.map θ.colour id)) :=
  endsTransportIso (F := id) (F' := id) θ.iso s

/-- The colour of a recoloured coupon: the conjugate morphism. -/
def coupon {s t : List (TangleEnd (UnrolledWeightModule r))}
    (box : CouponColour (UnrolledWeightModule r) s t) :
    CouponColour (UnrolledWeightModule r) (s.map (Prod.map θ.colour id))
      (t.map (Prod.map θ.colour id)) :=
  (θ.endsIso s).inv ≫ box ≫ (θ.endsIso t).hom

/-- The recoloured diagram evaluates to the conjugate morphism. -/
theorem eval_mapColours {s t : List (TangleEnd (UnrolledWeightModule r))}
    (d : SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) s t) :
    (d.mapColours θ.colour θ.coupon).eval id (fun _ _ f ↦ f) =
      (θ.endsIso s).inv ≫ d.eval id (fun _ _ f ↦ f) ≫ (θ.endsIso t).hom := by
  have h := SlicedTangle.eval_mapColours (F := id) (F' := id) θ.iso
    (G := fun _ _ f ↦ f) (G' := fun _ _ f ↦ f) (g := fun {_ _} box ↦ θ.coupon box)
    (fun s t box ↦ ((θ.endsIso s).hom_inv_id_assoc _).symm) d
  exact ((Iso.inv_comp_eq (θ.endsIso s)).2 h).symm

/-- Diagrams whose values differ by a scalar keep this under recolouring. -/
theorem eval_mapColours_eq_smul {s t : List (TangleEnd (UnrolledWeightModule r))}
    {d d' : SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) s t}
    {c : ℂ} (h : d.eval id (fun _ _ f ↦ f) = c • d'.eval id (fun _ _ f ↦ f)) :
    (d.mapColours θ.colour θ.coupon).eval id (fun _ _ f ↦ f) =
      c • (d'.mapColours θ.colour θ.coupon).eval id (fun _ _ f ↦ f) := by
  rw [eval_mapColours, eval_mapColours, h, Linear.smul_comp, Linear.comp_smul]

end Recolouring

end UnrolledWeightModule

open UnrolledWeightModule (Recolouring weightDegree_of_iso)

/-- A decorated surface with every colour replaced by its image. -/
@[reducible]
def DecoratedSurface.recolour (S : DecoratedSurface r) (θ : Recolouring r) : DecoratedSurface r :=
  { S with
    colour := fun i ↦ θ.colour (S.colour i)
    omega_meridian := fun i γ h ↦ weightDegree_of_iso (θ.iso _) (S.omega_meridian i γ h) }

namespace EmbeddedRibbonGraph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (T : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) I M)

/-- A ribbon graph with every colour replaced by its image and every coupon by its conjugate. -/
@[reducible]
def recolourAlong (θ : Recolouring r) :
    EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) I M :=
  T.recolour (Coupon' := CouponColour (UnrolledWeightModule r)) θ.colour
    fun c ↦ θ.coupon (T.label c).box

variable {T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] {f : M → N}
  {T' : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) J N}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- What carries a graph onto another carries the recoloured graph onto the other recoloured. -/
theorem IsCarriedBy.recolourAlong (h : IsCarriedBy f T T') (θ : Recolouring r) :
    IsCarriedBy f (T.recolourAlong θ) (T'.recolourAlong θ) := by
  obtain ⟨eL, eE, eC, hlc, hec, hlab, hcp, hloop, hedge⟩ := h
  refine ⟨eL, eE, eC, fun i ↦ congrArg θ.colour (hlc i), fun i ↦ congrArg θ.colour (hec i),
    fun c ↦ congrArg (fun a : CouponLabel (UnrolledWeightModule r)
      (CouponColour (UnrolledWeightModule r)) ↦ a.mapLabel θ.colour (θ.coupon a.box)) (hlab c),
    fun c ↦ ?_, hloop, hedge⟩
  obtain ⟨ρ, hρ, hbij, hfix, heq⟩ := hcp c
  refine ⟨ρ, hρ, hbij, hfix.mono (union_subset_union_right _ ?_), heq⟩
  rintro _ ⟨p, rfl⟩
  obtain ⟨q, rfl⟩ := ((T.label c).portEquiv θ.colour (θ.coupon (T.label c).box)).surjective p
  exact ⟨q, (CouponLabel.portPoint_portEquiv _ _ _ q).symm⟩

end EmbeddedRibbonGraph

namespace DecoratedCobordism

variable {S T : DecoratedSurface r} (M : DecoratedCobordism S T) (θ : Recolouring r)

/-- A decorated cobordism with every colour replaced by its image and every coupon by its
conjugate, between the recoloured surfaces. -/
def recolour : DecoratedCobordism (S.recolour θ) (T.recolour θ) where
  bordism := M.bordism
  weight := M.weight
  graph := M.graph.recolourAlong θ
  endEquiv := M.endEquiv
  isMarkedEnd i b e he := by
    have h0 := M.isMarkedEnd i b e (by
      have he' : (M.graph.endpoint.trans (Equiv.sumCongr
        (Equiv.sigmaCongrRight fun c ↦ (M.graph.label c).portEquiv θ.colour
          (θ.coupon (M.graph.label c).box)) (Equiv.refl _))) (i, b) = Sum.inr e := he
      rcases hx : M.graph.endpoint (i, b) with x | x <;> simp [hx] at he' ⊢
      exact congrArg Sum.inr (Sum.inr_injective he'))
    revert h0
    rcases hE : M.endEquiv e with p | p <;> rintro ⟨⟨h1, h2⟩, h3⟩
    · exact ⟨⟨congrArg θ.colour h1, h2⟩, h3⟩
    · exact ⟨⟨congrArg θ.colour h1, h2⟩, h3⟩
  image_inter_boundary := M.image_inter_boundary
  omega := M.omega
  omega_inFace := M.omega_inFace
  omega_outFace := M.omega_outFace
  omega_meridian e γ h := by
    rcases e with i | i
    · exact weightDegree_of_iso (θ.iso _) (M.omega_meridian (Sum.inl i) γ h)
    · exact weightDegree_of_iso (θ.iso _) (M.omega_meridian (Sum.inr i) γ h)
  admissible x hx := by
    rcases M.admissible x hx with ⟨e, he, hc⟩ | h
    · refine Or.inl ⟨e, ?_, hc⟩
      rcases e with i | i <;> exact Projective.of_iso (θ.iso _) he
    · exact Or.inr h

variable {M}

/-- Recolouring respects diffeomorphisms. -/
theorem IsDiffeomorphic.recolour {N : DecoratedCobordism S T} (h : M.IsDiffeomorphic N)
    (θ : Recolouring r) : (M.recolour θ).IsDiffeomorphic (N.recolour θ) := by
  obtain ⟨hw, φ, hφ, hin, hout, hg, hf⟩ := h
  exact ⟨hw, φ, hφ, hin, hout, hg.recolourAlong θ, hf⟩

end DecoratedCobordism

end Canon

end
