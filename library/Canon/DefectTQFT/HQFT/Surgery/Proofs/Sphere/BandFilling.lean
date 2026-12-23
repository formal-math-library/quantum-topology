/-
The filling of the sphere by the drawing of a presentation with bands.
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Sphere.BandTracks

/-!
# The filling of a presentation in the sphere

The drawing of a presentation with a band on each component of its link fills the sphere, with the
map seen from the viewer: the coupons and arcs of the presented filling keep their colours and
morphisms, and a band has any colour of the degree of its track and the identity on its coupon.

## Main definitions

* `ShortProofs.SurgeryHQFT.bandFilling`: the filling.
* `ShortProofs.SurgeryHQFT.bandTrack`: tracks of the bands whose shifts are given elements.

## Main results

* `ShortProofs.SurgeryHQFT.trackShift_bandTrack`: the shift of such a track.
-/

open Set CategoryTheory TensorCat DefectTQFT HQFT Braid Braid.ClosedBraid FieldTheoryResults.CutExterior
open FieldTheoryResults.SurgeryHQFT
open scoped Manifold unitInterval

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}
  (Q : SurgeryPresentation P)
  (τ : ∀ c : Fin Q.components,
    Path x (bandMap Q ((bandGraph Q).couponBase (Fin.natAdd P.graph.coupons c))))
  (γ : ∀ z, Path x z) (hγ : γ x = Path.refl x) (B : Fin Q.components → C)

/-- The colours: those of the filling on its arcs and given ones on the bands. -/
def bandColour (a : (bandGraph Q).Arc) : C :=
  Sum.elim P.colouring.colour B ((bandArcEquiv Q).symm a)

/-- The colours of the arcs and of the bands. -/
theorem bandColour_bandArc (b : P.graph.Arc ⊕ Fin Q.components) :
    bandColour Q B (bandArc Q b) = Sum.elim P.colouring.colour B b :=
  congrArg _ ((bandArcEquiv Q).symm_apply_apply b)

/-- The labels of the inputs of a coupon. -/
def bandInputs (c : Fin (bandGraph Q).coupons) : List (G × (bandGraph Q).Arc) :=
  List.ofFn fun i => (trackIn φ (bandMap Q) (bandArcTrack Q τ) (bandCouponTrack Q τ) c i, ⟨c, i⟩)

/-- The labels of the outputs of a coupon. -/
def bandOutputs (c : Fin (bandGraph Q).coupons) : List (G × (bandGraph Q).Arc) :=
  List.ofFn fun j => (trackOut φ (bandMap Q) (bandArcTrack Q τ) (bandCouponTrack Q τ) c j,
    (bandGraph Q).perm.symm ⟨c, j⟩)

include hγ in
/-- **The inputs of an old coupon** are those of the coupon of the filling. -/
theorem bandInputs_old (c : Fin P.graph.coupons) :
    bandInputs Q τ (Fin.castAdd Q.components c) =
      (P.colouring.inputs c).map (Prod.map id fun a => bandArc Q (.inl a)) := by
  have hsz : P.graph.size c = bandSize Q (Fin.castAdd Q.components c) :=
    (Fin.append_left P.graph.size (fun _ => 1) c).symm
  rw [bandInputs, Colouring.inputs, List.map_ofFn, List.ofFn_congr hsz]
  refine List.ofFn_inj.2 (funext fun i => ?_)
  exact Prod.ext (trackIn_old Q τ γ hγ ⟨c, i.cast hsz.symm⟩) rfl

include hγ in
/-- **The outputs of an old coupon** are those of the coupon of the filling. -/
theorem bandOutputs_old (c : Fin P.graph.coupons) :
    bandOutputs Q τ (Fin.castAdd Q.components c) =
      (P.colouring.outputs c).map (Prod.map id fun a => bandArc Q (.inl a)) := by
  have hsz : P.graph.size c = bandSize Q (Fin.castAdd Q.components c) :=
    (Fin.append_left P.graph.size (fun _ => 1) c).symm
  rw [bandOutputs, Colouring.outputs, List.map_ofFn, List.ofFn_congr hsz]
  refine List.ofFn_inj.2 (funext fun i => ?_)
  exact Prod.ext (trackOut_old Q τ γ hγ ⟨c, i.cast hsz.symm⟩)
    (bandGraph_perm_symm Q (.inl ⟨c, i.cast hsz.symm⟩))

include hγ in
/-- **A band has one input**, with the element one. -/
theorem bandInputs_band (c : Fin Q.components) :
    bandInputs Q τ (Fin.natAdd P.graph.coupons c) = [(1, bandArc Q (.inr c))] := by
  have hsz : bandSize Q (Fin.natAdd P.graph.coupons c) = 1 :=
    Fin.append_right P.graph.size (fun _ => 1) c
  rw [bandInputs, List.ofFn_congr hsz, List.ofFn_succ, List.ofFn_zero]
  exact congrArg (fun a => [a]) (Prod.ext (trackIn_band Q τ γ hγ c) rfl)

include hγ in
/-- **A band has one output**, with the element one. -/
theorem bandOutputs_band (c : Fin Q.components) :
    bandOutputs Q τ (Fin.natAdd P.graph.coupons c) = [(1, bandArc Q (.inr c))] := by
  have hsz : bandSize Q (Fin.natAdd P.graph.coupons c) = 1 :=
    Fin.append_right P.graph.size (fun _ => 1) c
  rw [bandOutputs, List.ofFn_congr hsz, List.ofFn_succ, List.ofFn_zero]
  exact congrArg (fun a => [a]) (Prod.ext (trackOut_band Q τ γ hγ c)
    (bandGraph_perm_symm Q (.inr c)))

/-- A row of old arcs has the object of the row in the filling. -/
theorem rowObj_old (r : List (G × P.graph.Arc)) :
    rowObj S (bandColour Q B) (r.map (Prod.map id fun a => bandArc Q (.inl a))) =
      rowObj S P.colouring.colour r :=
  (rowObj_map S (bandColour Q B) _ r).trans
    (congrArg (fun V => rowObj S V r) (funext fun a => bandColour_bandArc Q B (.inl a)))

/-- The morphisms: those of the filling on its coupons and identities on the bands. -/
def bandHom : ∀ c : Fin (bandGraph Q).coupons,
    rowObj S (bandColour Q B) (bandInputs Q τ c) ⟶ rowObj S (bandColour Q B) (bandOutputs Q τ c) :=
  Fin.addCases (motive := fun c => rowObj S (bandColour Q B) (bandInputs Q τ c) ⟶
      rowObj S (bandColour Q B) (bandOutputs Q τ c))
    (fun c =>
      eqToHom ((congrArg (rowObj S _) (bandInputs_old Q τ γ hγ c)).trans (rowObj_old Q B _)) ≫
        P.colouring.hom c ≫ eqToHom
          ((congrArg (rowObj S _) (bandOutputs_old Q τ γ hγ c)).trans (rowObj_old Q B _)).symm)
    fun c => eqToHom (congrArg (rowObj S _)
      ((bandInputs_band Q τ γ hγ c).trans (bandOutputs_band Q τ γ hγ c).symm))

/-- The morphism of an old coupon. -/
theorem bandHom_old (c : Fin P.graph.coupons) :
    bandHom Q τ γ hγ B (Fin.castAdd Q.components c) =
      eqToHom ((congrArg (rowObj S _) (bandInputs_old Q τ γ hγ c)).trans (rowObj_old Q B _)) ≫
        P.colouring.hom c ≫ eqToHom
          ((congrArg (rowObj S _) (bandOutputs_old Q τ γ hγ c)).trans (rowObj_old Q B _)).symm := by
  simp [bandHom]

/-- The morphism of a band. -/
theorem bandHom_band (c : Fin Q.components) :
    bandHom Q τ γ hγ B (Fin.natAdd P.graph.coupons c) = eqToHom (congrArg (rowObj S _)
      ((bandInputs_band Q τ γ hγ c).trans (bandOutputs_band Q τ γ hγ c).symm)) := by
  simp [bandHom]

variable (hB : ∀ c, S.grading.component
  (trackDegree φ (bandMap Q) (bandArcTrack Q τ) (bandArc Q (.inr c))) (B c))

include hγ hB in
/-- The colours have the degrees of the tracks. -/
theorem bandColour_mem (a : (bandGraph Q).Arc) :
    S.grading.component (trackDegree φ (bandMap Q) (bandArcTrack Q τ) a) (bandColour Q B a) := by
  obtain ⟨b, rfl⟩ := (bandArcEquiv Q).surjective a
  show S.grading.component (trackDegree φ (bandMap Q) (bandArcTrack Q τ) (bandArc Q b))
    (bandColour Q B (bandArc Q b))
  rw [bandColour_bandArc]
  rcases b with a | c
  · rw [trackDegree_old Q τ γ hγ]
    exact P.colouring.colour_mem a
  · exact hB c

/-- **The filling of the sphere by a presentation with bands.** -/
abbrev bandFilling : Filling S φ where
  bare := sphereBare
  isEmpty₀ := ⟨fun m => m.elim⟩
  graph := bandGraph Q
  map := bandMap Q
  map_basepoint p := p.elim
  colouring := colouringOfTracks φ (bandMap Q) (bandArcTrack Q τ) (bandCouponTrack Q τ) S
    (bandColour Q B) (bandColour_mem Q τ γ hγ B hB) (bandHom Q τ γ hγ B)

/-- Every element is the class of a loop. -/
theorem exists_loop_class {Y : Type v'} [TopologicalSpace Y] {y : Y} {H : Type w'} [Group H]
    (ψ : FundamentalGroup.Concat Y y ≃* H) (h : H) :
    ∃ p : Path y y, ψ (FundamentalGroup.Concat.mk p) = h := by
  obtain ⟨q, rfl⟩ := ψ.surjective h
  obtain ⟨p, hp⟩ := Quotient.mk_surjective q.unop.toPath
  exact ⟨p, congrArg ψ (congrArg MulOpposite.op (congrArg FundamentalGroup.fromPath hp))⟩

/-- A track of a band, through a loop that makes the shift of the band the given element. -/
def bandTrack (g : Fin Q.components → G) (c : Fin Q.components) :
    Path x (bandMap Q ((bandGraph Q).couponBase (Fin.natAdd P.graph.coupons c))) :=
  ((Classical.choose (exists_loop_class φ ((g c)⁻¹ * lowPotential Q.word 0 Q.slots (sphereDegree Q γ)
    (bandLow Q c 0 (by rw [abs_zero]; positivity))))).trans (γ _))

include hγ in
/-- **The shift of such a track is the given element.** -/
theorem trackShift_bandTrack (g : Fin Q.components → G) (c : Fin Q.components) :
    trackShift Q (bandTrack Q γ g) γ c = g c := by
  have h : pathClass φ γ (γ (bandMap Q ((bandGraph Q).couponBase
      (Fin.natAdd P.graph.coupons c)))) = 1 := by
    rw [← map_one φ]
    refine congrArg φ ?_
    rw [DefectTQFT.SurgeryHQFT.closeUp, hγ]
    exact congrArg MulOpposite.op (congrArg FundamentalGroup.fromPath
      (Quotient.sound (Path.Homotopic.symm ⟨by
        exact (Path.Homotopy.reflTransSymm _).trans (Path.Homotopy.reflTrans _).symm⟩)))
  have e : pathClass φ γ (bandTrack Q γ g c) = (g c)⁻¹ * lowPotential Q.word 0 Q.slots
      (sphereDegree Q γ) (bandLow Q c 0 (by rw [abs_zero]; positivity)) := by
    rw [bandTrack, pathClass_trans, h, mul_one, ← pathClass_of_loop φ γ hγ]
    exact Classical.choose_spec (exists_loop_class φ _)
  rw [trackShift, e, mul_inv_rev, inv_inv, mul_inv_cancel_left]

end ShortProofs.SurgeryHQFT

end
