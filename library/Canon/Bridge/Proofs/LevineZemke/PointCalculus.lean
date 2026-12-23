/-
The signed dots of a drawn link on homology.
-/
import Canon.Bridge.Proofs.LevineZemke.CrossingHomotopy
import Canon.Other.Proofs.Lemmas.Knot.ProjectionComponents
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Normalised.Forced

/-!
# The calculus of dots on homology

On homology the signed dot at a point depends only on the component of the link through the point,
so any point of a component gives the action of its variable.

## Main results

* `Canon.LinkHomology.EqOnHomology.comp_left`, `Canon.LinkHomology.EqOnHomology.comp_right`: maps
  that agree on homology, composed with chain maps;
* `Canon.LinkHomology.eqOnHomology_signedDot`: the points of one component;
* `Canon.LinkHomology.eqOnHomology_componentAction_X`: the variable of a component acts as the
  signed dot at any of its points;
* `Canon.LinkHomology.khovanovDifferential_comp_componentAction`: the action is by chain maps.
-/

noncomputable section

open MvPolynomial Sum

namespace Canon.LinkHomology

open UnorientedVirtualTangleDiagram

variable {R : Type*} [CommRing R]

namespace EqOnHomology

variable {D D' D'' : LinkDiagram} {f g h : Chains R D →ₗ[R] Chains R D'}

/-- A map agrees with itself on homology. -/
theorem refl (f : Chains R D →ₗ[R] Chains R D') : EqOnHomology R f f := fun z _ => by
  rw [sub_self]
  exact zero_mem _

/-- Equal maps agree on homology. -/
theorem of_eq (e : f = g) : EqOnHomology R f g :=
  e ▸ refl f

/-- Agreement on homology is symmetric. -/
theorem symm (e : EqOnHomology R f g) : EqOnHomology R g f := fun z hz => by
  simpa using neg_mem (e z hz)

/-- Agreement on homology is transitive. -/
theorem trans (e : EqOnHomology R f g) (e' : EqOnHomology R g h) : EqOnHomology R f h :=
  fun z hz => by simpa using add_mem (e z hz) (e' z hz)

/-- Sums of maps agreeing on homology agree on homology. -/
theorem add {f' g' : Chains R D →ₗ[R] Chains R D'} (e : EqOnHomology R f g)
    (e' : EqOnHomology R f' g') : EqOnHomology R (f + f') (g + g') := fun z hz => by
  simpa [add_sub_add_comm] using add_mem (e z hz) (e' z hz)

/-- Multiples of maps agreeing on homology agree on homology. -/
theorem smul (e : EqOnHomology R f g) (c : R) : EqOnHomology R (c • f) (c • g) := fun z hz => by
  simpa [smul_sub] using Submodule.smul_mem _ c (e z hz)

/-- Integer multiples of maps agreeing on homology agree on homology. -/
theorem zsmul (e : EqOnHomology R f g) (c : ℤ) : EqOnHomology R (c • f) (c • g) := fun z hz => by
  simpa [smul_sub] using zsmul_mem (e z hz) c

/-- A chain map after maps that agree on homology. -/
theorem comp_left (e : EqOnHomology R f g) {k : Chains R D' →ₗ[R] Chains R D''}
    (hk : khovanovDifferential R D'' ∘ₗ k = k ∘ₗ khovanovDifferential R D') :
    EqOnHomology R (k ∘ₗ f) (k ∘ₗ g) := fun z hz => by
  obtain ⟨w, hw⟩ := e z hz
  refine ⟨k w, ?_⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← map_sub, ← hw]
  exact LinearMap.congr_fun hk w

/-- A chain map before maps that agree on homology. -/
theorem comp_right {f g : Chains R D' →ₗ[R] Chains R D''} (e : EqOnHomology R f g)
    {k : Chains R D →ₗ[R] Chains R D'}
    (hk : khovanovDifferential R D' ∘ₗ k = k ∘ₗ khovanovDifferential R D) :
    EqOnHomology R (f ∘ₗ k) (g ∘ₗ k) := fun z hz => e (k z) <| by
  have h := LinearMap.congr_fun hk z
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hz, map_zero] at h
  exact h

/-- A null-homotopic difference. -/
theorem of_homotopy {l : Chains R D →ₗ[R] Chains R D'}
    (e : f - g = khovanovDifferential R D' ∘ₗ l + l ∘ₗ khovanovDifferential R D) :
    EqOnHomology R f g := fun z hz => by
  refine ⟨l z, ?_⟩
  rw [← LinearMap.sub_apply, e]
  simp [hz]

end EqOnHomology

variable (R) (X : DrawnDiagram)

/-- The diagram of a drawn diagram is planar. -/
theorem isPlanar_diagram : X.diagram.IsPlanar :=
  isPlanar_of_ofLinkDiagram X.drawing.isPlanar_ofLinkDiagram

/-- A signed dot commutes with the differential. -/
theorem khovanovDifferential_comp_signedDot (p : MarkedPoint X.diagram.toUnorientedDiagram) :
    khovanovDifferential R X.diagram ∘ₗ signedDot R X p =
      signedDot R X p ∘ₗ khovanovDifferential R X.diagram := by
  rw [signedDot, LinearMap.comp_smul, LinearMap.smul_comp,
    khovanovDifferential_comp_pointDot R X.diagram (isPlanar_diagram X)]

/-- The two ends of an edge have one signed dot. -/
theorem signedDot_edge (x : Fin X.diagram.numCrossings × Fin 4) :
    signedDot R X (inl (X.diagram.edge x)) = signedDot R X (inl x) := by
  rw [signedDot, signedDot, windingColour_edge]
  refine congrArg _ (chains_ext R fun g g' => ?_)
  obtain ⟨B, y⟩ := g'
  rw [pointDot_apply, pointDot_apply]
  have e : markedCircle (D := X.diagram.toUnorientedDiagram) (inl (X.diagram.edge x)) B =
      markedCircle (inl x) B := X.diagram.toUnorientedDiagram.circleThrough_edge B x
  rw [e]

/-- The dots at the four slots of a crossing: the sum of two opposite ones is that of the other
two. -/
theorem pointDot_crossing (D : LinkDiagram) (c : Fin D.numCrossings) :
    pointDot R D (inl (c, 1)) + pointDot R D (inl (c, 3)) =
      pointDot R D (inl (c, 0)) + pointDot R D (inl (c, 2)) := by
  refine chains_ext R fun g g' => ?_
  obtain ⟨B, y⟩ := g'
  simp only [LinearMap.add_apply, Pi.add_apply, pointDot_apply]
  have key : ∀ s, markedCircle (D := D.toUnorientedDiagram) (inl (c, s)) B = markedCircle
      (inl (c, if c ∈ B then ![3, 2, 1, 0] s else ![1, 0, 3, 2] s)) B := fun s => by
    exact (D.toUnorientedDiagram.circleThrough_smoothPartner B (c, s)).symm
  by_cases hc : c ∈ B
  · have h0 : markedCircle (D := D.toUnorientedDiagram) (inl (c, 0)) B =
        markedCircle (inl (c, 3)) B := (key 0).trans (by rw [if_pos hc]; rfl)
    have h1 : markedCircle (D := D.toUnorientedDiagram) (inl (c, 1)) B =
        markedCircle (inl (c, 2)) B := (key 1).trans (by rw [if_pos hc]; rfl)
    rw [h0, h1, add_comm]
  · have h0 : markedCircle (D := D.toUnorientedDiagram) (inl (c, 0)) B =
        markedCircle (inl (c, 1)) B := (key 0).trans (by rw [if_neg hc]; rfl)
    have h2 : markedCircle (D := D.toUnorientedDiagram) (inl (c, 2)) B =
        markedCircle (inl (c, 3)) B := (key 2).trans (by rw [if_neg hc]; rfl)
    rw [h0, h2]

/-- Opposite slots of a crossing have one signed dot on homology. -/
theorem eqOnHomology_signedDot_opposite (x : Fin X.diagram.numCrossings × Fin 4) :
    EqOnHomology R (signedDot R X (inl (X.diagram.opposite x))) (signedDot R X (inl x)) := by
  obtain ⟨c, s⟩ := x
  have hopp : X.diagram.opposite (c, s) = (c, s + 2) := rfl
  have hsum : pointDot R X.diagram (inl (c, s)) + pointDot R X.diagram (inl (c, s + 2)) =
      pointDot R X.diagram (inl (c, 0)) + pointDot R X.diagram (inl (c, 2)) := by
    fin_cases s
    · rfl
    · exact pointDot_crossing R X.diagram c
    · exact add_comm _ _
    · exact (add_comm _ _).trans (pointDot_crossing R X.diagram c)
  have hcol : windingColour X (inl (c, s + 2)) = !windingColour X (inl (c, s)) :=
    (isCanonicalColour_windingColour X).apply_add_two c s
  rw [hopp, signedDot, signedDot, hcol]
  have hdiff : EqOnHomology R (pointDot R X.diagram (inl (c, s + 2)))
      (-pointDot R X.diagram (inl (c, s))) := by
    refine EqOnHomology.of_homotopy (l := crossingBack R X.diagram c) ?_
    rw [crossingBack_homotopy X.diagram (isPlanar_diagram X) c, sub_neg_eq_add, add_comm, hsum]
  cases windingColour X (inl (c, s))
  · simpa using (hdiff.zsmul (-1))
  · simpa using hdiff

/-- **Points of one component have one signed dot on homology.** -/
theorem eqOnHomology_signedDot {p q : MarkedPoint X.diagram.toUnorientedDiagram}
    (h : pointComponent X p = pointComponent X q) :
    EqOnHomology R (signedDot R X p) (signedDot R X q) := by
  rcases p with x | k <;> rcases q with y | k'
  · have hrel : generatedSetoid X.diagram.edge X.diagram.opposite x y := by
      have hto : ∀ z, generatedSetoid X.diagram.edge X.diagram.opposite z
          (z.1, X.diagram.outSlot z.1 (LinkDiagram.isUpper z)) := fun z =>
        LinkDiagram.eq_or_eq_opposite_of_isUpper.elim (fun e => e ▸ .refl _)
          fun e => .rel _ _ (Or.inr (by rw [e, X.diagram.opposite_involutive, ← e]))
      exact .trans _ _ _ (hto x) (.trans _ _ _
        (LinkDiagram.IsProjectionOf.rel_of_component_eq X.drawing.injective X.drawing.mem_range
          X.drawing.next (x := (x.1, LinkDiagram.isUpper x)) (y := (y.1, LinkDiagram.isUpper y)) h)
        (.symm _ _ (hto y)))
    clear h
    induction hrel with
    | rel a b hab =>
      rcases hab with rfl | rfl
      · exact EqOnHomology.of_eq (signedDot_edge R X a).symm
      · exact (eqOnHomology_signedDot_opposite R X a).symm
    | refl a => exact EqOnHomology.refl _
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · exact absurd h ((X.drawing.freeCircle k').2 _)
  · exact absurd h.symm ((X.drawing.freeCircle k).2 _)
  · obtain rfl : k = k' := X.drawing.freeCircle.injective (Subtype.ext h)
    exact EqOnHomology.refl _

/-- **The variable of a component acts as the signed dot at any of its points.** -/
theorem eqOnHomology_componentAction_X (p : MarkedPoint X.diagram.toUnorientedDiagram) :
    EqOnHomology R (componentAction R X (MvPolynomial.X (pointComponent X p)))
      (signedDot R X p) := by
  rw [componentAction_X]
  exact eqOnHomology_signedDot R X (pointComponent_componentPoint X _)

/-- The action of the components is by chain maps. -/
theorem khovanovDifferential_comp_componentAction
    (q : MvPolynomial (Fin X.link.numComponents) ℤ) :
    khovanovDifferential R X.diagram ∘ₗ componentAction R X q =
      componentAction R X q ∘ₗ khovanovDifferential R X.diagram := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    exact (Algebra.commutes a (khovanovDifferential R X.diagram :
      Module.End R (Chains R X.diagram))).symm
  | add q q' hq hq' => rw [map_add, LinearMap.comp_add, LinearMap.add_comp, hq, hq']
  | mul_X q i hq =>
    rw [map_mul, Module.End.mul_eq_comp, componentAction_X, ← LinearMap.comp_assoc, hq,
      LinearMap.comp_assoc, khovanovDifferential_comp_signedDot, LinearMap.comp_assoc]

end Canon.LinkHomology

end
