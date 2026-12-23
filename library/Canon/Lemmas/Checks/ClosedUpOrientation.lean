/-
The orientation of the closed-up manifolds of the componentwise-signature bordism bicategory.
-/
import Canon.Lemmas.Bordism.SignatureClosed
import Canon.Lemmas.BordismPresentation.Signature.ClosedUp.Charts

/-!
# Closed-up manifolds have one orientation

The closed-up surface of a surface and the closed-up 3-manifold of a 3-dimensional bordism carry
the orientation of the piece in the middle.  With the opposite orientation and the same inclusions
they are no longer closed up from it.

## Main results

* `Checks.ClosedUpOrientation.IsClosedUpSurface.not_reverse`
* `Checks.ClosedUpOrientation.not_isClosedUpBordism_ofClosed_neg`
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Checks.ClosedUpOrientation

open BordismB BordismB.CSig

open ClosedOrientedManifold (empty)

/-- The closed-up surface of a surface with a point, taken with the opposite orientation, is not the
closed-up surface of it, for the same three inclusions. -/
theorem IsClosedUpSurface.not_reverse {Y₀ Y₁ : ClosedOrientedManifold 1}
    {F₀ : BordismB (empty 1) Y₀} {S : BordismB Y₀ Y₁} {F₁ : BordismB (empty 1) Y₁}
    {C : BordismB (empty 1) (empty 1)} {iIn : F₀.carrier → C.carrier}
    {iS : S.carrier → C.carrier} {iOut : F₁.reverse.carrier → C.carrier} [Nonempty S.carrier]
    (h : IsClosedUpSurface F₀ S F₁ C iIn iS iOut) :
    ¬ IsClosedUpSurface F₀ S F₁ C.reverse iIn iS iOut := by
  -- a point of the surface off its boundary
  obtain ⟨w, hin, hout⟩ : ∃ w : S.carrier, w ∉ S.inCollar '' {p | p.1.1 0 = 0} ∧
      w ∉ S.outCollar '' {p | p.1.1 0 = 0} := by
    obtain ⟨w⟩ := ‹Nonempty S.carrier›
    by_cases hin : w ∈ S.inCollar '' {p | p.1.1 0 = 0}
    · obtain ⟨⟨-, y⟩, -, -⟩ := hin
      refine ⟨S.inCollar (Manifold.halfLineMk 1, y), ?_, ?_⟩
      · rintro ⟨p, hp, e⟩
        rw [S.injective_inCollar e] at hp
        simp [Manifold.halfLineMk] at hp
      · rintro ⟨p, -, e⟩
        exact disjoint_right.1 S.disjoint_range ⟨p, e⟩ ⟨_, rfl⟩
    by_cases hout : w ∈ S.outCollar '' {p | p.1.1 0 = 0}
    · obtain ⟨⟨-, y⟩, -, -⟩ := hout
      refine ⟨S.outCollar (Manifold.halfLineMk 1, y), ?_, ?_⟩
      · rintro ⟨p, -, e⟩
        exact disjoint_left.1 S.disjoint_range ⟨p, e⟩ ⟨_, rfl⟩
      · rintro ⟨p, hp, e⟩
        rw [S.injective_outCollar e] at hp
        simp [Manifold.halfLineMk] at hp
    exact ⟨w, hin, hout⟩
  -- there the inclusion preserves orientation
  have key : ∀ {C' : BordismB (empty 1) (empty 1)} {iIn' : F₀.carrier → C'.carrier}
      {iS' : S.carrier → C'.carrier} {iOut' : F₁.reverse.carrier → C'.carrier},
      IsClosedUpSurface F₀ S F₁ C' iIn' iS' iOut' →
        S.orientation.PreservesAt C'.orientation iS' w := by
    rintro C' _ _ iOut' ⟨G, a₁, a₂, c, h₁, h₂, rfl, rfl⟩
    have hc : a₂ w ∉ G.outCollar '' {p | p.1.1 0 = 0} := by
      rintro ⟨p, hp, e⟩
      obtain ⟨ε, hε, he⟩ := h₁.exists_outCollar
      have hp' : p.1.1 0 = 0 := hp
      rw [← he p (by rw [hp']; exact hε)] at e
      exact hout ⟨p, hp, h₁.injective_right e⟩
    exact (h₂.preservesAt_left _ hc).comp (h₁.preservesAt_right w hin)
      ((h₂.isLocalDiffeomorphAt_left _ hc).mdifferentiableAt (by simp))
      ((h₁.isLocalDiffeomorphAt_right w hin).mdifferentiableAt (by simp))
  exact fun h' => (key h).not_neg (key h')

variable {A B : Obj} (f g : Hom A B) [IsEmpty A.manifold.carrier] [IsEmpty B.manifold.carrier]
  [IsEmpty f.bordism.carrier] [IsEmpty g.bordism.carrier] (X : Type) [TopologicalSpace X]
  [T2Space X] [CompactSpace X]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (1 + 1))) X]
  [IsManifold ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ X]
  [BoundarylessManifold ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) X]
  (o : Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) X)

/-- A closed oriented 3-manifold with a point is its own closed-up 3-manifold
(`BordismB.CSig.isClosedUpBordism_ofClosed`), but with the opposite orientation it is not, whatever
the inclusions of the other pieces. -/
theorem not_isClosedUpBordism_ofClosed_neg [Nonempty X] (iS : f.bounding.carrier → X)
    (iIn : (TwoBordism.cylinder A.bounding).carrier → X)
    (iOut : (TwoBordism.cylinder B.bounding.reverse).carrier → X)
    (iT : g.bounding.carrier → X) :
    ¬ IsClosedUpBordism (TwoBordism.ofClosed f.bordism g.bordism X o)
      (TwoBordism.ofClosed (emptyBordism (empty 1) (empty 1)) (emptyBordism (empty 1) (empty 1))
        X (-o)) iS iIn id iOut iT := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty X›
  have := isEmpty_cylinder_carrier A.manifold
  have := isEmpty_cylinder_carrier B.manifold
  exact (o.preservesAt_id x).not_neg (h.locally_bordism (b := x) (fun z => isEmptyElim z)
    (fun z => isEmptyElim z) (fun z => isEmptyElim z) fun z => isEmptyElim z).2

end Checks.ClosedUpOrientation

end
