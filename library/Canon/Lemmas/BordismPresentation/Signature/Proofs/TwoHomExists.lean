/-
Representatives of 2-morphisms of the componentwise-signature bordism bicategory over every
3-dimensional bordism.
-/
import Canon.Lemmas.Bordism.TwoHGlue
import Canon.Lemmas.Bordism.TwoVGlue
import Canon.Lemmas.BordismPresentation.Model.TimeReverse
import Canon.Lemmas.BordismPresentation.Signature.Proofs.ThreeBound

/-!
# Representatives of 2-morphisms over every bordism

The closed-up 3-manifold of a bordism between the surfaces of two 1-morphisms exists: two
horizontal gluings with the cylinders over the bounding surfaces of the objects, a vertical gluing
with the bounding 3-manifold of the source and one with the reversed bounding 3-manifold of the
target.  It bounds componentwise, so every bordism underlies a representative of a 2-morphism.

## Main results

* `BordismB.CSig.exists_isClosedUpBordism`: the closed-up 3-manifold exists.
* `BordismB.CSig.exists_twoHom`: every bordism is the bordism of a representative.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace BordismB

/-- A bordism between bordisms whose four faces have no points is a manifold without boundary. -/
theorem TwoBordism.boundarylessManifold {m : ℕ} {M N : ClosedOrientedManifold m}
    [IsEmpty M.carrier] [IsEmpty N.carrier] {S T : BordismB M N} [IsEmpty S.carrier]
    [IsEmpty T.carrier] (W : TwoBordism S T) :
    BoundarylessManifold ((𝓡∂ 1).prod (𝓡∂ (m + 1))) W.carrier := by
  refine ⟨fun x => (ModelWithCorners.isInteriorPoint_or_isBoundaryPoint x).resolve_right
    fun hx => ?_⟩
  have hx' : x ∈ ((𝓡∂ 1).prod (𝓡∂ (m + 1))).boundary W.carrier := hx
  rw [W.boundary_eq] at hx'
  have hM : IsEmpty (BordismB.cylinder M).carrier :=
    inferInstanceAs (IsEmpty (Icc (0 : ℝ) 1 × M.carrier))
  have hN : IsEmpty (BordismB.cylinder N).carrier :=
    inferInstanceAs (IsEmpty (Icc (0 : ℝ) 1 × N.carrier))
  rcases hx' with (⟨p, -, -⟩ | ⟨p, -, -⟩) | ⟨p, -, -⟩ | ⟨p, -, -⟩ <;> exact isEmptyElim p.2

namespace CSig

open ClosedOrientedManifold (empty)

variable {A B : Obj} {f g : Hom A B}

/-- Every bordism between the surfaces of two 1-morphisms has a closed-up 3-manifold. -/
theorem exists_isClosedUpBordism (X : TwoBordism f.bordism g.bordism) :
    ∃ (C : TwoBordism (emptyBordism (empty 1) (empty 1)) (emptyBordism (empty 1) (empty 1)))
      (iS : f.bounding.carrier → C.carrier)
      (iIn : (TwoBordism.cylinder A.bounding).carrier → C.carrier)
      (iX : X.carrier → C.carrier)
      (iOut : (TwoBordism.cylinder B.bounding.reverse).carrier → C.carrier)
      (iT : g.bounding.carrier → C.carrier),
      IsClosedUpBordism X C iS iIn iX iOut iT := by
  obtain ⟨G, a₁, a₂, c, hG, hc, hcI, hcS⟩ := f.isClosedUp
  obtain ⟨G', b₁, b₂, d, hG', hd, hdI, hdS⟩ := g.isClosedUp
  obtain ⟨P, j₁, j₂, hP⟩ :=
    TwoBordism.exists_isHorizontalGluing hG hG' (TwoBordism.cylinder A.bounding) X
  obtain ⟨Q, k₁, k₂, hQ⟩ :=
    TwoBordism.exists_isHorizontalGluing hc hd P (TwoBordism.cylinder B.bounding.reverse)
  obtain ⟨R, l₁, l₂, hR⟩ := TwoBordism.exists_isVerticalGluing f.bounding Q
  obtain ⟨C, n, iT, hC⟩ :=
    TwoBordism.exists_isVerticalGluing R (BordismPresentation.timeReverse g.bounding)
  exact ⟨C, n ∘ l₁, n ∘ l₂ ∘ k₁ ∘ j₁, n ∘ l₂ ∘ k₁ ∘ j₂, n ∘ l₂ ∘ k₂, iT,
    G, G', P, Q, R, a₁, a₂, b₁, b₂, c, d, j₁, j₂, k₁, k₂, l₁, l₂, n, hP, hQ,
    ⟨hcI.symm, hcS.symm, hdI.symm, hdS.symm⟩, hR, hC.1, rfl, rfl, rfl, rfl⟩

/-- **A representative of a 2-morphism over every bordism.** -/
theorem exists_twoHom (X : TwoBordism f.bordism g.bordism) :
    ∃ x : TwoHom f g, x.bordism = X := by
  obtain ⟨C, iS, iIn, iX, iOut, iT, h⟩ := exists_isClosedUpBordism X
  have : IsEmpty (emptyBordism (empty 1) (empty 1)).carrier := inferInstanceAs (IsEmpty Empty)
  have := C.boundarylessManifold
  obtain ⟨W, hW⟩ := exists_componentwise_bounding_closedUp C.orientation
  exact ⟨⟨X, C, iS, iIn, iX, iOut, iT, h, W, hW⟩, rfl⟩

end CSig

end BordismB

end
