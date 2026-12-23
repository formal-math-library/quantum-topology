import Canon.CobordismLow.Framed.CellUnion
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ForgetCells
import Canon.Other.Proofs.TQFT.Extended.TensorFunctor

/-!
# Oriented cells under framed cells

An oriented bordism lies under a framed one if it has the same length and its cylinder is the
orientation of the framed surface, and an oriented class lies under a framed class if they have
representatives with the same oriented surface. This relation does not ask the two sides to have
equal types, so it passes through disjoint unions without casts, and it determines the oriented
class.

## Main definitions

* `CobordismLow.FramedBordism.Underlies M A`: `A` is the oriented bordism under `M`.
* `CobordismLow.FramedTwoCell.Underlies η θ`: `θ` is the oriented class under `η`.
-/

open CategoryTheory

noncomputable section

namespace CobordismLow

variable {X Y Z X₂ Y₂ : FramedPoints} {X' Y' Z' X₂' Y₂' : Canon.BordismPoints ℤˣ}

/-- Signed points with the sheet of framed points are their signed points. -/
theorem FramedPoints.eq_orientedPoints {X' : Canon.BordismPoints ℤˣ}
    (h : X'.sheet = X.sheet.orientation) : X' = X.orientedPoints :=
  Canon.BordismPoints.ext (eq_of_cylinder_eq (eq_of_cylinder_eq
    (h.trans X.orientation_sheet)))

/-- An oriented bordism under a framed one: the signed points of the ends, the length and the
oriented surface are the same. -/
structure FramedBordism.Underlies (M : FramedBordism X Y) (A : Canon.MooreBordism X' Y') :
    Prop where
  source : X'.sheet = X.sheet.orientation
  target : Y'.sheet = Y.sheet.orientation
  length_eq : A.length = M.length
  cylinder_eq : A.toSubmanifold.cylinder = M.toSurface.orientation

namespace FramedBordism.Underlies

variable {M : FramedBordism X Y} {A : Canon.MooreBordism X' Y'}

/-- The oriented bordism underlies. -/
theorem oriented (M : FramedBordism X Y) : M.Underlies M.oriented :=
  ⟨X.orientation_sheet.symm, Y.orientation_sheet.symm, rfl, M.cylinder_oriented⟩

/-- An oriented bordism between the signed points underlies only as the oriented bordism. -/
theorem eq {A : Canon.MooreBordism X.orientedPoints Y.orientedPoints} (h : M.Underlies A) :
    A = M.oriented :=
  Canon.MooreBordism.ext h.length_eq
    (eq_of_cylinder_eq (h.cylinder_eq.trans M.cylinder_oriented.symm))

/-- The identity underlies the identity. -/
theorem id (hX : X'.sheet = X.sheet.orientation) :
    (FramedBordism.id X).Underlies (Canon.MooreBordism.id X') := by
  obtain rfl := X.eq_orientedPoints hX
  exact FramedBordism.oriented_id X ▸ oriented _

/-- Composites underlie composites. -/
theorem comp {N : FramedBordism Y Z} {B : Canon.MooreBordism Y' Z'} (hA : M.Underlies A)
    (hB : N.Underlies B) : (M.comp N).Underlies (A.comp B) := by
  obtain rfl := X.eq_orientedPoints hA.source
  obtain rfl := Y.eq_orientedPoints hA.target
  obtain rfl := Z.eq_orientedPoints hB.target
  obtain rfl := hA.eq
  obtain rfl := hB.eq
  exact M.oriented_comp N ▸ oriented _

/-- Disjoint unions underlie disjoint unions. -/
theorem disjUnion {N : FramedBordism X₂ Y₂} {B : Canon.MooreBordism X₂' Y₂'} (hA : M.Underlies A)
    (hB : N.Underlies B) : (M.disjUnion N).Underlies (A.disjUnion B) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Canon.BordismPoints.sheet_disjUnion, hA.source, hB.source, FramedPoints.sheet_disjUnion,
      FramedSurface.orientation_disjUnion]
  · rw [Canon.BordismPoints.sheet_disjUnion, hA.target, hB.target, FramedPoints.sheet_disjUnion,
      FramedSurface.orientation_disjUnion]
  · change max A.length B.length = max M.length N.length
    rw [hA.length_eq, hB.length_eq]
  · rw [Canon.MooreBordism.cylinder_disjUnion, hA.cylinder_eq, hB.cylinder_eq]
    exact (FramedSurface.orientation_disjUnion _ _).symm

/-- A lengthened bordism lies over the lengthened oriented bordism. -/
theorem withLength (hA : M.Underlies A) {L : ℝ} (hL : M.length ≤ L) (hL' : A.length ≤ L) :
    (M.withLength L hL).Underlies (A.withLength L hL') :=
  ⟨hA.source, hA.target, rfl, hA.cylinder_eq⟩

end FramedBordism.Underlies

namespace FramedTwoCell

variable {M N P : FramedBordism X Y} {A B C : Canon.MooreBordism X' Y'}

/-- An oriented class under a framed one: representatives with one oriented surface. -/
structure Underlies (η : M ⟶ N) (θ : A ⟶ B) : Prop where
  source : M.Underlies A
  target : N.Underlies B
  exists_rep : ∃ (S : FramedTwoBordism M N) (T : Canon.TwoBordism A B),
    mk S = η ∧ Canon.TwoCell.mk T = θ ∧ T.toSubmanifold = S.toSurface.orientation

namespace Underlies

variable {η : M ⟶ N} {θ θ' : A ⟶ B}

/-- The oriented class underlies. -/
protected theorem oriented (η : M ⟶ N) : Underlies η (FramedTwoCell.oriented η) := by
  obtain ⟨S, rfl⟩ := FramedTwoCell.exists_rep η
  exact ⟨.oriented M, .oriented N, S, S.oriented, rfl, rfl, rfl⟩

/-- A framed class has at most one oriented class under it between given bordisms. -/
theorem unique (h : Underlies η θ) (h' : Underlies η θ') : θ = θ' := by
  obtain ⟨-, -, S, T, rfl, rfl, hT⟩ := h
  obtain ⟨-, -, S', T', hS, rfl, hT'⟩ := h'
  obtain ⟨R, hR⟩ := FramedSurface.IsEquivalent.isDiffeomorphicRel (mk_eq_mk_iff.1 hS.symm)
  exact Canon.TwoCell.mk_eq_mk_iff.2 ⟨R, by rwa [hT, hT']⟩

/-- Between the signed points the class underneath is the oriented class. -/
theorem eq_oriented {θ : M.oriented ⟶ N.oriented} (h : Underlies η θ) :
    θ = FramedTwoCell.oriented η :=
  h.unique (.oriented η)

/-- Identities lie under identities. -/
protected theorem id (h : M.Underlies A) : Underlies (𝟙 M) (𝟙 A) :=
  ⟨h, h, _, _, rfl, rfl, h.cylinder_eq⟩

/-- Composites lie under composites. -/
protected theorem comp {η' : N ⟶ P} {θ' : B ⟶ C} (h : Underlies η θ) (h' : Underlies η' θ') :
    Underlies (η ≫ η') (θ ≫ θ') := by
  obtain rfl := X.eq_orientedPoints h.source.source
  obtain rfl := Y.eq_orientedPoints h.source.target
  obtain rfl := h.source.eq
  obtain rfl := h.target.eq
  obtain rfl := h'.target.eq
  rw [h.eq_oriented, h'.eq_oriented, ← FramedTwoCell.oriented_vcomp]
  exact .oriented _

/-- Inverses lie under inverses. -/
theorem inv {e : M ≅ N} {e' : A ≅ B} (h : Underlies e.hom e'.hom) :
    Underlies e.inv e'.inv := by
  obtain rfl := X.eq_orientedPoints h.source.source
  obtain rfl := Y.eq_orientedPoints h.source.target
  obtain rfl := h.source.eq
  obtain rfl := h.target.eq
  have h1 : (orientedFunctor X Y).mapIso e = e' := Iso.ext h.eq_oriented.symm
  rw [← h1]
  exact .oriented _

/-- Equalities lie under equalities. -/
theorem eqToHom (hM : M = N) (hA : A = B) (h : M.Underlies A) :
    Underlies (eqToHom hM) (CategoryTheory.eqToHom hA) := by
  subst hM hA
  exact .id h

/-- Cylinders on one surface lie under cylinders on one surface. -/
theorem shapeIso (hM : M.toSurface = N.toSurface) (hA : A.toSubmanifold = B.toSubmanifold)
    (h : M.Underlies A) (h' : N.Underlies B) :
    Underlies (FramedTwoCell.shapeIso M N hM).hom (Canon.TwoCell.shapeIso hA).hom :=
  ⟨h, h', _, _, rfl, rfl, h.cylinder_eq⟩

/-- Disjoint unions lie under disjoint unions. -/
theorem disjUnion {M₂ N₂ : FramedBordism X₂ Y₂} {A₂ B₂ : Canon.MooreBordism X₂' Y₂'}
    {η₂ : M₂ ⟶ N₂} {θ₂ : A₂ ⟶ B₂} (h : Underlies η θ) (h₂ : Underlies η₂ θ₂) :
    Underlies (FramedTwoCell.disjUnion η η₂ : M.disjUnion M₂ ⟶ N.disjUnion N₂)
      (Canon.TwoCell.disjUnion θ θ₂) := by
  obtain ⟨hM, hN, S, T, rfl, rfl, hT⟩ := h
  obtain ⟨hM₂, hN₂, S₂, T₂, rfl, rfl, hT₂⟩ := h₂
  refine ⟨hM.disjUnion hM₂, hN.disjUnion hN₂, S.disjUnion S₂, T.disjUnion T₂, rfl, rfl, ?_⟩
  change Canon.pointTags.prodId.prodId.union T.toSubmanifold T₂.toSubmanifold = _
  rw [hT, hT₂]
  exact (FramedSurface.orientation_disjUnion _ _).symm

/-- A whiskering on the left lies under the horizontal composite with an identity. -/
theorem isWhiskerLeft {L : FramedBordism X Y} {G H : FramedBordism Y Z}
    {L' : Canon.MooreBordism X' Y'} {G' H' : Canon.MooreBordism Y' Z'}
    {S : FramedTwoBordism G H} {θ : G' ⟶ H'} {U : FramedTwoBordism (L.comp G) (L.comp H)}
    (hU : FramedTwoBordism.IsWhiskerLeft L S U) (hL : L.Underlies L')
    (h : Underlies (FramedTwoCell.mk S : G ⟶ H) θ) :
    Underlies (FramedTwoCell.mk U : L.comp G ⟶ L.comp H) (Canon.TwoCell.hcomp (𝟙 L') θ) := by
  obtain rfl := X.eq_orientedPoints hL.source
  obtain rfl := Y.eq_orientedPoints hL.target
  obtain rfl := Z.eq_orientedPoints h.source.target
  obtain rfl := hL.eq
  obtain rfl := h.source.eq
  obtain rfl := h.target.eq
  rw [h.eq_oriented]
  exact ⟨hL.comp h.source, hL.comp h.target, U, _, rfl,
    (Canon.TwoCell.hcomp_mk hU.oriented).symm, Canon.TwoBordism.copy_toSubmanifold _ _ _⟩

/-- A whiskering on the right lies under the horizontal composite with an identity. -/
theorem isWhiskerRight {G H : FramedBordism X Y} {L : FramedBordism Y Z}
    {G' H' : Canon.MooreBordism X' Y'} {L' : Canon.MooreBordism Y' Z'}
    {S : FramedTwoBordism G H} {θ : G' ⟶ H'} {U : FramedTwoBordism (G.comp L) (H.comp L)}
    (hU : FramedTwoBordism.IsWhiskerRight S L U) (hL : L.Underlies L')
    (h : Underlies (FramedTwoCell.mk S : G ⟶ H) θ) :
    Underlies (FramedTwoCell.mk U : G.comp L ⟶ H.comp L) (Canon.TwoCell.hcomp θ (𝟙 L')) := by
  obtain rfl := Y.eq_orientedPoints hL.source
  obtain rfl := Z.eq_orientedPoints hL.target
  obtain rfl := X.eq_orientedPoints h.source.source
  obtain rfl := hL.eq
  obtain rfl := h.source.eq
  obtain rfl := h.target.eq
  rw [h.eq_oriented]
  exact ⟨h.source.comp hL, h.target.comp hL, U, _, rfl,
    (Canon.TwoCell.hcomp_mk hU.oriented).symm, Canon.TwoBordism.copy_toSubmanifold _ _ _⟩

end Underlies

end FramedTwoCell

end CobordismLow
