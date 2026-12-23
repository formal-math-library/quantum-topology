import Canon.Lemmas.ClassicalLanglands.Fourier.SpencerFrame.Coordinates
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Slice
import Canon.Lemmas.ClassicalLanglands.TopForm.Frame

/-!
# The differential frame of a global frame of vector fields

Commuting global vector fields that form a basis of the vector fields on every open lift to a
differential frame of `D_X(W)` for every affine open `W` inside an affine open with coordinates:
the coordinates pass to `W`, the inclusion being etale, and the matrix that takes their derivations
to the vector fields is invertible.

## Main results

* `ClassicalLanglands.exists_frame_of_globalFrame`: the frame.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry

namespace DerivedGeometry.CoordinateSystem

variable {k A ι : Type*} [CommRing k] [CommRing A] [Algebra k A] (c : CoordinateSystem k A ι)

/-- Coordinates with any number of variables of a trivial algebra. -/
def ofSubsingleton [Subsingleton A] (ι : Type*) : CoordinateSystem k A ι where
  coord _ := 0
  basis :=
    haveI := Module.subsingleton A Ω[A⁄k]
    .ofRepr (LinearEquiv.ofSubsingleton _ _)
  basis_apply _ :=
    haveI := Module.subsingleton A Ω[A⁄k]
    Subsingleton.elim _ _

end DerivedGeometry.CoordinateSystem

namespace ClassicalLanglands

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

attribute [local instance] sectionsAlgebra

/-- Restriction between affine opens is etale. -/
theorem etale_restrictSections {U W : X.left.Opens} (hU : IsAffineOpen U) (hW : IsAffineOpen W)
    (h : W ≤ U) : (restrictSections X h).toRingHom.Etale := by
  have e := HasRingHomProperty.appLE @Etale (𝟙 X.left) inferInstance ⟨U, hU⟩ ⟨W, hW⟩
    (show W ≤ (𝟙 X.left : X.left ⟶ X.left) ⁻¹ᵁ U from h)
  rw [show Scheme.Hom.appLE (𝟙 X.left) U W h = X.left.presheaf.map (homOfLE h).op from
    Category.id_comp _] at e
  exact e

/-- An affine open inside an affine open with coordinates has coordinates. -/
theorem nonempty_coordinateSystem_of_le {U W : X.left.Opens} {ι : Type*} (hU : IsAffineOpen U)
    (hW : IsAffineOpen W) (h : W ≤ U) (c : CoordinateSystem k Γ(X.left, U) ι) :
    Nonempty (CoordinateSystem k Γ(X.left, W) ι) := by
  let := restrictionAlgebra X h
  have := isScalarTower_restriction X h
  have : Algebra.Etale Γ(X.left, U) Γ(X.left, W) :=
    RingHom.etale_algebraMap.1 (etale_restrictSections hU hW h)
  exact ⟨c.ofFormallyEtale Γ(X.left, W)⟩

variable [CharZero k]

/-- A global frame of commuting vector fields gives a frame of the operators on every affine open
inside an affine open with coordinates. -/
theorem exists_frame_of_globalFrame {n m : ℕ} (P : Fin n → vectorFields X ⊤)
    (hP : ∀ U : X.left.Opens, Function.Bijective fun a : Fin n → Γ(X.left, U) =>
      ∑ i, a i • restrictVectorField (le_top : U ≤ ⊤) (P i))
    (hcomm : ∀ i j, vectorFieldBracket (P i) (P j) = 0) {U W : X.left.Opens}
    (hU : IsAffineOpen U) (hW : IsAffineOpen W) (h : W ≤ U)
    (c : CoordinateSystem k Γ(X.left, U) (Fin m)) :
    ∃ Φ : DifferentialFrame Γ(X.left, W) (differentialOperatorsOn X W) n,
      (∀ r, Φ.coeff r = mulOn X W r) ∧
        ∀ i, Φ.op i = (restrictVectorField (le_top : W ≤ ⊤) (P i)).1 := by
  obtain ⟨b, hb⟩ := exists_basis_of_bijective _ (hP W)
  obtain ⟨c'⟩ : Nonempty (CoordinateSystem k Γ(X.left, W) (Fin n)) := by
    obtain ⟨c₁⟩ := nonempty_coordinateSystem_of_le hU hW h c
    rcases subsingleton_or_nontrivial Γ(X.left, W) with hs | hs
    · exact ⟨.ofSubsingleton _⟩
    · exact ⟨c₁.reindex ((coordinateFieldBasis hW c₁ le_rfl).indexEquiv b)⟩
  obtain ⟨Φ, hΦ, hop⟩ := exists_frame_of_basis (differentialFrameOn X hW c')
    (vectorFields X W).subtype
    (fun r θ => congrArg (· * θ.1) (coe_differentialFrameOn_coeff X hW c' r).symm)
    (coordinateFieldBasis hW c' le_rfl) b
    (fun j => congrArg Subtype.val (congrFun (coe_coordinateFieldBasis hW c' le_rfl) j))
    fun i j => by
      have h₀ : (P i).1 * (P j).1 - (P j).1 * (P i).1 = 0 := congrArg Subtype.val (hcomm i j)
      exact (congrArg₂ Commute (congrArg Subtype.val (hb i)) (congrArg Subtype.val (hb j))).mpr
        ((show Commute (P i).1 (P j).1 from sub_eq_zero.1 h₀).map (restrictOperators X le_top))
  exact ⟨Φ, fun r => congr($hΦ r).trans (coe_differentialFrameOn_coeff X hW c' r),
    fun i => (hop i).trans (congrArg Subtype.val (hb i))⟩

end ClassicalLanglands

end
