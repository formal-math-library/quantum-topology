/-
The exterior of a row of clasps is a product over the surface.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.Clasp.Product
import Canon.Lemmas.FiniteTypeFoundations.Topology.Dig

/-!
# The exterior of a row of clasps

Read back through the straightening, the product of the square model is one of the exterior of a
row of clasps, between parametrisations of its two dug faces and over the walls of the cube, the
parametrisation of the bottom being changed by some homeomorphism of the surface fixing the rim.

## Main results

* `FiniteTypeFoundations.exists_claspExteriorProduct`.
-/

open Set Topology

noncomputable section

namespace FiniteTypeFoundations

open Clasp

variable {g : ℕ}

theorem Clasp.eq_setHeight_of_rim {x : standardSurface g}
    (hx : max |(x : Space) 0| |(x : Space) 1| = 1) {top : Bool} {p : modelSurface 0 0}
    (hp : p = faceUnder top x) :
    (p : Space) = setHeight x (faceHeight top) ∧
      max |(setHeight (x : Space) (faceHeight top)) 0|
        |(setHeight (x : Space) (faceHeight top)) 1| = 1 := by
  obtain ⟨e0, e1, e2⟩ := setHeight_apply (x : Space) (faceHeight top)
  refine ⟨?_, by rw [e0, e1]; exact hx⟩
  rw [hp, coe_faceUnder, eq_iff_coord]
  exact ⟨e0.symm, e1.symm, e2.symm⟩

/-- **The exterior of a row of clasps is a product** between its two dug faces, up to a
homeomorphism of the surface fixing the rim. -/
theorem exists_claspExteriorProduct (g : ℕ)
    (D : Bool → C(standardSurface g, (claspBottomTop g).exterior))
    (hinj : ∀ top, Function.Injective (D top))
    (hflat : ∀ top, ∀ x ∈ flatPart g,
      (D top x : (claspBottomTop g).carrier) = (claspBottomTop g).param (faceUnder top x))
    (hrange : ∀ top, range (fun x => (D top x : (claspBottomTop g).carrier)) =
      (claspBottomTop g).dugFace top) :
    ∃ (h : standardSurface g ≃ₜ standardSurface g)
      (Ψ : C(standardSurface g × Icc (-1 : ℝ) 1, (claspBottomTop g).carrier)),
      (∀ x : standardSurface g, max |(x : Space) 0| |(x : Space) 1| = 1 → h x = x) ∧
      IsEmbedding Ψ ∧ range Ψ = (claspBottomTop g).exterior ∧
      (∀ x, Ψ (x, ⟨1, by norm_num⟩) = D true x) ∧
      (∀ x, Ψ (x, ⟨-1, by norm_num⟩) = D false (h x)) ∧
      ∀ (x : standardSurface g) (p : sideFaces) (z : Icc (-1 : ℝ) 1),
        (x : Space) 0 = (p : Space) 0 → (x : Space) 1 = (p : Space) 1 →
        (z : ℝ) = (p : Space) 2 → Ψ (x, z) = (claspBottomTop g).side p := by
  obtain ⟨Θ, hcube, hwall, hext, hdug⟩ := exists_exteriorModel g
  let a : Bool → C(standardSurface g, Space) := fun top =>
    ⟨fun x => Θ (spacePoint (D top x : (claspBottomTop g).carrier)),
      Θ.continuous.comp (continuous_spacePoint.comp
        (continuous_subtype_val.comp (D top).continuous))⟩
  have hspace : Function.Injective (spacePoint (g := g)) := fun x y e => Subtype.ext e
  have ha : ∀ top, Function.Injective (a top) := fun top x y e =>
    hinj top (Subtype.ext (hspace (Θ.injective e)))
  have hA : ∀ top, range (a top) = collarLevel g top 0 := fun top => by
    rw [← hdug top, ← hrange top, ← range_comp]
    rfl
  have hrim : ∀ top (x : standardSurface g), max |(x : Space) 0| |(x : Space) 1| = 1 →
      a top x = setHeight x (faceHeight top) := fun top x hx => by
    obtain ⟨e, hw⟩ := eq_setHeight_of_rim hx (top := top) rfl
    show Θ (spacePoint (D top x : (claspBottomTop g).carrier)) = _
    rw [hflat top x (apply_two_eq_zero_of_rim x.2 hx)]
    show Θ (faceUnder top x : Space) = _
    rw [e, hwall _ hw]
  obtain ⟨h, P, hh, hPinj, hPrange, hP1, hP0, hPrim⟩ :=
    exists_squareProduct (a true) (a false) (ha true) (ha false) (hA true) (hA false)
      (hrim true) (hrim false)
  have hmem : ∀ p, Θ.symm (P p) ∈ standardCube := fun p => by
    refine (hcube _).1 ?_
    rw [Θ.apply_symm_apply]
    exact (hPrange ▸ mem_range_self p : P p ∈ {q | q ∈ standardCube ∧ _}).1
  let Ψ : C(standardSurface g × Icc (-1 : ℝ) 1, (claspBottomTop g).carrier) :=
    ⟨fun p => (⟨Θ.symm (P p), hmem p⟩ : standardCube),
      (Θ.symm.continuous.comp P.continuous).subtype_mk _⟩
  have hΨ : ∀ p, spacePoint (Ψ p) = Θ.symm (P p) := fun _ => rfl
  have hchar : ∀ p (y : (claspBottomTop g).carrier), P p = Θ (spacePoint y) → Ψ p = y :=
    fun p y e => hspace (by rw [hΨ, e, Θ.symm_apply_apply])
  have : CompactSpace (standardSurface g) :=
    isCompact_iff_compactSpace.1 (isCompact_standardSurface g)
  refine ⟨h, Ψ, hh, ?_, ?_, fun x => hchar _ _ (hP1 x), fun x => hchar _ _ (hP0 x),
    fun x p z h0 h1 hz => hchar _ _ ?_⟩
  · refine (Continuous.isClosedEmbedding Ψ.continuous fun p q e => hPinj ?_).isEmbedding
    have := congrArg spacePoint e
    rwa [hΨ, hΨ, Θ.symm.injective.eq_iff] at this
  · ext y
    have hy : y ∈ (claspBottomTop g).exterior ↔ Θ (spacePoint y) ∈ range P := by
      rw [hPrange, ← hext]
      exact ⟨mem_image_of_mem (fun x => Θ (spacePoint x)), fun ⟨y', hy', e⟩ =>
        hspace (Θ.injective e) ▸ hy'⟩
    rw [hy]
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p, by rw [hΨ, Θ.apply_symm_apply]⟩
    · rintro ⟨p, e⟩
      exact ⟨p, hchar p y e⟩
  · have hx : max |(x : Space) 0| |(x : Space) 1| = 1 := by rw [h0, h1]; exact p.2.1
    rw [hPrim x z hx, show spacePoint ((claspBottomTop g).side p) = (p : Space) from rfl,
      hwall _ p.2.1, hz, eq_iff_coord]
    obtain ⟨e0, e1, e2⟩ := setHeight_apply (x : Space) ((p : Space) 2)
    exact ⟨e0.trans h0, e1.trans h1, e2⟩

end FiniteTypeFoundations

end
