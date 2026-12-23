/-
From the skein algebra of smooth diagrams to that of topological diagrams.
-/
import Canon.Bridge.Proofs.MarkedSkein.Relations
import Canon.Lemmas.MarkedSurface.Naturality
import Canon.Other.Proofs.Skein.Marked.ClassicalAlgebra

/-!
# The map of classical skein algebras

Once isotopic smooth diagrams have ambient isotopic points, sending a diagram to the class of its
points respects all defining relations, so it gives a ring homomorphism of skein algebras, also
along a homeomorphism onto another marked surface.

## Main results

* `Canon.MarkedSurface.exists_classicalHom`: the ring homomorphism.
-/

noncomputable section

open Set

namespace Canon.MarkedSurface

/-- The ring homomorphism from the algebra of smooth diagrams, provided isotopy of diagrams gives
ambient isotopy of their points. -/
theorem exists_classicalHom {S : Type*} [TopologicalSpace S] (T : MarkedSurface)
    (hiso : ∀ D D' : CurveDiagram T, D.IsIsotopic D' →
      _root_.MarkedSurface.AmbientIsotopic (T.marked : Set T.carrier) D.image D'.image)
    (h : T.carrier ≃ₜ S) {M : Set S} (hM : h '' (T.marked : Set T.carrier) = M) :
    ∃ Φ : ClassicalSkeinAlgebra T →+* _root_.MarkedSurface.SkeinAlgebra M,
      ∀ D : CurveDiagram T,
        Φ (ClassicalSkeinAlgebra.mk D) = _root_.MarkedSurface.SkeinAlgebra.mk M (h '' D.image) := by
  subst hM
  obtain ⟨e, he⟩ := _root_.MarkedSurface.SkeinAlgebra.exists_ringEquiv_image h
    (T.marked : Set T.carrier)
  set μ : CurveDiagram T → _root_.MarkedSurface.SkeinAlgebra (T.marked : Set T.carrier) :=
    fun D => _root_.MarkedSurface.SkeinAlgebra.mk _ D.image
  have hK : ∀ D : CurveDiagram T,
      _root_.MarkedSurface.IsCurveDiagram (T.marked : Set T.carrier) D.image :=
    CurveDiagram.isCurveDiagram_image
  let g : MvPolynomial (CurveDiagram T) ℤ →+*
      _root_.MarkedSurface.SkeinAlgebra (T.marked : Set T.carrier) :=
    MvPolynomial.eval₂Hom (Int.castRingHom _) μ
  have hgX : ∀ D, g (MvPolynomial.X D) = μ D := fun D => MvPolynomial.eval₂Hom_X' _ _ D
  have hempty : μ (CurveDiagram.empty T) = 1 := by
    have : (CurveDiagram.empty T).image = (∅ : Set T.carrier) :=
      iUnion_eq_empty.2 fun i => i.elim0
    rw [show μ (CurveDiagram.empty T) = _root_.MarkedSurface.SkeinAlgebra.mk _
      (CurveDiagram.empty T).image from rfl, this, _root_.MarkedSurface.SkeinAlgebra.mk_empty]
  have hg : ∀ p ∈ classicalSkeinRelations T, g p = 0 := by
    rintro p (⟨D, D', hD, rfl⟩ | rfl | ⟨D₁, D₂, D, hD, rfl⟩ | ⟨φ, D, DA, DB, hD, rfl⟩ |
      ⟨D, D', hD, rfl⟩ | ⟨D, D', hD, rfl⟩ | ⟨D, hD, rfl⟩)
    · rw [map_sub, hgX, hgX, sub_eq_zero]
      exact _root_.MarkedSurface.SkeinAlgebra.mk_eq_of_ambientIsotopic (hK D) (hK D') (hiso D D' hD)
    · rw [map_sub, hgX, map_one, hempty, sub_self]
    · rw [map_sub, map_mul, hgX, hgX, hgX, sub_eq_zero]
      show _ = _root_.MarkedSurface.SkeinAlgebra.mk _ D.image
      rw [hD.1]
      exact (_root_.MarkedSurface.SkeinAlgebra.mk_union_of_transverse (hK D₁) (hK D₂)
        (hD.1 ▸ hK D) hD.transverse).symm
    · rw [map_sub, map_sub, hgX, hgX, hgX]
      have := _root_.MarkedSurface.SkeinAlgebra.mk_eq_add_of_isResolution (hK D) (hK DB) (hK DA)
        hD.image_isResolution
      linear_combination this
    · obtain ⟨P, hcard, hfin, hP⟩ := hD.exists_image_isLoopRemoval
      obtain rfl : P = ∅ := (ncard_eq_zero hfin).1 hcard
      rw [map_add, map_mul, map_ofNat, hgX, hgX]
      have := _root_.MarkedSurface.SkeinAlgebra.mk_eq_neg_two_mul_of_isLoopRemoval (hK D) (hK D') hP
      linear_combination this
    · obtain ⟨P, hcard, -, hP⟩ := hD.exists_image_isLoopRemoval
      obtain ⟨a, rfl⟩ := ncard_eq_one.1 hcard
      rw [map_sub, map_mul, map_ofNat, hgX, hgX]
      have := _root_.MarkedSurface.SkeinAlgebra.mk_eq_two_mul_of_isLoopRemoval (hK D) (hK D') hP
      linear_combination this
    · rw [hgX]
      exact _root_.MarkedSurface.SkeinAlgebra.mk_eq_zero_of_hasMonogon (hK D) hD.image_hasMonogon
  let F := Ideal.Quotient.lift (Ideal.span (classicalSkeinRelations T)) g fun a ha =>
    (Ideal.span_le.2 (fun p hp => hg p hp) : Ideal.span _ ≤ RingHom.ker g) ha
  refine ⟨e.toRingHom.comp F, fun D => ?_⟩
  show e (F (ClassicalSkeinAlgebra.mk D)) = _
  rw [show F (ClassicalSkeinAlgebra.mk D) = μ D from
    (Ideal.Quotient.lift_mk _ _ _).trans (hgX D)]
  exact he _

end Canon.MarkedSurface
