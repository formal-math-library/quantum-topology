import Canon.CobordismLow.Framed.Bicategory
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.CurveIso
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Objects
import Canon.Lemmas.CobordismLow.Arcs
import Canon.Lemmas.CobordismLow.Transfer.Relabelling
import Canon.Other.Proofs.Category.Biequivalence

/-!
# Every framed 0-manifold is equivalent to a sum of standard points

A relabelling that fixes both ends is an isomorphism of framed 1-bordisms, so the arcs over a
bijection of framed points and those over its inverse make an equivalence, as do the lines to
standard bases. Every object of the framed bordism bicategory is therefore equivalent to the
disjoint union named by a word.

## Main results

* `CobordismLow.FramedPoints.areEquivalentObjects_of_bijection`.
* `CobordismLow.FramedPoints.exists_word_areEquivalentObjects`.
-/

open Set CategoryTheory Bicategory Canon SymmetricMonoidalComputad
open Canon.Bord2.Oriented (Point)

noncomputable section

namespace CobordismLow

/-- Equivalence of objects of a bicategory is transitive. -/
theorem areEquivalentObjects_trans {B : Type*} [Bicategory B] {a b c : B}
    (h : AreEquivalentObjects a b) (h' : AreEquivalentObjects b c) : AreEquivalentObjects a c := by
  obtain ⟨f, g, ⟨i⟩, ⟨j⟩⟩ := h
  obtain ⟨f', g', ⟨i'⟩, ⟨j'⟩⟩ := h'
  exact ⟨f ≫ f', g' ≫ g,
    ⟨i ≪≫ whiskerLeftIso f ((λ_ g).symm ≪≫ whiskerRightIso i' g ≪≫ α_ _ _ _) ≪≫
      (α_ _ _ _).symm⟩,
    ⟨α_ _ _ _ ≪≫ whiskerLeftIso g' ((α_ _ _ _).symm ≪≫ whiskerRightIso j f' ≪≫ λ_ f') ≪≫ j'⟩⟩

namespace FramedBordism

variable {X Y : FramedPoints} {M N : FramedBordism X Y}

/-- A relabelling over identities at both ends is an isomorphism. -/
theorem Relabelling.nonempty_iso (r : Relabelling (.refl X) (.refl Y) M N) :
    Nonempty (M ≅ N) := by
  have hm : ∀ p : ℝ × Ambient, p ∈ M.curve → ((0 : ℝ), p) ∈ M.toSurface.carrier := fun _ h ↦ h
  obtain ⟨δ, hδ, hr⟩ := r.exists_collar
  refine nonempty_iso_of_isExactDiffeo (φ := fun p ↦ (p.1, r.pos p))
    (ψ := fun p ↦ (p.1, r.posInv p)) ⟨r.isFramedMap, r.isFramedMap_inv,
      fun p hp ↦ congrArg Prod.snd (r.left_inv (hm p hp)),
      fun p hp ↦ congrArg Prod.snd (r.right_inv (show ((0 : ℝ), p) ∈ N.toSurface.carrier from hp)),
      δ, hδ, M.length - δ, fun p hp hpt ↦ Prod.ext rfl ?_⟩
  rcases hpt with h | h
  · exact ((hr _ (hm p hp)).1 h).trans (FramedPoints.Bijection.toFun_refl _)
  · exact ((hr _ (hm p hp)).2 h).trans (FramedPoints.Bijection.toFun_refl _)

/-- A sheet of any length is isomorphic to the identity. -/
theorem nonempty_id_iso_cylinder (X : FramedPoints) (L : ℝ) (hL : 0 ≤ L) :
    Nonempty (FramedBordism.id X ≅ cylinder X L hL) :=
  ⟨FramedTwoCell.shapeIso _ _ rfl⟩

/-- The arcs over a bijection followed by those over its inverse are isomorphic to the
identity. -/
theorem nonempty_id_iso_arcs_comp_arcs (e : X.Bijection Y) :
    Nonempty (FramedBordism.id X ≅ (arcs e).comp (arcs e.symm)) := by
  obtain ⟨i⟩ := nonempty_id_iso_cylinder X (1 + 1) (add_nonneg zero_le_one zero_le_one)
  let s : Relabelling e (FramedPoints.Bijection.refl X) (cylinder X 1 zero_le_one)
      (arcs e.symm) :=
    ((Relabelling.ofPoints e 1 zero_le_one).trans (Relabelling.arcs e.symm)).cast
      (FramedPoints.Bijection.ext fun _ ↦ rfl)
      (FramedPoints.Bijection.ext fun x ↦ e.toEquiv.symm_apply_apply x)
  obtain ⟨j⟩ := ((Relabelling.arcs e).glue s).nonempty_iso
  exact ⟨i ≪≫ eqToIso (cylinder_comp_cylinder X zero_le_one zero_le_one).symm ≪≫ j⟩

end FramedBordism

namespace FramedPoints

/-- Framed points in bijection, bases kept, are equivalent. -/
theorem areEquivalentObjects_of_bijection {X Y : FramedPoints} (e : X.Bijection Y) :
    AreEquivalentObjects X Y := by
  obtain ⟨i⟩ := FramedBordism.nonempty_id_iso_arcs_comp_arcs e
  obtain ⟨j⟩ := FramedBordism.nonempty_id_iso_arcs_comp_arcs e.symm
  rw [show e.symm.symm = e from Bijection.ext fun _ ↦ rfl] at j
  exact ⟨FramedBordism.arcs e, FramedBordism.arcs e.symm, ⟨i⟩, ⟨j.symm⟩⟩

/-- Every framed 0-manifold is equivalent to the disjoint union named by a word. -/
theorem exists_word_areEquivalentObjects (X : FramedPoints) :
    ∃ w : Word Point, AreEquivalentObjects (wordPoints w) X := by
  obtain ⟨B, hB, M, N, ⟨ψ, hψ⟩, ⟨ψ', hψ'⟩⟩ := exists_isStandard_inverse_lines X
  obtain ⟨w, ⟨e⟩⟩ := exists_word_bijection B hB
  obtain ⟨i⟩ := hψ.nonempty_iso
  obtain ⟨j⟩ := hψ'.nonempty_iso
  obtain ⟨i₀⟩ := FramedBordism.nonempty_id_iso_cylinder B 2 zero_le_two
  obtain ⟨j₀⟩ := FramedBordism.nonempty_id_iso_cylinder X 2 zero_le_two
  exact ⟨w, areEquivalentObjects_trans (areEquivalentObjects_of_bijection e)
    ⟨M, N, ⟨i₀ ≪≫ i⟩, ⟨j.symm ≪≫ j₀.symm⟩⟩⟩

end FramedPoints

end CobordismLow
