/-
The mapping cone of the inclusion of a degreewise split extension.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Extension
import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit

/-!
# Cones of split inclusions

If `K` is a degreewise split extension of `B` by `A` and `e : K ≃ L` is a homotopy equivalence,
the mapping cone of `A ⟶ K ⟶ L` is homotopy equivalent to `B`.
-/

open CategoryTheory Limits Pretriangulated

noncomputable section

namespace BarNatan

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts (Mat_ C)]

/-- **The cone of a split inclusion followed by a homotopy equivalence is the quotient**, up to
homotopy. -/
theorem nonempty_homotopyEquiv_mappingCone_incl
    {A B K L : CochainComplex (Mat_ C) ℤ} (s : TwistedSum.Splitting A B K)
    (e : HomotopyEquiv K L) :
    Nonempty (HomotopyEquiv (CochainComplex.mappingCone (s.incl ≫ e.hom)) B) := by
  let S := ShortComplex.mk s.incl s.proj (HomologicalComplex.hom_ext _ _ s.incl_proj)
  let σ : ∀ i, (S.map (HomologicalComplex.eval _ _ i)).Splitting := fun i =>
    { r := s.ret i
      s := s.sec i
      f_r := s.incl_ret i
      s_g := s.sec_proj i
      id := s.total i }
  have h₂ : CochainComplex.trianglehOfDegreewiseSplit S σ ∈
      distTriang (HomotopyCategory (Mat_ C) (ComplexShape.up ℤ)) :=
    (HomotopyCategory.distinguished_iff_iso_trianglehOfDegreewiseSplit _).2
      ⟨S, σ, ⟨Iso.refl _⟩⟩
  let i := isoTriangleOfIso₁₂ _ _
    (HomotopyCategory.mappingCone_triangleh_distinguished (s.incl ≫ e.hom)) h₂ (Iso.refl _)
    (HomotopyCategory.isoOfHomotopyEquiv e.symm) (by
      change (HomotopyCategory.quotient (Mat_ C) _).map (s.incl ≫ e.hom) ≫
        (HomotopyCategory.quotient _ _).map e.inv =
          𝟙 _ ≫ (HomotopyCategory.quotient _ _).map s.incl
      rw [← Functor.map_comp, Category.id_comp]
      exact HomotopyCategory.eq_of_homotopy _ _ ((Homotopy.ofEq (Category.assoc _ _ _)).trans
        ((e.homotopyHomInvId.compLeft s.incl).trans (Homotopy.ofEq (Category.comp_id _)))))
  exact ⟨HomotopyCategory.homotopyEquivOfIso (Triangle.π₃.mapIso i)⟩

end BarNatan

end
