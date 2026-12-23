/-
The monoidal structure of the open-closed cobordism category: disjoint union.
-/
import Canon.Bordism.OpenClosed.DiffeomorphismClass
import Canon.Lemmas.OpenClosedBordism.TensorLaws
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Disjoint union as a monoidal structure

The open-closed cobordism category is monoidal under disjoint union, with the empty
one-manifold as unit; the structure isomorphisms are those of the canonical diffeomorphisms.

## Main definitions

* `OpenClosedBordism.Hom.tensor f g`: the disjoint union of two classes.
* `CompactOrientedCurve.monoidalCategory`: the monoidal structure.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory CompactOrientedCurve

noncomputable section

namespace OpenClosedBordism

variable {X Y Z X' Y' Z' X'' Y'' : CompactOrientedCurve}

/-- Disjoint union respects equivalence in both cobordisms. -/
theorem equiv_sum_sum ⦃W V : OpenClosedBordism X Y⦄ (h : W.Equiv V)
    ⦃W' V' : OpenClosedBordism X' Y'⦄ (h' : W'.Equiv V') : (W.sum W').Equiv (V.sum V') :=
  Equiv.sum h h'

namespace Hom

/-- The disjoint union of two classes: the class of the disjoint union of representatives. -/
def tensor (f : Hom X Y) (g : Hom X' Y') : Hom (X.sum X') (Y.sum Y') :=
  Quotient.map₂ OpenClosedBordism.sum (fun _ _ h _ _ h' => Equiv.sum h h') f g

/-- The disjoint union of the classes of two cobordisms is the class of their disjoint union. -/
theorem mk_tensor_mk (W : OpenClosedBordism X Y) (W' : OpenClosedBordism X' Y') :
    (mk W).tensor (mk W') = mk (W.sum W') :=
  rfl

/-- A composite of disjoint unions is the disjoint union of the composites. -/
theorem tensor_comp_tensor (f : Hom X Y) (g : Hom Y Z) (f' : Hom X' Y') (g' : Hom Y' Z') :
    (f.tensor f').comp (g.tensor g') = (f.comp g).tensor (f'.comp g') := by
  obtain ⟨W₁, rfl⟩ := f.exists_rep
  obtain ⟨W₂, rfl⟩ := g.exists_rep
  obtain ⟨W₁', rfl⟩ := f'.exists_rep
  obtain ⟨W₂', rfl⟩ := g'.exists_rep
  rw [mk_comp_mk (isGluing_glue W₁ W₂), mk_comp_mk (isGluing_glue W₁' W₂'), mk_tensor_mk,
    mk_tensor_mk, mk_tensor_mk]
  exact mk_comp_mk ((isGluing_glue W₁ W₂).sum (isGluing_glue W₁' W₂'))

/-- The disjoint union of two identities is the identity. -/
theorem id_tensor_id (X X' : CompactOrientedCurve) :
    (Hom.id X).tensor (Hom.id X') = Hom.id (X.sum X') :=
  mk_eq_mk_iff.2 (cylinder_sum_equiv X X')

/-- The disjoint union of the classes of two diffeomorphisms is the class of their disjoint
union. -/
theorem ofDiffeo_tensor_ofDiffeo (f : X.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Y.carrier)
    (hf : X.orientation.Preserves Y.orientation f) (g : X'.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Y'.carrier)
    (hg : X'.orientation.Preserves Y'.orientation g) :
    (ofDiffeo f hf).tensor (ofDiffeo g hg) =
      ofDiffeo (sumCongr f g) (preserves_sumCongr hf hg) :=
  mk_eq_mk_iff.2 (ofDiffeo_sum_equiv f hf g hg)

/-- Naturality of the associativity isomorphism. -/
theorem tensor_comp_associator (f : Hom X Y) (g : Hom X' Y') (h : Hom X'' Y'') :
    ((f.tensor g).tensor h).comp (ofDiffeo (sumAssoc Y Y' Y'') (preserves_sumAssoc Y Y' Y'')) =
      (ofDiffeo (sumAssoc X X' X'') (preserves_sumAssoc X X' X'')).comp
        (f.tensor (g.tensor h)) := by
  obtain ⟨W, rfl⟩ := f.exists_rep
  obtain ⟨W', rfl⟩ := g.exists_rep
  obtain ⟨W'', rfl⟩ := h.exists_rep
  exact mk_comp_ofDiffeo_eq (sum_assoc_equiv W W' W'')

/-- Naturality of the symmetry isomorphism. -/
theorem tensor_comp_braiding (f : Hom X Y) (g : Hom X' Y') :
    (f.tensor g).comp (ofDiffeo (sumComm Y Y') (preserves_sumComm Y Y')) =
      (ofDiffeo (sumComm X X') (preserves_sumComm X X')).comp (g.tensor f) := by
  obtain ⟨W, rfl⟩ := f.exists_rep
  obtain ⟨W', rfl⟩ := g.exists_rep
  exact mk_comp_ofDiffeo_eq (sum_comm_equiv W W')

/-- Naturality of the right unit isomorphism. -/
theorem tensor_comp_rightUnitor (f : Hom X Y) :
    (f.tensor (Hom.id CompactOrientedCurve.empty)).comp
        (ofDiffeo (sumEmpty Y) (preserves_sumEmpty Y)) =
      (ofDiffeo (sumEmpty X) (preserves_sumEmpty X)).comp f := by
  obtain ⟨W, rfl⟩ := f.exists_rep
  exact mk_comp_ofDiffeo_eq (sum_empty_equiv W (cylinder CompactOrientedCurve.empty))

/-- Naturality of the left unit isomorphism. -/
theorem tensor_comp_leftUnitor (f : Hom X Y) :
    ((Hom.id CompactOrientedCurve.empty).tensor f).comp
        (ofDiffeo (emptySum Y) (preserves_emptySum Y)) =
      (ofDiffeo (emptySum X) (preserves_emptySum X)).comp f := by
  obtain ⟨W, rfl⟩ := f.exists_rep
  exact mk_comp_ofDiffeo_eq (empty_sum_equiv W (cylinder CompactOrientedCurve.empty))

/-- The pentagon identity. -/
theorem pentagon (W X Y Z : CompactOrientedCurve) :
    ((ofDiffeo (sumAssoc W X Y) (preserves_sumAssoc W X Y)).tensor (Hom.id Z)).comp
        ((ofDiffeo (sumAssoc W (X.sum Y) Z) (preserves_sumAssoc W (X.sum Y) Z)).comp
          ((Hom.id W).tensor (ofDiffeo (sumAssoc X Y Z) (preserves_sumAssoc X Y Z)))) =
      (ofDiffeo (sumAssoc (W.sum X) Y Z) (preserves_sumAssoc (W.sum X) Y Z)).comp
        (ofDiffeo (sumAssoc W X (Y.sum Z)) (preserves_sumAssoc W X (Y.sum Z))) := by
  rw [← ofDiffeo_refl Z, ← ofDiffeo_refl W, ofDiffeo_tensor_ofDiffeo, ofDiffeo_tensor_ofDiffeo,
    ofDiffeo_comp_ofDiffeo, ofDiffeo_comp_ofDiffeo, ofDiffeo_comp_ofDiffeo]
  refine ofDiffeo_congr _ _ ?_
  rintro (((w | x) | y) | z) <;> rfl

/-- The triangle identity. -/
theorem triangle (X Y : CompactOrientedCurve) :
    (ofDiffeo (sumAssoc X CompactOrientedCurve.empty Y)
        (preserves_sumAssoc X CompactOrientedCurve.empty Y)).comp
        ((Hom.id X).tensor (ofDiffeo (emptySum Y) (preserves_emptySum Y))) =
      (ofDiffeo (sumEmpty X) (preserves_sumEmpty X)).tensor (Hom.id Y) := by
  rw [← ofDiffeo_refl X, ← ofDiffeo_refl Y, ofDiffeo_tensor_ofDiffeo, ofDiffeo_tensor_ofDiffeo,
    ofDiffeo_comp_ofDiffeo]
  refine ofDiffeo_congr _ _ ?_
  rintro ((x | e) | y)
  · rfl
  · exact isEmptyElim e
  · rfl

/-- The first hexagon identity. -/
theorem hexagon_forward (X Y Z : CompactOrientedCurve) :
    (ofDiffeo (sumAssoc X Y Z) (preserves_sumAssoc X Y Z)).comp
        ((ofDiffeo (sumComm X (Y.sum Z)) (preserves_sumComm X (Y.sum Z))).comp
          (ofDiffeo (sumAssoc Y Z X) (preserves_sumAssoc Y Z X))) =
      ((ofDiffeo (sumComm X Y) (preserves_sumComm X Y)).tensor (Hom.id Z)).comp
        ((ofDiffeo (sumAssoc Y X Z) (preserves_sumAssoc Y X Z)).comp
          ((Hom.id Y).tensor (ofDiffeo (sumComm X Z) (preserves_sumComm X Z)))) := by
  rw [← ofDiffeo_refl Z, ← ofDiffeo_refl Y, ofDiffeo_tensor_ofDiffeo, ofDiffeo_tensor_ofDiffeo,
    ofDiffeo_comp_ofDiffeo, ofDiffeo_comp_ofDiffeo, ofDiffeo_comp_ofDiffeo,
    ofDiffeo_comp_ofDiffeo]
  refine ofDiffeo_congr _ _ ?_
  rintro ((x | y) | z) <;> rfl

/-- The second hexagon identity. -/
theorem hexagon_reverse (X Y Z : CompactOrientedCurve) :
    (ofDiffeo (sumAssoc X Y Z).symm (preserves_sumAssoc_symm X Y Z)).comp
        ((ofDiffeo (sumComm (X.sum Y) Z) (preserves_sumComm (X.sum Y) Z)).comp
          (ofDiffeo (sumAssoc Z X Y).symm (preserves_sumAssoc_symm Z X Y))) =
      ((Hom.id X).tensor (ofDiffeo (sumComm Y Z) (preserves_sumComm Y Z))).comp
        ((ofDiffeo (sumAssoc X Z Y).symm (preserves_sumAssoc_symm X Z Y)).comp
          ((ofDiffeo (sumComm X Z) (preserves_sumComm X Z)).tensor (Hom.id Y))) := by
  rw [← ofDiffeo_refl X, ← ofDiffeo_refl Y, ofDiffeo_tensor_ofDiffeo, ofDiffeo_tensor_ofDiffeo,
    ofDiffeo_comp_ofDiffeo, ofDiffeo_comp_ofDiffeo, ofDiffeo_comp_ofDiffeo,
    ofDiffeo_comp_ofDiffeo]
  refine ofDiffeo_congr _ _ ?_
  rintro (x | y | z) <;> rfl

end Hom

end OpenClosedBordism

open OpenClosedBordism

namespace CompactOrientedCurve

/-- The monoidal structure of the open-closed cobordism category: the tensor product is disjoint
union of one-manifolds and of cobordisms, and the unit is the empty one-manifold; the structure
isomorphisms are those of the canonical diffeomorphisms.

See more: lauda-pfeiffer-open-closed-strings p.16, moore-segal-dbranes-ktheory-2d-tft p.6
Convention: one boundary label, as in `2Cob^ext`; all one-manifolds rather than the skeleton of sequences, so not strict, and `OpenClosedWord.monoidalCategory` is its strict form on sequences; the symmetry is a separate instance. -/
instance monoidalCategory : MonoidalCategory CompactOrientedCurve where
  tensorObj X Y := X.sum Y
  whiskerLeft X _ _ f := Quotient.map₂ OpenClosedBordism.sum equiv_sum_sum (𝟙 X) f
  whiskerRight f X := Quotient.map₂ OpenClosedBordism.sum equiv_sum_sum f (𝟙 X)
  tensorHom f g := Quotient.map₂ OpenClosedBordism.sum equiv_sum_sum f g
  tensorUnit := empty
  associator X Y Z := isoOfDiffeo (sumAssoc X Y Z) (preserves_sumAssoc X Y Z)
  leftUnitor X := isoOfDiffeo (emptySum X) (preserves_emptySum X)
  rightUnitor X := isoOfDiffeo (sumEmpty X) (preserves_sumEmpty X)
  tensorHom_def f g :=
    ((Hom.tensor_comp_tensor f (Hom.id _) (Hom.id _) g).trans
      (congrArg₂ Hom.tensor (Hom.comp_id f) (Hom.id_comp g))).symm
  id_tensorHom_id := Hom.id_tensor_id
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := Hom.tensor_comp_tensor f₁ g₁ f₂ g₂
  whiskerLeft_id := Hom.id_tensor_id
  id_whiskerRight := Hom.id_tensor_id
  associator_naturality := Hom.tensor_comp_associator
  leftUnitor_naturality := Hom.tensor_comp_leftUnitor
  rightUnitor_naturality := Hom.tensor_comp_rightUnitor
  pentagon := Hom.pentagon
  triangle := Hom.triangle

end CompactOrientedCurve
