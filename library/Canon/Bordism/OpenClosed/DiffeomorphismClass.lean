/-
The morphisms of the open-closed cobordism category attached to diffeomorphisms.
-/
import Canon.Bordism.OpenClosed.Category
import Canon.Bordism.OpenClosed.Relabel
import Canon.Lemmas.OpenClosedBordism.DisjointUnion

/-!
# The morphism of a diffeomorphism

An orientation-preserving diffeomorphism of compact oriented one-manifolds gives an isomorphism
in the open-closed cobordism category, by the cylinder read through it.

## Main definitions

* `OpenClosedBordism.Hom.ofDiffeo f hf`: the class of `OpenClosedBordism.ofDiffeo f hf`.
* `CompactOrientedCurve.isoOfDiffeo f hf`: the isomorphism it gives.

## Main results

* `OpenClosedBordism.Hom.mk_comp_ofDiffeo`, `OpenClosedBordism.Hom.ofDiffeo_comp_mk`: composing
  with it relabels an end.
-/

open scoped Manifold ContDiff
open CategoryTheory Manifold

noncomputable section

namespace OpenClosedBordism

variable {X X' Y Y' Z : CompactOrientedCurve}

namespace Hom

/-- The class of the cobordism attached to an orientation-preserving diffeomorphism. -/
def ofDiffeo (f : X.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Y.carrier)
    (hf : X.orientation.Preserves Y.orientation f) : Hom X Y :=
  mk (OpenClosedBordism.ofDiffeo f hf)

/-- Composing with the class of a diffeomorphism of the target relabels the outgoing end. -/
theorem mk_comp_ofDiffeo (W : OpenClosedBordism X Y)
    (g : Y.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Y'.carrier) (hg : Y.orientation.Preserves Y'.orientation g) :
    (mk W).comp (ofDiffeo g hg) = mk (W.relabelOut g hg) := by
  obtain ⟨j₁, j₂, h, hin, hout⟩ := exists_isGluing_self_cylinder W
  exact mk_comp_mk (W₂ := OpenClosedBordism.ofDiffeo g hg) (V := W.relabelOut g hg)
    (j₁ := j₁) (j₂ := j₂) ⟨h, hin, fun y => hout (g.symm y)⟩

/-- Composing the class of a diffeomorphism onto the source with a class relabels the incoming
end. -/
theorem ofDiffeo_comp_mk (W : OpenClosedBordism X Y)
    (f : X'.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ X.carrier) (hf : X'.orientation.Preserves X.orientation f) :
    (ofDiffeo f hf).comp (mk W) = mk (W.relabelIn f hf) := by
  obtain ⟨j₁, j₂, h, hin, hout⟩ := exists_isGluing_cylinder_self W
  rw [ofDiffeo, mk_eq_mk_iff.2 (relabelIn_cylinder_equiv f hf)]
  exact mk_comp_mk (W₁ := (cylinder X).relabelIn f hf) (V := W.relabelIn f hf)
    (j₁ := j₁) (j₂ := j₂) ⟨h, fun x => hin (f x), hout⟩

/-- The classes of two diffeomorphisms with the same values are equal. -/
theorem ofDiffeo_congr {f g : X.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Y.carrier}
    (hf : X.orientation.Preserves Y.orientation f) (hg : X.orientation.Preserves Y.orientation g)
    (h : ∀ x, f x = g x) : ofDiffeo f hf = ofDiffeo g hg := by
  obtain rfl : f = g := Diffeomorph.ext h
  rfl

/-- The class of the identity diffeomorphism is the identity. -/
theorem ofDiffeo_refl (X : CompactOrientedCurve) :
    ofDiffeo (Diffeomorph.refl (𝓡∂ 1) X.carrier ∞)
      (Manifold.Orientation.preserves_diffeomorph_refl X.orientation) = id X :=
  mk_eq_mk_iff.2 ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.preserves_diffeomorph_refl _,
    fun _ => rfl, fun _ => rfl⟩

/-- The classes of two composable diffeomorphisms compose to that of the composite. -/
theorem ofDiffeo_comp_ofDiffeo (f : X.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Y.carrier)
    (hf : X.orientation.Preserves Y.orientation f) (g : Y.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Z.carrier)
    (hg : Y.orientation.Preserves Z.orientation g) :
    (ofDiffeo f hf).comp (ofDiffeo g hg) = ofDiffeo (f.trans g) (hf.diffeomorph_trans hg) :=
  mk_comp_ofDiffeo (OpenClosedBordism.ofDiffeo f hf) g hg

/-- The class of a diffeomorphism followed by that of its inverse is the identity. -/
theorem ofDiffeo_comp_ofDiffeo_symm (f : X.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Y.carrier)
    (hf : X.orientation.Preserves Y.orientation f)
    (hf' : Y.orientation.Preserves X.orientation f.symm) :
    (ofDiffeo f hf).comp (ofDiffeo f.symm hf') = id X := by
  rw [ofDiffeo_comp_ofDiffeo, ← ofDiffeo_refl]
  exact ofDiffeo_congr _ _ f.symm_apply_apply

/-- A square of two classes and two diffeomorphisms commutes when the relabelled cobordisms are
equivalent. -/
theorem mk_comp_ofDiffeo_eq {W : OpenClosedBordism X Y} {W' : OpenClosedBordism X' Y'}
    {f : X.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ X'.carrier} {hf : X.orientation.Preserves X'.orientation f}
    {g : Y.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Y'.carrier} {hg : Y.orientation.Preserves Y'.orientation g}
    (h : (W.relabelOut g hg).Equiv (W'.relabelIn f hf)) :
    (mk W).comp (ofDiffeo g hg) = (ofDiffeo f hf).comp (mk W') := by
  rw [mk_comp_ofDiffeo, ofDiffeo_comp_mk]
  exact mk_eq_mk_iff.2 h

end Hom

end OpenClosedBordism

/-- The isomorphism of the open-closed cobordism category attached to an orientation-preserving
diffeomorphism. -/
def CompactOrientedCurve.isoOfDiffeo {X Y : CompactOrientedCurve}
    (f : X.carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Y.carrier) (hf : X.orientation.Preserves Y.orientation f) :
    X ≅ Y where
  hom := OpenClosedBordism.Hom.ofDiffeo f hf
  inv := OpenClosedBordism.Hom.ofDiffeo f.symm hf.diffeomorph_symm
  hom_inv_id := OpenClosedBordism.Hom.ofDiffeo_comp_ofDiffeo_symm f hf hf.diffeomorph_symm
  inv_hom_id := OpenClosedBordism.Hom.ofDiffeo_comp_ofDiffeo_symm f.symm hf.diffeomorph_symm hf
