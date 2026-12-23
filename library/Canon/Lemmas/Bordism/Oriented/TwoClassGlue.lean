/-
The horizontal composite of classes of oriented bordisms between bordisms, for the gluings of
the sources and of the targets.
-/
import Canon.Lemmas.Bordism.Oriented.TwoClassAssoc

/-!
# The horizontal composition over the gluing of oriented bordisms

The horizontal composite of two classes of oriented bordisms between bordisms is taken for
presentations of the composite of the sources and of the composite of the targets as gluings
(`BordismB.TwoBordism.Class.hcomp`).  Here the presentations are the gluings `BordismB.glue`,
which gives an operation on classes with the laws of the horizontal composition of a
bicategory.

## Main definitions

* `BordismB.TwoBordism.Class.hglue f g`: the horizontal composite of two classes, from the
  gluing of the sources to the gluing of the targets.

## Main results

* `Class.hglue_id_id`, `Class.hglue_vcomp`: the horizontal composition preserves identities and
  satisfies the interchange law.
* `Class.hglue_ofDiffeo`: the horizontal composite of the classes of two mapping cylinders is
  the class of the mapping cylinder of the glued isomorphism.
* `Class.hglue_hglue_vcomp_assoc`: naturality of the associator.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

namespace TwoBordism.Class

variable {m : ℕ} {M N P Q : ClosedOrientedManifold m}

/-- The horizontal composite of two classes of bordisms between bordisms, for the gluings of the
sources and of the targets. -/
def hglue {S T : BordismB M N} {S' T' : BordismB N P} (f : Class S T) (g : Class S' T') :
    Class (glue S S') (glue T T') :=
  hcomp (isGluing_glueL_glueR S S') (isGluing_glueL_glueR T T') f g

/-- The horizontal composite is the horizontal composite of the relation `Class.IsHComp`, for
the inclusions of the pieces in the gluings. -/
theorem isHComp_hglue {S T : BordismB M N} {S' T' : BordismB N P} (f : Class S T)
    (g : Class S' T') :
    IsHComp (glueL S S') (glueR S S') (glueL T T') (glueR T T') f g (hglue f g) :=
  isHComp_hcomp _ _ f g

/-- The horizontal composite of two identity classes is the identity class of the gluing. -/
theorem hglue_id_id (S : BordismB M N) (S' : BordismB N P) :
    hglue (Class.id S) (Class.id S') = Class.id (glue S S') :=
  hcomp_id_id _

/-- Interchange: the horizontal composite of two vertical composites is the vertical composite of
the two horizontal composites. -/
theorem hglue_vcomp {S T U : BordismB M N} {S' T' U' : BordismB N P} (f : Class S T)
    (g : Class T U) (f' : Class S' T') (g' : Class T' U') :
    hglue (vcomp f g) (vcomp f' g') = vcomp (hglue f f') (hglue g g') :=
  hcomp_vcomp _ _ _ f g f' g'

/-- A horizontal composite is the composite of the two whiskerings, in either order. -/
theorem hglue_eq_vcomp {S T : BordismB M N} {S' T' : BordismB N P} (f : Class S T)
    (g : Class S' T') :
    hglue f g = vcomp (hglue f (Class.id S')) (hglue (Class.id T) g) := by
  rw [← hglue_vcomp, vcomp_id, id_vcomp]

/-- A horizontal composite is the composite of the two whiskerings in the other order: the
whiskering of `g` first, then that of `f`. -/
theorem hglue_eq_vcomp' {S T : BordismB M N} {S' T' : BordismB N P} (f : Class S T)
    (g : Class S' T') :
    hglue f g = vcomp (hglue (Class.id S) g) (hglue f (Class.id T')) := by
  rw [← hglue_vcomp, vcomp_id, id_vcomp]

/-- The horizontal composite of the classes of two isomorphisms of bordisms is the class of the
isomorphism of the gluings that they induce. -/
theorem hglue_ofDiffeo {S T : BordismB M N} {S' T' : BordismB N P} (φ : CollarDiffeo S T)
    (φ' : CollarDiffeo S' T') : hglue (ofDiffeo φ) (ofDiffeo φ') = ofDiffeo (glueDiffeo φ φ') :=
  hcomp_ofDiffeo_glue φ φ'

/-- The associativity isomorphisms of the gluing are natural in the three classes of bordisms
between bordisms. -/
theorem hglue_hglue_vcomp_assoc {S₁ T₁ : BordismB M N} {S₂ T₂ : BordismB N P}
    {S₃ T₃ : BordismB P Q} (f : Class S₁ T₁) (g : Class S₂ T₂) (h : Class S₃ T₃) :
    vcomp (hglue (hglue f g) h) (ofDiffeo (assocDiffeo T₁ T₂ T₃)) =
      vcomp (ofDiffeo (assocDiffeo S₁ S₂ S₃)) (hglue f (hglue g h)) :=
  hcomp_hcomp_vcomp_assoc f g h

/-- If `x` followed by the class of an isomorphism `q` is the class of an isomorphism `p`
followed by `y`, then `x` is `p`, then `y`, then the inverse of `q`. -/
theorem eq_vcomp_vcomp_ofDiffeo_symm {S T S' T' : BordismB M N} {x : Class S T}
    {y : Class S' T'} {p : CollarDiffeo S S'} {q : CollarDiffeo T T'}
    (h : vcomp x (ofDiffeo q) = vcomp (ofDiffeo p) y) :
    x = vcomp (ofDiffeo p) (vcomp y (ofDiffeo q.symm)) := by
  rw [← vcomp_assoc, ← h, vcomp_assoc, vcomp_ofDiffeo_symm, vcomp_id]

/-- If `x` followed by the class of an isomorphism `q` is the class of an isomorphism `p`
followed by `y`, then `y` is the inverse of `p`, then `x`, then `q`. -/
theorem eq_ofDiffeo_symm_vcomp_vcomp {S T S' T' : BordismB M N} {x : Class S T}
    {y : Class S' T'} {p : CollarDiffeo S S'} {q : CollarDiffeo T T'}
    (h : vcomp x (ofDiffeo q) = vcomp (ofDiffeo p) y) :
    y = vcomp (ofDiffeo p.symm) (vcomp x (ofDiffeo q)) := by
  rw [h, ← vcomp_assoc, vcomp_ofDiffeo_symm', id_vcomp]

end TwoBordism.Class

end BordismB
