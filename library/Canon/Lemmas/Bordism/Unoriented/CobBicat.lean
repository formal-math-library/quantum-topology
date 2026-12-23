/-
The horizontal composition of classes of bordisms between bordisms, for the gluing of bordisms.
-/
import Canon.Lemmas.Bordism.Unoriented.TwoClassTriangle
import Mathlib.CategoryTheory.Bicategory.Basic

/-!
# Horizontal composition for the gluing of bordisms

Bordisms compose by the gluing `Unoriented.BordismB.glue`, and classes of bordisms between
bordisms compose horizontally over it.  These are the laws from which the bordism bicategory
`Unoriented.CobBicat` is built.

## Main definitions

* `Unoriented.BordismB.TwoBordism.Class.hglue f g`: the horizontal composite of two classes, for
  the gluings of the sources and of the targets.

## Main results

The laws of a bicategory are: the unit laws and associativity of the vertical composition
(`Class.id_vcomp`, `Class.vcomp_id`, `Class.vcomp_assoc`), the interchange law
(`Class.hglue_vcomp`), naturality of the associator (`Class.hglue_hglue_vcomp_assoc`) and of the
unitors (`Class.hcomp_id_vcomp_leftUnitDiffeo`, `Class.hcomp_id_vcomp_rightUnitDiffeo`), the
pentagon (`pentagon_assocDiffeo`) and the triangle (`Class.triangle`).
-/

open scoped Manifold ContDiff
open CategoryTheory Set

namespace Unoriented

noncomputable section

open Unoriented.BordismB Unoriented.BordismB.TwoBordism

namespace BordismB.TwoBordism.Class

variable {m : ℕ} {M N P Q : ClosedManifold m}

/-- The horizontal composite of two classes of bordisms between bordisms, for the gluings of the
sources and of the targets. -/
def hglue {S T : BordismB M N} {S' T' : BordismB N P} (f : Class S T) (g : Class S' T') :
    Class (glue S S') (glue T T') :=
  hcomp (show IsGluing S S' _ _ _ from isGluing_glueL_glueR ..)
    (show IsGluing T T' _ _ _ from isGluing_glueL_glueR ..) f g

theorem hglue_id_id (S : BordismB M N) (S' : BordismB N P) :
    hglue (Class.id S) (Class.id S') = Class.id (glue S S') :=
  hcomp_id_id _

theorem hglue_vcomp {S T U : BordismB M N} {S' T' U' : BordismB N P} (f : Class S T)
    (g : Class T U) (f' : Class S' T') (g' : Class T' U') :
    hglue (vcomp f g) (vcomp f' g') = vcomp (hglue f f') (hglue g g') :=
  hcomp_vcomp _ _ _ f g f' g'

/-- A horizontal composite is the composite of the two whiskerings, in either order. -/
theorem hglue_eq_vcomp {S T : BordismB M N} {S' T' : BordismB N P} (f : Class S T)
    (g : Class S' T') :
    hglue f g = vcomp (hglue f (Class.id S')) (hglue (Class.id T) g) := by
  rw [← hglue_vcomp, vcomp_id, id_vcomp]

theorem hglue_eq_vcomp' {S T : BordismB M N} {S' T' : BordismB N P} (f : Class S T)
    (g : Class S' T') :
    hglue f g = vcomp (hglue (Class.id S) g) (hglue f (Class.id T')) := by
  rw [← hglue_vcomp, vcomp_id, id_vcomp]

theorem hglue_ofDiffeo {S T : BordismB M N} {S' T' : BordismB N P} (φ : CollarDiffeo S T)
    (φ' : CollarDiffeo S' T') : hglue (ofDiffeo φ) (ofDiffeo φ') = ofDiffeo (glueDiffeo φ φ') :=
  hcomp_ofDiffeo_glue φ φ'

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

/-- Whiskering on the left by a bordism preserves vertical composition. -/
theorem hglue_id_vcomp (f : BordismB M N) {g h i : BordismB N P} (η : Class g h)
    (θ : Class h i) :
    hglue (Class.id f) (vcomp η θ) = vcomp (hglue (Class.id f) η) (hglue (Class.id f) θ) := by
  rw [← hglue_vcomp, vcomp_id]

/-- Whiskering on the right by a bordism preserves vertical composition. -/
theorem hglue_vcomp_id {f g h : BordismB M N} (η : Class f g) (θ : Class g h)
    (i : BordismB N P) :
    hglue (vcomp η θ) (Class.id i) = vcomp (hglue η (Class.id i)) (hglue θ (Class.id i)) := by
  rw [← hglue_vcomp, vcomp_id]

/-- Whiskering on the left by a glued bordism is whiskering twice, up to the associativity
isomorphisms. -/
theorem hglue_id_glue (f : BordismB M N) (g : BordismB N P) {h h' : BordismB P Q}
    (η : Class h h') :
    hglue (Class.id (glue f g)) η = vcomp (ofDiffeo (assocDiffeo f g h))
      (vcomp (hglue (Class.id f) (hglue (Class.id g) η)) (ofDiffeo (assocDiffeo f g h').symm)) := by
  have e := hglue_hglue_vcomp_assoc (Class.id f) (Class.id g) η
  rw [hglue_id_id] at e
  exact eq_vcomp_vcomp_ofDiffeo_symm e

/-- Whiskering on the right by a glued bordism is whiskering twice, up to the associativity
isomorphisms. -/
theorem hglue_glue_id {f f' : BordismB M N} (η : Class f f') (g : BordismB N P)
    (h : BordismB P Q) :
    hglue η (Class.id (glue g h)) = vcomp (ofDiffeo (assocDiffeo f g h).symm)
      (vcomp (hglue (hglue η (Class.id g)) (Class.id h)) (ofDiffeo (assocDiffeo f' g h))) := by
  have e := hglue_hglue_vcomp_assoc η (Class.id g) (Class.id h)
  rw [hglue_id_id] at e
  exact eq_ofDiffeo_symm_vcomp_vcomp e

/-- Whiskering on the two sides commutes, up to the associativity isomorphisms. -/
theorem hglue_hglue_id_id (f : BordismB M N) {g g' : BordismB N P} (η : Class g g')
    (h : BordismB P Q) :
    hglue (hglue (Class.id f) η) (Class.id h) = vcomp (ofDiffeo (assocDiffeo f g h))
      (vcomp (hglue (Class.id f) (hglue η (Class.id h))) (ofDiffeo (assocDiffeo f g' h).symm)) :=
  eq_vcomp_vcomp_ofDiffeo_symm (hglue_hglue_vcomp_assoc (Class.id f) η (Class.id h))

/-- The two whiskerings of a pair of classes commute. -/
theorem hglue_exchange {f g : BordismB M N} {h i : BordismB N P} (η : Class f g)
    (θ : Class h i) :
    vcomp (hglue (Class.id f) θ) (hglue η (Class.id i)) =
      vcomp (hglue η (Class.id h)) (hglue (Class.id g) θ) :=
  (hglue_eq_vcomp' η θ).symm.trans (hglue_eq_vcomp η θ)

/-- The pentagon of the classes of the associativity isomorphisms. -/
theorem pentagon_hglue {R : ClosedManifold m} (f : BordismB M N) (g : BordismB N P)
    (h : BordismB P Q) (i : BordismB Q R) :
    vcomp (hglue (ofDiffeo (assocDiffeo f g h)) (Class.id i))
        (vcomp (ofDiffeo (assocDiffeo f (glue g h) i))
          (hglue (Class.id f) (ofDiffeo (assocDiffeo g h i)))) =
      vcomp (ofDiffeo (assocDiffeo (glue f g) h i)) (ofDiffeo (assocDiffeo f g (glue h i))) := by
  rw [← ofDiffeo_refl, ← ofDiffeo_refl, hglue_ofDiffeo, hglue_ofDiffeo, vcomp_ofDiffeo,
    vcomp_ofDiffeo, vcomp_ofDiffeo, pentagon_assocDiffeo]

end BordismB.TwoBordism.Class

end

end Unoriented
