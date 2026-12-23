/-
Forgetting the orientations, as a strict homomorphism of bordism bicategories.
-/
import Canon.Bordism.CobBicat
import Canon.Bordism.Unoriented.CobBicat
import Canon.Lemmas.Bordism.Oriented.TwoClassForget
import Canon.Lemmas.Bordism.TwoGluingSegments
import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor

/-!
# Forgetting the orientations of the bordism bicategory

The oriented and the unoriented bordism bicategory are constructed alike.  Forgetting the
orientations of manifolds, of bordisms and of classes of bordisms between bordisms is a strict
homomorphism from the one to the other: it carries gluings to gluings, cylinders to cylinders and
the constraints to the constraints.

## Main definitions

* `BordismB.TwoBordism.Class.forget c`: the class of bordisms between bordisms under a class of
  oriented ones.
* `Oriented.CobBicat.forget m`: the strict homomorphism.

## Main results

* `BordismB.TwoBordism.Class.forget_vcomp`, `BordismB.TwoBordism.Class.forget_hglue`: the two
  compositions are kept.
-/

open CategoryTheory Bicategory

noncomputable section

namespace BordismB

variable {m : ℕ} {M N P : ClosedOrientedManifold m}

/-- The bordism under a gluing of oriented bordisms is the gluing of the bordisms under them. -/
theorem forget_glue (W₁ : BordismB M N) (W₂ : BordismB N P) :
    (glue W₁ W₂).forget = Unoriented.BordismB.glue W₁.forget W₂.forget :=
  rfl

namespace TwoBordism.Class

variable {S T U : BordismB M N}

/-- The class of bordisms between bordisms under a class of oriented ones. -/
def forget (c : Class S T) : Unoriented.BordismB.TwoBordism.Class S.forget T.forget :=
  Quotient.lift (s := setoid S T) (fun V => Unoriented.BordismB.TwoBordism.Class.mk V.forget)
    (fun _ _ h => Unoriented.BordismB.TwoBordism.Class.mk_eq_mk_iff.2 (Equiv.forget h)) c

/-- The class of an oriented bordism between bordisms goes to the class of the one under it. -/
theorem forget_mk (V : TwoBordism S T) :
    (mk V).forget = Unoriented.BordismB.TwoBordism.Class.mk V.forget :=
  rfl

/-- The class of the cylinder goes to the class of the cylinder. -/
theorem forget_id (S : BordismB M N) :
    (Class.id S).forget = Unoriented.BordismB.TwoBordism.Class.id S.forget :=
  rfl

/-- The class of a mapping cylinder goes to the class of the mapping cylinder. -/
theorem forget_ofDiffeo (p : CollarDiffeo S T) :
    (ofDiffeo p).forget = Unoriented.BordismB.TwoBordism.Class.ofDiffeo p.forget :=
  rfl

/-- Forgetting the orientations commutes with the vertical composition. -/
theorem forget_vcomp (f : Class S T) (g : Class T U) :
    (vcomp f g).forget = Unoriented.BordismB.TwoBordism.Class.vcomp f.forget g.forget := by
  obtain ⟨W₁, W₂, X, j₁, j₂, hf, hg, hX, h⟩ := isVComp_vcomp f g
  obtain ⟨k₁, k₂, hk⟩ := h.exists_isVGluing_forget
  rw [← hX, ← hf, ← hg]
  exact Unoriented.BordismB.TwoBordism.Class.IsVComp.eq_vcomp ⟨_, _, _, _, _, rfl, rfl, rfl, hk⟩

/-- Forgetting the orientations commutes with the horizontal composition. -/
theorem forget_hglue {S T : BordismB M N} {S' T' : BordismB N P} (f : Class S T)
    (g : Class S' T') :
    (hglue f g).forget = Unoriented.BordismB.TwoBordism.Class.hglue f.forget g.forget := by
  obtain ⟨W, W', X, j, j', hf, hg, hX, hA, hB, ⟨c1, c2, c3, c4, c5, c6, -⟩, hin, hout,
    ⟨ε₁, hε₁, hs⟩, ε₂, hε₂, ht⟩ := isHComp_hglue f g
  rw [← hX, ← hf, ← hg]
  exact Unoriented.BordismB.TwoBordism.Class.IsHComp.eq_hcomp
    ⟨W.forget, W'.forget, X.forget, j, j', rfl, rfl, rfl, ⟨hA.forget, hB.forget⟩, c1, c2, c3,
      fun a ha => (c4 a ha).1, fun b hb => (c5 b hb).1, c6,
      ⟨min ε₁ ε₂, lt_min hε₁ hε₂,
        fun p hp => (hs p.1 (lt_of_lt_of_le hp (min_le_left _ _))).1 p.2,
        fun p hp => (hs p.1 (lt_of_lt_of_le hp (min_le_left _ _))).2 p.2,
        fun p hp => (ht p.1 (lt_of_lt_of_le hp (min_le_right _ _))).1 p.2,
        fun p hp => (ht p.1 (lt_of_lt_of_le hp (min_le_right _ _))).2 p.2⟩, hin, hout⟩ _ _

end TwoBordism.Class

end BordismB

namespace Oriented.CobBicat

open BordismB BordismB.TwoBordism

variable {m : ℕ} {W X Y Z : CobBicat m}

/-- The closed manifold under an object of the oriented bordism bicategory. -/
abbrev forgetObj (X : CobBicat m) : Unoriented.CobBicat m :=
  X.as.forget

/-- The bordism under a 1-morphism of the oriented bordism bicategory. -/
abbrev forgetHom (f : X ⟶ Y) : forgetObj X ⟶ forgetObj Y :=
  BordismB.forget (M := X.as) (N := Y.as) f

/-- The class under a 2-morphism of the oriented bordism bicategory. -/
abbrev forgetHom₂ {f g : X ⟶ Y} (η : f ⟶ g) : forgetHom f ⟶ forgetHom g :=
  Class.forget η

/-- Forgetting the orientations keeps the associator. -/
theorem forgetHom₂_associator (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    forgetHom₂ (α_ f g h).hom = (α_ (forgetHom f) (forgetHom g) (forgetHom h)).hom :=
  congrArg Unoriented.BordismB.TwoBordism.Class.ofDiffeo
    (Unoriented.BordismB.IsReassociation.eq (W₁ := forgetHom f) (W₂ := forgetHom g)
      (W₃ := forgetHom h)
      (p := (assocDiffeo (M := W.as) (N := X.as) (P := Y.as) (Q := Z.as) f g h).forget)
      ⟨assocDiffeo_left _ _ _, assocDiffeo_middle _ _ _, assocDiffeo_right _ _ _⟩
      (Unoriented.BordismB.isReassociation_reassociation _ _ _))

/-- Forgetting the orientations keeps the left unitor. -/
theorem forgetHom₂_leftUnitor (f : X ⟶ Y) :
    forgetHom₂ (λ_ f).hom = (λ_ (forgetHom f)).hom := by
  obtain ⟨σ, β, h₁, h₂, h₃⟩ := exists_leftUnitDiffeo_form (M := X.as) (N := Y.as) f one_pos
  exact Unoriented.BordismB.IsSqueezeIn.ofDiffeo_eq (W := forgetHom f)
    (p := (leftUnitDiffeo (M := X.as) (N := Y.as) f 1 one_pos).forget)
    ⟨σ, β, 1, fun s x => h₁ (s, x), h₂, h₃⟩ (Unoriented.BordismB.isSqueezeIn_squeezeIn _)

/-- Forgetting the orientations keeps the right unitor. -/
theorem forgetHom₂_rightUnitor (f : X ⟶ Y) :
    forgetHom₂ (ρ_ f).hom = (ρ_ (forgetHom f)).hom := by
  obtain ⟨σ, β, h₁, h₂, h₃⟩ := exists_rightUnitDiffeo_form (M := X.as) (N := Y.as) f one_pos
  exact Unoriented.BordismB.IsSqueezeOut.ofDiffeo_eq (W := forgetHom f)
    (p := (rightUnitDiffeo (M := X.as) (N := Y.as) f 1 one_pos).forget)
    ⟨σ, β, 1, fun s x => h₁ (s, x), h₂, h₃⟩ (Unoriented.BordismB.isSqueezeOut_squeezeOut _)

/-- **Forgetting the orientations** is a strict homomorphism from the oriented to the unoriented
bordism bicategory. -/
def forget (m : ℕ) : StrictPseudofunctor (CobBicat m) (Unoriented.CobBicat m) :=
  StrictPseudofunctor.mk'
    { obj := forgetObj
      map := forgetHom
      map₂ := forgetHom₂
      map₂_id := fun f => Class.forget_id f
      map₂_comp := fun η θ => Class.forget_vcomp η θ
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl
      map₂_whisker_left := fun f _ _ η => (Class.forget_hglue (Class.id f) η).trans
        ((Category.id_comp _).trans (Category.comp_id (forgetHom f ◁ forgetHom₂ η))).symm
      map₂_whisker_right := fun η h => (Class.forget_hglue η (Class.id h)).trans
        ((Category.id_comp _).trans (Category.comp_id (forgetHom₂ η ▷ forgetHom h))).symm
      map₂_left_unitor := fun f => (forgetHom₂_leftUnitor f).trans (Category.id_comp _).symm
      map₂_right_unitor := fun f => (forgetHom₂_rightUnitor f).trans (Category.id_comp _).symm
      map₂_associator := fun f g h => (forgetHom₂_associator f g h).trans
        ((Category.id_comp _).trans (Category.comp_id _)).symm }

end Oriented.CobBicat

end
