/-
The category of surfaces and bordisms with a spin structure and a p₁-structure.
-/
import Canon.Lemmas.Bordism.SpinP1.RelabelOut
import Canon.Lemmas.Supplements.SpinP1.GluingAssoc
import Canon.Lemmas.Supplements.SpinP1.GluingUnit
import Mathlib.CategoryTheory.Iso

/-!
# The category of spin surfaces with `p₁`-structure

The closed oriented surfaces with a spin structure and a `p₁`-structure are the objects of a
category.  A morphism is a class of bordisms with both structures, composition is gluing, and the
identity is the class of the product cylinder.  A diffeomorphism that carries both structures gives
a morphism, the class of its mapping cylinder.

## Main definitions

* `BordismB.SpinP1Surface.category`: the category.
* `BordismB.SpinP1Surface.homMk W`: the morphism that the bordism `W` represents.
* `BordismB.SpinP1Surface.Carries S T f`: the diffeomorphism `f` carries both structures.
* `BordismB.SpinP1Surface.ofDiffeo f h`: the morphism of a diffeomorphism.

## Main results

* `BordismB.SpinP1Bordism.IsGluing.homMk_eq`: all gluings represent the composite.
* `BordismB.SpinP1Surface.homMk_comp_ofDiffeo_eq`: naturality of the morphisms of diffeomorphisms.
-/

open Set Manifold CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

namespace SpinP1Surface

variable {R S T U : SpinP1Surface}

/-- The bordisms from `S` to `T`, up to equivalence. -/
def homSetoid (S T : SpinP1Surface) : Setoid (SpinP1Bordism S T) :=
  ⟨SpinP1Bordism.Equiv, SpinP1Bordism.Equiv.refl, SpinP1Bordism.Equiv.symm,
    SpinP1Bordism.Equiv.trans⟩

/-- The **category of closed oriented surfaces with a spin structure and a `p₁`-structure**: a
morphism is a class of bordisms with both structures, composition is gluing, and the identity is the
class of the product cylinder.  All gluings represent one morphism
(`BordismB.SpinP1Bordism.IsGluing.homMk_eq`). -/
instance category : Category SpinP1Surface where
  Hom S T := Quotient (homSetoid S T)
  id S := Quotient.mk _ (SpinP1Bordism.cylinder S)
  comp := Quotient.map₂ (fun W₁ W₂ => (W₁.exists_isGluing W₂).choose) fun W₁ _ h V₁ _ h' =>
    (W₁.exists_isGluing V₁).choose_spec.choose_spec.choose_spec.equiv_of_equiv
      (SpinP1Bordism.exists_isGluing _ _).choose_spec.choose_spec.choose_spec h h'
  id_comp := by
    rintro S T ⟨W⟩
    exact Quotient.sound (Supplements.SpinP1.equiv_of_isGluing_cylinder_left
      (SpinP1Bordism.isMappingCylinder_cylinder S)
      (SpinP1Bordism.exists_isGluing _ W).choose_spec.choose_spec.choose_spec)
  comp_id := by
    rintro S T ⟨W⟩
    exact Quotient.sound (Supplements.SpinP1.equiv_of_isGluing_cylinder_right
      (SpinP1Bordism.isMappingCylinder_cylinder T)
      (W.exists_isGluing _).choose_spec.choose_spec.choose_spec)
  assoc := by
    rintro R S T U ⟨W₁⟩ ⟨W₂⟩ ⟨W₃⟩
    exact Quotient.sound (Supplements.SpinP1.equiv_of_isGluing_assoc
      (W₁.exists_isGluing W₂).choose_spec.choose_spec.choose_spec
      (SpinP1Bordism.exists_isGluing _ W₃).choose_spec.choose_spec.choose_spec
      (W₂.exists_isGluing W₃).choose_spec.choose_spec.choose_spec
      (W₁.exists_isGluing _).choose_spec.choose_spec.choose_spec)

/-- The morphism that a bordism represents. -/
def homMk (W : SpinP1Bordism S T) : S ⟶ T :=
  Quotient.mk (homSetoid S T) W

theorem homMk_surjective : Function.Surjective (homMk : SpinP1Bordism S T → (S ⟶ T)) :=
  Quotient.mk_surjective

theorem homMk_eq_iff {W W' : SpinP1Bordism S T} : homMk W = homMk W' ↔ W.Equiv W' :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

theorem id_eq_homMk (S : SpinP1Surface) : 𝟙 S = homMk (SpinP1Bordism.cylinder S) :=
  rfl

end SpinP1Surface

open SpinP1Surface

/-- **All gluings of two bordisms represent the composite.** -/
theorem SpinP1Bordism.IsGluing.homMk_eq {S T U : SpinP1Surface} {W₁ : SpinP1Bordism S T}
    {W₂ : SpinP1Bordism T U} {X : SpinP1Bordism S U} {j₁ j₂} (h : W₁.IsGluing W₂ X j₁ j₂) :
    homMk X = homMk W₁ ≫ homMk W₂ :=
  Quotient.sound (h.equiv_of_equiv (W₁.exists_isGluing W₂).choose_spec.choose_spec.choose_spec
    (.refl _) (.refl _))

namespace SpinP1Surface

variable {R S T U : SpinP1Surface}

/-- The diffeomorphism `f` carries the orientation, the `p₁`-structure and the spin structure of `S`
to those of `T`. -/
structure Carries (S T : SpinP1Surface)
    (f : S.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.manifold.carrier) : Prop where
  preserves : S.toP1Surface.Preserves T.toP1Surface f
  spin : S.spin.IsPullback f T.spin univ

namespace Carries

variable {f : S.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.manifold.carrier}
  {g : T.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ U.manifold.carrier}

theorem isPullback (h : S.Carries T f) :
    S.spin.IsPullback f T.spin univ ∧ S.p1Structure.IsPullback f T.p1Structure :=
  ⟨h.spin, fun y u => (h.preserves.p1Structure y u).symm⟩

/-- The identity carries both structures. -/
theorem refl (S : SpinP1Surface) : S.Carries S (Diffeomorph.refl _ _ _) :=
  ⟨.refl _, RigidSpinStructure.isPullback_refl _⟩

/-- A composite carries both structures. -/
theorem trans (h : S.Carries T f) (h' : T.Carries U g) : S.Carries U (f.trans g) :=
  have hc : ContMDiff (𝓡 2) (𝓡 2) 1 f := f.contMDiff.of_le (by simp)
  have hd : ContMDiff (𝓡 2) (𝓡 2) 1 g := g.contMDiff.of_le (by simp)
  ⟨h.preserves.trans h'.preserves, RigidSpinStructure.IsPullback.comp_univ (f := f) (g := g)
    h.preserves.orientation h'.preserves.orientation hc hd h.spin h'.spin⟩

/-- The inverse carries both structures. -/
theorem symm (h : S.Carries T f) : T.Carries S f.symm :=
  have hc : ContMDiff (𝓡 2) (𝓡 2) 1 f := f.contMDiff.of_le (by simp)
  have hd : ContMDiff (𝓡 2) (𝓡 2) 1 f.symm := f.symm.contMDiff.of_le (by simp)
  have hf := h.preserves.orientation
  ⟨h.preserves.symm, (h.spin.symm hf hf.diffeomorph_symm hc hd f.apply_symm_apply
    f.symm_apply_apply).mono fun p _ => ⟨_, mem_univ _,
      OrientedFrameBundle.push_push_of_rightInverse hf hf.diffeomorph_symm hc hd f.apply_symm_apply
        p⟩⟩

end Carries

/-- The morphism of a diffeomorphism that carries both structures: the class of its mapping
cylinder. -/
def ofDiffeo (f : S.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.manifold.carrier) (h : S.Carries T f) :
    S ⟶ T :=
  homMk ((SpinP1Bordism.cylinder T).relabelIn f h.preserves.orientation h.isPullback)

/-- The morphism of a diffeomorphism is that of all its mapping cylinders. -/
theorem _root_.BordismB.SpinP1Bordism.IsMappingCylinder.homMk_eq
    {f : S.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.manifold.carrier} {hf} {W : SpinP1Bordism S T}
    (hW : W.IsMappingCylinder f hf) (h : S.Carries T f) : homMk W = ofDiffeo f h :=
  homMk_eq_iff.2 (hW.equiv (SpinP1Bordism.isMappingCylinder_relabelIn_cylinder _ h.isPullback))

@[simp]
theorem ofDiffeo_refl (S : SpinP1Surface) (h : S.Carries S (Diffeomorph.refl _ _ _)) :
    ofDiffeo (Diffeomorph.refl _ _ _) h = 𝟙 S :=
  ((SpinP1Bordism.isMappingCylinder_cylinder S).homMk_eq h).symm

/-- Diffeomorphisms with the same values have one morphism. -/
theorem ofDiffeo_congr {f g : S.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.manifold.carrier}
    (e : ∀ x, f x = g x) (hf : S.Carries T f) (hg : S.Carries T g) :
    ofDiffeo f hf = ofDiffeo g hg := by
  obtain rfl : f = g := Diffeomorph.ext e
  rfl

/-- Composing with the morphism of a diffeomorphism reads the incoming end through it. -/
theorem ofDiffeo_comp_homMk {f : R.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.manifold.carrier}
    (h : R.Carries S f) (W : SpinP1Bordism S T) :
    ofDiffeo f h ≫ homMk W = homMk (W.relabelIn f h.preserves.orientation h.isPullback) := by
  obtain ⟨X, j₁, j₂, e⟩ := ((SpinP1Bordism.cylinder S).relabelIn f h.preserves.orientation
    h.isPullback).exists_isGluing W
  exact e.homMk_eq.symm.trans (homMk_eq_iff.2
    ((SpinP1Bordism.isMappingCylinder_relabelIn_cylinder _ h.isPullback).equiv_relabelIn e))

/-- Composing with the morphism of a diffeomorphism reads the outgoing end through it. -/
theorem homMk_comp_ofDiffeo (W : SpinP1Bordism R S)
    {g : S.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.manifold.carrier} (h : S.Carries T g) :
    homMk W ≫ ofDiffeo g h = homMk (W.relabelOut g h.preserves.orientation h.isPullback) := by
  obtain ⟨X, j₁, j₂, e, hX⟩ :=
    W.exists_isGluing_relabelOut (hg := h.preserves.orientation) h.isPullback
  exact e.homMk_eq.symm.trans (homMk_eq_iff.2 hX)

/-- The morphisms of diffeomorphisms compose as these do. -/
theorem ofDiffeo_comp_ofDiffeo {f : R.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.manifold.carrier}
    {g : S.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.manifold.carrier} (h : R.Carries S f)
    (h' : S.Carries T g) : ofDiffeo f h ≫ ofDiffeo g h' = ofDiffeo (f.trans g) (h.trans h') :=
  ofDiffeo_comp_homMk h _

/-- The isomorphism of a diffeomorphism that carries both structures. -/
@[simps]
def isoOfDiffeo (f : S.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.manifold.carrier) (h : S.Carries T f) :
    S ≅ T where
  hom := ofDiffeo f h
  inv := ofDiffeo f.symm h.symm
  hom_inv_id := by
    rw [ofDiffeo_comp_ofDiffeo, ← ofDiffeo_refl S (.refl S)]
    exact ofDiffeo_congr f.symm_apply_apply _ _
  inv_hom_id := by
    rw [ofDiffeo_comp_ofDiffeo, ← ofDiffeo_refl T (.refl T)]
    exact ofDiffeo_congr f.apply_symm_apply _ _

/-- **Naturality**: a diffeomorphism of bordisms that carries both structures, over diffeomorphisms
`f` and `g` of the ends, makes a commutative square. -/
theorem homMk_comp_ofDiffeo_eq {X : SpinP1Bordism S T} {Y : SpinP1Bordism R U}
    {f : S.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ R.manifold.carrier} (hf : S.Carries R f)
    {g : T.manifold.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ U.manifold.carrier} (hg : T.Carries U g)
    (h : ∃ ψ : X.bordism.carrier ≃ₘ^∞⟮𝓡∂ 3, 𝓡∂ 3⟯ Y.bordism.carrier,
      X.bordism.orientation.Preserves Y.bordism.orientation ψ ∧
      (∀ t y, ψ (X.bordism.inCollar (t, y)) = Y.bordism.inCollar (t, f y)) ∧
      (∀ t y, ψ (X.bordism.outCollar (t, y)) = Y.bordism.outCollar (t, g y)) ∧
      X.spin.IsPullback ψ Y.spin X.bordism.endFrames ∧
      X.p1Structure.IsPullback ψ Y.p1Structure) :
    homMk X ≫ ofDiffeo g hg = ofDiffeo f hf ≫ homMk Y := by
  obtain ⟨ψ, hψ, hin, hout, hσ, hα⟩ := h
  rw [homMk_comp_ofDiffeo, ofDiffeo_comp_homMk]
  exact homMk_eq_iff.2 (SpinP1Bordism.equiv_relabel_of_diffeomorph ψ hψ hin hout hσ hα _ _)

end SpinP1Surface

end BordismB
