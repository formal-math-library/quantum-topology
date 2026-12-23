import Canon.Lemmas.ClassicalLanglands.TorusTorsor.Points
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

/-!
# Characters of a point of a split torus

A morphism from a scheme `W` over `k` to the split torus `Spec k[M]` is a homomorphism from `M`
to the units of the global functions of `W`; products and composition with morphisms of schemes
are computed character by character.

## Main results

* `AlgebraicGeometry.SplitTorus.charactersEquiv`: the bijection, an isomorphism of groups.
* `AlgebraicGeometry.SplitTorus.characters_comp`: its naturality.
-/

universe u

open CategoryTheory CartesianMonoidalCategory
open scoped MonObj

noncomputable section

namespace AlgebraicGeometry.SplitTorus

/-- A map of rings into global functions is recovered from the morphism to the spectrum. -/
theorem ΓSpecIso_inv_toSpecΓ_SpecMap {X : Scheme.{u}} {B : CommRingCat.{u}} (φ : B ⟶ Γ(X, ⊤)) :
    (Scheme.ΓSpecIso B).inv ≫ (X.toSpecΓ ≫ Spec.map φ).appTop = φ := by
  simp

/-- A morphism to an affine scheme is recovered from its map of global functions. -/
theorem toSpecΓ_SpecMap_ΓSpecIso_inv_appTop {X : Scheme.{u}} {B : CommRingCat.{u}}
    (g : X ⟶ Spec B) :
    X.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso B).inv ≫ g.appTop) = g := by
  rw [Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv,
    Category.comp_id]

variable {k : Type u} [CommRing k] {M : Type u} [AddCommGroup M]

/-- The constants among the global functions of a scheme over `k`. -/
@[implicit_reducible]
def globalAlgebra (W : Over (Spec (CommRingCat.of k))) : Algebra k Γ(W.left, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ W.hom.appTop).hom.toAlgebra

attribute [local instance] globalAlgebra

/-- The canonical morphism to the spectrum of the global functions, over `k`. -/
def toSpecGlobal (W : Over (Spec (CommRingCat.of k))) : W ⟶ spec k Γ(W.left, ⊤) :=
  Over.homMk W.left.toSpecΓ (toSpecΓ_SpecMap_ΓSpecIso_inv_appTop W.hom)

/-- Morphisms from `W` to an affine scheme over `k` are those from the spectrum of the global
functions. -/
theorem bijective_toSpecGlobal_comp (W : Over (Spec (CommRingCat.of k))) :
    Function.Bijective fun g : spec k Γ(W.left, ⊤) ⟶ scheme k M ↦ toSpecGlobal W ≫ g := by
  constructor
  · intro g g' h
    apply Over.OverMorphism.ext
    obtain ⟨a, ha⟩ := Spec.map_surjective g.left
    obtain ⟨b, hb⟩ := Spec.map_surjective g'.left
    rw [← ha, ← hb]
    congr 1
    have h' : W.left.toSpecΓ ≫ Spec.map a = W.left.toSpecΓ ≫ Spec.map b := by
      rw [ha, hb]; exact congrArg (fun f ↦ f.left) h
    exact (ΓSpecIso_inv_toSpecΓ_SpecMap a).symm.trans
      ((congrArg (fun f ↦ _ ≫ Scheme.Hom.appTop f) h').trans (ΓSpecIso_inv_toSpecΓ_SpecMap b))
  · intro g
    let a : CommRingCat.of (AddMonoidAlgebra k M) ⟶ Γ(W.left, ⊤) :=
      (Scheme.ΓSpecIso (CommRingCat.of (AddMonoidAlgebra k M))).inv ≫ g.left.appTop
    have hg : W.left.toSpecΓ ≫ Spec.map a = g.left :=
      toSpecΓ_SpecMap_ΓSpecIso_inv_appTop g.left
    refine ⟨Over.homMk (Spec.map a) ?_, Over.OverMorphism.ext hg⟩
    change Spec.map a ≫ Spec.map (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M))) =
      Spec.map ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ W.hom.appTop)
    rw [← Spec.map_comp]
    congr 1
    rw [← ΓSpecIso_inv_toSpecΓ_SpecMap (X := W.left)
      (CommRingCat.ofHom (algebraMap k (AddMonoidAlgebra k M)) ≫ a), Spec.map_comp,
      ← Category.assoc (W.left.toSpecΓ), hg]
    exact congrArg (fun f ↦ _ ≫ Scheme.Hom.appTop f) (Over.w g)

variable (M) in
/-- Morphisms to a split torus are the homomorphisms from the characters to the units of the
global functions. -/
def charactersEquiv (W : Over (Spec (CommRingCat.of k))) :
    (W ⟶ scheme k M) ≃* (Multiplicative M →* (Γ(W.left, ⊤))ˣ) :=
  letI e : (spec k Γ(W.left, ⊤) ⟶ scheme k M) ≃* (W ⟶ scheme k M) :=
    { toEquiv := Equiv.ofBijective _ (bijective_toSpecGlobal_comp W)
      map_mul' := fun g g' ↦ MonObj.comp_mul (M := scheme k M) (toSpecGlobal W) g g' }
  ((pointsEquiv k Γ(W.left, ⊤)).trans e).symm

/-- The characters of a composite are the pullbacks of the characters. -/
theorem characters_comp {W W' : Over (Spec (CommRingCat.of k))} (f : W' ⟶ W)
    (g : W ⟶ scheme k M) :
    charactersEquiv M W' (f ≫ g) =
      (Units.map f.left.appTop.hom.toMonoidHom).comp (charactersEquiv M W g) := by
  let φ : Γ(W.left, ⊤) →ₐ[k] Γ(W'.left, ⊤) :=
    { f.left.appTop.hom with
      commutes' := fun c ↦ by
        change f.left.appTop.hom (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ W.hom.appTop).hom c) =
          ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ W'.hom.appTop).hom c
        rw [← CommRingCat.comp_apply, Category.assoc, ← Scheme.Hom.comp_appTop, Over.w] }
  have hf : f ≫ toSpecGlobal W = toSpecGlobal W' ≫ specMap k φ :=
    Over.OverMorphism.ext (Scheme.toSpecΓ_naturality f.left)
  apply (charactersEquiv M W').symm.injective
  rw [MulEquiv.symm_apply_apply]
  change _ = toSpecGlobal W' ≫
    pointsEquiv k _ ((Units.map φ.toMonoidHom).comp (charactersEquiv M W g))
  rw [← pointsEquiv_comp, ← Category.assoc, ← hf, Category.assoc]
  exact congrArg (f ≫ ·) ((charactersEquiv M W).symm_apply_apply g).symm

end AlgebraicGeometry.SplitTorus
