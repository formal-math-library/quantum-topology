import Canon.AlgebraicGeometry.Perfectoid.VSheaf.Basic
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# The site of schemes

The schemes, with open immersions and affine schemes, are an example of `PerfdData`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Perfectoid

namespace ComplementaryLemmas.SchemeSite

/-- The site of schemes, with open immersions and affine schemes. -/
noncomputable def schemes : PerfdData.{u + 1, u, u} Scheme.{u} where
  space := Scheme.forgetToTop
  ring := Scheme.Γ
  IsAffinoid := IsAffine
  openImmersion := @IsOpenImmersion
  isOpenEmbedding f hf := f.isOpenEmbedding
  compactSpace {X} hX := have : IsAffine X := hX; inferInstanceAs (CompactSpace X)
  exists_point {X Y Z} f g x y h := by
    obtain ⟨z, hx, hy⟩ := Scheme.Pullback.exists_preimage_pullback x y h
    exact ⟨pullback f g, z, pullback.fst f g, pullback.snd f g, pullback.condition, hx, hy⟩

/-- The functions on `Spec Γ(X)` are those on `X`. -/
theorem isoSpec_inv_appTop (X : Scheme.{u}) [IsAffine X] :
    X.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(X, ⊤)).inv := by
  rw [← cancel_mono (Scheme.ΓSpecIso Γ(X, ⊤)).hom, Iso.inv_hom_id, ← Scheme.toSpecΓ_appTop,
    ← Scheme.Hom.comp_appTop]
  exact congrArg Scheme.Hom.appTop X.isoSpec.hom_inv_id

/-- Over an affine scheme, the maps into an affine scheme are the maps of algebras of functions. -/
theorem existsUnique_lift_of_isAffine {X Y T : Scheme.{u}} [IsAffine X] [IsAffine Y] (f : X ⟶ Y)
    (g : T ⟶ Y) (φ : Γ(X, ⊤) ⟶ Γ(T, ⊤)) (hφ : f.appTop ≫ φ = g.appTop) :
    ∃! h : T ⟶ X, h ≫ f = g ∧ h.appTop = φ := by
  have key : (T.toSpecΓ ≫ Spec.map φ ≫ X.isoSpec.inv).appTop = φ := by
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Category.assoc, Scheme.toSpecΓ_appTop,
      Scheme.ΓSpecIso_naturality, isoSpec_inv_appTop, Iso.inv_hom_id_assoc]
  refine ⟨T.toSpecΓ ≫ Spec.map φ ≫ X.isoSpec.inv, ⟨ext_of_isAffine ?_, key⟩, fun k hk =>
    ext_of_isAffine (hk.2.trans key.symm)⟩
  rw [Scheme.Hom.comp_appTop, key, hφ]

end ComplementaryLemmas.SchemeSite
