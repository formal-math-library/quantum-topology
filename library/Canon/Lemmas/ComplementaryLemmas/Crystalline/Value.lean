/-
The values of a function on the thickenings of the crystalline site.
-/
import Canon.AlgebraicGeometry.AbelianVariety.CrystallineSite

/-!
# The values of a function on the thickenings of the crystalline site

A function on `X` has a value on the scheme over `X` of every thickening. Morphisms of thickenings
are compatible with the values, and the Frobenius raises them to the power `p`.

## Main results

All names are in `ComplementaryLemmas.Crystalline`.

* `valueHom T`: the value of a function; `residueHom_valueHom`, `valueHom_frobenius`.
* `valueHom_trivialThickening`: the value on an affine open is the restriction.
-/

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ComplementaryLemmas.Crystalline

open DeRham Thickening

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
  {X : Over (Spec (.of k))}

/-- The pull-back of functions of `X` to the scheme of a thickening. -/
def valueHom (T : Thickening p X) : Γ(X.left, ⊤) →+* T.residue :=
  (T.point.left.appTop ≫ (Scheme.ΓSpecIso (.of T.residue)).hom).hom

/-- The values of a function are compatible. -/
theorem residueHom_valueHom {T T' : Thickening p X} (u : T ⟶ T') (s : Γ(X.left, ⊤)) :
    residueHom u (valueHom T s) = valueHom T' s := by
  have h : Spec.map (CommRingCat.ofHom (residueHom u)) ≫ T.point.left = T'.point.left :=
    Hom.point_comp u
  have h' : T.point.left.appTop ≫ (Scheme.ΓSpecIso (.of T.residue)).hom ≫
      CommRingCat.ofHom (residueHom u) =
        T'.point.left.appTop ≫ (Scheme.ΓSpecIso (.of T'.residue)).hom := by
    rw [← Scheme.ΓSpecIso_naturality, ← h, Scheme.Hom.comp_appTop, Category.assoc]
  exact congrArg (fun f => f.hom s) h'

/-- The values of a function at the image of a thickening under the Frobenius. -/
theorem valueHom_frobenius (T : Thickening p X) (s : Γ(X.left, ⊤)) :
    valueHom T.frobenius s = valueHom T s ^ p := by
  have h' : (Spec.map (CommRingCat.ofHom (powHom (k := k) p T.residue)) ≫ T.point.left).appTop ≫
      (Scheme.ΓSpecIso (.of T.residue)).hom = T.point.left.appTop ≫
        (Scheme.ΓSpecIso (.of T.residue)).hom ≫
          CommRingCat.ofHom (powHom (k := k) p T.residue) := by
    rw [← Scheme.ΓSpecIso_naturality, Scheme.Hom.comp_appTop, Category.assoc]
  exact congrArg (fun f => f.hom s) h'

/-- Morphisms of thickenings commute with the reduction. -/
theorem proj_sectionsHom {T T' : Thickening p X} (u : T ⟶ T') (a : T.sections) :
    T'.proj (sectionsHom u a) = residueHom u (T.proj a) := Hom.comm u a

attribute [local instance] residueAlgebra in
/-- Functions lift to a thickening. -/
theorem surjective_proj (T : Thickening p X) : Function.Surjective T.proj :=
  T.toPDThickening.isPDThickening.1

attribute [local instance] AbelianScheme.sectionsAlgebra

/-- The pull-back of functions to the spectrum of the ring of functions of an affine open. -/
theorem fromSpec_appTop {Y : Scheme.{u}} {U : Y.Opens} (hU : IsAffineOpen U) :
    hU.fromSpec.appTop ≫ (Scheme.ΓSpecIso Γ(Y, U)).hom = Y.presheaf.map (homOfLE le_top).op := by
  have h := congrArg Scheme.Hom.appTop hU.fromSpec_toSpecΓ
  rw [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop] at h
  rw [← cancel_epi (Scheme.ΓSpecIso Γ(Y, ⊤)).hom, ← Category.assoc, h, Scheme.ΓSpecIso_naturality]

/-- The value of a function on an affine open is its restriction. -/
theorem valueHom_trivialThickening (U : X.left.affineOpens) (s : Γ(X.left, ⊤)) :
    valueHom (trivialThickening p U) s = restrictSections X (le_top : U.1 ≤ ⊤) s :=
  congrArg (fun f => f.hom s) (fromSpec_appTop U.2)

end ComplementaryLemmas.Crystalline
