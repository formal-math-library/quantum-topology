import Canon.ClassicalLanglands.BunStack
import Canon.ClassicalLanglands.SquareRootDet
import Canon.LanglandsStatement.StackLine
import Mathlib.AlgebraicGeometry.Group.Affine

/-!
# The determinant line on the stack of bundles

The determinant bundle `det_G : P ↦ D(g_P) ⊗ D(g ⊗ O)⁻¹` of a family of `G`-bundles on a curve is
a module on the test scheme.  Over an affine test scheme it is given by its global sections, so a
line on the stack of bundles on algebras is the determinant line when it has these as its modules,
naturally.

## Main definitions

* `LanglandsStatement.bunFamily`: a point of the stack on algebras as a family over its spectrum,
  with `bunFamilyMap` on morphisms.
* `LanglandsStatement.IsDetLine`: a line is the determinant line.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  ClassicalLanglands

namespace LanglandsStatement

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {C : Over (Spec (CommRingCat.of k))}

/-- A bundle over an algebra as a family over the spectrum of the algebra. -/
abbrev bunFamily (a : BunPoint C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
    Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) :=
  ⟨(algSpec (CommRingCat.of k)).obj (op a.algebra), a.torsor⟩

/-- A morphism of bundles over algebras as a morphism of families, in the other direction. -/
abbrev bunFamilyMap {a b : BunPoint C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}
    (φ : a ⟶ b) : bunFamily b ⟶ bunFamily a :=
  ⟨(algSpec (CommRingCat.of k)).map φ.map.op, φ.torsor⟩

/-- A line on the stack of `G`-bundles on algebras is the determinant line `det_G`: its module at a
bundle `P` over `R` is identified with the global sections of the determinant bundle
`det RΓ(C, g_P) ⊗ det RΓ(C, g ⊗ O)⁻¹` of the family over `Spec R`, linearly over `R`, and its maps
are the base change of sections.  The source's case is a smooth projective curve `C` over a field of
characteristic zero; here `k` is any field, and the determinant bundle is trivial by default unless
`C` is a smooth projective curve over an algebraically closed field, or a point.

See more: glc-i-construction-functor p.11
Convention: the determinant bundle is that of families of bundles, read on affine test schemes through global sections; these determine it, a module on an affine scheme that is quasi-coherent being that of its sections. `G` is any affine algebraic group; by default the line is trivial unless `C` is a smooth projective curve over an algebraically closed field (in the source any field of characteristic zero) or a point, where the same formula is used; `C` is any scheme. -/
def IsDetLine [Algebra.FiniteType k H]
    (L : StackLine (bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))) :
    Prop :=
  ∃ τ : ∀ a : BunPoint C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))),
      L.module a →+ Γ((Bun.detAdjoint H C).obj (bunFamily a), ⊤),
    (∀ a, Function.Bijective (τ a)) ∧
      (∀ a (r : (bunStack C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))).p.obj a)
          (x : L.module a),
        τ a (r • x) = (show Γ((Bun.toBase.obj (bunFamily a)).left, ⊤) from
          (Scheme.ΓSpecIso (CommRingCat.of a.algebra)).inv.hom (show a.algebra from r)) • τ a x) ∧
      ∀ {a b : BunPoint C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}
        (φ : a ⟶ b) (x : L.module a),
        τ b (L.map φ x) = ((Bun.detAdjoint H C).map (bunFamilyMap φ)).app ⊤
          (Scheme.Modules.pullbackSec ((algSpec (CommRingCat.of k)).map φ.map.op).left
            ((Bun.detAdjoint H C).obj (bunFamily a)) ⊤ (τ a x))

end LanglandsStatement

end
