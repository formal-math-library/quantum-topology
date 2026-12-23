import Canon.ClassicalLanglands.BorelTorus.Nilradical
import Canon.ClassicalLanglands.BunBorel
import Canon.ClassicalLanglands.BunDeterminant
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

/-!
# The determinant bundle of `Bun_G` and the candidate for its square root on `Bun_T`

For a reductive group `G = Spec H` with a Borel subgroup `B`, maximal torus `T` and unipotent
radical `N`, `det_G` is the normalised determinant bundle of the adjoint representation on
`Bun_G`; its restriction to `Bun_T` is that of `Lie G` as a representation of `T`; and `R` is that
of `n = Lie N`, twisted by a square root `θ` of the canonical bundle of the curve.

## Main definitions

* `ClassicalLanglands.Bun.detAdjoint`: the line bundle `det_G` on `Bun_G`.
* `HopfAlgebra.BorelTorus.detRestriction`: its restriction to `Bun_T`.
* `HopfAlgebra.BorelTorus.radicalDet`: the line bundle `R` on `Bun_T`.
* `HopfAlgebra.BorelTorus.BunFibreInduced`: `Bun_{N,F}` together with its map to `Bun_G`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace ClassicalLanglands.Bun

variable {k : Type u} [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] (C : Over (Spec (CommRingCat.of k)))

/-- The determinant bundle `det_G : P ↦ D(g_P) ⊗ D(g ⊗ O)⁻¹` on `Bun_G`, `g = Lie G` with the
adjoint action: the normalised determinant of the adjoint representation, with trivial twist.

The source has a reductive group `G` and a smooth projective curve `C` over a field of
characteristic zero; here `G` is any affine algebraic group and `C` any scheme over any field.
Unless `C` is a smooth projective curve over an algebraically closed field, or a point, the twist
counts as zero and the bundle is the trivial one.

See more: glc-i-construction-functor p.11
Convention: `g_P` is written `g_P ⊗ O`, to which it is canonically isomorphic. -/
def detAdjoint :
    StackModule
      (Bun.toBase (C := C) (G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :=
  normalisedDet (HopfAlgebra.adjointComodule k H) (Scheme.Modules.structureModule C.left)

end ClassicalLanglands.Bun

namespace HopfAlgebra.BorelTorus

open ClassicalLanglands

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (P : BorelTorus k H X) (C : Over (Spec (CommRingCat.of k)))

/-- The restriction of `det_G` to `Bun_T`, along the map that induces a `G`-bundle from a
`T`-bundle: `F ↦ D(g_F) ⊗ D(g ⊗ O)⁻¹`, with `T` acting on `g` through `T → G` by conjugation,
as the associated bundle of the induced `G`-bundle is that of the restricted representation.

See more: glc-i-construction-functor p.11
Convention: it is formed from the restricted representation, so that no induced torsor is chosen. -/
def detRestriction :
    StackModule (Bun.toBase (C := C) (G :=
      (Spec (CommRingCat.of (AddMonoidAlgebra k X))).asOver (Spec (CommRingCat.of k)))) :=
  Bun.normalisedDet ((adjointComodule k H).restrict P.torus.toCoalgHom)
    (Scheme.Modules.structureModule C.left)

/-- The line bundle `R : F ↦ D(n_F ⊗ θ) ⊗ D(n ⊗ θ)⁻¹` on `Bun_T`, `n = Lie N` with `T` acting by
conjugation and `θ` a module on `C`, meant for a square root of the canonical bundle of a curve.

This is the line (1.4) of the source, for the parabolic subgroup `B`. The line (1.3), which has
factors for `n` and for its opposite, is isomorphic to `detRestriction` and, for such a `θ`, to
`R ⊗ R`.

The source has a reductive group `G` and a smooth projective curve `C`; here `G` is any affine
algebraic group, with the Borel subgroup and the torus of `P`, and `C` any scheme over `k`. Where
`θ` is no vector bundle, or `C` neither such a curve nor a point, `θ` counts as zero and `R` is the
trivial bundle.

See more: glc-i-construction-functor p.11
Convention: `θ` may be any module; the source's case is a square root of the canonical bundle of a curve. `R` is the line (1.4) of the source for `P = B`, a square root of the line (1.3), and not (1.3) itself. -/
def radicalDet (θ : C.left.Modules) :
    StackModule (Bun.toBase (C := C) (G :=
      (Spec (CommRingCat.of (AddMonoidAlgebra k X))).asOver (Spec (CommRingCat.of k)))) :=
  Bun.normalisedDet P.radicalComodule θ

namespace BunInduced

variable {P C}

omit [Algebra.FiniteType k H] in
theorem toBunGroup_comp_toBase :
    Functor.comp (D := Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
        (toBunGroup : BunInduced P C ⥤ _) Bun.toBase =
      @Functor.comp (BunInduced P C) _
        (Bun C ((Spec (CommRingCat.of (AddMonoidAlgebra k X))).asOver (Spec (CommRingCat.of k))))
        Bun.instCategory _ _ toBunTorus Bun.toBase := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun a b f => ?_
  simp only [Functor.comp_map]
  exact f.group_base.trans f.torus_base.symm

end BunInduced

section Fibre

variable {P C} (F : SchemeTorsor
  ((Spec (CommRingCat.of (AddMonoidAlgebra k X))).asOver (Spec (CommRingCat.of k))) C)

variable (P) in
/-- `Bun_{N,F}`, the fibre of `Bun_B → Bun_T` at the `T`-torsor `F`, over which `Bun_B` maps to
`Bun_G`: the fibre product over the stack of `B`-bundles of `Bun_{N,F}` and `Bun_B` with its
induced bundles, so an object is an object of each and an isomorphism of their `B`-bundles.

See more: glc-i-construction-functor p.11
Convention: the induced torsors are part of an object, as in `BunInduced`; forgetting them gives an equivalence with `BunFixedTorus` wherever induced torsors exist. -/
def BunFibreInduced : Type (u + 1) :=
  Limits.CategoricalPullback (BunInduced.toBorel (P := P) (C := C))
    (BunFixedTorus.toBun (F := F))

instance : Category (BunFibreInduced P F) :=
  inferInstanceAs (Category (Limits.CategoricalPullback (BunInduced.toBorel (P := P) (C := C))
    (BunFixedTorus.toBun (F := F))))

variable (P) in
/-- The map `Bun_{N,F} → Bun_B → Bun_G`.

See more: glc-i-construction-functor p.11 -/
def BunFibreInduced.toBunGroup : BunFibreInduced P F ⥤
    Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) :=
  Limits.CategoricalPullback.π₁ _ _ ⋙ BunInduced.toBunGroup

end Fibre

end HopfAlgebra.BorelTorus

end
