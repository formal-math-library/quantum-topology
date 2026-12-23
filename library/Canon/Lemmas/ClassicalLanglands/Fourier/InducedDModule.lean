import Canon.ClassicalLanglands.DeRhamFourier
import Canon.Lemmas.ClassicalLanglands.Fourier.InductionExact

/-!
# The D-module induced from a module

The induced D-modules of an `O_X`-module `M` are defined by their universal property. They are
those isomorphic to the tensor product `D_X ⊗_O M`, the sheaf of D-modules that induction makes of
`M`. On a smooth scheme in characteristic zero, that of a quasi-coherent module is quasi-coherent.

## Main results

* `ClassicalLanglands.isInducedDModule_iff_nonempty_iso`: the tensor product.
* `ClassicalLanglands.isInducedDModule_induceQuasicoherent`: quasi-coherent modules.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry Opposite

namespace ClassicalLanglands

/-- The D-modules induced from `M` are those isomorphic to the tensor product `D_X ⊗_O M`. -/
theorem isInducedDModule_iff_nonempty_iso {k : Type u} [CommRing k]
    {X : Over (Spec (CommRingCat.of k))} {M : X.left.Modules} {N : DModule X} :
    IsInducedDModule M N ↔ Nonempty (N.obj ≅ (induceAction X).obj M) := by
  let r := (induceActionAdjunction X).corepresentableBy M
  refine ⟨fun ⟨u, hu⟩ => ?_, fun ⟨e⟩ => ?_⟩
  · let r' : (forgetAction X ⋙ coyoneda.obj (op M)).CorepresentableBy N.obj :=
      ⟨.ofBijective _ (hu _), fun g f => by simp [← Category.assoc]⟩
    exact ⟨r'.uniqueUpToIso r⟩
  · let r' := r.ofIsoObj e
    exact ⟨r'.homEquiv (𝟙 _), fun N' => (funext fun f => r'.homEquiv_eq f) ▸ r'.homEquiv.bijective⟩

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]

/-- Induction has the universal property of an induced D-module. -/
theorem isInducedDModule_induceQuasicoherent (M : (Scheme.Modules.qcProp X.left).FullSubcategory) :
    IsInducedDModule M.obj ((induceQuasicoherent X).obj M) :=
  isInducedDModule_iff_nonempty_iso.2 ⟨.refl _⟩

end ClassicalLanglands

end
