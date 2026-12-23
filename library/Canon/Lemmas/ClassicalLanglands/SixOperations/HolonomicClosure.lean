import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Extension
import Canon.Lemmas.ClassicalLanglands.DModule.Inequality
import Canon.Lemmas.ClassicalLanglands.DModule.Serre
import Mathlib.CategoryTheory.ObjectProperty.Extensions
import Mathlib.CategoryTheory.ObjectProperty.Kernels

/-!
# Holonomic modules are closed under kernels, cokernels and extensions

On a smooth scheme over a field of characteristic zero the holonomic `D_X`-modules contain zero and
are closed under isomorphisms, kernels, cokernels and extensions in the category of all
`D_X`-modules. So the complexes with holonomic cohomology form a triangulated subcategory
(`DerivedCategory.homologyIn`).

## Main results

* `ClassicalLanglands.isHolonomicDModule_kernel`, `ClassicalLanglands.isHolonomicDModule_cokernel`
* `ClassicalLanglands.isHolonomicDModule_of_shortExact`
* the instances making `DerivedCategory.homologyIn IsHolonomicDModule` triangulated.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry Limits

namespace ClassicalLanglands

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {M N : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- A holonomic module is quasi-coherent. -/
private theorem quasicoherent (hM : IsHolonomicDModule M) : isQuasicoherentDModule X M :=
  (isCoherentDModule_iff_forall_finite.1 (isHolonomicDModule_iff.1 hM).1).1

/-- A quasi-coherent submodule of a holonomic module is holonomic. -/
theorem IsHolonomicDModule.of_mono (hM : IsHolonomicDModule M) (f : N ⟶ M) [Mono f]
    (hN : isQuasicoherentDModule X N) : IsHolonomicDModule N := by
  obtain ⟨hc, h⟩ := isHolonomicDModule_iff.1 hM
  have hq := quasicoherent hM
  exact isHolonomicDModule_iff.2 ⟨hc.of_mono f hN, fun U m c =>
    ((hasCharDimLE_dSections_iff U.2 c (S := .mk f (cokernel.π f) (cokernel.condition f))
      ⟨ShortComplex.exact_cokernel f⟩ hq (isQuasicoherentDModule_cokernel f hN hq)).1
        (h U m c)).1⟩

/-- A quasi-coherent quotient of a holonomic module is holonomic. -/
theorem IsHolonomicDModule.of_epi (hM : IsHolonomicDModule M) (f : M ⟶ N) [Epi f]
    (hN : isQuasicoherentDModule X N) : IsHolonomicDModule N := by
  obtain ⟨hc, h⟩ := isHolonomicDModule_iff.1 hM
  exact isHolonomicDModule_iff.2 ⟨hc.of_epi f hN, fun U m c =>
    ((hasCharDimLE_dSections_iff U.2 c (S := .mk (kernel.ι f) f (kernel.condition f))
      ⟨ShortComplex.exact_kernel f⟩ (quasicoherent hM) hN).1 (h U m c)).2⟩

/-- The kernel of a map of holonomic modules is holonomic. -/
theorem isHolonomicDModule_kernel (f : M ⟶ N) (hM : IsHolonomicDModule M)
    (hN : IsHolonomicDModule N) : IsHolonomicDModule (kernel f) :=
  hM.of_mono (kernel.ι f) (isQuasicoherentDModule_kernel f (quasicoherent hM) (quasicoherent hN))

/-- The cokernel of a map of holonomic modules is holonomic. -/
theorem isHolonomicDModule_cokernel (f : M ⟶ N) (hM : IsHolonomicDModule M)
    (hN : IsHolonomicDModule N) : IsHolonomicDModule (cokernel f) :=
  hN.of_epi (cokernel.π f)
    (isQuasicoherentDModule_cokernel f (quasicoherent hM) (quasicoherent hN))

/-- An extension of holonomic modules, among all modules, is holonomic. -/
theorem isHolonomicDModule_of_shortExact
    {S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf X))} (hS : S.ShortExact)
    (h₁ : IsHolonomicDModule S.X₁) (h₃ : IsHolonomicDModule S.X₃) : IsHolonomicDModule S.X₂ := by
  have : (S.map (forgetAction X)).X₁.IsQuasicoherent := quasicoherent h₁
  have : (S.map (forgetAction X)).X₃.IsQuasicoherent := quasicoherent h₃
  have h₂ : isQuasicoherentDModule X S.X₂ :=
    Scheme.Modules.isQuasicoherent_X₂_of_shortExact (hS.map_of_exact (forgetAction X))
  obtain ⟨hc₁, hd₁⟩ := isHolonomicDModule_iff.1 h₁
  obtain ⟨hc₃, hd₃⟩ := isHolonomicDModule_iff.1 h₃
  exact isHolonomicDModule_iff.2 ⟨isCoherentDModule_of_shortExact hS hc₁ h₂ hc₃, fun U m c =>
    (hasCharDimLE_dSections_iff U.2 c hS h₂ (quasicoherent h₃)).2 ⟨hd₁ U m c, hd₃ U m c⟩⟩

instance isClosedUnderIsomorphisms_isHolonomicDModule :
    (IsHolonomicDModule (X := X)).IsClosedUnderIsomorphisms where
  of_iso e h := h.of_mono e.inv ((isQuasicoherentDModule X).prop_of_iso e (quasicoherent h))

/-- The zero module has a characteristic variety of every dimension. -/
private theorem hasCharDimLE_of_subsingleton {R D : Type*} [CommRing R] [Ring D] {n : ℕ}
    (Φ : DifferentialFrame R D n) (M : Type*) [AddCommGroup M] [Module D M] [Subsingleton M]
    (d : ℕ) : Φ.HasCharDimLE M d := by
  refine ⟨⟨⟨∅, Subsingleton.elim _ _⟩⟩, fun G _ P hP hle => (hP.ne_top ?_).elim⟩
  have : ∀ j, Subsingleton (G.Piece j) := fun j => (QuotientAddGroup.mk_surjective).subsingleton
  have : Subsingleton G.Gr := ⟨fun a b => DFinsupp.ext fun _ => Subsingleton.elim _ _⟩
  exact top_le_iff.1 ((Module.annihilator_eq_top_iff.2 this).ge.trans hle)

/-- A zero object is holonomic. -/
theorem isHolonomicDModule_of_isZero (hM : IsZero M) : IsHolonomicDModule M := by
  have hsub : ∀ U : X.left.Opens, Subsingleton (dSections M U) := fun U => ⟨fun a b => by
    have h := congrArg (fun g : M ⟶ M => g.val.app (.op U) (a - b)) (hM.eq_of_src (𝟙 M) 0)
    exact sub_eq_zero.1 h⟩
  have hq : isQuasicoherentDModule X M := (isQuasicoherentDModule X).prop_of_isZero hM
  refine isHolonomicDModule_iff.2 ⟨isCoherentDModule_iff_forall_finite.2 ⟨hq, fun U _ => ?_⟩,
    fun U m c => ?_⟩
  · have := hsub U
    exact ⟨⟨∅, Subsingleton.elim _ _⟩⟩
  · have := hsub U.1
    exact hasCharDimLE_of_subsingleton _ _ m

instance containsZero_isHolonomicDModule : (IsHolonomicDModule (X := X)).ContainsZero := by
  obtain ⟨Z, hZ, -⟩ := (isQuasicoherentDModule X).exists_prop_of_containsZero
  exact ⟨⟨Z, hZ, isHolonomicDModule_of_isZero hZ⟩⟩

instance isClosedUnderKernels_isHolonomicDModule :
    (IsHolonomicDModule (X := X)).IsClosedUnderKernels := by
  constructor
  rintro _ ⟨f, c, hc, hM, hN⟩
  exact (IsHolonomicDModule (X := X)).prop_of_iso
    ((kernelIsKernel f).conePointUniqueUpToIso hc) (isHolonomicDModule_kernel f hM hN)

instance isClosedUnderCokernels_isHolonomicDModule :
    (IsHolonomicDModule (X := X)).IsClosedUnderCokernels := by
  constructor
  rintro _ ⟨f, c, hc, hM, hN⟩
  exact (IsHolonomicDModule (X := X)).prop_of_iso
    ((cokernelIsCokernel f).coconePointUniqueUpToIso hc) (isHolonomicDModule_cokernel f hM hN)

instance isClosedUnderExtensions_isHolonomicDModule :
    (IsHolonomicDModule (X := X)).IsClosedUnderExtensions where
  prop_X₂_of_shortExact hS h₁ h₃ := isHolonomicDModule_of_shortExact hS h₁ h₃

end ClassicalLanglands
