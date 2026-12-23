/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.ChartDimension
import Canon.Lemmas.ClassicalLanglands.DModule.Coherent
import Canon.Lemmas.ClassicalLanglands.DModule.FiniteLength

/-!
# Submodules, quotients and extensions of D-modules

On a smooth scheme over a field of characteristic zero coherence passes to quasi-coherent
submodules and quotients and to extensions, as does the bound on the dimension of the
characteristic variety in a coordinate chart. When the scheme is quasi-compact and the bound is
the number of coordinates in every chart, the module has finite length.

## Main results

* `ClassicalLanglands.IsCoherentDModule.of_mono`, `ClassicalLanglands.IsCoherentDModule.of_epi`,
  `ClassicalLanglands.isCoherentDModule_of_shortExact`.
* `ClassicalLanglands.hasCharDimLE_dSections_iff`: the bound in a chart on a short exact sequence.
* `ClassicalLanglands.hasFiniteLengthDModule_of_hasCharDimLE`.
-/

universe u

noncomputable section

namespace ClassicalLanglands

/-- The middle of an exact sequence is finitely generated if the outer terms are and the second
map is surjective. -/
theorem finite_of_exact {R A B C : Type*} [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] [AddCommGroup C] [Module R C] [Module.Finite R A] [Module.Finite R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C) (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    Module.Finite R B :=
  haveI : Module.Finite R (B ⧸ LinearMap.range f) :=
    Module.Finite.equiv ((Submodule.quotEquivOfEq _ _ (LinearMap.exact_iff.1 hfg).symm).trans
      (g.quotKerEquivOfSurjective hg)).symm
  haveI : Module.Finite R (LinearMap.range f) := Module.Finite.range f
  Module.Finite.of_submodule_quotient (LinearMap.range f)

open AlgebraicGeometry CategoryTheory DerivedGeometry Opposite TopologicalSpace

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]

omit [CharZero k] in
/-- The functions on an affine open of a smooth scheme form an algebra of finite type. -/
theorem finiteType_sections {U : X.left.Opens} (hU : IsAffineOpen U) :
    Algebra.FiniteType k Γ(X.left, U) :=
  have := smooth_sections (k := k) hU
  inferInstance

omit [CharZero k] in
/-- The functions on an affine open of a smooth scheme form a Noetherian ring. -/
theorem isNoetherianRing_sections {U : X.left.Opens} (hU : IsAffineOpen U) :
    IsNoetherianRing Γ(X.left, U) :=
  have := finiteType_sections (X := X) hU
  Algebra.FiniteType.isNoetherianRing k _

variable {M N : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- A finitely generated module over a subalgebra with a frame over a Noetherian ring is
Noetherian. -/
private theorem isNoetherian_subalgebra {A B R : Type*} [CommRing A] [Ring B] [Algebra A B]
    {D : Subalgebra A B} [CommRing R] [IsNoetherianRing R] {n : ℕ} (Φ : DifferentialFrame R D n)
    (M : Type*) [AddCommGroup M] [Module D M] [Module.Finite D M] : IsNoetherian D M :=
  Φ.isNoetherian_of_finite M

/-- `finite_of_exact` for modules over a subalgebra. -/
private theorem finite_of_exact_subalgebra {K E : Type*} [CommRing K] [Ring E] [Algebra K E]
    {D : Subalgebra K E} {A B C : Type*} [AddCommGroup A] [Module D A] [AddCommGroup B] [Module D B]
    [AddCommGroup C] [Module D C] [Module.Finite D A] [Module.Finite D C] (f : A →ₗ[D] B)
    (g : B →ₗ[D] C) (hfg : Function.Exact f g) (hg : Function.Surjective g) : Module.Finite D B :=
  finite_of_exact f g hfg hg

omit [CharZero k] [Smooth X.hom] in
/-- Sections of a map of `D_X`-modules. -/
private theorem exists_sectionsMap (f : M ⟶ N) (U : X.left.Opens) :
    ∃ g : sectionsModule X M U →ₗ[differentialOperatorsOn X U] sectionsModule X N U,
      ∀ s, g s = f.val.app (op U) s :=
  ⟨dSectionsMap f U, fun _ => rfl⟩

/-- A quasi-coherent submodule of a coherent `D_X`-module is coherent. -/
theorem IsCoherentDModule.of_mono (hM : IsCoherentDModule M) (f : N ⟶ M) [Mono f]
    (hN : isQuasicoherentDModule X N) : IsCoherentDModule N := by
  refine isCoherentDModule_iff_exists_finite.2 ⟨hN, fun x => ?_⟩
  obtain ⟨U, hxU, hU, n, ⟨c⟩⟩ := exists_isAffineOpen_coordinateSystem X x
  have : IsNoetherianRing Γ(X.left, U) := isNoetherianRing_sections hU
  have := hM.finite hU
  have := isNoetherian_subalgebra (differentialFrameOn X hU c) (sectionsModule X M U)
  obtain ⟨g, hg⟩ := exists_sectionsMap f U
  exact ⟨U, hxU, hU, Module.Finite.of_injective g fun s t h =>
    app_injective_of_mono f U ((hg s).symm.trans (h.trans (hg t)))⟩

/-- A quasi-coherent quotient of a coherent `D_X`-module is coherent. -/
theorem IsCoherentDModule.of_epi (hM : IsCoherentDModule M) (f : M ⟶ N) [Epi f]
    (hN : isQuasicoherentDModule X N) : IsCoherentDModule N :=
  isCoherentDModule_iff_forall_finite.2 ⟨hN, fun U hU =>
    have := hM.finite hU
    have hM' := (isCoherentDModule_iff_exists_finite.1 hM).1
    have ⟨g, hg⟩ := exists_sectionsMap f U
    Module.Finite.of_surjective g fun t => (app_surjective_of_epi hU f hM' hN t).imp fun s h =>
      (hg s).trans h⟩

variable {S : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf X))}

/-- A quasi-coherent extension of coherent `D_X`-modules is coherent. -/
theorem isCoherentDModule_of_shortExact (hS : S.ShortExact) (h1 : IsCoherentDModule S.X₁)
    (h2 : isQuasicoherentDModule X S.X₂) (h3 : IsCoherentDModule S.X₃) :
    IsCoherentDModule S.X₂ := by
  refine isCoherentDModule_iff_forall_finite.2 ⟨h2, fun U hU => ?_⟩
  have := hS.mono_f
  have := hS.epi_g
  have := h1.finite hU
  have := h3.finite hU
  obtain ⟨f, hf⟩ := exists_sectionsMap S.f U
  obtain ⟨g, hg⟩ := exists_sectionsMap S.g U
  have h3' := (isCoherentDModule_iff_exists_finite.1 h3).1
  have hs : Function.Surjective g := fun t =>
    (app_surjective_of_epi hU S.g h2 h3' t).imp fun s h => (hg s).trans h
  refine finite_of_exact_subalgebra f g (fun x => ?_) hs
  rw [hg]
  exact (exact_sections_of_shortExact hS U x).trans (exists_congr fun y => by rw [hf])

variable {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ}
  (c : CoordinateSystem k Γ(X.left, U) (Fin n))

/-- In a chart, the middle term of a short exact sequence has characteristic variety of dimension
at most `d` exactly when both ends have. -/
theorem hasCharDimLE_dSections_iff (hS : S.ShortExact) (h2 : isQuasicoherentDModule X S.X₂)
    (h3 : isQuasicoherentDModule X S.X₃) {d : ℕ} :
    (differentialFrameOn X hU c).HasCharDimLE (dSections S.X₂ U) d ↔
      (differentialFrameOn X hU c).HasCharDimLE (dSections S.X₁ U) d ∧
        (differentialFrameOn X hU c).HasCharDimLE (dSections S.X₃ U) d := by
  have := hS.mono_f
  have := hS.epi_g
  have : IsNoetherianRing Γ(X.left, U) := isNoetherianRing_sections hU
  have hi := app_injective_of_mono S.f U
  have hs := app_surjective_of_epi hU S.g h2 h3
  exact ⟨fun h => ⟨h.of_injective (dSectionsMap S.f U) hi, h.of_surjective (dSectionsMap S.g U) hs⟩,
    fun h => h.1.of_exact h.2 (dSectionsMap S.f U) hi (dSectionsMap S.g U) hs
      (exact_sections_of_shortExact hS U)⟩

/-- On a quasi-compact scheme a quasi-coherent `D_X`-module whose characteristic variety has in
each chart at most the dimension of the chart has finite length. -/
theorem hasFiniteLengthDModule_of_hasCharDimLE [CompactSpace X.left]
    (hM : isQuasicoherentDModule X M)
    (h : ∀ (U : X.left.Opens) (hU : IsAffineOpen U) (n : ℕ)
      (c : CoordinateSystem k Γ(X.left, U) (Fin n)),
      (differentialFrameOn X hU c).HasCharDimLE (dSections M U) n) :
    HasFiniteLengthDModule M := by
  choose V hxV hV m hc using exists_isAffineOpen_coordinateSystem X
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (V x : Set X.left))
    (fun x => (V x).isOpen) fun x _ => Set.mem_iUnion.2 ⟨x, hxV x⟩
  refine hasFiniteLengthDModule_of_cover hM (fun x : t => V x) (fun x => hV x)
    (eq_top_iff.2 fun x _ => ?_) fun x => ?_
  · obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
    exact Opens.mem_iSup.2 ⟨⟨y, hy⟩, hxy⟩
  · have := finiteType_sections (X := X) (hV x)
    exact (h _ (hV x) _ (hc x.1).some).isFiniteLength
      (isCoordinate_differentialFrameOn (hV x) _)

end ClassicalLanglands
