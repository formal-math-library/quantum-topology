import Canon.AlgebraicGeometry.IndCoh.SingularSupport
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic

open CategoryTheory Limits TopologicalSpace Polynomial ZeroObject

namespace ConstructibleWidening.HalfPlaneStrata

attribute [local instance] HasDerivedCategory.standard

/-- `ℂ` with its analytic (metric) topology, as a topological space: the complex points
of the affine line over `ℂ`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §B.4.1, unnumbered.
Catalogue: rt-def-constructible-sheaf-7. -/
noncomputable abbrev complexLine : TopCat.{0} := TopCat.of ℂ

/-- The open upper half-plane `{z | 0 < Im z}`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §B.4.1, unnumbered.
Catalogue: rt-def-constructible-sheaf-7. -/
def halfPlane : Set complexLine := {z : ℂ | 0 < z.im}

/-- The admissible strata of the probe, the two half-planes `{Im z > 0}`, `{Im z ≤ 0}`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §B.4.1, unnumbered.
Catalogue: rt-def-constructible-sheaf-7. -/
def halfPlaneStrata : Set (Set complexLine) := {halfPlane, halfPlaneᶜ}

/-- A zero sheaf of `ℚ`-vector spaces is locally constant with finite-dimensional stalks.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §B.4.1, unnumbered.
Catalogue: rt-def-constructible-sheaf-7. -/
theorem isLocallyConstant_of_isZero {Y : TopCat.{0}} (F : Y.Sheaf (ModuleCat.{0} ℚ))
    (hF : IsZero F) :
    F.IsLocallyConstant ∧ ∀ y : Y, Module.Finite ℚ (F.presheaf.stalk y) := by
  have hv : IsZero F.presheaf := Functor.map_isZero (TopCat.Sheaf.forget _ Y) hF
  refine ⟨fun y ↦ ⟨⊤, trivial, ?_⟩, fun y ↦ ?_⟩
  · have h1 : IsZero ((⊤ : Opens Y).sheafRestrict.obj F) :=
      IsZero.of_full_of_faithful_of_isZero (sheafToPresheaf _ _) _
        (Functor.isZero _ fun _ ↦ hv.obj _)
    have := (constantSheafAdj (Opens.grothendieckTopology (⊤ : Opens Y)) (ModuleCat.{0} ℚ)
      terminalIsTerminal).isLeftAdjoint
    have h2 : IsZero ((constantSheaf (Opens.grothendieckTopology (⊤ : Opens Y))
        (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ PUnit)) :=
      Functor.map_isZero _ (ModuleCat.isZero_of_subsingleton _)
    exact Sheaf.isConstant_of_iso _ (h1.iso h2)
  · have h : IsZero (F.presheaf.stalk y) :=
      Functor.map_isZero (TopCat.Presheaf.stalkFunctor _ y) hv
    have : Subsingleton (F.presheaf.stalk y) := ModuleCat.subsingleton_of_isZero h
    infer_instance

/-- Fact (1), the declaration at the instance: on `X = ℂ` with the half-planes as admissible
strata, the zero complex is constructible, by the partition `ℂ = {Im z > 0} ⊔ {Im z ≤ 0}`.
Degenerate in `K` (`K = 0`); the strata are the point of the probe.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §B.4.1, unnumbered.
Catalogue: rt-def-constructible-sheaf-7. -/
theorem isAnalyticConstructible_zero :
    TopCat.Sheaf.IsAnalyticConstructible (k := ℚ) halfPlaneStrata
      (0 : DerivedCategory (complexLine.Sheaf (ModuleCat.{0} ℚ))) := by
  refine ⟨⟨0, 0, fun i _ ↦ Functor.map_isZero _ (isZero_zero _)⟩, halfPlaneStrata,
    (Set.finite_singleton _).insert _, subset_rfl, ?_, ?_, fun i s _ ↦ isLocallyConstant_of_isZero _
      (Functor.map_isZero _ (Functor.map_isZero _ (isZero_zero _)))⟩
  · rintro s (rfl | rfl) t (rfl | rfl) hst
    · exact absurd rfl hst
    · exact disjoint_compl_right
    · exact disjoint_compl_left
    · exact absurd rfl hst
  · rw [halfPlaneStrata, Set.sUnion_pair, Set.union_compl_self]

/-- The Zariski-closed subsets of the affine line `𝔸¹(ℂ) = ℂ`, the common zero loci of
families of polynomials.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §B.4.1, unnumbered.
Catalogue: rt-def-constructible-sheaf-7. -/
def zariskiClosed : Set (Set ℂ) := {F | ∃ T : Set ℂ[X], F = {z | ∀ p ∈ T, p.eval z = 0}}

/-- The Zariski-locally-closed subsets of `𝔸¹(ℂ) = ℂ`, the sets `U ∩ F` with `U`
Zariski-open and `F` Zariski-closed: the admissible strata of the source for `X = 𝔸¹`.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §B.4.1, unnumbered.
Catalogue: rt-def-constructible-sheaf-7. -/
def zariskiLocallyClosed : Set (Set ℂ) :=
  {s | ∃ U F : Set ℂ, Uᶜ ∈ zariskiClosed ∧ F ∈ zariskiClosed ∧ s = U ∩ F}

/-- A Zariski-closed subset of `ℂ` is all of `ℂ` or finite (a non-zero polynomial has
finitely many roots).
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §B.4.1, unnumbered.
Catalogue: rt-def-constructible-sheaf-7. -/
theorem eq_univ_or_finite_of_mem_zariskiClosed {F : Set ℂ} (hF : F ∈ zariskiClosed) :
    F = Set.univ ∨ F.Finite := by
  obtain ⟨T, rfl⟩ := hF
  by_cases h : ∀ p ∈ T, p = 0
  · left
    exact Set.eq_univ_of_forall fun z p hp ↦ by rw [h p hp, eval_zero]
  · right
    obtain ⟨p, hp, hp0⟩ := not_forall₂.1 h
    exact (finite_setOfPred_isRoot hp0).subset fun z hz ↦ hz p hp

/-- A Zariski-locally-closed subset of `ℂ` is finite or has finite complement.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §B.4.1, unnumbered.
Catalogue: rt-def-constructible-sheaf-7. -/
theorem finite_or_finite_compl_of_mem_zariskiLocallyClosed {s : Set ℂ}
    (hs : s ∈ zariskiLocallyClosed) : s.Finite ∨ sᶜ.Finite := by
  obtain ⟨U, F, hU, hF, rfl⟩ := hs
  rcases eq_univ_or_finite_of_mem_zariskiClosed hF with rfl | hF
  · rw [Set.inter_univ]
    rcases eq_univ_or_finite_of_mem_zariskiClosed hU with hU | hU
    · left
      rw [← compl_compl U, hU, Set.compl_univ]
      exact Set.finite_empty
    · exact Or.inr hU
  · exact Or.inl (hF.subset Set.inter_subset_right)

/-- Fact (2), the dropped assumption fails at the instance: the upper half-plane is one of the
admissible strata of the instance, and it is not Zariski-locally-closed in `ℂ` (it is infinite, and
so is its complement), so the strata are not the Zariski-locally-closed subsets, as the source
requires.
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §B.4.1, unnumbered.
Catalogue: rt-def-constructible-sheaf-7. -/
theorem halfPlaneStrata_not_subset_zariskiLocallyClosed :
    halfPlane ∈ halfPlaneStrata ∧ ¬ halfPlaneStrata ⊆ zariskiLocallyClosed := by
  refine ⟨Set.mem_insert _ _, fun hsub ↦ ?_⟩
  rcases finite_or_finite_compl_of_mem_zariskiLocallyClosed (hsub (Set.mem_insert _ _)) with
    h | h
  · refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ (n : ℂ) + Complex.I) ?_ ?_ h
    · intro m n hmn
      have := congrArg Complex.re hmn
      simpa using this
    · intro n
      change 0 < ((n : ℂ) + Complex.I).im
      simp
  · refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ (n : ℂ)) ?_ ?_ h
    · exact Nat.cast_injective
    · intro n hn
      change 0 < (n : ℂ).im at hn
      simp at hn

end ConstructibleWidening.HalfPlaneStrata
