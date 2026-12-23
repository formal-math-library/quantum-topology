/-
The equivalence of hat complexes is symmetric and transitive, and makes their copies equivalent.
-/
import Canon.FloerAnalysis.HatComplex
import Canon.Lemmas.FloerAnalysis.ALG.AbsoluteGrading
import Canon.Lemmas.FloerAnalysis.ALG.HatPartners
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves

/-!
# Equivalence of hat complexes

## Main results

* `FloerAnalysis.AreHatEquivalent.refl`, `.symm`, `.trans`: the laws of the equivalence of hat
  complexes; `FloerAnalysis.AreHatEquivalentForGenericPaths.symm`, `.trans` the same for generic
  paths.
* `FloerAnalysis.areFilteredHomotopyEquivalent_unfiltered`: forgetting the levels.
* `FloerAnalysis.IsHatComplex.exists_equivalent_shiftComplex`: copies of the hat complexes of two
  equivalent diagrams are equivalent after shifts of grading and level, when every pair of
  generators has a relative degree and a class with one multiplicity at all basepoints.
-/

open scoped Manifold ContDiff

namespace FloerAnalysis

open HeegaardFloer GridConcordance

/-- Forgetting the levels keeps an equivalence. -/
theorem areFilteredHomotopyEquivalent_unfiltered {G G' : Type*}
    {d : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)} {deg : G → G → ℤ → Prop} {A : G → ℤ}
    {d' : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)} {deg' : G' → G' → ℤ → Prop} {A' : G' → ℤ}
    (e : AreFilteredHomotopyEquivalent d deg A d' deg' A') :
    AreFilteredHomotopyEquivalent d deg (fun _ => (0 : ℤ)) d' deg' (fun _ => (0 : ℤ)) :=
  e.map_levels (φ := fun _ => (0 : ℤ)) monotone_const

variable {D D' D'' : PointedDiagram}
  {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {J' : ℝ → ∀ x : SymmetricProductSpace D'.Surface D'.d,
    TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x}
  {J'' : ℝ → ∀ x : SymmetricProductSpace D''.Surface D''.d,
    TangentSpace 𝓘(ℝ, Fin D''.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D''.d → ℂ) x}
  {z : Finset D.Surface} {z' : Finset D'.Surface} {z'' : Finset D''.Surface}

/-- A hat complex is equivalent to itself as soon as it is a relatively graded complex and, when
filtered, levels exist and are not raised by the differential. -/
theorem AreHatEquivalent.refl
    (h : IsRelativelyGradedComplex (D.hatDifferential J) D.HasDegreeDifference fun _ => (0 : ℤ))
    (hz : D.VanishesOnPeriodic z → (∃ A : D.Generator → ℤ, D.IsLevel z A) ∧
      ∀ A : D.Generator → ℤ, D.IsLevel z A → ∀ x,
        ∀ y ∈ (D.hatDifferential J (Finsupp.single x 1)).support, A y ≤ A x) :
    AreHatEquivalent D J z D J z := by
  have := D.finite_generator
  have hp : HasFilteredPartners D J z D J z := fun hv => ⟨hv, (hz hv).1, fun A hA =>
    ⟨A, hA, AreFilteredHomotopyEquivalent.refl
      { d_comp_d := h.d_comp_d
        exists_grading := h.exists_grading
        deg_of_mem_support := h.deg_of_mem_support
        level_le_of_mem_support := (hz hv).2 A hA
        exists_level_le := (Set.finite_range A).bddAbove.imp fun _ hs x => hs ⟨x, rfl⟩ }⟩⟩
  exact ⟨AreFilteredHomotopyEquivalent.refl h, hp, hp⟩

/-- Equivalence of hat complexes is symmetric. -/
theorem AreHatEquivalent.symm (h : AreHatEquivalent D J z D' J' z') : AreHatEquivalent D' J' z' D J z :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

/-- Levels have partners through a middle diagram. -/
theorem HasFilteredPartners.trans (h : HasFilteredPartners D J z D' J' z')
    (h' : HasFilteredPartners D' J' z' D'' J'' z'') :
    HasFilteredPartners D J z D'' J'' z'' := fun hD => ⟨(h' (h hD).1).1, (h hD).2.1, fun A hA => by
  obtain ⟨A', hA', e⟩ := (h hD).2.2 A hA
  obtain ⟨A'', hA'', e'⟩ := (h' (h hD).1).2.2 A' hA'
  exact ⟨A'', hA'', e.trans e'⟩⟩

/-- Equivalence of hat complexes is transitive. -/
theorem AreHatEquivalent.trans (h : AreHatEquivalent D J z D' J' z')
    (h' : AreHatEquivalent D' J' z' D'' J'' z'') :
    AreHatEquivalent D J z D'' J'' z'' :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h'.2.2.trans h.2.2⟩

/-- Equivalence for generic paths is symmetric. -/
theorem AreHatEquivalentForGenericPaths.symm {data : AnalyticData D} {data' : AnalyticData D'}
    (h : AreHatEquivalentForGenericPaths data z data' z') :
    AreHatEquivalentForGenericPaths data' z' data z := by
  obtain ⟨P, P', hP, hP', he⟩ := h
  exact ⟨P', P, hP', hP, fun J' J hJ' hJ => (he J J' hJ hJ').symm⟩

/-- Equivalence for generic paths is transitive when two generic sets of paths of the middle
diagram meet. -/
theorem AreHatEquivalentForGenericPaths.trans {data : AnalyticData D} {data' : AnalyticData D'}
    {data'' : AnalyticData D''} (h : AreHatEquivalentForGenericPaths data z data' z')
    (h' : AreHatEquivalentForGenericPaths data' z' data'' z'')
    (hmeet : ∀ Q₁ Q₂, data'.HoldsForGenericPath Q₁ → data'.HoldsForGenericPath Q₂ →
      ∃ I, Q₁ I ∧ Q₂ I) :
    AreHatEquivalentForGenericPaths data z data'' z'' := by
  obtain ⟨P, Q₁, hP, hQ₁, he⟩ := h
  obtain ⟨Q₂, P'', hQ₂, hP'', he'⟩ := h'
  obtain ⟨I, hI₁, hI₂⟩ := hmeet Q₁ Q₂ hQ₁ hQ₂
  exact ⟨P, P'', hP, hP'', fun J J'' hJ hJ'' => (he J I hJ hI₁).trans (he' I J'' hI₂ hJ'')⟩

/-- Two integer levels for the same points differ by the same amount at generators that a class
with one multiplicity at all basepoints joins. -/
theorem PointedDiagram.IsLevel.sub_eq_sub {A B : D.Generator → ℤ} (hA : D.IsLevel z A)
    (hB : D.IsLevel z B) {x y : D.Generator}
    (hxy : ∃ (φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y) (c : ℤ) (n : D.Surface → ℤ),
      (∀ i, IsClassMultiplicity (Set.range ∘ D.lower) (Set.range ∘ D.upper) (D.w i) φ c) ∧
        ∀ p ∈ z, IsClassMultiplicity (Set.range ∘ D.lower) (Set.range ∘ D.upper) p φ (n p)) :
    A x - B x = A y - B y := by
  obtain ⟨φ, c, n, hw, hn⟩ := hxy
  have h1 := hA x y φ c n hw hn
  have h2 := hB x y φ c n hw hn
  omega

/-- Copies of the hat complexes of two equivalent filtered diagrams are equivalent after shifts of
grading and level, when every pair of generators of the diagrams has a relative degree and the
second diagram has between any two generators a class with one multiplicity at all basepoints and
multiplicities at the marked points. -/
theorem IsHatComplex.exists_equivalent_shiftComplex {C C' : FilteredComplex}
    (hC : IsHatComplex D J z C) (hC' : IsHatComplex D' J' z' C')
    (h : AreHatEquivalent D J z D' J' z') (hz : D.VanishesOnPeriodic z)
    (hdeg : ∀ x y, ∃ m, D.HasDegreeDifference x y m)
    (hdeg' : ∀ x y, ∃ m, D'.HasDegreeDifference x y m)
    (hconn : ∀ x y : D'.Generator,
      ∃ (φ : WhitneyClass (torus (Set.range ∘ D'.lower)) (torus (Set.range ∘ D'.upper))
        (x : SymmetricProductSpace D'.Surface D'.d) y) (c : ℤ) (n : D'.Surface → ℤ),
        (∀ i, IsClassMultiplicity (Set.range ∘ D'.lower) (Set.range ∘ D'.upper) (D'.w i) φ c) ∧
          ∀ p ∈ z', IsClassMultiplicity (Set.range ∘ D'.lower) (Set.range ∘ D'.upper) p φ (n p)) :
    ∃ c t : ℤ, C.Equivalent (shiftComplex C' c t) := by
  obtain ⟨e, heM, heA, hed⟩ := hC
  obtain ⟨e', heM', heA', hed'⟩ := hC'
  obtain ⟨A', hA', hequiv⟩ := (h.2.1 hz).2.2 _ heA
  obtain ⟨t, ht⟩ : ∃ t, ∀ x, A' (e' x) = C'.level x + t := by
    by_cases hne : Nonempty C'.Generator
    · obtain ⟨x₀⟩ := hne
      refine ⟨A' (e' x₀) - C'.level x₀, fun x => ?_⟩
      have := hA'.sub_eq_sub heA' (hconn (e' x) (e' x₀))
      simp only [Function.comp_apply, Equiv.symm_apply_apply] at this
      omega
    · exact ⟨0, fun x => absurd ⟨x⟩ hne⟩
  suffices hkey : AreFilteredHomotopyEquivalent C.d
      (fun x y m => C.maslov x - C.maslov y = m) C.level (shiftComplex C' 0 t).d
      (fun x y m => (shiftComplex C' 0 t).maslov x - (shiftComplex C' 0 t).maslov y = m)
      (shiftComplex C' 0 t).level by
    obtain ⟨c, hc⟩ := FloerAnalysis.exists_equivalent_shiftComplex hkey
    refine ⟨c, t, hc.trans ?_⟩
    exact FilteredComplex.Equivalent.of_generatorEquiv (Equiv.refl _)
      (fun x => by
        change C'.maslov x + c = C'.maslov x + 0 + c
        ring)
      (fun x => by
        change C'.level x + t = C'.level x + t + 0
        ring)
      fun x => Finsupp.mapDomain_id
  have h1 := hequiv.1
  have h2 := hequiv.2.1
  have hiff : ∀ x y m, C.maslov x - C.maslov y = m ↔ D.HasDegreeDifference (e x) (e y) m :=
    fun x y m => ⟨fun hm => by
      obtain ⟨m', hm'⟩ := hdeg (e x) (e y)
      obtain rfl : m' = m := (heM x y m' hm').symm.trans hm
      exact hm', heM x y m⟩
  have hiff' : ∀ x y m, C'.maslov x + 0 - (C'.maslov y + 0) = m ↔
      D'.HasDegreeDifference (e' x) (e' y) m :=
    fun x y m => ⟨fun hm => by
      obtain ⟨m', hm'⟩ := hdeg' (e' x) (e' y)
      obtain rfl : m' = m := by
        have := heM' x y m' hm'
        omega
      exact hm', fun hm => by
        have := heM' x y m hm
        omega⟩
  refine ((AreFilteredHomotopyEquivalent.of_generatorEquiv
    (isRelativelyGradedComplex_filteredComplex C) h1 e hiff (fun x => by simp) fun x => ?_).trans
      hequiv).trans (AreFilteredHomotopyEquivalent.of_generatorEquiv
        (isRelativelyGradedComplex_filteredComplex (shiftComplex C' 0 t)) h2 e' hiff'
        (fun x => ht x) fun x => ?_).symm
  all_goals
    refine Finsupp.ext fun y => ?_
  · rw [← e.apply_symm_apply y, Finsupp.mapDomain_apply e.injective, hed]
  · rw [← e'.apply_symm_apply y]
    exact (Finsupp.mapDomain_apply e'.injective _ _).trans (hed' x _)

end FloerAnalysis
