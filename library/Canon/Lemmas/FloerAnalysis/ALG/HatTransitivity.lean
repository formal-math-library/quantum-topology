/-
Equivalence of filtered hat complexes is transitive, as levels are rigid on each part.
-/
import Canon.FloerAnalysis.HatComplex
import Canon.Lemmas.FloerAnalysis.ALG.FilteredEquivalence
import Canon.Lemmas.FloerAnalysis.CLS.DiagramRealisation
import Canon.Lemmas.FloerAnalysis.CLS.DiagramRealisationOne
import Canon.Lemmas.FloerAnalysis.HAT.LevelExistence
import Canon.Lemmas.HeegaardFloer.DiagramClasses

/-!
# Transitivity of the equivalence of filtered hat complexes

Two generators with a relative degree are joined by a class with one multiplicity at all
basepoints, as periodic domains prescribe the multiplicities at the basepoints.  So two choices of
levels for one set of filtering points differ by one constant on each part of the relative
grading, and such a change on one side of an equivalence is followed by one on the other side.

## Main results

* `FloerAnalysis.AreFilteredHomotopyEquivalent.exists_add_levels`: levels shifted on each part.
* `FloerAnalysis.PointedDiagram.IsLevel.sub_eq_sub_of_hasDegreeDifference`: rigidity of levels.
* `FloerAnalysis.AreEquivalent.trans`, `FloerAnalysis.AreEquivalentForGenericPaths.trans`.
-/

open scoped Manifold ContDiff

open HeegaardFloer Set

namespace FloerAnalysis

section Algebra

variable {G G' : Type*} {d : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)}
  {deg : G → G → ℤ → Prop} {A : G → ℤ} {d' : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)}
  {deg' : G' → G' → ℤ → Prop} {A' : G' → ℤ}

/-- A shift of the levels that is constant on each part keeps a relatively graded filtered
complex with finitely many generators. -/
theorem IsRelativelyGradedComplex.add_levels [Finite G] (h : IsRelativelyGradedComplex d deg A)
    {s : G → ℤ}
    (hs : ∀ x y m, deg x y m → s x = s y) :
    IsRelativelyGradedComplex d deg fun x => A x + s x where
  d_comp_d := h.d_comp_d
  exists_grading := h.exists_grading
  deg_of_mem_support := h.deg_of_mem_support
  level_le_of_mem_support x y hy := by
    rw [hs x y 1 (h.deg_of_mem_support x y hy)]
    exact add_le_add_left (h.level_le_of_mem_support x y hy) _
  exists_level_le := (Set.finite_range fun x => A x + s x).bddAbove.imp fun _ hs x => hs ⟨x, rfl⟩

/-- A shift constant on each part of the second complex is met by one on the first, so that the
shifted filtered complexes are equivalent. -/
theorem AreFilteredHomotopyEquivalent.exists_add_levels [Finite G] [Finite G']
    (e : AreFilteredHomotopyEquivalent d deg A d' deg' A') {s' : G' → ℤ}
    (hs' : ∀ x y m, deg' x y m → s' x = s' y) :
    ∃ s : G → ℤ, (∀ x y m, deg x y m → s x = s y) ∧
      AreFilteredHomotopyEquivalent d deg (fun x => A x + s x) d' deg'
        (fun x => A' x + s' x) := by
  classical
  obtain ⟨h1, h2, f, g, h, h', R, hf, hg, hR, hh, hh', rest⟩ := e
  -- the shift of the part of a partner
  let P : G → ℤ → Prop := fun x t => ∃ y x' m, deg x y m ∧ R y x' ∧ s' x' = t
  have huniq : ∀ {x t u}, P x t → P x u → t = u := by
    rintro x t u ⟨y, x', m, hy, hR₁, rfl⟩ ⟨z, z', n, hz, hR₂, rfl⟩
    exact hs' x' z' (-m + n)
      ((hR y x' z z' _ hR₁ hR₂).1 (h1.deg_add y x z _ _ (h1.deg_symm x y m hy) hz))
  let s : G → ℤ := fun x => if hx : ∃ t, P x t then hx.choose else 0
  have hval : ∀ {x t}, P x t → s x = t := fun {x t} hx => by
    have hex : ∃ u, P x u := ⟨t, hx⟩
    simp only [s, dif_pos hex]
    exact huniq hex.choose_spec hx
  have hs : ∀ x y m, deg x y m → s x = s y := fun x y m hm => by
    by_cases hx : ∃ t, P x t
    · obtain ⟨t, ht⟩ := hx
      rw [hval ht]
      obtain ⟨z, x', n, hz, hRz, rfl⟩ := ht
      exact (hval ⟨z, x', _, h1.deg_add y x z _ _ (h1.deg_symm x y m hm) hz, hRz, rfl⟩).symm
    · by_cases hy : ∃ t, P y t
      · obtain ⟨t, z, x', n, hz, hRz, rfl⟩ := hy
        exact absurd ⟨_, z, x', _, h1.deg_add x y z _ _ hm hz, hRz, rfl⟩ hx
      · simp only [s, dif_neg hx, dif_neg hy]
  have hRs : ∀ {x x'}, R x x' → s x = s' x' := fun {x x'} hx =>
    hval ⟨x, x', 0, h1.deg_self x, hx, rfl⟩
  refine ⟨s, hs, h1.add_levels hs, h2.add_levels hs', f, g, h, h', R, fun x x' hx => ?_,
    fun x' x hx => ?_, hR, fun x y hy => ?_, fun x y hy => ?_, rest⟩
  · exact ⟨(hf x x' hx).1, add_le_add (hf x x' hx).2 (hRs (hf x x' hx).1).ge⟩
  · exact ⟨(hg x' x hx).1, add_le_add (hg x' x hx).2 (hRs (hg x' x hx).1).le⟩
  · exact ⟨(hh x y hy).1, add_le_add (hh x y hy).2 (hs y x 1 (hh x y hy).1).le⟩
  · exact ⟨(hh' x y hy).1, add_le_add (hh' x y hy).2 (hs' y x 1 (hh' x y hy).1).le⟩

end Algebra

namespace PointedDiagram

variable {D : PointedDiagram} {z : Finset D.Surface}

/-- Two generators joined by a class are joined by one with one multiplicity at all
basepoints. -/
theorem exists_isDomain_apply_w_eq {x y : D.Generator}
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y) :
    ∃ (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y) (f : D.Surface → ℤ) (c : ℤ),
      IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f ∧ ∀ i, f (D.w i) = c := by
  rcases Nat.lt_or_ge D.d 2 with h | h
  · have hd : D.d = 1 := by have := D.d_pos; omega
    obtain ⟨f, hf⟩ := exists_isDomain φ
    obtain ⟨g, hg, hgw⟩ := D.exists_isPeriodicDomain_apply_w fun m => -f (D.w m)
    obtain ⟨χ, c, hχ⟩ := exists_isDomain_add_of_isPeriodicDomain hd y.2 hg
    exact ⟨_, _, c, isDomain_juxtapose x.2 y.2 y.2 hf hχ, fun i => by simp [hgw]⟩
  · obtain ⟨ψ, f, hf, hw⟩ := exists_isDomain_apply_w h φ fun _ => 0
    exact ⟨ψ, f, 0, hf, hw⟩

/-- A class with one multiplicity at all basepoints gives a relative degree. -/
theorem exists_hasDegreeDifference_of_multiplicity {x y : D.Generator}
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : SymmetricProductSpace D.Surface D.d) y) {c : ℤ}
    (hc : ∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ c) :
    ∃ m, D.HasDegreeDifference x y m := by
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses φ
  exact ⟨_, φ, μ, fun _ => c, hμ, hc, rfl⟩

/-- A shift of levels that is constant on each part gives levels. -/
theorem IsLevel.add_of_forall_eq {A s : D.Generator → ℤ} (hA : D.IsLevel z A)
    (hs : ∀ x y m, D.HasDegreeDifference x y m → s x = s y) :
    D.IsLevel z fun x => A x + s x := fun x y φ c n hc hn => by
  obtain ⟨m, hm⟩ := exists_hasDegreeDifference_of_multiplicity φ hc
  simp only [hs x y m hm, add_sub_add_right_eq_sub]
  exact hA x y φ c n hc hn

/-- Two levels for points that filter differ by the same amount at generators with a relative
degree. -/
theorem IsLevel.sub_eq_sub_of_hasDegreeDifference (hv : D.VanishesOnPeriodic z)
    {A B : D.Generator → ℤ} (hA : D.IsLevel z A) (hB : D.IsLevel z B) {x y : D.Generator} {m : ℤ}
    (h : D.HasDegreeDifference x y m) : A x - B x = A y - B y := by
  obtain ⟨φ, -, -, -, -, -⟩ := h
  obtain ⟨ψ, f, c, hf, hw⟩ := exists_isDomain_apply_w_eq φ
  have hoff : ∀ {p : D.Surface}, p ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper →
      p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := fun hp => hp
  have hz := notMem_of_vanishes_periodic
    (disjoint_left.2 (by rintro _ ⟨i, rfl⟩; exact D.w_notMem i)) hv
  have hc : ∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) ψ c := fun i =>
    (hf _ (hoff (D.w_notMem i)) c).2 (hw i).symm
  have hn : ∀ p ∈ z, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) p ψ (f p) :=
    fun p hp => (hf _ (hoff (hz p hp)) _).2 rfl
  have h1 := hA x y ψ c f hc hn
  have h2 := hB x y ψ c f hc hn
  omega

end PointedDiagram

variable {D D' D'' : PointedDiagram}
  {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {J' : ℝ → ∀ x : SymmetricProductSpace D'.Surface D'.d,
    TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x}
  {J'' : ℝ → ∀ x : SymmetricProductSpace D''.Surface D''.d,
    TangentSpace 𝓘(ℝ, Fin D''.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D''.d → ℂ) x}
  {z : Finset D.Surface} {z' : Finset D'.Surface} {z'' : Finset D''.Surface}

/-- Equivalence of filtered hat complexes is transitive. -/
theorem AreEquivalent.trans (h : AreEquivalent D J z D' J' z')
    (h' : AreEquivalent D' J' z' D'' J'' z'') : AreEquivalent D J z D'' J'' z'' := by
  obtain ⟨hv, hv', A, A₁, hA, hA₁, e⟩ := h
  obtain ⟨-, hv'', A₂, A'', hA₂, hA'', e'⟩ := h'
  have := D.finite_generator
  have := D'.finite_generator
  obtain ⟨s, hs, he⟩ := e.exists_add_levels (s' := fun x => A₂ x - A₁ x) fun x y m hm =>
    hA₂.sub_eq_sub_of_hasDegreeDifference hv' hA₁ hm
  simp only [add_sub_cancel] at he
  exact ⟨hv, hv'', _, A'', hA.add_of_forall_eq hs, hA'', he.trans e'⟩

/-- Equivalence of filtered hat complexes for generic paths is transitive when two generic sets of
paths of the middle diagram meet. -/
theorem AreEquivalentForGenericPaths.trans {data : AnalyticData D} {data' : AnalyticData D'}
    {data'' : AnalyticData D''} (h : AreEquivalentForGenericPaths data z data' z')
    (h' : AreEquivalentForGenericPaths data' z' data'' z'')
    (hmeet : ∀ Q₁ Q₂, data'.HoldsForGenericPath Q₁ → data'.HoldsForGenericPath Q₂ →
      ∃ I, Q₁ I ∧ Q₂ I) :
    AreEquivalentForGenericPaths data z data'' z'' := by
  obtain ⟨P, Q₁, hP, hQ₁, he⟩ := h
  obtain ⟨Q₂, P'', hQ₂, hP'', he'⟩ := h'
  obtain ⟨I, hI₁, hI₂⟩ := hmeet Q₁ Q₂ hQ₁ hQ₂
  exact ⟨P, P'', hP, hP'', fun J J'' hJ hJ'' => (he J I hJ hI₁).trans (he' I J'' hI₂ hJ'')⟩

end FloerAnalysis
