/-
A pointed diagram with its two families of circles interchanged.
-/
import Canon.FloerAnalysis.HatComplex
import Canon.Lemmas.FloerAnalysis.ALG.FilteredEquivalence
import Canon.Lemmas.FloerAnalysis.ALG.HatPartners
import Canon.Lemmas.FloerAnalysis.ALG.RelativeGradingLaws
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves
import Canon.Lemmas.FloerAnalysis.HAT.Differential
import Canon.Lemmas.FloerAnalysis.ISO.DualEquivalence
import Canon.Lemmas.FloerAnalysis.ISO.DualPath
import Canon.Lemmas.FloerAnalysis.Multi.CrossingTransfer

/-!
# Interchanging the two families of a pointed diagram

The diagram `(Σ, β, α, w)` has the generators of `(Σ, α, β, w)`, the opposite relative grading and
levels, and for the reversed path the transposed hat differential.  So an equivalence of hat
complexes of two diagrams gives one of the interchanged diagrams.  This turns statements about
moves of the upper circles into statements about moves of the lower circles.

## Main results

* `FloerAnalysis.Duality.dual`: the interchanged diagram, with
  `isAdmissible_dual`, `vanishesOnPeriodic_dual_iff`, `hasDegreeDifference_dual_iff`,
  `isLevel_dual_iff`, `hatDifferential_dual_apply`.
* `FloerAnalysis.Duality.areEquivalent_of_dual`,
  `FloerAnalysis.Duality.areEquivalentForGenericPaths_of_dual`: equivalences transfer.
-/

noncomputable section

open Set HeegaardFloer
open scoped Manifold ContDiff

namespace FloerAnalysis.Duality

/-- The diagram with the lower and the upper circles interchanged. -/
abbrev dual (D : PointedDiagram) : PointedDiagram where
  genus := D.genus
  k := D.k
  d := D.d
  d_add_one := D.d_add_one
  d_pos := D.d_pos
  Surface := D.Surface
  topology := D.topology
  chartedSpace := D.chartedSpace
  riemannSurface := D.riemannSurface
  nonemptySurface := D.nonemptySurface
  isOfType := D.isOfType
  lower := D.upper
  upper := D.lower
  w := D.w
  lower_isSmoothEmbedding := D.upper_isSmoothEmbedding
  upper_isSmoothEmbedding := D.lower_isSmoothEmbedding
  lower_disjoint := D.upper_disjoint
  upper_disjoint := D.lower_disjoint
  transverse := crosses_symm D.transverse
  w_injective := D.w_injective
  w_notMem m h := D.w_notMem m h.symm
  lower_component := D.upper_component
  upper_component := D.lower_component

/-- The data of a diagram serve the interchanged one. -/
abbrev dualData {D : PointedDiagram} (A : AnalyticData D) : AnalyticData (dual D) where
  marked := A.marked
  nearDiagonal := A.nearDiagonal
  metric := A.metric
  isData := A.exists_isNearlySymmetric.elim fun _ h => (isNearlySymmetric_swap.2 h).1
  meetsEveryRegion := by
    have h := A.meetsEveryRegion
    unfold MeetsEveryRegion at h ⊢
    simpa only [union_comm ((range ∘ (dual D).lower) _)] using h
  disjoint_closure := union_comm (torus (range ∘ D.lower)) _ ▸ A.disjoint_closure
  w_mem := A.w_mem

variable (D : PointedDiagram)

/-- A generator of the interchanged diagram as a generator of the diagram. -/
def dualGenerator : (dual D).Generator ≃ D.Generator :=
  Equiv.setCongr (inter_comm _ _)

/-- Admissibility does not depend on the order of the families. -/
theorem isAdmissible_dual (h : D.IsAdmissible) : (dual D).IsAdmissible :=
  fun φ hφ hpos y hy =>
    h φ (isPeriodicDomain_swap hφ) (fun x hx => hpos x (by rwa [union_comm])) y
      (by rwa [union_comm])

/-- Filtering does not depend on the order of the families. -/
theorem vanishesOnPeriodic_dual_iff (z : Finset D.Surface) :
    (dual D).VanishesOnPeriodic z ↔ D.VanishesOnPeriodic z :=
  ⟨fun h P hP => h P (isPeriodicDomain_swap hP), fun h P hP => h P (isPeriodicDomain_swap hP)⟩

/-- The relative degree of the interchanged diagram is the opposite one. -/
theorem hasDegreeDifference_dual_iff (x y : (dual D).Generator) (m : ℤ) :
    (dual D).HasDegreeDifference x y m ↔
      D.HasDegreeDifference (dualGenerator D y) (dualGenerator D x) m := by
  have hμ := fun φ μ => hasClassMaslovIndex_classEquiv_iff
    (x := (y : SymmetricProductSpace D.Surface D.d))
    (y := (x : SymmetricProductSpace D.Surface D.d))
    (q := SymmetricProductSpace.mk (S := D.Surface) (d := D.d))
    (fun p p' => SymmetricProductSpace.mk_eq_mk_iff p p') D.isCurveFamily_lower
    D.isCurveFamily_upper
    D.crosses φ μ
  constructor
  · rintro ⟨φ, μ, nw, h1, h2, rfl⟩
    obtain ⟨ψ, rfl⟩ := classEquiv.surjective φ
    exact ⟨ψ, μ, nw, (hμ ψ μ).1 h1,
      fun i => (hasClassMultiplicity_classEquiv_iff ψ _).1 (h2 i), rfl⟩
  · rintro ⟨φ, μ, nw, h1, h2, rfl⟩
    exact ⟨classEquiv φ, μ, nw, (hμ φ μ).2 h1,
      fun i => (hasClassMultiplicity_classEquiv_iff φ _).2 (h2 i), rfl⟩

/-- The levels of the interchanged diagram are the opposite ones. -/
theorem isLevel_dual_iff {Γ : Type*} [AddCommGroupWithOne Γ] (z : Finset D.Surface)
    (A : D.Generator → Γ) :
    (dual D).IsLevel z (fun x => -A (dualGenerator D x)) ↔ D.IsLevel z A := by
  constructor
  · intro h x y φ c n hc hn
    have := h ((dualGenerator D).symm y) ((dualGenerator D).symm x) (classEquiv φ) c n
      (fun i => (hasClassMultiplicity_classEquiv_iff φ _).2 (hc i))
      fun p hp => (hasClassMultiplicity_classEquiv_iff φ _).2 (hn p hp)
    simp only [Equiv.apply_symm_apply, neg_sub_neg] at this
    exact this
  · intro h x y φ c n hc hn
    obtain ⟨ψ, rfl⟩ := classEquiv.surjective φ
    rw [neg_sub_neg]
    exact h (dualGenerator D y) (dualGenerator D x) ψ c n
      (fun i => (hasClassMultiplicity_classEquiv_iff ψ _).1 (hc i))
      fun p hp => (hasClassMultiplicity_classEquiv_iff ψ _).1 (hn p hp)

variable (J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
  TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x)

/-- For the reversed path the differential of the interchanged diagram is the transpose. -/
theorem hatDifferential_dual_apply (x y : (dual D).Generator) :
    (dual D).hatDifferential (reversePath 𝓘(ℝ, Fin D.d → ℂ) J) (Finsupp.single x 1) y =
      D.hatDifferential J (Finsupp.single (dualGenerator D y) 1) (dualGenerator D x) := by
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ D.lower) ∩
      torus.model SymmetricProductSpace.mk (range ∘ D.upper)) := D.finite_generator
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ D.upper) ∩
      torus.model SymmetricProductSpace.mk (range ∘ D.lower)) := (dual D).finite_generator
  refine (HatDifferential.single_apply _ _).trans
    (Eq.trans ?_ (HatDifferential.single_apply _ _).symm)
  refine diskCount_reverse (fun p p' => SymmetricProductSpace.mk_eq_mk_iff p p')
    D.isCurveFamily_lower D.isCurveFamily_upper D.crosses fun φ => ?_
  refine and_congr (forall_congr' fun μ => imp_congr (hasClassMaslovIndex_classEquiv_iff
    (fun p p' => SymmetricProductSpace.mk_eq_mk_iff p p') D.isCurveFamily_lower
    D.isCurveFamily_upper
    D.crosses φ μ) Iff.rfl) ?_
  exact forall_congr' fun i => forall_congr' fun n =>
    iff_congr (hasClassMultiplicity_classEquiv_iff φ n) Iff.rfl

variable {D}

/-- A bijection of the generators carries the laws of a relatively graded complex along. -/
theorem isRelativelyGradedComplex_of_generatorEquiv {G G' Γ : Type*} [Preorder Γ]
    {d : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)} {deg : G → G → ℤ → Prop} {A : G → Γ}
    {d' : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)} {deg' : G' → G' → ℤ → Prop} {A' : G' → Γ}
    (h : IsRelativelyGradedComplex d deg A) (σ : G ≃ G')
    (hdeg : ∀ x y m, deg x y m ↔ deg' (σ x) (σ y) m) (hA : ∀ x, A' (σ x) = A x)
    (hd : ∀ x, Finsupp.mapDomain σ (d (Finsupp.single x 1)) = d' (Finsupp.single (σ x) 1)) :
    IsRelativelyGradedComplex d' deg' A' := by
  have hall : ∀ w, Finsupp.mapDomain σ (d w) = d' (Finsupp.mapDomain σ w) := fun w => by
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add w₁ w₂ h₁ h₂ => simp only [Finsupp.mapDomain_add, map_add, h₁, h₂]
    | single a c =>
      rw [← Finsupp.smul_single_one, map_smul, Finsupp.mapDomain_smul, hd,
        Finsupp.mapDomain_smul, Finsupp.mapDomain_single, map_smul]
  have hsupp : ∀ x y, σ y ∈ (d' (Finsupp.single (σ x) 1)).support →
      y ∈ (d (Finsupp.single x 1)).support := fun x y hy => by
    rwa [Finsupp.mem_support_iff, ← hd, Finsupp.mapDomain_apply σ.injective,
      ← Finsupp.mem_support_iff] at hy
  exact
    { d_comp_d := Counts.ext_entries fun u v => by
        obtain ⟨u, rfl⟩ := σ.surjective u
        rw [LinearMap.comp_apply, ← hd u, ← hall, ← LinearMap.comp_apply, h.d_comp_d]
        simp
      exists_grading := exists_grading_of_laws (fun x => by
        obtain ⟨x, rfl⟩ := σ.surjective x
        exact (hdeg x x 0).1 (h.deg_self x))
        (fun x y m hm => by
        obtain ⟨x, rfl⟩ := σ.surjective x
        obtain ⟨y, rfl⟩ := σ.surjective y
        exact (hdeg y x _).1 (h.deg_symm x y m ((hdeg x y m).2 hm)))
        fun x y z m n hm hn => by
        obtain ⟨x, rfl⟩ := σ.surjective x
        obtain ⟨y, rfl⟩ := σ.surjective y
        obtain ⟨z, rfl⟩ := σ.surjective z
        exact (hdeg x z _).1 (h.deg_add x y z m n ((hdeg x y m).2 hm) ((hdeg y z n).2 hn))
      deg_of_mem_support := fun x y hy => by
        obtain ⟨x, rfl⟩ := σ.surjective x
        obtain ⟨y, rfl⟩ := σ.surjective y
        exact (hdeg x y 1).1 (h.deg_of_mem_support x y (hsupp x y hy))
      level_le_of_mem_support := fun x y hy => by
        obtain ⟨x, rfl⟩ := σ.surjective x
        obtain ⟨y, rfl⟩ := σ.surjective y
        rw [hA, hA]
        exact h.level_le_of_mem_support x y (hsupp x y hy)
      exists_level_le := h.exists_level_le.imp fun s hs => σ.surjective.forall.2 fun x => by
        rw [hA]
        exact hs x }

/-- An equivalence of two filtered hat complexes gives one of the interchanged diagrams with the
opposite levels. -/
theorem areFilteredHomotopyEquivalent_of_dual {D' : PointedDiagram}
    {J' : ℝ → ∀ x : SymmetricProductSpace D'.Surface D'.d,
      TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x}
    {B : (dual D).Generator → ℤ} {B' : (dual D').Generator → ℤ}
    (e : AreFilteredHomotopyEquivalent
      ((dual D).hatDifferential (reversePath 𝓘(ℝ, Fin D.d → ℂ) J)) (dual D).HasDegreeDifference B
      ((dual D').hatDifferential (reversePath 𝓘(ℝ, Fin D'.d → ℂ) J'))
      (dual D').HasDegreeDifference B') :
    AreFilteredHomotopyEquivalent (D.hatDifferential J) D.HasDegreeDifference
      (fun x => -B ((dualGenerator D).symm x)) (D'.hatDifferential J') D'.HasDegreeDifference
      fun x => -B' ((dualGenerator D').symm x) := by
  have key : ∀ {E : PointedDiagram}
      {K : ℝ → ∀ x : SymmetricProductSpace E.Surface E.d,
        TangentSpace 𝓘(ℝ, Fin E.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin E.d → ℂ) x}
      {C : (dual E).Generator → ℤ},
      IsRelativelyGradedComplex ((dual E).hatDifferential (reversePath 𝓘(ℝ, Fin E.d → ℂ) K))
        (dual E).HasDegreeDifference C →
      haveI := (dual E).finite_generator
      AreFilteredHomotopyEquivalent
        (transpose ((dual E).hatDifferential (reversePath 𝓘(ℝ, Fin E.d → ℂ) K)))
        (fun x y m => (dual E).HasDegreeDifference y x m) (fun x => -C x)
        (E.hatDifferential K) E.HasDegreeDifference fun x => -C ((dualGenerator E).symm x) := by
    intro E K C h
    have := (dual E).finite_generator
    have hd : ∀ u v, transpose ((dual E).hatDifferential (reversePath 𝓘(ℝ, Fin E.d → ℂ) K))
        (Finsupp.single u 1) v =
        E.hatDifferential K (Finsupp.single (dualGenerator E u) 1) (dualGenerator E v) :=
      fun u v => by rw [transpose_single_apply, hatDifferential_dual_apply]
    have hmap : ∀ u, Finsupp.mapDomain (dualGenerator E)
        (transpose ((dual E).hatDifferential (reversePath 𝓘(ℝ, Fin E.d → ℂ) K))
          (Finsupp.single u 1)) =
        E.hatDifferential K (Finsupp.single (dualGenerator E u) 1) := fun u => by
      refine Finsupp.ext fun v => ?_
      rw [← (dualGenerator E).apply_symm_apply v,
        Finsupp.mapDomain_apply (dualGenerator E).injective, hd]
    have h' := isRelativelyGradedComplex_dual h
    have hdeg := fun x y m => hasDegreeDifference_dual_iff E y x m
    have hlev : ∀ x, -C ((dualGenerator E).symm (dualGenerator E x)) = -C x := fun x => by simp
    exact AreFilteredHomotopyEquivalent.of_generatorEquiv h'
      (isRelativelyGradedComplex_of_generatorEquiv h' (dualGenerator E) hdeg hlev hmap)
      (dualGenerator E) hdeg hlev hmap
  have := (dual D).finite_generator
  have := (dual D').finite_generator
  exact ((key e.1).symm.trans (areFilteredHomotopyEquivalent_dual e)).trans (key e.2.1)

variable {D' : PointedDiagram} {J}
  {J' : ℝ → ∀ x : SymmetricProductSpace D'.Surface D'.d,
    TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x}
  {z : Finset D.Surface} {z' : Finset D'.Surface}

/-- Partners of levels for the interchanged diagrams give partners for the diagrams. -/
theorem hasFilteredPartners_of_dual
    (h : HasFilteredPartners (dual D) (reversePath 𝓘(ℝ, Fin D.d → ℂ) J) z (dual D')
      (reversePath 𝓘(ℝ, Fin D'.d → ℂ) J') z') :
    HasFilteredPartners D J z D' J' z' := fun hv => by
  obtain ⟨hv', ⟨B, hB⟩, hpartner⟩ := h ((vanishesOnPeriodic_dual_iff D z).2 hv)
  refine ⟨(vanishesOnPeriodic_dual_iff D' z').1 hv',
    ⟨fun x => -B ((dualGenerator D).symm x), (isLevel_dual_iff D z _).1 ?_⟩, fun A hA => ?_⟩
  · simpa using hB
  obtain ⟨B', hB', e⟩ := hpartner _ ((isLevel_dual_iff D z A).2 hA)
  refine ⟨fun x => -B' ((dualGenerator D').symm x), (isLevel_dual_iff D' z' _).1 ?_, ?_⟩
  · simpa using hB'
  · simpa using areFilteredHomotopyEquivalent_of_dual J e

/-- **Interchanging the families**: if the interchanged diagrams have equivalent hat complexes
for the reversed paths, the diagrams have equivalent hat complexes. -/
theorem areEquivalent_of_dual
    (h : AreHatEquivalent (dual D) (reversePath 𝓘(ℝ, Fin D.d → ℂ) J) z (dual D')
      (reversePath 𝓘(ℝ, Fin D'.d → ℂ) J') z') :
    AreHatEquivalent D J z D' J' z' :=
  ⟨by simpa using areFilteredHomotopyEquivalent_of_dual J h.1, hasFilteredPartners_of_dual h.2.1,
    hasFilteredPartners_of_dual h.2.2⟩

/-- If the interchanged diagrams have equivalent hat complexes for generic paths, so have the
diagrams. -/
theorem areEquivalentForGenericPaths_of_dual {data : AnalyticData D} {data' : AnalyticData D'}
    (h : AreHatEquivalentForGenericPaths (dualData data) z (dualData data') z') :
    AreHatEquivalentForGenericPaths data z data' z' := by
  obtain ⟨P, P', hP, hP', he⟩ := h
  exact ⟨_, _, holdsForGenericPath_reverse hP, holdsForGenericPath_reverse hP',
    fun _ _ hJ hJ' => areEquivalent_of_dual (he _ _ hJ hJ')⟩

end FloerAnalysis.Duality
