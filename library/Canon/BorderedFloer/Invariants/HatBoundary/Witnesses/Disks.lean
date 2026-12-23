/-
The disks that the hat differential of a diagram counts, and the broken disks of its square.
-/
import Canon.BorderedFloer.Invariants.HatBoundary.Witnesses.Bigons
import Canon.Lemmas.FloerAnalysis.CLS.JuxtaposeClass
import Canon.Lemmas.FloerAnalysis.EN.Domain
import Canon.Lemmas.FloerAnalysis.HS.NiceCounts
import Canon.Lemmas.FloerAnalysis.INV.GenusZero

/-!
# The disks that the hat differential counts

If finitely many disks are counted, the coefficients of the differential are their numbers, and the
coefficients of its square are the numbers of broken disks.  These are sorted by the classes of
index two that miss the basepoint, so the square is zero if each of these has an even number of
them.  The class of a counted disk has no negative multiplicity.

## Main definitions

* `BorderedFloer.HatBoundaryModels.countedDisks`, `BorderedFloer.HatBoundaryModels.brokenDisks`.

## Main results

* `BorderedFloer.HatBoundaryModels.hatBoundaryMap_apply_eq_ncard`: the coefficients.
* `BorderedFloer.HatBoundaryModels.hatBoundaryMap_comp_self_eq_zero`: the square.
* `BorderedFloer.HatBoundaryModels.exists_nonneg_isDomain`: positivity.
-/

open scoped Manifold ContDiff
open HeegaardFloer FloerAnalysis Set

namespace BorderedFloer.HatBoundaryModels

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram o}

/-- The disks from `x` to `y`, up to translation, in the classes of index one that miss the
basepoint. -/
def countedDisks (J : D.StructurePath) (x y : D.Generator) :
    Set (Set C(Metric.closedBall (0 : ℂ) 1, D.SymProduct)) :=
  {O | ∃ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1,
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
    IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint φ 0 ∧
    O ∈ unparametrizedModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ}

/-- The broken disks of the class `φ` from `x` to `z`: a counted disk from `x` to some `y` and one
from `y` to `z`, whose classes compose to `φ`. -/
def brokenDisks (J : D.StructurePath) {x z : D.Generator}
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 z.1) :
    Set (D.Generator × Set C(Metric.closedBall (0 : ℂ) 1, D.SymProduct) ×
      Set C(Metric.closedBall (0 : ℂ) 1, D.SymProduct)) :=
  {p | p.2.1 ∈ countedDisks J x p.1 ∧ p.2.2 ∈ countedDisks J p.1 z ∧
    ∃ (φ₁ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 p.1.1)
      (φ₂ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p.1.1 z.1),
      p.2.1 ∈ unparametrizedModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 p.1.1 φ₁ ∧
      p.2.2 ∈ unparametrizedModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) p.1.1 z.1 φ₂ ∧ juxtapose φ₁ φ₂ = φ}

/-- The basepoint lies off the circles. -/
theorem basepoint_mem_offCurves (D : AnalyticDiagram o) :
    D.basepoint ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := by
  have hw := DiagramClasses.basepoint_notMem D.isDiagram (a := D.lower) (b := D.upper)
    (fun _ _ => ⟨rfl, rfl⟩) (w' := fun _ => D.basepoint) (fun _ => rfl) 0
  rintro (h | h)
  · exact (mem_iUnion.1 h).elim fun i => (hw i).1
  · exact (mem_iUnion.1 h).elim fun i => (hw i).2

variable {J : D.StructurePath}

/-- If `φ` is the one class from `x` to `y` that has index one and misses the basepoint, the
coefficient is the number of its disks. -/
theorem hatBoundaryMap_apply_of_unique {x y : D.Generator}
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
    (hφ : ∀ ψ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ 1 ∧
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint ψ 0 ↔ ψ = φ) :
    D.hatBoundaryMap J (Finsupp.single x 1) y =
      (unparametrizedModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ).ncard := by
  have hu := fun ψ => (and_congr (forall_isMaslovIndex_iff ψ 1)
    (forall_isClassMultiplicity_iff ψ 0)).trans (hφ ψ)
  rw [hatBoundaryMap_single_apply]
  simp_rw [hu]
  exact finsum_mem_singleton

/-- If the differential is zero, the dimension of its homology is the number of generators. -/
theorem finrank_homology_of_eq_zero (h : D.hatBoundaryMap J = 0) :
    Module.finrank (ZMod 2) (differentialHomology (D.hatBoundaryMap J)) = Nat.card D.Generator := by
  have := AnalyticBridge.finite_generator D
  have := Fintype.ofFinite D.Generator
  obtain ⟨e⟩ := INV.nonempty_differentialHomology_zero h
  exact e.finrank_eq.trans ((Module.finrank_finsupp_self _).trans Nat.card_eq_fintype_card.symm)

/-- If finitely many disks are counted, the coefficients are their numbers. -/
theorem hatBoundaryMap_apply_eq_ncard {x y : D.Generator} (h : (countedDisks J x y).Finite) :
    D.hatBoundaryMap J (Finsupp.single x 1) y = (countedDisks J x y).ncard := by
  classical
  set P := fun φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 =>
    unparametrizedModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ
  set s : Set (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) :=
    {φ | IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint φ 0 ∧ (P φ).Nonempty}
  have hsub : ∀ φ ∈ s, P φ ⊆ countedDisks J x y := fun φ hφ O hO => ⟨φ, hφ.1, hφ.2.1, hO⟩
  have hU : ⋃ φ ∈ s, P φ = countedDisks J x y :=
    Subset.antisymm (iUnion₂_subset hsub) fun O ⟨φ, hμ, hn, hO⟩ =>
      mem_iUnion₂.2 ⟨φ, ⟨hμ, hn, O, hO⟩, hO⟩
  have hs : s.Finite := by
    choose! O hO using fun φ (hφ : φ ∈ s) => hφ.2.2
    exact Finite.of_injOn (fun φ hφ => hsub φ hφ (hO φ hφ)) (fun φ hφ ψ hψ e =>
      eq_of_mem_unparametrizedModuli (hO φ hφ) (e ▸ hO ψ hψ)) h
  rw [← hU, hs.ncard_biUnion (fun φ hφ => h.subset (hsub φ hφ)) fun φ _ ψ _ hne =>
    disjoint_left.2 fun O hφ hψ => hne (eq_of_mem_unparametrizedModuli hφ hψ),
    hatBoundaryMap_single_apply]
  refine (finsum_congr fun φ => ?_).trans (Nat.cast_finsum_mem hs _).symm
  rw [finsum_eq_if, finsum_eq_if, forall_isMaslovIndex_iff, forall_isClassMultiplicity_iff]
  split_ifs with h1 h2 h2
  · rfl
  · have h0 : P φ = ∅ := not_nonempty_iff_eq_empty.1 fun hn => h2 ⟨h1.1, h1.2, hn⟩
    exact (congrArg (fun O => (ncard O : ZMod 2)) h0).trans (by rw [ncard_empty, Nat.cast_zero])
  · exact absurd ⟨h2.1, h2.2.1⟩ h1
  · rfl

/-- The square of the differential is zero if finitely many disks are counted and every class of
index two that misses the basepoint has an even number of broken disks. -/
theorem hatBoundaryMap_comp_self_eq_zero (hfin : ∀ x y, (countedDisks J x y).Finite)
    (h : ∀ (x z : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 z.1),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 2 →
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint φ 0 →
          Even (brokenDisks J φ).ncard) :
    D.hatBoundaryMap J ∘ₗ D.hatBoundaryMap J = 0 := by
  obtain ⟨ha, hb, hab⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram
    (a := D.lower) (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  have := AnalyticBridge.finite_generator D
  have hfin' : ∀ x y, Finite (countedDisks J x y) := fun x y => (hfin x y).to_subtype
  have hc := fun x y : D.Generator => (hatBoundaryMap_single_apply x y).symm.trans
    (hatBoundaryMap_apply_eq_ncard (hfin x y))
  refine BrokenCount.comp_eq_zero (M := fun x y => countedDisks J x y)
    (N := fun x y => countedDisks J x y) hc hc
    (C := fun x z => WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 z.1)
    (fun x z t => juxtapose t.2.1.2.choose t.2.2.2.choose) fun x z φ => ?_
  set f := fun t : Σ y, countedDisks J x y × countedDisks J y z =>
    juxtapose t.2.1.2.choose t.2.2.2.choose
  set g := fun t : Σ y, countedDisks J x y × countedDisks J y z => (t.1, t.2.1.1, t.2.2.1)
  have hg : g.Injective := by
    rintro ⟨y, ⟨O₁, h₁⟩, O₂, h₂⟩ ⟨y', ⟨O₁', h₁'⟩, O₂', h₂'⟩ e
    cases e
    rfl
  have hgf : g '' {t | f t = φ} = brokenDisks J φ := by
    refine Subset.antisymm ?_ fun p ⟨h₁, h₂, φ₁, φ₂, hO₁, hO₂, e⟩ =>
      ⟨⟨p.1, ⟨p.2.1, h₁⟩, ⟨p.2.2, h₂⟩⟩, ?_, rfl⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨t.2.1.2, t.2.2.2, _, _, t.2.1.2.choose_spec.2.2, t.2.2.2.choose_spec.2.2, ht⟩
    · rw [← e]
      exact congrArg₂ juxtapose (eq_of_mem_unparametrizedModuli h₁.choose_spec.2.2 hO₁)
        (eq_of_mem_unparametrizedModuli h₂.choose_spec.2.2 hO₂)
  change ((Nat.card {t | f t = φ} : ℕ) : ZMod 2) = 0
  rw [Nat.card_coe_set_eq, ← ncard_image_of_injective _ hg, hgf]
  rcases (brokenDisks J φ).eq_empty_or_nonempty with h0 | ⟨p, h₁, h₂, φ₁, φ₂, hO₁, hO₂, e⟩
  · rw [h0, ncard_empty, Nat.cast_zero]
  · obtain ⟨ψ₁, hμ₁, hn₁, hψ₁⟩ := h₁
    obtain ⟨ψ₂, hμ₂, hn₂, hψ₂⟩ := h₂
    obtain rfl := eq_of_mem_unparametrizedModuli hψ₁ hO₁
    obtain rfl := eq_of_mem_unparametrizedModuli hψ₂ hO₂
    refine (ZMod.natCast_eq_zero_iff_even).2 (h x z φ ?_ ?_)
    · rw [← e]
      exact (isMaslovIndex_juxtapose ha hb hab x.2 p.1.2 z.2 hμ₁ hμ₂ 2).2 rfl
    · rw [← e]
      exact isClassMultiplicity_juxtapose (basepoint_mem_offCurves D) x.2 p.1.2 z.2 hn₁ hn₂

/-- **Positivity.**  For a path of nearly symmetric structures a coefficient that is not zero comes
from a class without negative multiplicity. -/
theorem exists_nonneg_isDomain
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J)
    {x y : D.Generator} (hxy : D.hatBoundaryMap J (Finsupp.single x 1) y ≠ 0) :
    ∃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
      (f : D.Surface → ℤ), IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧ f D.basepoint = 0 ∧
      ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f p := by
  obtain ⟨φ, hμ, hn, -, u, hu, -⟩ := exists_class_of_hatBoundaryMap_ne_zero hxy
  obtain ⟨ha, hb, -⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram
    (a := D.lower) (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  obtain ⟨J₀, ⟨-, -, hV, -, hBV, -, -⟩, -⟩ := D.exists_isNearlySymmetric
  obtain ⟨f, hf, hpos⟩ := FloerAnalysis.exists_nonneg_isDomain ha.isClosed_range hb.isClosed_range
    D.meetsEveryRegion hV hBV hJ.2.1 hu
  exact ⟨φ, f, hμ, hf, ((hf _ (basepoint_mem_offCurves D) 0).1 hn).symm, hpos⟩

end BorderedFloer.HatBoundaryModels
