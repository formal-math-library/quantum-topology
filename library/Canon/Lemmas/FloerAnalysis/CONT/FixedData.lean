/-
Continuation for one diagram: the hat complexes of two paths are equivalent.
-/
import Canon.Lemmas.FloerAnalysis.ALG.HatEquivalence
import Canon.Lemmas.FloerAnalysis.ALG.HatPartners
import Canon.Lemmas.FloerAnalysis.CLS.DiagramPeriodic
import Canon.Lemmas.FloerAnalysis.CONT.ClassRanks
import Canon.Lemmas.FloerAnalysis.CONT.PositiveOrder
import Canon.Lemmas.FloerAnalysis.CONT.UnipotentEquivalence
import Canon.Lemmas.FloerAnalysis.HAT.Assembly
import Canon.Lemmas.FloerAnalysis.HAT.Conclusion
import Canon.Lemmas.FloerAnalysis.HAT.DiagramLevels
import Canon.Lemmas.FloerAnalysis.HAT.RelativeGrading

/-!
# Two paths of one diagram

Suppose that finitely many points are given in the classes of index zero that avoid the
basepoints, such as the solutions of the continuation equation of a family joining two paths, that
their classes have non-negative domains, that a class with zero domain joins a generator only to
itself, that every generator has an odd number of points to itself, and that the broken pairs over
every class of index one bound compact one-manifolds.  Then, in an admissible diagram, the map
that counts the points is unipotent for the order by non-negative domains and keeps degree and
levels, so the two filtered hat complexes are equivalent (Ozsváth and Szabó, p.48).  It keeps
every label that is constant along the classes avoiding the basepoints, so the classes of such a
label have isomorphic homology too (p.50).

## Main results

* `FloerAnalysis.areEquivalent_of_continuation`: the equivalence.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer

namespace FloerAnalysis

variable {D : PointedDiagram}

/-- The classes of Whitney discs between two generators. -/
private abbrev Cls (x y : D.Generator) : Type :=
  WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
    (x : SymmetricProductSpace D.Surface D.d) (y : SymmetricProductSpace D.Surface D.d)

/-- The classes of a given index that avoid the basepoints. -/
private abbrev Avoids {x y : D.Generator} (μ : ℤ) (φ : Cls x y) : Prop :=
  IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ

/-- The discs of a class up to translation. -/
private abbrev Orbits (J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x)
    {x y : D.Generator} (φ : Cls x y) :=
  unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
    (torus (range ∘ D.upper)) x.1 y.1 φ

/-- Juxtaposed classes that avoid the basepoints avoid them, and their indices add. -/
private theorem avoids_juxtapose {x y z : D.Generator} {μ ν : ℤ} {φ : Cls x y} {ψ : Cls y z}
    (hφ : Avoids μ φ) (hψ : Avoids ν ψ) : Avoids (μ + ν) (juxtapose φ ψ) :=
  ⟨((isWFree_juxtapose_iff (fun i => D.w_notMem i) x.2 y.2 z.2 φ ψ).1 hφ.1).2 hψ.1,
    (isMaslovIndex_juxtapose D.isCurveFamily_lower D.isCurveFamily_upper D.crosses x.2 y.2 z.2
      hφ.2 hψ.2 _).2 rfl⟩

/-- The composable pairs of a point of a class in `P` and one of a class in `P'` with a given
juxtaposition, as pairs over the classes. -/
private def pairEquiv {M M' : ∀ x y : D.Generator, Cls x y → Type*}
    {P P' Q Q' : ∀ x y : D.Generator, Cls x y → Prop} (h : ∀ x y φ, P x y φ ↔ Q x y φ)
    (h' : ∀ x y φ, P' x y φ ↔ Q' x y φ) (x z : D.Generator) (χ : Cls x z) :
    {t : Σ y, (Σ φ : {φ // P x y φ}, M x y φ.1) × Σ ψ : {ψ // P' y z ψ}, M' y z ψ.1 //
        juxtapose t.2.1.1.1 t.2.2.1.1 = χ} ≃
      Σ (y : D.Generator) (φ : {φ // Q x y φ}) (ψ : {ψ // Q' y z ψ ∧ juxtapose φ.1 ψ = χ}),
        M x y φ.1 × M' y z ψ.1 where
  toFun t := ⟨t.1.1, ⟨t.1.2.1.1.1, (h _ _ _).1 t.1.2.1.1.2⟩,
    ⟨t.1.2.2.1.1, (h' _ _ _).1 t.1.2.2.1.2, t.2⟩, t.1.2.1.2, t.1.2.2.2⟩
  invFun s := ⟨⟨s.1, ⟨⟨s.2.1.1, (h _ _ _).2 s.2.1.2⟩, s.2.2.2.1⟩,
    ⟨⟨s.2.2.1.1, (h' _ _ _).2 s.2.2.1.2.1⟩, s.2.2.2.2⟩⟩, s.2.2.1.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finitely many classes with points, each with finitely many, have finitely many points. -/
private theorem finite_points {x y : D.Generator} {P : Type*} {Q : Cls x y → Prop}
    {N : Cls x y → Set P} (hcls : {φ | Q φ ∧ (N φ).Nonempty}.Finite)
    (hpts : ∀ φ, Q φ → (N φ).Finite) : Finite (Σ φ : {φ // Q φ}, N φ.1) := by
  have := hcls.to_subtype
  have (φ : {φ | Q φ ∧ (N φ).Nonempty}) : Finite (N φ.1) := (hpts φ.1 φ.2.1).to_subtype
  refine Finite.of_injective (β := Σ φ : {φ | Q φ ∧ (N φ).Nonempty}, N φ.1)
    (fun p => ⟨⟨p.1.1, p.1.2, p.2.1, p.2.2⟩, p.2⟩) ?_
  rintro ⟨⟨φ, hφ⟩, O⟩ ⟨⟨φ', hφ'⟩, O'⟩ h
  cases h
  rfl

/-- **Continuation for one diagram.**  Points of classes of index zero with the properties of the
solutions of a continuation equation make the hat complexes of two paths equivalent, class by
class. -/
theorem areEquivalent_of_continuation (A A' : NearlySymmetricData D)
    {J J' : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hJ : A.IsPath J) (hJ' : A'.IsPath J') (hD : D.IsAdmissible) (z : Finset D.Surface)
    (hsq : D.hatDifferential J ∘ₗ D.hatDifferential J = 0)
    (hsq' : D.hatDifferential J' ∘ₗ D.hatDifferential J' = 0)
    (hcls : ∀ x y : D.Generator, {φ : Cls x y | IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧ (Orbits J φ).Nonempty}.Finite)
    (horb : ∀ (x y : D.Generator) (φ : Cls x y),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 → (Orbits J φ).Finite)
    (hcls' : ∀ x y : D.Generator, {φ : Cls x y | IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧ (Orbits J' φ).Nonempty}.Finite)
    (horb' : ∀ (x y : D.Generator) (φ : Cls x y),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 → (Orbits J' φ).Finite)
    {P : Type*} (N : ∀ x y : D.Generator, Cls x y → Set P)
    (hNcls : ∀ x y : D.Generator, {φ | Avoids 0 φ ∧ (N x y φ).Nonempty}.Finite)
    (hNfin : ∀ (x y : D.Generator) (φ : Cls x y), Avoids 0 φ → (N x y φ).Finite)
    (hnn : ∀ (x y : D.Generator) (φ : Cls x y), Avoids 0 φ → (N x y φ).Nonempty →
      ∃ f, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧
        ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f p)
    (hzero : ∀ (x y : D.Generator) (φ : Cls x y) (f : D.Surface → ℤ), Avoids 0 φ →
      (N x y φ).Nonempty → IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
      (∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f p = 0) → y = x)
    (hdiag : ∀ x : D.Generator,
      (Nat.card (Σ φ : {φ : Cls x x // Avoids 0 φ}, N x x φ.1) : ZMod 2) = 1)
    (hends : ∀ (x v : D.Generator) (χ : Cls x v), Avoids 1 χ →
      ∃ (W : Type) (_ : TopologicalSpace W) (_ : CompactSpace W) (_ : T2Space W)
        (_ : ChartedSpace (EuclideanHalfSpace 1) W),
        Nonempty (↥((𝓡∂ 1).boundary W) ≃
          (Σ (y : D.Generator) (φ : {φ : Cls x y // Avoids 0 φ})
            (ψ : {ψ : Cls y v // Avoids 1 ψ ∧ juxtapose φ.1 ψ = χ}),
              N x y φ.1 × Orbits J' ψ.1) ⊕
          (Σ (y : D.Generator) (φ : {φ : Cls x y // Avoids 1 φ})
            (ψ : {ψ : Cls y v // Avoids 0 ψ ∧ juxtapose φ.1 ψ = χ}),
              Orbits J φ.1 × N y v ψ.1))) :
    AreHatEquivalent D J z D J' z ∧ HaveIsomorphicClasses D J J' := by
  classical
  have : Finite D.Generator := D.finite_generator
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ D.lower) ∩
      torus.model SymmetricProductSpace.mk (range ∘ D.upper)) := D.finite_generator
  have huniq : ∀ (x y : D.Generator) (φ : Cls x y) (μ ν : ℤ),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ ν → μ = ν :=
    fun _ _ _ _ _ => isMaslovIndex_unique
  obtain ⟨w, hw⟩ := PointedDiagram.exists_weight_lt_of_nonneg_domain hD fun x φ f hφ hf =>
    ⟨f, by
      simpa using D.isPeriodicDomain_sub_const hf (c := 0) fun m =>
        ((hf _ (D.w_notMem m) 0).1 ((hφ m 0).2 rfl)).symm, fun p _ => rfl⟩
  have key : ∀ {Γ : Type} [Preorder Γ] (L : D.Generator → Γ),
      IsRelativelyGradedComplex (D.hatDifferential J) D.HasDegreeDifference L →
      IsRelativelyGradedComplex (D.hatDifferential J') D.HasDegreeDifference L →
      (∀ (x y : D.Generator) (φ : Cls x y) (f : D.Surface → ℤ), Avoids 0 φ →
        IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
        (∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f p) → L y ≤ L x) →
      AreFilteredHomotopyEquivalent (D.hatDifferential J) D.HasDegreeDifference L
        (D.hatDifferential J') D.HasDegreeDifference L := by
    intro Γ _ L hd hd' hL
    have hf := HatAssembly.finite_counted hcls horb
    have hf' := HatAssembly.finite_counted hcls' horb'
    have hfN : ∀ x y : D.Generator, Finite (Σ φ : {φ : Cls x y // Avoids 0 φ}, N x y φ.1) :=
      fun x y => finite_points (hNcls x y) (hNfin x y)
    simp only [PointedDiagram.hatDifferential, HatDifferential.hatFloerDifferential_eq]
      at hd hd' ⊢
    refine @UnipotentEquivalence.of_counts D.Generator Γ (Set D.Generator) _ _ _ _ _ _ _ (fun x y => Σ φ : {φ : Cls x y // Avoids 0 φ}, N x y φ.1)
      hf hf' hfN
      (fun x y => HatDifferential.diskCount_eq_natCard (hf x y))
      (fun x y => HatDifferential.diskCount_eq_natCard (hf' x y)) _ _ hd hd' w hdiag ?_
      (fun x v => Cls x v)
      (fun x v => Sum.elim (fun t => juxtapose t.2.1.1.1 t.2.2.1.1)
        (fun t => juxtapose t.2.1.1.1 t.2.2.1.1)) ?_
    · rintro x y ⟨⟨φ, hφ⟩, u⟩
      obtain ⟨f, hfd, hf0⟩ := hnn x y φ hφ ⟨u, u.2⟩
      refine ⟨PointedDiagram.hasDegreeDifference_of_isWFree hφ.2 hφ.1, hL x y φ f hφ hfd hf0,
        fun hne => hw x y φ f hφ.1 hfd hf0 ?_⟩
      by_contra h
      simp only [not_exists, not_and, not_not] at h
      exact hne (hzero x y φ f hφ ⟨u, u.2⟩ hfd h)
    · intro x v χ
      rw [Nat.card_congr (Equiv.subtypeSum.trans (Equiv.sumCongr
        (pairEquiv (M := fun x y φ => ↥(N x y φ)) (M' := fun x y φ => ↥(Orbits J' φ))
          (P := fun x y φ => Avoids 0 φ) (fun _ _ _ => Iff.rfl) (HatAssembly.counted_iff huniq)
          x v χ)
        (pairEquiv (M := fun x y φ => ↥(Orbits J φ)) (M' := fun x y φ => ↥(N x y φ))
          (P' := fun x y φ => Avoids 0 φ) (HatAssembly.counted_iff huniq) (fun _ _ _ => Iff.rfl)
          x v χ)))]
      by_cases h : Avoids 1 χ
      · obtain ⟨W, _, _, _, _, ⟨e⟩⟩ := hends x v χ h
        exact (OneManifold.natCast_card_eq_zero_of_boundary_equiv e).2
      · have : IsEmpty (Σ (y : D.Generator) (φ : {φ : Cls x y // Avoids 0 φ})
            (ψ : {ψ : Cls y v // Avoids 1 ψ ∧ juxtapose φ.1 ψ = χ}),
              N x y φ.1 × Orbits J' ψ.1) :=
          ⟨fun ⟨y, a, b, _⟩ => h (b.2.2 ▸ avoids_juxtapose a.2 b.2.1)⟩
        have : IsEmpty (Σ (y : D.Generator) (φ : {φ : Cls x y // Avoids 1 φ})
            (ψ : {ψ : Cls y v // Avoids 0 ψ ∧ juxtapose φ.1 ψ = χ}),
              Orbits J φ.1 × N y v ψ.1) :=
          ⟨fun ⟨y, a, b, _⟩ => h (b.2.2 ▸ avoids_juxtapose a.2 b.2.1)⟩
        rw [Nat.card_of_isEmpty, Nat.cast_zero]
  have h0 := key (fun _ => (0 : ℤ))
    (PointedDiagram.isRelativelyGradedComplex_hat hsq fun _ _ _ => le_rfl)
    (PointedDiagram.isRelativelyGradedComplex_hat hsq' fun _ _ _ => le_rfl)
    fun _ _ _ _ _ _ _ => le_rfl
  have hlevel : D.VanishesOnPeriodic z → (∃ L : D.Generator → ℤ, D.IsLevel z L) ∧
      ∀ L : D.Generator → ℤ, D.IsLevel z L →
        AreFilteredHomotopyEquivalent (D.hatDifferential J) D.HasDegreeDifference L
          (D.hatDifferential J') D.HasDegreeDifference L := fun hz => by
    refine ⟨PointedDiagram.exists_isLevel hz, fun L hL => key L ?_ ?_ ?_⟩
    · exact PointedDiagram.isRelativelyGradedComplex_hat hsq fun x y hy =>
        PointedDiagram.level_le_of_mem_support A hJ hz hL hy
    · exact PointedDiagram.isRelativelyGradedComplex_hat hsq' fun x y hy =>
        PointedDiagram.level_le_of_mem_support A' hJ' hz hL hy
    · intro x y φ f hφ hf hpos
      have h := hL x y φ 0 f (fun i => (hφ.1 i 0).2 rfl)
        fun p hp => (hf p (hz.mem_offCurves hp) _).2 rfl
      simp only [sub_zero, Int.cast_id] at h
      have : 0 ≤ ∑ p ∈ z, f p := Finset.sum_nonneg fun p hp => hpos p (hz.mem_offCurves hp)
      omega
  refine ⟨⟨h0, fun hz => ⟨hz, (hlevel hz).1, fun L hL => ⟨L, hL, (hlevel hz).2 L hL⟩⟩,
    fun hz => ⟨hz, (hlevel hz).1, fun L hL => ⟨L, hL, ((hlevel hz).2 L hL).symm⟩⟩⟩, ?_⟩
  intro α lab hlab l
  -- the label `l` is the upper one of two levels
  let s : α → ℤ := fun a => if a = l then 1 else 0
  rw [show ({l} : Set α) = s ⁻¹' {1} by ext a; simp [s]]
  exact (key (s ∘ lab)
    (PointedDiagram.isRelativelyGradedComplex_hat hsq fun _ _ hy => (congrArg s
      (PointedDiagram.label_eq_of_hatDifferential_ne_zero hlab (Finsupp.mem_support_iff.1 hy))).le)
    (PointedDiagram.isRelativelyGradedComplex_hat hsq' fun _ _ hy => (congrArg s
      (PointedDiagram.label_eq_of_hatDifferential_ne_zero hlab (Finsupp.mem_support_iff.1 hy))).le)
    fun x y φ _ hφ _ _ => (congrArg s (hlab x y φ hφ.1)).le).nonempty_levelHomologyEquiv
      (C := {1})

end FloerAnalysis
