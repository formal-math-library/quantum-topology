/-
The Seiberg-Witten invariants count the monopoles on the spinor bundle of a spin-c structure.
-/
import Canon.Lemmas.Checks.SeibergWitten.Proofs.SpincFields
import Canon.Lemmas.Checks.SeibergWitten.SpinorSign
import Canon.Lemmas.Checks.SeibergWittenValues.ChamberMetric
import Canon.Lemmas.Checks.SeibergWittenValues.EveryMetric
import Canon.Lemmas.Checks.SeibergWittenValues.PositiveChamber

/-!
# The Seiberg-Witten invariants of a spin-c structure

Let `S` be a spin-c structure of a closed connected oriented Riemannian three-manifold.  A smooth
closed two-form is regular for `S` when the moduli space of monopoles on the spinor bundle of `S` is
finite and its points are irreducible and non-degenerate, and then the points are counted with
signs.  The invariant of `S` is this count, for every metric and every regular form, and for first
Betti number one for every regular form on the positive side of the wall.

## Main definitions and results

* `Checks.SeibergWitten.SpincStructure.count`: the count.
* `Checks.SeibergWitten.SpincStructure.IsRegular.isInvariant_iff`: the invariant, for `b₁ ≥ 2`.
* `Checks.SeibergWitten.SpincStructure.IsRegular.isChamberInvariant_iff`: the case `b₁ = 1`.
-/

open AlgebraicTopology Set Module Manifold SeibergWitten
open scoped Manifold ContDiff

noncomputable section

namespace Checks.SeibergWitten.SpincStructure

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {lc : CovariantDerivative (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : M) → TangentSpace (𝓡 3) x} {η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ}

variable (lc e η) in
/-- The monopoles on the spinor bundle of a spin-c structure, for the perturbation `i η`. -/
abbrev Monopole (S : SpincStructure g o) : Type :=
  SpinorMonopole (EuclideanSpace ℂ (Fin 2)) lc e S.clifford η

variable (lc e η) in
/-- The moduli space of a spin-c structure: the monopoles modulo gauge transformations. -/
abbrev ModuliSpace (S : SpincStructure g o) : Type :=
  Quot (SpinorMonopole.IsGaugeEquivalent : S.Monopole lc e η → S.Monopole lc e η → Prop)

variable (lc he η) in
/-- A smooth closed two-form `η` is *regular* for a spin-c structure when the moduli space for the
perturbation `i η` is finite and its points are irreducible and non-degenerate. -/
structure IsRegular (S : SpincStructure g o) : Prop where
  /-- The form is smooth. -/
  isSmoothForm : IsSmoothForm (𝓡 3) η
  /-- The form is closed. -/
  extDeriv_eq_zero : Manifold.extDeriv (𝓡 3) η = 0
  /-- The moduli space is finite. -/
  finite : Finite (S.ModuliSpace lc e η)
  /-- Its points are irreducible. -/
  isIrreducible (p : S.Monopole lc e η) : p.IsIrreducible
  /-- Its points are non-degenerate. -/
  isNondegenerate (p : S.Monopole lc e η) : p.IsNondegenerate he

variable (lc he η) in
/-- The number of points of the moduli space, counted with their signs. -/
def count (S : SpincStructure g o) : ℤ := ∑ᶠ q : S.ModuliSpace lc e η, q.out.sign he

variable [T2Space M] [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]

/-- The regular forms are the smooth suitable ones of the frame model. -/
theorem isRegular_iff (S : SpincStructure g o) (hlc : IsLeviCivita g lc)
    (hg : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M))
    (hu0 : ∀ x, u x ≠ 0) (hS : S.HasField u) (k : ℕ) :
    S.IsRegular lc he η ↔ IsSmoothForm (𝓡 3) η ∧ IsSuitable he u k η := by
  refine ⟨fun h => ⟨h.1, (S.isSuitable_iff hlc he hg ho hu hu0 hS h.1 k).2
    ⟨h.2, h.3, fun p => ⟨h.4 p, h.5 p⟩⟩⟩, fun ⟨h, hs⟩ => ?_⟩
  obtain ⟨h2, h3, h4⟩ := (S.isSuitable_iff hlc he hg ho hu hu0 hS h k).1 hs
  exact ⟨h, h2, h3, fun p => (h4 p).1, fun p => (h4 p).2⟩

/-- The count is that of the frame model. -/
theorem IsRegular.isMonopoleCount_iff {S : SpincStructure g o} (hη : S.IsRegular lc he η)
    (hlc : IsLeviCivita g lc)
    (hg : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M))
    (hu0 : ∀ x, u x ≠ 0) (hS : S.HasField u) {n : ℤ} :
    IsMonopoleCount he u η n ↔ n = S.count lc he η := by
  obtain ⟨Φ, h⟩ := (S.hasField_iff he hg ho hu hu0).1 hS
  have he' : ∀ i, ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, e i x⟩ : TangentBundle (𝓡 3) M) :=
    fun i => contMDiffOn_univ.1 (he.contMDiffOn i)
  exact SpinorMonopole.isMonopoleCount_iff finrank_euclideanSpace_fin h hlc hg
    (fun i j => hη.isSmoothForm.contMDiff_apply_vectorFields (he' i) (he' j))
    ((S.isRegular_iff hlc hg ho hu hu0 hS 0).1 hη).2

/-- **The Seiberg-Witten invariant of a spin-c structure** of a closed connected oriented
three-manifold with first Betti number at least two is its count, for every metric and every regular
form. -/
theorem IsRegular.isInvariant_iff {S : SpincStructure g o} (hη : S.IsRegular lc he η)
    (hb : 2 ≤ bettiNumber 1 M) (hlc : IsLeviCivita g lc)
    (hg : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) {n : ℤ} :
    SeibergWitten.IsInvariant o S.eulerStructure n ↔ n = S.count lc he η := by
  obtain ⟨u, hu, hs, hS, h⟩ := S.exists_hasField
  obtain ⟨N, hN, hN'⟩ := SeibergWittenValues.exists_forall_metric hb o he ho hs hu
  rw [h, hN, ← hη.isMonopoleCount_iff hlc hg ho hs hu.2.1 hS, (hN' g).2 e he u 0 η hg ho
    (.of_isRelativeVectorField hu) ((S.isRegular_iff hlc hg ho hs hu.2.1 hS 0).1 hη).2]

/-- Regular forms exist when the first Betti number is at least two. -/
theorem exists_isRegular (hb : 2 ≤ bettiNumber 1 M) (S : SpincStructure g o)
    (hlc : IsLeviCivita g lc) (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hg : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) :
    ∃ η, S.IsRegular lc he η := by
  obtain ⟨u, hu, hs, hS, -⟩ := S.exists_hasField
  obtain ⟨η, h, hη⟩ := SeibergWittenValues.exists_isSuitable hb he hs hu.2.1
  exact ⟨η, (S.isRegular_iff hlc hg ho hs hu.2.1 hS 0).2 ⟨h, hη 0⟩⟩

section Chamber

variable {t : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
  (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)}

variable (lc e η t) in
/-- A two-form `η` is *positive* for a class `t ∈ H₁(M)` when the class of `η + F` is Poincaré dual
to a positive multiple of `t`, where `i F = F_A` is the complex trace of the curvature of a spin-c
connection, written in the frame `e`. -/
def IsPositive (S : SpincStructure g o) : Prop :=
  ∃ (cov : ComplexVectorBundle.Connection (𝓡 3) (EuclideanSpace ℂ (Fin 2)) S.Spinor)
    (K : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] (S.Spinor x →L[ℂ] S.Spinor x))
    (F : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] ℝ),
    IsDiracConnection lc S.clifford cov ∧ cov.IsCurvatureTensor K ∧
      (∀ x k, LinearMap.trace ℂ (S.Spinor x)
        (K x ![e (k + 1) x, e (k + 2) x] : S.Spinor x →L[ℂ] S.Spinor x) =
          Complex.I * F x ![e (k + 1) x, e (k + 2) x]) ∧
        ∃ r > 0, IsPeriodDual (𝓡 3) o (η + F) r t

/-- The positive forms are the positive chamber. -/
theorem isPositive_iff (hb : bettiNumber 1 M = 1) (ht : ¬ IsOfFinAddOrder t)
    (S : SpincStructure g o) (hlc : IsLeviCivita g lc)
    (hg : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M))
    (hu0 : ∀ x, u x ≠ 0) (hS : S.HasField u) {k : ℕ} (hη : η ∈ closedTwoForms he k) :
    S.IsPositive lc e η t ↔ η ∈ IsChamberInvariant.positiveChamber o he u k t := by
  obtain ⟨Φ, h⟩ := (S.hasField_iff he hg ho hu hu0).1 hS
  constructor
  · rintro ⟨cov, K, F, hD, hK, hF, hr⟩
    obtain ⟨a, ha, -⟩ := hD.existsUnique_gaugeField hlc hg h
    refine (SeibergWittenValues.mem_positiveChamber_iff_isPeriodDual hb ht o ho hu hu0 hη
      ha.contMDiff fun x i => ?_).2 hr
    have h1 := (hF x i).symm.trans (ha.trace_curvature h hK i x)
    exact_mod_cast mul_left_cancel₀ Complex.I_ne_zero h1
  · intro hP
    obtain ⟨cov, hD, ha⟩ := h.exists_isDiracConnection hg _ hlc
      (contMDiff_const (c := (0 : Fin 3 → ℝ)))
    obtain ⟨K, hK⟩ := ChernWeil.exists_isCurvature (ComplexVectorBundle.Connection.hasLeibniz cov)
      cov.contMDiff
    have hK' := ComplexVectorBundle.Connection.isCurvatureTensor_iff_isCurvature.2 hK
    refine ⟨cov, K, frameTwoForm he fun x i => curvature he u x 0 (fun i => frameDeriv e i
      (fun _ => (0 : Fin 3 → ℝ)) x) (i + 1) (i + 2), hD, hK', fun x i => ?_, ?_⟩
    · rw [frameTwoForm_apply_succ, ha.trace_curvature h hK' i x]
    · exact (SeibergWittenValues.mem_positiveChamber_iff_isPeriodDual hb ht o ho hu hu0 hη
        ha.contMDiff fun x i => by rw [frameTwoForm_apply_succ]).1 hP

/-- **The invariant of the positive chamber** of a spin-c structure of a closed connected oriented
three-manifold with first Betti number one is its count, for every metric and every regular positive
form. -/
theorem IsRegular.isChamberInvariant_iff {S : SpincStructure g o} (hη : S.IsRegular lc he η)
    (hη' : S.IsPositive lc e η t) (hb : bettiNumber 1 M = 1) (ht : ¬ IsOfFinAddOrder t)
    (hlc : IsLeviCivita g lc)
    (hg : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) {n : ℤ} :
    IsChamberInvariant o S.eulerStructure t n ↔ n = S.count lc he η := by
  obtain ⟨u, hu, hs, hS, h⟩ := S.exists_hasField
  obtain ⟨N, hN, hN'⟩ := SeibergWittenValues.exists_forall_metric_chamber hb ht o he ho hs hu
  have hη₀ := ((S.isRegular_iff hlc hg ho hs hu.2.1 hS 0).1 hη).2
  rw [h, hN, ← hη.isMonopoleCount_iff hlc hg ho hs hu.2.1 hS, (hN' g).2 e he u 0 η hg ho
    (.of_isRelativeVectorField hu)
      ((S.isPositive_iff hb ht hlc hg ho hs hu.2.1 hS hη₀.1.1).1 hη') hη₀]

/-- Regular positive forms exist when the first Betti number is one. -/
theorem exists_isRegular_and_isPositive (hb : bettiNumber 1 M = 1) (ht : ¬ IsOfFinAddOrder t)
    (S : SpincStructure g o) (hlc : IsLeviCivita g lc)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hg : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) :
    ∃ η, S.IsRegular lc he η ∧ S.IsPositive lc e η t := by
  obtain ⟨u, hu, hs, hS, -⟩ := S.exists_hasField
  obtain ⟨η, h, hη⟩ := Chambers.exists_suitable_mem_positiveChamber hb ht o he ho hs hu.2.1
  exact ⟨η, (S.isRegular_iff hlc hg ho hs hu.2.1 hS 0).2 ⟨h, (hη 0).2⟩,
    (S.isPositive_iff hb ht hlc hg ho hs hu.2.1 hS (hη 0).2.1.1).2 (hη 0).1⟩

end Chamber

end Checks.SeibergWitten.SpincStructure
