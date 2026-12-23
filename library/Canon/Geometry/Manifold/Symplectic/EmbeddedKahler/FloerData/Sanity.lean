/-
Tests of Lagrangian Floer cohomology in Kähler submanifolds.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Floer.Sanity
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.FloerData
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.Invariance
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Nested.Lagrangian
import Canon.Lemmas.FurtherNotions.KahlerFloer.ConnectedGrading
import Canon.Lemmas.FurtherNotions.KahlerFloer.Lens.Data
import Canon.Lemmas.FurtherNotions.KahlerFloer.TwoSphere
import Canon.Lemmas.FurtherProofs.SeidelSmith.FloerDataExists
import Mathlib.Algebra.Field.ZMod

/-!
# Tests of Lagrangian Floer cohomology

* In a fibre of the adjoint quotient, compact exact Lagrangian submanifolds with gradings have data,
  and nothing else has.  The cohomology does not depend on the data.
* The source's setting: closed connected Lagrangian submanifolds with trivial first homology have
  gradings and data, and all of these give one cohomology, up to a shift of the degrees.
* For all data there are finitely many generators and rigid strips, each generator has one degree,
  the index of a strip is the difference of the degrees at its ends, and the differential raises the
  degree by one and has square zero.
* Two circles that meet in two points, of the degrees zero and one: the differential carries one to
  the other, and the cohomology vanishes.
* A two-sphere with itself: the cohomology is that of the sphere, one-dimensional in the degrees
  zero and two.
* A point, with gradings that differ by `m`: the cohomology lies in degree `m`.
* Submanifolds that are not compact, gradings that lift no squared phase, forms with zeros and sets
  that are not closed have no data.
-/

noncomputable section

namespace EmbeddedKahler.FloerDataSanity

open Set HeegaardFloer Manifold
open FurtherNotions.KahlerFloer FurtherNotions.KahlerFloer.Lens
open scoped ContDiff InnerProductSpace

open Models

/-! ### The graded cohomology -/

/-- A complex with one generator in degree zero, sent to one in degree one, is acyclic in both
degrees. -/
theorem gradedCohomology_pair (k : ℤ) :
    Subsingleton (gradedCohomology (R := ZMod 2) (V := ZMod 2 × ZMod 2)
      ((0 : _ →ₗ[ZMod 2] ZMod 2).prod (LinearMap.fst _ _ _))
      (fun i => if i = 0 then LinearMap.ker (LinearMap.snd (ZMod 2) (ZMod 2) (ZMod 2))
        else if i = 1 then LinearMap.ker (LinearMap.fst (ZMod 2) (ZMod 2) (ZMod 2)) else ⊥) k) := by
  refine Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 ?_)
  rintro ⟨⟨a, b⟩, hC, hD⟩ -
  obtain rfl : a = 0 := by simpa using congrArg Prod.snd (LinearMap.mem_ker.1 hD)
  by_cases h1 : k = 1
  · subst h1
    exact ⟨(b, 0), by simp, by simp⟩
  · obtain rfl : b = 0 := by
      by_cases h0 : k = 0
      · simpa [h0] using hC
      · simpa [h0, h1] using hC
    exact Submodule.zero_mem _

/-- With the zero differential the cohomology in a degree is the piece in that degree. -/
theorem gradedCohomology_zero {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]
    (C : ℤ → Submodule R V) (k : ℤ) :
    Nonempty (gradedCohomology (0 : V →ₗ[R] V) C k ≃ₗ[R] C k) :=
  ⟨(Submodule.quotEquivOfEqBot _ (by simp)).trans
    (LinearEquiv.ofEq _ _ (by simp))⟩

/-- The cohomology depends on two of the pieces alone. -/
theorem gradedCohomology_congr {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]
    (f : V →ₗ[R] V) {C C' : ℤ → Submodule R V} {k l : ℤ} (h : C k = C' l)
    (h' : C (k - 1) = C' (l - 1)) :
    Nonempty (gradedCohomology f C k ≃ₗ[R] gradedCohomology f C' l) := by
  have key (A B A' B' : Submodule R V) (hA : A = A') (hB : B = B') :
      Nonempty ((↥(A ⊓ LinearMap.ker f) ⧸ (B.map f).comap (A ⊓ LinearMap.ker f).subtype) ≃ₗ[R]
        ↥(A' ⊓ LinearMap.ker f) ⧸ (B'.map f).comap (A' ⊓ LinearMap.ker f).subtype) := by
    subst hA hB
    exact ⟨LinearEquiv.refl _ _⟩
  exact key _ _ _ _ h h'

/-- A quotient of cocycles by boundaries is finite when the module is. -/
theorem finite_gradedCohomology {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]
    [Finite V] (f : V →ₗ[R] V) (C : ℤ → Submodule R V) (k : ℤ) :
    Finite (gradedCohomology f C k) := by
  unfold gradedCohomology
  exact Finite.of_surjective _ (Submodule.mkQ_surjective _)

/-! ### All data -/

section General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}
  {Y : Set E} {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {L₀ L₁ : Set E} {θ₀ θ₁ : E → ℝ}

variable (D : FloerData Y η L₀ θ₀ L₁ θ₁)

/-- The generators are finite in number. -/
theorem finite_generator : Finite D.Generator :=
  FurtherNotions.KahlerFloer.finite_generator D

/-- So are the rigid strips between two of them. -/
theorem finite_rigidStrips (x y : D.Generator) :
    (rigidStrips D.J D.firstSet D.secondSet x.1 y.1).Finite :=
  FurtherNotions.KahlerFloer.finite_rigidStrips D x.2 y.2

/-- Every generator has exactly one degree. -/
theorem existsUnique_hasDegree (x : D.Generator) : ∃! k, D.HasDegree x k :=
  FurtherNotions.KahlerFloer.existsUnique_hasDegree D x

/-- The differential of a generator is the finite sum over the generators, with the numbers of rigid
strips as coefficients. -/
theorem differential_apply (x y : D.Generator) : D.differential (Finsupp.single y 1) x =
    (rigidStrips D.J D.firstSet D.secondSet x.1 y.1).ncard := by
  have := finite_generator D
  have := Fintype.ofFinite D.Generator
  rw [FloerData.differential, Finsupp.linearCombination_single, one_smul, finsum_eq_sum_of_fintype,
    Finsupp.finsetSum_apply, Finset.sum_eq_single x (fun z _ hz => Finsupp.single_eq_of_ne hz.symm)
      (by simp), Finsupp.single_eq_same]

/-- The differential raises the degree by one. -/
theorem map_differential_le (k : ℤ) :
    (Finsupp.supported (ZMod 2) (ZMod 2) {x | D.HasDegree x k}).map D.differential ≤
      Finsupp.supported (ZMod 2) (ZMod 2) {x | D.HasDegree x (k + 1)} :=
  FurtherNotions.KahlerFloer.map_differential_le D k

/-- **The square of the differential is zero.** -/
theorem differential_comp_self : D.differential ∘ₗ D.differential = 0 :=
  FurtherNotions.KahlerFloer.differential_comp_self D

/-- **The relative Maslov index**: the index of a strip between two generators is the difference of
their degrees. -/
theorem index_eq_sub {x y : D.Generator} {i j : ℤ}
    (hi : D.HasDegree x i) (hj : D.HasDegree y j)
    {φ : WhitneyClass D.firstSet D.secondSet (x : D.M) y} {u : C(Metric.closedBall (0 : ℂ) 1, D.M)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) D.J D.firstSet D.secondSet (x : D.M) y φ) {n : ℕ}
    (h : IsCutOutWithIndex D.J φ u n) : (n : ℤ) = i - j := by
  obtain ⟨deg, hdeg, hind⟩ := exists_degree D
  rw [← (hdeg x i).1 hi, ← (hdeg y j).1 hj]
  exact (hind x x.2 y y.2 φ u hu).2 n h

/-- The cohomology is finite, as there are finitely many generators. -/
theorem finite_cohomology (k : ℤ) : Finite (D.cohomology k) := by
  have := finite_generator D
  have : Finite (D.Generator →₀ ZMod 2) := Finite.of_injective _ DFunLike.coe_injective
  exact finite_gradedCohomology _ _ k

variable {D}

/-- If the differential is zero, the cohomology in a degree is spanned by the generators of that
degree. -/
theorem cohomology_of_differential_eq_zero (h : D.differential = 0) (k : ℤ) :
    Nonempty (D.cohomology k ≃ₗ[ZMod 2]
      Finsupp.supported (ZMod 2) (ZMod 2) {x | D.HasDegree x k}) := by
  have h1 : ∀ f : (D.Generator →₀ ZMod 2) →ₗ[ZMod 2] (D.Generator →₀ ZMod 2), f = 0 →
      Nonempty (gradedCohomology f (fun i => Finsupp.supported (ZMod 2) (ZMod 2)
        {x | D.HasDegree x i}) k ≃ₗ[ZMod 2]
          Finsupp.supported (ZMod 2) (ZMod 2) {x | D.HasDegree x k}) := by
    rintro _ rfl
    exact gradedCohomology_zero _ k
  exact h1 D.differential h

/-- Its dimension is then the number of generators of that degree. -/
theorem finrank_cohomology_of_differential_eq_zero (h : D.differential = 0) (k : ℤ) :
    Module.finrank (ZMod 2) (D.cohomology k) = {x | D.HasDegree x k}.ncard := by
  have := finite_generator D
  have := Fintype.ofFinite {x | D.HasDegree x k}
  obtain ⟨e⟩ := cohomology_of_differential_eq_zero h k
  rw [e.finrank_eq, (Finsupp.supportedEquivFinsupp (M := ZMod 2) (R := ZMod 2) _).finrank_eq,
    Module.finrank_finsupp_self, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

end General

/-! ### Shifts of the gradings -/

section Shift

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}
  {Y : Set E} {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {L L₀ L₁ : Set E} {θ θ₀ θ₁ : E → ℝ}

/-- An integer does not change the phase of a lift. -/
theorem exp_add_intCast (c : ℝ) (m : ℤ) :
    Circle.exp (2 * Real.pi * (c + m)) = Circle.exp (2 * Real.pi * c) := by
  rw [mul_add, Circle.exp_add, mul_comm _ (m : ℝ), Circle.exp_int_mul_two_pi, mul_one]

/-- So it may be added to a grading. -/
theorem isGradedLagrangian_add_intCast (h : IsGradedLagrangian Y η L θ) (m : ℤ) :
    IsGradedLagrangian Y η L fun y => θ y + m :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.add continuousOn_const, fun y hy => by
    rw [exp_add_intCast]
    exact h.2.2.2.2.2 y hy⟩

/-- The data with the integers `a` and `b` added to the two gradings. -/
def shifted (D : FloerData Y η L₀ θ₀ L₁ θ₁) (a b : ℤ) :
    FloerData Y η L₀ (fun y => θ₀ y + a) L₁ (fun y => θ₁ y + b) where
  M := D.M
  finiteDimensional := D.finiteDimensional
  ι := D.ι
  isKahlerEmbedding := D.isKahlerEmbedding
  range_eq := D.range_eq
  isVolumeFormOn := D.isVolumeFormOn
  isGradedLagrangian_fst := isGradedLagrangian_add_intCast D.isGradedLagrangian_fst a
  isGradedLagrangian_snd := isGradedLagrangian_add_intCast D.isGradedLagrangian_snd b
  isCompact_fst := D.isCompact_fst
  isCompact_snd := D.isCompact_snd
  hamiltonian := D.hamiltonian
  flow := D.flow
  isHamiltonianFlow := D.isHamiltonianFlow
  grading y s := D.grading y s + b
  continuousOn_grading := D.continuousOn_grading.add continuousOn_const
  grading_zero y hy := by rw [D.grading_zero y hy]
  hasSquaredPhase y hy s hs := by
    rw [exp_add_intCast]
    exact D.hasSquaredPhase y hy s hs
  J := D.J
  isRegularPath := D.isRegularPath

/-- **The degree is the second grading less the first**, up to a term that does not depend on the
lifts: it falls by `a` and rises by `b`. -/
theorem hasDegree_shifted (D : FloerData Y η L₀ θ₀ L₁ θ₁) (a b k : ℤ) (x : D.Generator) :
    (shifted D a b).HasDegree x (k - a + b) ↔ D.HasDegree x k := by
  constructor <;> rintro ⟨y, hy, hx, n, e, α, h1, h2, h3, h4, h5, h6⟩ <;>
    refine ⟨y, hy, hx, n, e, α, h1, h2, h3, h4, h5, ?_⟩ <;>
    simp only [shifted] at h6 ⊢ <;> push_cast at h6 ⊢ <;> linarith

/-- **The shift of a grading moves the cohomology by as much**: with `a` and `b` added to the two
lifts, the cohomology of degree `k` is found in degree `k - a + b`. -/
theorem cohomology_shifted (D : FloerData Y η L₀ θ₀ L₁ θ₁) (a b k : ℤ) :
    Nonempty ((shifted D a b).cohomology (k - a + b) ≃ₗ[ZMod 2] D.cohomology k) :=
  gradedCohomology_congr D.differential
    (C := fun i => Finsupp.supported (ZMod 2) (ZMod 2) {x | (shifted D a b).HasDegree x i})
    (congrArg (Finsupp.supported (ZMod 2) (ZMod 2))
      (Set.ext fun x => hasDegree_shifted D a b k x))
    (congrArg (Finsupp.supported (ZMod 2) (ZMod 2)) (Set.ext fun x => by
      rw [show k - a + b - 1 = k - 1 - a + b by ring]; exact hasDegree_shifted D a b (k - 1) x))

end Shift

/-! ### What has data -/

section Lagrangian

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {d : ℕ}
  {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]
  {ι : M → E}

/-- The dimension of the manifold over the real numbers is `2 d`. -/
theorem finrank_tangent_range (hι : IsKahlerEmbedding (d := d) ι) {y : E} (hy : y ∈ range ι) :
    Module.finrank ℝ (tangent (range ι) y) = 2 * d := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  obtain ⟨z, rfl⟩ := hy
  let f : (Fin d → ℂ) →ₗ[ℝ] E := (SeidelSmith.complexDifferential hι z).restrictScalars ℝ
  have hf : Function.Injective f := SeidelSmith.injective_mfderiv_of_isKahlerEmbedding hι z
  have h : tangent (range ι) (ι z) = LinearMap.range f :=
    Submodule.ext fun w => SeidelSmith.mem_tangent_range_iff hι
  rw [h, LinearMap.finrank_range_of_inj hf, Module.finrank_pi_fintype]
  simp [mul_comm]

/-- The compact graded Lagrangian submanifolds are the compact exact Lagrangian submanifolds of the
symplectic manifold, with a grading. -/
theorem isGradedLagrangian_iff (hι : IsKahlerEmbedding (d := d) ι) {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ}
    {L : Set E} {θ : E → ℝ} : IsGradedLagrangian (range ι) η L θ ∧ IsCompact L ↔
      IsCompactExactLagrangian (range ι) L ∧ IsGrading η L θ := by
  constructor
  · rintro ⟨h, hc⟩
    obtain ⟨k, hk, hkL⟩ := SeidelSmith.exists_contDiff_primitive h hc.isClosed
    exact ⟨⟨isSymplecticSubmanifold_range hι, h.1, hc, ⟨d, h.2.1, fun y hy =>
      finrank_tangent_range hι (h.1 hy)⟩, h.2.2.1, k, hk, hkL⟩, h.2.2.2.2⟩
  · rintro ⟨⟨-, h1, hc, ⟨e, he, hd⟩, h0, k, hk, hkL⟩, hθ⟩
    refine ⟨⟨h1, fun y hy => ?_, h0, ⟨univ, k, isOpen_univ, subset_univ L, hk.contDiffOn, hkL⟩, hθ⟩,
      hc⟩
    have h2 := hd y hy
    rw [finrank_tangent_range hι (h1 hy)] at h2
    obtain rfl : d = e := by omega
    exact he y hy

open AlgebraicTopology in
/-- The source's Lagrangian submanifolds of the `d`-dimensional complex submanifold `Y`: closed and
connected, with trivial first homology. -/
structure IsSourceLagrangian {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (d : ℕ)
    (Y L : Set E) : Prop where
  subset : L ⊆ Y
  isSubmanifold : HigherBord.IsSubmanifold d L
  symplecticForm_eq_zero : ∀ y ∈ L, ∀ v ∈ tangent L y, ∀ w ∈ tangent L y, symplecticForm v w = 0
  isCompact : IsCompact L
  isConnected : IsConnected L
  subsingleton_homology : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of L))

/-- They are exact and have gradings. -/
theorem IsSourceLagrangian.exists_isGrading (hι : IsKahlerEmbedding (d := d) ι)
    {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} (hη : IsVolumeFormOn (range ι) η) {L : Set E}
    (h : IsSourceLagrangian d (range ι) L) :
    IsCompactExactLagrangian (range ι) L ∧ ∃ θ, IsGrading η L θ := by
  have := EmbeddedKahler.Sanity.locallyPathConnectedSpace h.isSubmanifold
  have := isConnected_iff_connectedSpace.1 h.isConnected
  have : PathConnectedSpace L := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := h.subsingleton_homology
  exact ⟨EmbeddedKahler.Sanity.isCompactExactLagrangian_of_finite_homology
    (isSymplecticSubmanifold_range hι) h.subset h.isCompact h.isSubmanifold
    (fun y hy => finrank_tangent_range hι (h.subset hy)) h.symplecticForm_eq_zero,
    exists_isGrading_of_finite_homology hι hη h.subset h.isSubmanifold h.symplecticForm_eq_zero⟩

end Lagrangian

section Fibre

open SymplecticKhovanov FurtherTheory.SymplecticKhovanov SeidelSmith.Transport

variable {n : ℕ} {μ : Fin (2 * n) → ℂ} {L L₀ L₁ : Set (Slice n)}
  {θ θ₀ θ₁ θ₀' θ₁' : Slice n → ℝ}

/-- **What has data**: in the fibre of the adjoint quotient over distinct points, the compact exact
Lagrangian submanifolds with gradings have, and nothing else. -/
theorem nonempty_floerData_fibre_iff (hn : 1 ≤ n) (hμ : Function.Injective μ) :
    Nonempty (FloerData (fibre n μ) (fibreVolume n) L₀ θ₀ L₁ θ₁) ↔
      (IsCompactExactLagrangian (fibre n μ) L₀ ∧ IsGrading (fibreVolume n) L₀ θ₀) ∧
        IsCompactExactLagrangian (fibre n μ) L₁ ∧ IsGrading (fibreVolume n) L₁ θ₁ := by
  obtain ⟨M, i₁, i₂, -, i₃, ι, hι, hr⟩ := SeidelSmith.exists_isKahlerEmbedding_fibre hn hμ
  rw [← hr, ← isGradedLagrangian_iff hι, ← isGradedLagrangian_iff hι, hr]
  refine ⟨fun ⟨D⟩ => ⟨⟨D.isGradedLagrangian_fst, D.isCompact_fst⟩, D.isGradedLagrangian_snd,
    D.isCompact_snd⟩, fun ⟨⟨h₀, hc₀⟩, h₁, hc₁⟩ => ?_⟩
  refine SeidelSmith.nonempty_floerData (isRegularFibre_fibre hn hμ)
    (SeidelSmith.finrank_slice_eq_add n) hι hr (isVolumeFormOn_fibre hn hμ) h₀ h₁ hc₀ hc₁
    fun L θ hL hc ht => ?_
  rw [← hr] at h₀ hL
  exact SeidelSmith.exists_isRegularPath hι h₀ hL hc₀ hc ht

/-- A graded Lagrangian submanifold can rest. -/
theorem isExactPath_id (h : IsGradedLagrangian (fibre n μ) (fibreVolume n) L θ) (hc : IsCompact L) :
    IsExactPath (2 * n) (fun _ => fibre n μ) L fun _ => id := by
  obtain ⟨f, hf, hfL⟩ := SeidelSmith.exists_contDiff_primitive h hc.isClosed
  refine ⟨hc, h.2.1, contDiff_snd, fun _ _ => rfl, fun _ _ => h.1, fun _ _ => injOn_id L,
    fun _ _ y _ v _ hv => ?_, fun _ => f, hf.comp contDiff_snd, fun _ _ y hy v hv => ?_⟩
  · simpa using hv
  · rw [fderiv_id]
    exact (hfL y hy v hv).symm

/-- Data for gradings that are joined have the same cohomology. -/
theorem nonempty_equiv_of_areJoined (hn : 1 ≤ n) (hμ : Function.Injective μ)
    (h₀ : AreJoined (fibreVolume n) (fun _ => fibre n μ) L₀ θ₀ L₀ θ₀')
    (h₁ : AreJoined (fibreVolume n) (fun _ => fibre n μ) L₁ θ₁ L₁ θ₁')
    (D : FloerData (fibre n μ) (fibreVolume n) L₀ θ₀ L₁ θ₁)
    (D' : FloerData (fibre n μ) (fibreVolume n) L₀ θ₀' L₁ θ₁') (k : ℤ) :
    Nonempty (D.cohomology k ≃ₗ[ZMod 2] D'.cohomology k) := by
  refine nonempty_cohomology_equiv_of_areJoined (isTameFamily_fibreEquation hn)
    (isVolumeFamily_fibreEquation hn) (SeidelSmith.finrank_slice_eq_add n)
    (b := fun _ => μ) contDiff_const (fun _ _ => hμ) ?_ ?_ (level_fibreEquation hn μ)
    (level_fibreEquation hn μ) D D' k
  · simpa only [level_fibreEquation hn μ] using h₀
  · simpa only [level_fibreEquation hn μ] using h₁

/-- **The cohomology does not depend on the data**: not on the isotopy, nor on the almost complex
structures. -/
theorem nonempty_cohomology_equiv (hn : 1 ≤ n) (hμ : Function.Injective μ)
    (D D' : FloerData (fibre n μ) (fibreVolume n) L₀ θ₀ L₁ θ₁) (k : ℤ) :
    Nonempty (D.cohomology k ≃ₗ[ZMod 2] D'.cohomology k) :=
  nonempty_equiv_of_areJoined hn hμ
    (areJoined_self (isExactPath_id D.isGradedLagrangian_fst D.isCompact_fst)
      D.isGradedLagrangian_fst.2.2.2.2)
    (areJoined_self (isExactPath_id D.isGradedLagrangian_snd D.isCompact_snd)
      D.isGradedLagrangian_snd.2.2.2.2) D D' k

/-- Other gradings of connected submanifolds only shift it. -/
theorem exists_cohomology_shift (hn : 1 ≤ n) (hμ : Function.Injective μ) (h₀ : IsPreconnected L₀)
    (h₁ : IsPreconnected L₁) (D : FloerData (fibre n μ) (fibreVolume n) L₀ θ₀ L₁ θ₁)
    (D' : FloerData (fibre n μ) (fibreVolume n) L₀ θ₀' L₁ θ₁') :
    ∃ m : ℤ, ∀ k, Nonempty (D.cohomology (k + m) ≃ₗ[ZMod 2] D'.cohomology k) := by
  have h {L : Set (Slice n)} {θ θ' : Slice n → ℝ} (hL : IsPreconnected L)
      (hθ : IsGradedLagrangian (fibre n μ) (fibreVolume n) L θ) (hc : IsCompact L)
      (hθ' : IsGrading (fibreVolume n) L θ') :
      ∃ m : ℤ, AreJoined (fibreVolume n) (fun _ => fibre n μ) L θ L fun y => θ' y + m := by
    obtain ⟨m, hm⟩ := IsExactPath.exists_areJoined (isTameFamily_fibreEquation hn)
      (isVolumeFamily_fibreEquation hn) (β := fun _ => μ) (f := fun _ => id) (fun _ _ => hμ)
      (by simpa only [level_fibreEquation hn μ] using isExactPath_id hθ hc) hL hθ.2.2.2.2
      (by rwa [image_id])
    exact ⟨m, by simpa only [level_fibreEquation hn μ, image_id] using hm⟩
  obtain ⟨a, ha⟩ := h h₀ D.isGradedLagrangian_fst D.isCompact_fst D'.isGradedLagrangian_fst.2.2.2.2
  obtain ⟨b, hb⟩ := h h₁ D.isGradedLagrangian_snd D.isCompact_snd D'.isGradedLagrangian_snd.2.2.2.2
  refine ⟨b - a, fun k => ?_⟩
  obtain ⟨e⟩ := nonempty_equiv_of_areJoined hn hμ ha hb D (shifted D' a b) (k + (b - a))
  obtain ⟨e'⟩ := cohomology_shifted D' a b k
  rw [show k + (b - a) = k - a + b by ring] at e ⊢
  exact ⟨e.trans e'⟩

/-- The Lagrangians of nested matchings, products of two-spheres, are of the source's kind. -/
theorem isSourceLagrangian_of_isNested (hn : 1 ≤ n) {t : Fin (2 * n) → ℝ}
    (h : IsNestedMatchingLagrangian n t L) :
    IsSourceLagrangian (2 * n) (fibre n fun k => (t k : ℂ)) L := by
  have h1 := isCompactExactLagrangian_of_isNested hn h
  obtain ⟨h2, h3⟩ := simplyConnected_of_isSpherePower (isSpherePower_of_isNested h)
  exact ⟨h1.subset, (isExactPath_of_isNested h).isSubmanifold, h1.symplecticForm_eq_zero,
    h1.isCompact, isConnected_iff_connectedSpace.2 inferInstance,
    Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace
      (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv⟩

/-- **The source's setting**: two of its Lagrangian submanifolds have gradings and data, and all of
these give one cohomology, with a relative grading. -/
theorem exists_floerData_of_isSourceLagrangian (hn : 1 ≤ n) (hμ : Function.Injective μ)
    (h₀ : IsSourceLagrangian (2 * n) (fibre n μ) L₀)
    (h₁ : IsSourceLagrangian (2 * n) (fibre n μ) L₁) :
    (∃ θ₀ θ₁, Nonempty (FloerData (fibre n μ) (fibreVolume n) L₀ θ₀ L₁ θ₁)) ∧
      ∀ (θ₀ θ₁ θ₀' θ₁' : Slice n → ℝ) (D : FloerData (fibre n μ) (fibreVolume n) L₀ θ₀ L₁ θ₁)
        (D' : FloerData (fibre n μ) (fibreVolume n) L₀ θ₀' L₁ θ₁'),
        ∃ m : ℤ, ∀ k, Nonempty (D.cohomology (k + m) ≃ₗ[ZMod 2] D'.cohomology k) := by
  refine ⟨?_, fun θ₀ θ₁ θ₀' θ₁' D D' => exists_cohomology_shift hn hμ h₀.isConnected.isPreconnected
    h₁.isConnected.isPreconnected D D'⟩
  obtain ⟨M, i₁, i₂, -, i₃, ι, hι, hr⟩ := SeidelSmith.exists_isKahlerEmbedding_fibre hn hμ
  have hη : IsVolumeFormOn (range ι) (fibreVolume n) := hr ▸ isVolumeFormOn_fibre hn hμ
  obtain ⟨h₂, θ₀, hθ₀⟩ := IsSourceLagrangian.exists_isGrading hι hη (hr ▸ h₀)
  obtain ⟨h₃, θ₁, hθ₁⟩ := IsSourceLagrangian.exists_isGrading hι hη (hr ▸ h₁)
  exact ⟨θ₀, θ₁, (nonempty_floerData_fibre_iff hn hμ).2 ⟨⟨hr ▸ h₂, hθ₀⟩, hr ▸ h₃, hθ₁⟩⟩

end Fibre

/-! ### Two circles -/

/-- The circles meet in two points. -/
theorem generator_cases (x : data.Generator) : x = bottomCorner ∨ x = topCorner :=
  eq_corner x

/-- One has degree zero, the other degree one. -/
theorem hasDegree_corners (k : ℤ) :
    (data.HasDegree topCorner k ↔ k = 0) ∧ (data.HasDegree bottomCorner k ↔ k = 1) :=
  ⟨hasDegree_topCorner k, hasDegree_bottomCorner k⟩

/-- **The differential is not zero**: the one rigid strip leads from the corner of degree one at
`-∞` to the one of degree zero at `+∞`, so the latter goes to the former. -/
theorem differential_topCorner :
    data.differential (Finsupp.single topCorner 1) = Finsupp.single bottomCorner 1 := by
  refine Finsupp.ext fun x => ?_
  rw [differential_apply]
  obtain rfl | rfl := eq_corner x
  · rw [ncard_rigidStrips_corners, Nat.cast_one, Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne bottomCorner_ne_topCorner.symm,
      rigidStrips_data_eq_empty fun h => bottomCorner_ne_topCorner h.1.symm, ncard_empty,
      Nat.cast_zero]

/-- The other corner is closed. -/
theorem differential_bottomCorner : data.differential (Finsupp.single bottomCorner 1) = 0 :=
  Finsupp.ext fun x => by
    rw [differential_apply, rigidStrips_data_eq_empty fun h => bottomCorner_ne_topCorner h.2,
      ncard_empty, Nat.cast_zero, Finsupp.zero_apply]

/-- **The cohomology of the two circles vanishes** in every degree. -/
theorem cohomology_circles (k : ℤ) : Subsingleton (data.cohomology k) := by
  refine Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun ⟨v, hv, hker⟩ _ => ?_)
  have hval : ∀ x : data.Generator, ¬ data.HasDegree x k → v x = 0 := fun x hx => by
    by_contra h
    exact hx ((Finsupp.mem_supported _ v).1 hv (Finsupp.mem_support_iff.2 h))
  have hd : ∀ a b, data.differential (Finsupp.single bottomCorner a + Finsupp.single topCorner b) =
      Finsupp.single bottomCorner b := fun a b => by
    rw [← mul_one a, ← mul_one b, ← smul_eq_mul, ← smul_eq_mul, ← Finsupp.smul_single,
      ← Finsupp.smul_single, map_add, map_smul, map_smul, differential_topCorner,
      differential_bottomCorner, smul_zero, zero_add, Finsupp.smul_single]
  have hv2 : v = Finsupp.single bottomCorner (v bottomCorner) +
      Finsupp.single topCorner (v topCorner) := Finsupp.ext fun x => by
    obtain rfl | rfl := eq_corner x <;>
      simp [bottomCorner_ne_topCorner, bottomCorner_ne_topCorner.symm]
  have htop : v topCorner = 0 := by
    have h := LinearMap.mem_ker.1 hker
    rw [hv2, hd] at h
    exact Finsupp.single_eq_zero.1 h
  rw [htop, Finsupp.single_zero, add_zero] at hv2
  refine Submodule.mem_comap.2 (Submodule.mem_map.2 ?_)
  by_cases hk : k = 1
  · refine ⟨Finsupp.single topCorner (v bottomCorner), Finsupp.single_mem_supported _ _
      ((hasDegree_topCorner _).2 (by omega)), ?_⟩
    have h := hd 0 (v bottomCorner)
    rw [Finsupp.single_zero, zero_add] at h
    exact h.trans hv2.symm
  · refine ⟨0, zero_mem _, ?_⟩
    rw [hval bottomCorner fun h => hk ((hasDegree_bottomCorner k).1 h), Finsupp.single_zero] at hv2
    exact (map_zero _).trans hv2.symm

/-- The closed complex curve of the points `(4√3 ζ, 7 / (ζ + 2), 7 / (ζ - 2))`. -/
def twicePunctured : Set (EuclideanSpace ℂ (Fin 3)) :=
  {y | (y 0 / (4 * √3) + 2) * y 1 = 7 ∧ (y 0 / (4 * √3) - 2) * y 2 = 7}

/-- Its points with `ζ` on the circle of radius `√2` about `σ`. -/
def circleOver (σ : ℝ) : Set (EuclideanSpace ℂ (Fin 3)) :=
  {y ∈ twicePunctured | ‖y 0 / (4 * √3) - σ‖ ^ 2 = 2}

theorem range_embedding_eq : range embedding = twicePunctured := by
  rw [range_embedding]
  simp [twicePunctured, coordinate, div_eq_inv_mul]

theorem lagrangian_eq (σ : ℝ) : lagrangian σ = circleOver σ := by
  have h (ζ : plane) : ζ ∈ circle σ ↔ ‖embedding ζ 0 / (4 * √3) - σ‖ ^ 2 = 2 := by
    have h1 : embedding ζ 0 / (4 * √3) = ζ.1 0 :=
      (div_eq_inv_mul _ _).trans (coordinate_curve (ζ.1 0))
    rw [h1, Complex.sq_norm, Complex.normSq_apply, circle, mem_ofPred_eq, power, sub_eq_zero]
    simp [sq]
  rw [lagrangian, circleOver, ← range_embedding_eq]
  ext y
  constructor
  · rintro ⟨ζ, hζ, rfl⟩
    exact ⟨mem_range_self ζ, (h ζ).1 hζ⟩
  · rintro ⟨⟨ζ, rfl⟩, hζ⟩
    exact ⟨ζ, (h ζ).2 hζ, rfl⟩

/-- **Two circles** that meet in two points, of the degrees zero and one: the differential carries
the one of degree zero to the other, and the cohomology vanishes. -/
theorem exists_floerData_circles :
    ∃ (η : EuclideanSpace ℂ (Fin 3) → EuclideanSpace ℂ (Fin 3) [⋀^Fin 1]→ₗ[ℂ] ℂ)
      (θ₀ θ₁ : EuclideanSpace ℂ (Fin 3) → ℝ)
      (D : FloerData twicePunctured η (circleOver (-1)) θ₀ (circleOver 1) θ₁) (x y : D.Generator),
      x ≠ y ∧ (∀ z, z = x ∨ z = y) ∧ (∀ k, D.HasDegree x k ↔ k = 0) ∧
        (∀ k, D.HasDegree y k ↔ k = 1) ∧
        D.differential (Finsupp.single x 1) = Finsupp.single y 1 ∧
        D.differential (Finsupp.single y 1) = 0 ∧ ∀ k, Subsingleton (D.cohomology k) := by
  rw [← range_embedding_eq, ← lagrangian_eq, ← lagrangian_eq]
  exact ⟨volume, _, _, data, topCorner, bottomCorner, bottomCorner_ne_topCorner.symm,
    fun z => (eq_corner z).symm, hasDegree_topCorner, hasDegree_bottomCorner,
    differential_topCorner, differential_bottomCorner, cohomology_circles⟩

/-! ### The two-sphere -/

section Sphere

open FurtherNotions.AbouzaidSmith.Sphere SymplecticKhovanov KhovanovStudies.SymplecticKhovanov

/-- The Hermitian matrices in the fibre of the adjoint quotient over `-1` and `1`. -/
def hermitianSphere : Set (Slice 1) :=
  {y ∈ fibre 1 ![-1, 1] | (sliceMatrix y).IsHermitian}

theorem sphereFibre_eq : sphereFibre = fibre 1 ![-1, 1] := by
  rw [sphereFibre]
  congr! 1
  funext k
  fin_cases k <;> simp [symmetricPoints]

theorem roundSphere_eq : roundSphere = hermitianSphere := by
  have h1 (y : Slice 1) : adjointMap y = y ↔ (sliceMatrix y).IsHermitian := by
    rw [Matrix.IsHermitian.ext_iff, Subtype.ext_iff, PiLp.ext_iff]
    simp [sliceMatrix]
  ext y
  rw [hermitianSphere, mem_ofPred_eq, ← h1, fibre_one, roundSphere, realSphere, mem_ofPred_eq,
    quadric, mem_ofPred_eq, and_comm]
  norm_num

/-- **The cohomology of a two-sphere with itself is that of the sphere**: after an isotopy the
sphere meets itself in two poles, of the degrees zero and two. -/
theorem exists_floerData_sphere : ∃ (θ₀ : ℝ) (D : FloerData (fibre 1 ![-1, 1]) (fibreVolume 1)
      hermitianSphere (fun _ => θ₀) hermitianSphere fun _ => θ₀)
    (x y : D.Generator), (∀ z, z = x ∨ z = y) ∧ (∀ k, D.HasDegree x k ↔ k = 0) ∧
      (∀ k, D.HasDegree y k ↔ k = 2) ∧
      ∀ k, Module.finrank (ZMod 2) (D.cohomology k) = if k = 0 ∨ k = 2 then 1 else 0 := by
  rw [← sphereFibre_eq, ← roundSphere_eq]
  obtain ⟨θ₀, D, -, -, hb, hdeg, hD⟩ := exists_floerData_roundSphere
  obtain ⟨x, hx, hx'⟩ := hb.surjOn (.inl rfl : pole 1 ∈ ({pole 1, pole (-1)} : Set _))
  obtain ⟨y, hy, hy'⟩ := hb.surjOn (.inr rfl : pole (-1) ∈ ({pole 1, pole (-1)} : Set _))
  have hz : ∀ z : D.Generator, z = ⟨x, hx⟩ ∨ z = ⟨y, hy⟩ := fun z => by
    refine (hb.mapsTo z.2).imp (fun h => ?_) fun h => ?_
    exacts [Subtype.ext (hb.injOn z.2 hx (h.trans hx'.symm)),
      Subtype.ext (hb.injOn z.2 hy (h.trans hy'.symm))]
  have hdx : ∀ k, D.HasDegree ⟨x, hx⟩ k ↔ k = 0 := fun k => by
    rw [hdeg, hx', poleDegree_one, eq_comm]
  have hdy : ∀ k, D.HasDegree ⟨y, hy⟩ k ↔ k = 2 := fun k => by
    rw [hdeg, hy', poleDegree_neg_one, eq_comm]
  refine ⟨θ₀, D, ⟨x, hx⟩, ⟨y, hy⟩, hz, hdx, hdy, fun k => ?_⟩
  rw [finrank_cohomology_of_differential_eq_zero hD]
  split_ifs with hk
  · obtain rfl | rfl := hk
    · refine ncard_eq_one.2 ⟨⟨x, hx⟩, Subset.antisymm (fun z h => ?_) (singleton_subset_iff.2
        ((hdx 0).2 rfl))⟩
      exact (hz z).resolve_right fun h1 => by simpa using (hdy 0).1 (h1 ▸ h)
    · refine ncard_eq_one.2 ⟨⟨y, hy⟩, Subset.antisymm (fun z h => ?_) (singleton_subset_iff.2
        ((hdy 2).2 rfl))⟩
      exact (hz z).resolve_left fun h1 => by simpa using (hdx 2).1 (h1 ▸ h)
  · have := finite_generator D
    refine (ncard_eq_zero (toFinite _)).2 (eq_empty_of_forall_notMem fun z h => hk ?_)
    obtain rfl | rfl := hz z
    exacts [.inl ((hdx k).1 h), .inr ((hdy k).1 h)]

end Sphere

/-! ### The point -/

/-- Data for the point with the gradings `0` and `m`. -/
def pointData (m : ℤ) :
    FloerData (d := 0) ({0} : Set ℂ)
      (fun _ => AlternatingMap.constOfIsEmpty ℂ ℂ (Fin 0) 1)
      {0} (fun _ => 0) {0} (fun _ => (m : ℝ)) where
  M := Point
  ι := pointEmb
  isKahlerEmbedding := isKahlerEmbedding_point
  range_eq := range_pointEmb
  isVolumeFormOn := isVolumeFormOn_const_one _ fun _ _ => rfl
  isGradedLagrangian_fst := isGradedLagrangian_singleton _ ⟨0, by simp⟩
  isGradedLagrangian_snd := isGradedLagrangian_singleton _ ⟨m, rfl⟩
  isCompact_fst := isCompact_singleton
  isCompact_snd := isCompact_singleton
  hamiltonian := fun _ _ => 0
  flow := fun _ y => y
  isHamiltonianFlow := SeidelSmith.isHamiltonianFlow_id (range_pointEmb ▸
    isSymplecticSubmanifold_range isKahlerEmbedding_point)
  grading := fun _ _ => (m : ℝ)
  continuousOn_grading := continuousOn_const
  grading_zero := fun _ _ => rfl
  hasSquaredPhase := fun y hy s _ => by
    obtain rfl : y = 0 := hy
    simp only [image_id']
    refine (hasSquaredPhase_point_iff _).2 ?_
    rw [mul_comm]
    exact Circle.exp_int_mul_two_pi m
  J := complexStructurePath Point
  isRegularPath := isRegularPath_point

/-- Its one generator has the degree `m`, the second grading less the first, and no other. -/
theorem hasDegree_point_iff (m : ℤ) (x : (pointData m).Generator) (k : ℤ) :
    (pointData m).HasDegree x k ↔ k = m := by
  have hz : (pointData m).ι x = (0 : ℂ) := rfl
  simp only [FloerData.HasDegree, hz]
  simp only [pointData, image_id', tangent_singleton_zero, hasMaslovDegree_point_iff,
    mem_singleton_iff, exists_eq_left, sub_zero, true_and, Int.cast_inj]

/-- There is no differential. -/
theorem differential_point (m : ℤ) : (pointData m).differential = 0 := by
  refine Finsupp.lhom_ext fun y c => ?_
  have h : ∀ x : (pointData m).Generator, rigidStrips (pointData m).J (pointData m).firstSet
      (pointData m).secondSet x.1 y.1 = ∅ := fun x =>
    rigidStrips_point (complexStructurePath Point) _ _ x.1 y.1
  simp only [FloerData.differential, Finsupp.linearCombination_single, h, ncard_empty,
    Nat.cast_zero, Finsupp.single_zero, finsum_zero, smul_zero, LinearMap.zero_apply]

/-- The cohomology of the point is `ℤ/2` in degree `m`, and zero in the others. -/
theorem finrank_cohomology_point (m k : ℤ) :
    Module.finrank (ZMod 2) ((pointData m).cohomology k) = if k = m then 1 else 0 := by
  rw [finrank_cohomology_of_differential_eq_zero (differential_point m)]
  simp only [hasDegree_point_iff]
  split_ifs with hk
  · simp only [hk, ofPred_true]
    exact ncard_eq_one.2 ⟨⟨(0 : Point), rfl, 0, rfl, rfl⟩, eq_singleton_iff_unique_mem.2
      ⟨mem_univ _, fun x _ => Subtype.ext (Subsingleton.elim (α := Point) _ _)⟩⟩
  · simp [hk]

/-! ### What has no data -/

/-- The real line is not compact, so it has no data, be it the first submanifold or the second. -/
theorem isEmpty_floerData_line (η : ℂ → ℂ [⋀^Fin 1]→ₗ[ℂ] ℂ) (θ₀ θ₁ : ℂ → ℝ) :
    IsEmpty (FloerData univ η {y : ℂ | y.im = 0} θ₀ ∅ θ₁) ∧
      IsEmpty (FloerData univ η ∅ θ₀ {y : ℂ | y.im = 0} θ₁) := by
  have h : ¬ IsCompact {y : ℂ | y.im = 0} := fun h => by
    obtain ⟨r, hr⟩ := h.isBounded.exists_norm_le
    have h1 := hr ((|r| + 1 : ℝ) : ℂ) (by simp)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h1
    linarith [le_abs_self r]
  exact ⟨⟨fun D => h D.isCompact_fst⟩, ⟨fun D => h D.isCompact_snd⟩⟩

/-- The unit circle of the plane bounds a disc of positive area, so it is not exact. -/
theorem isEmpty_floerData_circle (η : ℂ → ℂ [⋀^Fin 1]→ₗ[ℂ] ℂ) (θ₀ θ₁ : ℂ → ℝ) :
    IsEmpty (FloerData univ η (Metric.sphere 0 1) θ₀ ∅ θ₁) := by
  refine ⟨fun D => EmbeddedKahler.Sanity.not_isCompactExactLagrangian_circle ?_⟩
  have h := D.isGradedLagrangian_fst
  obtain ⟨k, hk, hkL⟩ := SeidelSmith.exists_contDiff_primitive h (isCompact_sphere _ _).isClosed
  refine ⟨EmbeddedKahler.Sanity.isSymplecticSubmanifold_of_isOpen isOpen_univ, subset_univ _,
    isCompact_sphere _ _, ⟨1, h.2.1, fun y _ => ?_⟩, h.2.2.1, k, hk, hkL⟩
  rw [GradingTest.tangent_univ, finrank_top, Complex.finrank_real_complex]

/-- There are no data for the grading `1/2` of the point, whose phase is `-1`, as the first or the
second grading. -/
theorem isEmpty_floerData_half :
    IsEmpty (FloerData (d := 0) ({0} : Set ℂ)
      (fun _ => AlternatingMap.constOfIsEmpty ℂ ℂ (Fin 0) 1) {0} (fun _ => (1 / 2 : ℝ)) ∅
      (fun _ => 0)) ∧
    IsEmpty (FloerData (d := 0) ({0} : Set ℂ)
      (fun _ => AlternatingMap.constOfIsEmpty ℂ ℂ (Fin 0) 1) ∅ (fun _ => 0) {0}
      (fun _ => (1 / 2 : ℝ))) := by
  have h : ¬ IsGradedLagrangian (d := 0) ({0} : Set ℂ) (fun _ =>
      AlternatingMap.constOfIsEmpty ℂ ℂ (Fin 0) 1) {0} (fun _ => (1 / 2 : ℝ)) := fun h => by
    have h0 := h.2.2.2.2.2 0 rfl
    rw [hasSquaredPhase_point_iff] at h0
    have h1 := congrArg (fun z : Circle => (z : ℂ)) h0
    simp [Circle.coe_exp, mul_comm] at h1
    rw [mul_comm, Complex.exp_pi_mul_I] at h1
    norm_num at h1
  exact ⟨⟨fun D => h D.isGradedLagrangian_fst⟩, ⟨fun D => h D.isGradedLagrangian_snd⟩⟩

/-- There are no data for forms that vanish. -/
theorem isEmpty_floerData_zeroForm :
    IsEmpty (FloerData (d := 0) ({0} : Set ℂ) (fun _ => 0) ∅ (fun _ => 0) ∅ (fun _ => 0)) :=
  ⟨fun D => by
    obtain ⟨v, -, hv⟩ := D.isVolumeFormOn.2 0 rfl
    exact hv rfl⟩

/-- There are no data on the plane without its origin, which is not closed. -/
theorem isEmpty_floerData_punctured (η : ℂ → ℂ [⋀^Fin 1]→ₗ[ℂ] ℂ) :
    IsEmpty (FloerData ({0}ᶜ : Set ℂ) η ∅ (fun _ => 0) ∅ (fun _ => 0)) := by
  refine ⟨fun D => ?_⟩
  have h := D.isKahlerEmbedding.2.1
  rw [D.range_eq] at h
  have h2 := closure_compl_singleton (x := (0 : ℂ))
  rw [h.closure_eq] at h2
  exact absurd (h2 ▸ mem_univ (0 : ℂ)) (fun h => h rfl)

/-- There are no data in a space of infinite dimension. -/
theorem isEmpty_floerData_infinite
    (η : lp (fun _ : ℕ => ℂ) 2 → lp (fun _ : ℕ => ℂ) 2 [⋀^Fin 0]→ₗ[ℂ] ℂ) :
    IsEmpty (FloerData {0} η ∅ (fun _ => 0) ∅ (fun _ => 0)) := by
  refine ⟨fun D => ?_⟩
  have := D.finiteDimensional
  let b : HilbertBasis ℕ ℂ (lp (fun _ : ℕ => ℂ) 2) := ⟨LinearIsometryEquiv.refl ℂ _⟩
  have := b.orthonormal.linearIndependent.finite
  exact not_finite ℕ

/-! ### The isotopy and the continued grading -/

/-- The isotopy keeps the submanifold: in all data for the point with itself the point stays. -/
theorem nonempty_generator_point {θ₀ θ₁ : ℂ → ℝ} (D : FloerData (d := 0) ({0} : Set ℂ)
      (fun _ => AlternatingMap.constOfIsEmpty ℂ ℂ (Fin 0) 1) {0} θ₀ {0} θ₁) :
    Nonempty D.Generator := by
  obtain ⟨x, hx⟩ : (0 : ℂ) ∈ range D.ι := D.range_eq.ge rfl
  exact ⟨⟨x, hx, 0, rfl, ((D.isHamiltonianFlow.bijOn 1 ⟨zero_le_one, le_rfl⟩).mapsTo rfl).trans
    hx.symm⟩⟩

/-- An empty second submanifold leaves no generator, whatever the first is. -/
theorem isEmpty_generator_of_empty {θ₀ θ₁ : ℂ → ℝ}
    (D : FloerData (d := 0) ({0} : Set ℂ)
      (fun _ => AlternatingMap.constOfIsEmpty ℂ ℂ (Fin 0) 1) {0} θ₀ ∅ θ₁) :
    IsEmpty D.Generator :=
  ⟨fun x => by simpa [FloerData.secondSet] using x.2.2⟩

/-- The grading is continued from the given one: in all data for the point graded twice by zero
the generator has degree zero alone. -/
theorem degree_point_of_data (D : (FloerData (d := 0) ({0} : Set ℂ)
      (fun _ => AlternatingMap.constOfIsEmpty ℂ ℂ (Fin 0) 1) {0} (fun _ => 0) {0} (fun _ => 0)))
    (x : D.Generator) (k : ℤ) (h : D.HasDegree x k) : k = 0 := by
  obtain ⟨y, hy, hxy, h⟩ := h
  obtain rfl : y = 0 := hy
  have hz : D.ι x = 0 := (D.range_eq ▸ mem_range_self (f := D.ι) x.1 :)
  rw [image_singleton, hxy, hz, tangent_singleton_zero, hasMaslovDegree_point_iff, sub_zero] at h
  have hint : ∀ s : Icc (0 : ℝ) 1, ∃ m : ℤ, D.grading 0 s = m := fun s => by
    have hs := D.hasSquaredPhase 0 rfl s s.2
    rw [image_singleton, show D.flow s 0 = 0 from (D.isHamiltonianFlow.bijOn s s.2).mapsTo rfl,
      hasSquaredPhase_point_iff] at hs
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 hs
    exact ⟨m, mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) (by linarith)⟩
  have hc : Continuous fun s : Icc (0 : ℝ) 1 => D.grading 0 s :=
    D.continuousOn_grading.comp_continuous (continuous_const.prodMk continuous_subtype_val)
      fun s => ⟨rfl, s.2⟩
  choose m hm using hint
  have hm' : Continuous m := Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2
    (by simpa [Function.comp_def, ← hm] using hc)
  have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  have h01 : m ⟨1, zero_le_one, le_rfl⟩ = m ⟨0, le_rfl, zero_le_one⟩ :=
    PreconnectedSpace.constant inferInstance hm'
  have h1 := hm ⟨1, zero_le_one, le_rfl⟩
  rw [h01, ← hm, D.grading_zero 0 rfl] at h1
  exact_mod_cast (h.trans h1 : (k : ℝ) = 0)

end EmbeddedKahler.FloerDataSanity

end
