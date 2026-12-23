/-
Tests of the orientations of determinant lines over the cylinder.
-/
import Canon.InstantonFloer.Admissible.Orientation.DeterminantLine
import Canon.Lemmas.GaugeAnalysis.TorusFraming.Twisted
import Canon.Lemmas.InstantonFloer.Admissible.KernelBases
import Canon.Lemmas.InstantonFloer.Admissible.KernelRays
import Canon.Lemmas.InstantonFloer.Admissible.ShiftedOperator
import Canon.Lemmas.InstantonFloer.Admissible.SobolevSections.PlacedKink
import Canon.Lemmas.InstantonFloer.Admissible.VoidFramings
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.FirstOrder

/-!
# Tests of the orientations of determinant lines over the cylinder

The operator of a connection over a closed 3-manifold has a determinant line with two orientations,
and so has the linearised operator along its constant path.  Framings with the same unknowns give
the same orientation if and only if their equations orient the kernel of the stabilised operator in
the same way.  Solutions give an orientation if and only if the operator is onto and they are a
basis of its kernel, and two bases give the same one if and only if the change of bases is positive.
A basis gives the orientation of the framings by equations alone that are positive on it, which is
that of `v₁ ∧ ⋯ ∧ vₖ` in the top exterior power of the kernel.

For the flat connection on the twisted 3-torus the operator is invertible, and the empty basis of
its kernel gives an orientation.  There is an operator over the same cylinder with a kernel of
dimension one, where the positive multiples of a solution give one orientation.  Over the space with
no points each operator has two orientations.

A linear operator that has an orientation is Fredholm for all small weights.  The operator zero,
which is not Fredholm, has none.
-/

noncomputable section

set_option maxSynthPendingDepth 3

namespace InstantonFloer.Admissible.DeterminantLineSanity

open scoped ContDiff Manifold TensorProduct Topology
open Set Filter MeasureTheory InstantonWeb VoidCylinder
open Module (Basis Dual Ray finrank)
open Supplements.DeterminantLine (IsInducedBy)
open FurtherNotions.OrientationTransport (gen)
open GaugeAnalysis.TorusParity (axisField)
open GaugeAnalysis.TwistedTorus (circleConnection dualCircle)
open InstantonWeb.EmptyModel (baseAtlas)
open FurtherProofs.InstantonKnot.Official

section Algebra

open SingularInstanton

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {D : U → T} {E : Submodule ℝ U} {F : Submodule ℝ T} {Q0 : Set (U → ℝ)}

omit [AddCommGroup U] [Module ℝ U] in
/-- The two parts of the equation of a border. -/
private theorem extend_eq_iff {m n : ℕ} {ψ : Fin m → T} {Q : U → Fin n → ℝ}
    {R : Matrix (Fin n) (Fin m) ℝ} {x : U × (Fin m → ℝ)} {f : T} {y : Fin n → ℝ} :
    Border.extend D ψ Q R x = (f, y) ↔ D x.1 + ∑ j, x.2 j • ψ j = f ∧ Q x.1 + R.mulVec x.2 = y :=
  Prod.ext_iff

/-- The relative sign of framings with the same unknowns is that of their equations on the kernel of
the map with these unknowns. -/
private theorem relSign_mul_sign_det (hl : IsLinearMap ℝ fun u : E => D u) {m n : ℕ}
    {ψ : Fin m → T} {Q Q' : U → Fin n → ℝ} {R R' : Matrix (Fin n) (Fin m) ℝ}
    (hf : Border.IsFraming (⟨m, n, ψ, Q, R⟩ : Border U T) D E F Q0)
    (hg : Border.IsFraming (⟨m, n, ψ, Q', R'⟩ : Border U T) D E F Q0)
    {x : Fin n → U × (Fin m → ℝ)}
    (hx : ∀ j, (x j).1 ∈ E ∧ D (x j).1 + ∑ i, (x j).2 i • ψ i = 0) :
    relSign D (E : Set U) F Q0 (⟨m, n, ψ, Q, R⟩ : Border U T) ⟨m, n, ψ, Q', R'⟩ *
        (SignType.sign (Matrix.of fun i j => (Q' (x j).1 + R'.mulVec (x j).2) i).det : ℤ) =
      (SignType.sign (Matrix.of fun i j => (Q (x j).1 + R.mulVec (x j).2) i).det : ℤ) := by
  obtain ⟨-, -, fadd, fsmul, -⟩ := (Border.isFraming_mk_iff ψ Q R).1 hf
  obtain ⟨-, -, gadd, gsmul, gsol⟩ := (Border.isFraming_mk_iff ψ Q' R').1 hg
  let q : E × (Fin m → ℝ) →ₗ[ℝ] Fin n → ℝ :=
    LinearMap.coprod
      { toFun := fun u => Q u
        map_add' := fun u v => fadd u u.2 v v.2
        map_smul' := fun c u => fsmul c u u.2 } R.mulVecLin
  let q' : E × (Fin m → ℝ) →ₗ[ℝ] Fin n → ℝ :=
    LinearMap.coprod
      { toFun := fun u => Q' u
        map_add' := fun u v => gadd u u.2 v v.2
        map_smul' := fun c u => gsmul c u u.2 } R'.mulVecLin
  let L : E × (Fin m → ℝ) →ₗ[ℝ] T := LinearMap.coprod (hl.mk' _) (Fintype.linearCombination ℝ ψ)
  have hL (u : E × (Fin m → ℝ)) : L u = D u.1 + ∑ j, u.2 j • ψ j := by
    simp [L, Fintype.linearCombination_apply]
  let s (i : Fin n) := Border.solve D (E : Set U) ψ Q' R' (0, Pi.single i 1)
  have hs (i : Fin n) := Border.solve_spec (gsol 0 F.zero_mem (Pi.single i 1)).exists
  let y (i : Fin n) : E × (Fin m → ℝ) := (⟨(s i).1, (hs i).1⟩, (s i).2)
  have hy (i : Fin n) : L (y i) = 0 ∧ q' (y i) = Pi.single i 1 :=
    ⟨(hL _).trans (extend_eq_iff.1 (hs i).2).1, (extend_eq_iff.1 (hs i).2).2⟩
  let z (j : Fin n) : E × (Fin m → ℝ) := (⟨(x j).1, (hx j).1⟩, (x j).2)
  have hz (j : Fin n) : z j = ∑ i, q' (z j) i • y i := by
    have h1 : q' (∑ i, q' (z j) i • y i) = q' (z j) := by
      simp only [map_sum, map_smul, hy]
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    have h2 := (gsol 0 F.zero_mem (q' (z j))).unique (y₁ := (_, _)) (y₂ := (_, _))
      ⟨(z j).1.2, extend_eq_iff.2 ⟨(hx j).2, rfl⟩⟩
        ⟨(∑ i, q' (z j) i • y i).1.2, extend_eq_iff.2 ⟨(hL _).symm.trans (by simp [hy]), h1⟩⟩
    exact Prod.ext (Subtype.ext (Prod.mk.inj h2).1) (Prod.mk.inj h2).2
  set N : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => q (y j) i
  have hmul : (Matrix.of fun i j => q (z j) i) = N * Matrix.of fun i j => q' (z j) i := by
    refine Matrix.ext fun i j => ?_
    have h := congrFun (congrArg q (hz j)) i
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    simpa [N, Matrix.mul_apply, mul_comm] using h
  have hcomp : (Border.compMatrix D (E : Set U) ψ ψ Q Q' R R').det = N.det := by
    have h0 : Border.solve D (E : Set U) ψ Q' R' (0, 0) = 0 :=
      Border.solve_eq (gsol 0 F.zero_mem 0) ⟨E.zero_mem, extend_eq_iff.2
        ⟨(hL 0).symm.trans (map_zero L), map_zero q'⟩⟩
    have h1 : Border.compMatrix D (E : Set U) ψ ψ Q Q' R R' =
        Matrix.fromBlocks 1 (Matrix.of fun l i => (y i).2 l) 0 N := by
      ext l (i | i)
      · simp only [Border.compMatrix, Matrix.of_apply, Sum.elim_inl, sub_self]
        erw [h0]
        have h2 : Q 0 = 0 := hf.Q_zero E.zero_mem
        have h3 : Q' 0 = 0 := hg.Q_zero E.zero_mem
        cases l <;> simp [Matrix.one_apply, h2, h3]
      · have h2 (l) : (Q' (s i).1 + R'.mulVec (s i).2) l = Pi.single (M := fun _ => ℝ) i 1 l :=
          congrFun (hy i).2 l
        have h3 (l) : N l i = (Q (s i).1 + R.mulVec (s i).2) l := rfl
        cases l with
        | inl l => simp [Border.compMatrix, y, s]
        | inr l =>
          have h4 : (1 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) (.inr l) (.inr i) =
              Pi.single (M := fun _ => ℝ) i 1 l := by
            simp [Matrix.one_apply, Pi.single_apply]
          simp only [Border.compMatrix, Matrix.of_apply, Sum.elim_inr, Matrix.fromBlocks_apply₂₂,
            h3, h4, ← h2, Matrix.sub_mulVec, Pi.add_apply, Pi.sub_apply, s]
          ring
    rw [h1, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]
  have h1 : SignType.sign (Matrix.of fun i j => q (z j) i).det =
      SignType.sign N.det * SignType.sign (Matrix.of fun i j => q' (z j) i).det := by
    rw [hmul, Matrix.det_mul, sign_mul]
  rw [FloerAnalysis.Orientation.relSign_eq_sign_compMatrix hl hf hg, hcomp]
  refine Eq.trans ?_ (congrArg ((↑) : SignType → ℤ) h1.symm)
  push_cast
  rfl

end Algebra

section Unknowns

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {P : BifoldBundle A} {D : (ℝ → FramePair A) → ℝ → FramePair A} {o : DetOrientation P D} {m k : ℕ}
  {ψ : Fin m → ℝ → FramePair A} {Q Q' : (ℝ → FramePair A) → Fin k → ℝ}
  {R R' : Matrix (Fin k) (Fin m) ℝ} {u : Fin k → ℝ → FramePair A} {p : Fin k → Fin m → ℝ}

/-- **Solutions that give an orientation** are a basis of the kernel for all small weights, where
the operator is onto. -/
theorem surjOn_of_isGivenByKernel {v : Fin k → ℝ → FramePair A}
    (hD : ∀ᶠ ε in 𝓝[>] (0 : ℝ), SingularInstanton.IsLinearOn (extend P ε D) (sobolevSpace P ε 1)
      (sobolevSpace P ε 0)) (h : o.IsGivenByKernel v) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      SurjOn (extend P ε D) (sobolevSpace P ε 1) (sobolevSpace P ε 0) ∧
        ∀ u ∈ sobolevSpace P ε 1, extend P ε D u = 0 →
          ∃! c : Fin k → ℝ, ∑ j, c j • Submodule.Quotient.mk (v j) = u :=
  h.surjOn_and_existsUnique hD

/-- **Framings with the same unknowns** `ψ` give the same orientation if and only if their equations
orient the kernel of the operator with these unknowns in the same way. -/
theorem isGivenBy_iff_det_pos
    (hD : ∀ᶠ ε in 𝓝[>] (0 : ℝ), SingularInstanton.IsLinearOn (extend P ε D) (sobolevSpace P ε 1)
      (sobolevSpace P ε 0))
    (hb : o.IsGivenBy ⟨m, k, ψ, Q, R⟩) (hc : IsFraming P D ⟨m, k, ψ, Q', R'⟩)
    (hu : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j, (Submodule.Quotient.mk (u j) : SectionClass A) ∈
      sobolevSpace P ε 1 ∧ extend P ε D (Submodule.Quotient.mk (u j)) +
        ∑ i, p j i • Submodule.Quotient.mk (ψ i) = 0)
    (hpos : 0 < (Matrix.of fun i j => (Q (u j) + R.mulVec (p j)) i).det) :
    o.IsGivenBy ⟨m, k, ψ, Q', R'⟩ ↔
      0 < (Matrix.of fun i j => (Q' (u j) + R'.mulVec (p j)) i).det := by
  have key : ∀ᶠ ε in 𝓝[>] (0 : ℝ), SingularInstanton.relSign (extend P ε D) (sobolevSpace P ε 1)
      (sobolevSpace P ε 0) (classForms A) (classBorder ⟨m, k, ψ, Q, R⟩)
      (classBorder ⟨m, k, ψ, Q', R'⟩) *
        (SignType.sign (Matrix.of fun i j => (Q' (u j) + R'.mulVec (p j)) i).det : ℤ) = 1 := by
    filter_upwards [hD, hb.1.2, hc.2, hu] with ε ⟨⟨E, hE, hl⟩, F, hF⟩ h h' hu
    rw [← hE] at h h' hu ⊢
    rw [← hF] at h h' ⊢
    have h1 := relSign_mul_sign_det (ψ := fun j => (Submodule.Quotient.mk (ψ j) : SectionClass A))
      (Q := fun u => Q u.out) (Q' := fun u => Q' u.out) (R := R) (R' := R') hl h h'
        (x := fun j => (Submodule.Quotient.mk (u j), p j)) hu
    have h2 (j) : Q (Submodule.Quotient.mk (u j) : SectionClass A).out = Q (u j) :=
      hb.1.1.classBorder_mk (u j)
    have h3 (j) : Q' (Submodule.Quotient.mk (u j) : SectionClass A).out = Q' (u j) :=
      hc.1.classBorder_mk (u j)
    simp only [h2, h3, sign_pos hpos] at h1
    exact h1
  refine (DetOrientation.isGivenBy_iff hD hb).trans ⟨fun h => ?_, fun h => ⟨hc, ?_⟩⟩
  · obtain ⟨ε, h1, h2⟩ := (key.and h.2).exists
    rw [h2, one_mul] at h1
    exact sign_eq_one_iff.1 ((by decide : ∀ s : SignType, (s : ℤ) = 1 → s = 1) _ h1)
  · filter_upwards [key] with ε h1
    rwa [sign_pos h, SignType.coe_one, mul_one] at h1

/-- **The framings by equations alone** that give an orientation decide which bases of the kernel
give it: those on which the equations are positive. -/
theorem isGivenByKernel_iff_of_isGivenBy {ψ : Fin 0 → ℝ → FramePair A}
    {R : Matrix (Fin k) (Fin 0) ℝ} {v : Fin k → ℝ → FramePair A}
    (hD : ∀ᶠ ε in 𝓝[>] (0 : ℝ), SingularInstanton.IsLinearOn (extend P ε D) (sobolevSpace P ε 1)
      (sobolevSpace P ε 0))
    (hb : o.IsGivenBy ⟨0, k, ψ, Q, R⟩)
    (hv : ∀ j, v j ∈ cylinderSections P ∧ D (v j) = 0 ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (Submodule.Quotient.mk (v j) : SectionClass A) ∈ sobolevSpace P ε 1 ∧
        extend P ε D (Submodule.Quotient.mk (v j)) = 0) :
    o.IsGivenByKernel v ↔ 0 < (Matrix.of fun i j => Q (v j) i).det := by
  refine ⟨?_, fun h => ⟨hv, _, hb, rfl, rfl, h⟩⟩
  rintro ⟨-, ⟨m, n, ψ', Q', R'⟩, hb', rfl : m = 0, rfl : n = k, h⟩
  obtain rfl : ψ' = ψ := Subsingleton.elim _ _
  have h1 := (isGivenBy_iff_det_pos (p := fun _ => Fin.elim0) hD hb' hb.1 (u := v) ?_ ?_).1 hb
  · have h2 : 0 < (Matrix.of fun i j => Q (v j) i).det := by simpa using h1
    exact h2
  · filter_upwards [eventually_all.2 fun j => (hv j).2.2] with ε h j
    simpa using h j
  · have h2 : 0 < (Matrix.of fun i j => Q' (v j) i).det := h
    simpa using h2

/-- **The top exterior power**: framings make the orientations of the determinant line those of the
line `Λ^max (ker D) ⊗ (Λ^max (coker D))^*`.  If the solutions `v` give an orientation, the cokernel
is zero, and the orientation is that of `v₁ ∧ ⋯ ∧ vₖ`. -/
theorem exists_equiv_ray_of_isGivenByKernel [CompactSpace M] [T2Space M]
    (hD : IsCylinderOperator P D) {v : Fin k → ℝ → FramePair A} (h : o.IsGivenByKernel v) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ e : DetOrientation P D ≃
        Ray ℝ (⋀[ℝ]^(finrank ℝ (hD.Ker ε)) (hD.Ker ε) ⊗[ℝ]
          Dual ℝ (⋀[ℝ]^(finrank ℝ (hD.Coker ε)) (hD.Coker ε))),
      (∀ b, IsFraming P D b → ∀ o : DetOrientation P D, o.IsGivenBy b ↔
        IsInducedBy (classBorder b) (e o)) ∧
      ∃ (x : Basis (Fin k) ℝ (hD.Ker ε)) (c : Basis (Fin 0) ℝ (hD.Coker ε)) (h : gen x c ≠ 0),
        (∀ j, ((x j : sobolevSubmodule P ε 1) : SectionClass A) = Submodule.Quotient.mk (v j)) ∧
          e o = rayOfNeZero ℝ (gen x c) h :=
  ((DetOrientation.existsUnique_equiv_ray_of_fredholm hD (h.finiteDimensional hD)).and
    (DetOrientation.isGivenByKernel_iff_rayOfNeZero hD (h.finiteDimensional hD) h.1)).mono
      fun _ h' => h'.1.exists.elim fun e he => ⟨e, he, (h'.2 e he o).1 h⟩

end Unknowns

section Closed

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {P : BifoldBundle A} {g : BifoldMetric A} [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M]
  [T2Space M] [Nonempty M] (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) (ξ : UnitField g)
  {w : Set M} (π : Perturbation A univ w) (L : SpinLift P (univ \ (∅ ∪ w))) {α : FrameOneForm A}
  (hα : P.IsConnection α)

include ho hA hα

/-- **Over a closed 3-manifold** the determinant line of the operator of each connection has two
orientations. -/
theorem card_endOperator : Nat.card (DetOrientation P (endOperator ξ π L α)) = 2 :=
  card_detOrientation_endOperator ho hA ξ π L hα

/-- **The linearised operator** along the constant path of a connection has two orientations. -/
theorem card_pathOperator :
    Nat.card (DetOrientation P (pathOperator ξ π L (fun _ => α) fun _ => 0)) = 2 := by
  rw [← switchedOperator_top_zero ξ π L fun _ => α]
  exact (exists_isSlidingFamily ho hA ξ π L hα).choose_spec.card_detOrientation ⊤ 0

/-- **Bases of the kernel** give the same orientation if and only if the change of bases has
positive determinant. -/
theorem isGivenByKernel_iff {o : DetOrientation P (endOperator ξ π L α)} {k : ℕ}
    {v v' : Fin k → ℝ → FramePair A} {C : Matrix (Fin k) (Fin k) ℝ} (hv : o.IsGivenByKernel v)
    (hv' : ∀ j, v' j = ∑ i, C i j • v i)
    (h0 : ∀ j, v' j ∈ cylinderSections P ∧ endOperator ξ π L α (v' j) = 0) :
    o.IsGivenByKernel v' ↔ 0 < C.det :=
  isGivenByKernel_endOperator_iff_det_pos ho hA ξ π L hα hv hv' h0

/-- **Solutions give an orientation** if and only if, for all small weights, the operator is onto
and they are a basis of its kernel. -/
theorem exists_isGivenByKernel_iff {k : ℕ} {v : Fin k → ℝ → FramePair A}
    (hv : ∀ j, v j ∈ cylinderSections P ∧ endOperator ξ π L α (v j) = 0) :
    (∃ o : DetOrientation P (endOperator ξ π L α), o.IsGivenByKernel v) ↔ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      SurjOn (extend P ε (endOperator ξ π L α)) (sobolevSpace P ε 1) (sobolevSpace P ε 0) ∧
        ∀ u ∈ sobolevSpace P ε 1, extend P ε (endOperator ξ π L α) u = 0 →
          ∃! c : Fin k → ℝ, ∑ j, c j • Submodule.Quotient.mk (v j) = u :=
  DetOrientation.exists_isGivenByKernel_iff ho hA ξ π L hα hv

end Closed

section Fredholm

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {P : BifoldBundle A} {D : (ℝ → FramePair A) → ℝ → FramePair A} {i : A.Index} {x₀ : Coord 3}
  {ε : ℝ}

/-- There are infinitely many independent sections with compact support near a free point. -/
private theorem exists_linearIndependent (P : BifoldBundle A) [IsManifold I ∞ M] [T2Space M]
    [CompactSpace M] (hx₀ : A.IsRegularPoint i x₀) : ∃ φ : ℕ → ℝ → FramePair A,
      (∀ n, φ n ∈ testSections P) ∧
        LinearIndependent ℝ fun n => (Submodule.Quotient.mk (φ n) : SectionClass A) := by
  obtain ⟨V, hVo, hxV, hVi, F, θ, hF, -, -, hFK⟩ := exists_extendByZero P hx₀
  obtain ⟨r', hr', hrV'⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hVo.mem_nhds hxV)
  set r := min r' (1 / 2)
  have hr : 0 < r := lt_min hr' one_half_pos
  have hr2 : r ≤ 1 / 2 := min_le_right _ _
  have hrV : Metric.closedBall x₀ r ⊆ V :=
    (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans hrV'
  let e : Fin 3 → End3 := fun _ => FlatModel.generator
  let β (n : ℕ) : ContDiffBump ((n, x₀) : ℝ × Coord 3) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let φ (n : ℕ) (t : ℝ) : FramePair A := (0, F fun x => β n (t, x) • e)
  refine ⟨φ, fun n => ?_, linearIndependent_iff'.2 fun s c hc k hk => ?_⟩
  · refine (hFK _ hrV (isCompact_closedBall x₀ r)).2 (fun p => β n p • e)
      ((β n).contDiff.smul (contDiff_const (c := e))) (fun p μ => ?_) (fun p hp => ?_)
        ⟨n + r, fun p hp => ?_⟩
    · show star (β n p • FlatModel.generator) = -(β n p • FlatModel.generator)
      rw [star_smul, star_trivial, FlatModel.star_generator, smul_neg]
    · exact (congrArg (· • e) ((β n).zero_of_le_dist
        ((not_le.1 hp).le.trans (le_max_right _ _)))).trans (zero_smul ℝ e)
    · refine (congrArg (· • e) ((β n).zero_of_le_dist (le_trans ?_ (le_max_left _ _)))).trans
        (zero_smul ℝ e)
      show r ≤ |p.1 - n|
      have := abs_sub_abs_le_abs_sub p.1 n
      rw [Nat.abs_cast] at this
      linarith
  · let L (p : ℝ × Coord 3) : (ℝ → FramePair A) →ₗ[ℝ] End3 × (Fin 3 → End3) :=
      { toFun := fun u => valueAt u i p
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have h1 : (Submodule.Quotient.mk (∑ n ∈ s, c n • φ n) : SectionClass A) = 0 := by
      rw [← hc]
      exact map_sum (nullPaths A).mkQ _ _
    obtain ⟨p, h2, hp⟩ := (Measure.dense_of_ae
      ((Submodule.Quotient.mk_eq_zero _).1 h1 i)).exists_mem_open Metric.isOpen_ball
        ⟨((k : ℝ), x₀), Metric.mem_ball_self (half_pos hr)⟩
    have hp' := max_lt_iff.1 (Metric.mem_ball.1 hp)
    have hL (n : ℕ) : L p (φ n) = (0, β n p • e) := Prod.ext rfl
      (hF _ _ (hrV (hp'.2.le.trans (half_le_self hr.le))))
    have h3 : L p (∑ n ∈ s, c n • φ n) = (0, c k • e) := by
      rw [map_sum, Finset.sum_eq_single k (fun n _ hn => ?_) fun h => (h hk).elim, map_smul, hL,
        (β k).one_of_mem_closedBall (Metric.ball_subset_closedBall hp), one_smul]
      · exact Prod.ext (smul_zero _) rfl
      · have h4 : r ≤ |p.1 - n| := by
          have h5 : |p.1 - k| < r / 2 := hp'.1
          have h6 : (1 : ℝ) ≤ |(k : ℝ) - n| := by
            exact_mod_cast Int.one_le_abs (sub_ne_zero.2 (Nat.cast_injective.ne hn.symm))
          have := abs_sub_le (k : ℝ) p.1 n
          rw [abs_sub_comm] at h5
          linarith
        rw [map_smul, hL, (β n).zero_of_le_dist (h4.trans (le_max_left _ _)), zero_smul]
        exact smul_zero _
    have h4 : c k • e = 0 := (congrArg Prod.snd h3).symm.trans (congrArg Prod.snd h2)
    have h4' : c k • FlatModel.generator = 0 := congrFun h4 0
    refine (smul_eq_zero.1 h4').resolve_right fun h => ?_
    have h5 := congrArg (fun T : End3 => T (EuclideanSpace.single 1 1) 2) h
    simp [FlatModel.generator, FlatModel.ofMatrix_apply] at h5

/-- A linear map with an invertible border has a kernel and a cokernel of finite dimension. -/
private theorem finiteDimensional_of_border {U T : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup T] [Module ℝ T] {L : U →ₗ[ℝ] T} {m n : ℕ} {ψ : Fin m → T}
    (Q : U →ₗ[ℝ] Fin n → ℝ) (hQ : ∀ u, L u = 0 → Q u = 0 → u = 0)
    (hψ : ∀ y, ∃ u, ∃ p : Fin m → ℝ, L u + ∑ j, p j • ψ j = y) :
    FiniteDimensional ℝ L.ker ∧ FiniteDimensional ℝ (T ⧸ L.range) := by
  constructor
  · exact FiniteDimensional.of_injective (Q ∘ₗ L.ker.subtype) (LinearMap.ker_eq_bot.1
      (LinearMap.ker_eq_bot'.2 fun u h => Subtype.ext (hQ u u.2 h)))
  · refine Module.Finite.of_surjective (L.range.mkQ ∘ₗ Fintype.linearCombination ℝ ψ) fun y => ?_
    obtain ⟨y, rfl⟩ := L.range.mkQ_surjective y
    obtain ⟨u, p, rfl⟩ := hψ y
    exact ⟨p, (Submodule.Quotient.eq _).2 ⟨-u, by simp [Fintype.linearCombination_apply]⟩⟩

/-- Limits of combinations of smooth sections with compact support. -/
private theorem tendsToIn_smul_add [CompactSpace M] {k : ℕ} {c : ℝ} {φ ψ : ℕ → ℝ → FramePair A}
    {v w : ℝ → FramePair A} (hφ : ∀ n, φ n ∈ testSections P) (hψ : ∀ n, ψ n ∈ testSections P)
    (h : TendsToIn ε k φ v) (g : TendsToIn ε k ψ w) :
    TendsToIn ε k (fun n => c • φ n + ψ n) (c • v + w) := by
  refine tendsToIn_iff.2 ⟨fun i => ?_, fun i C hC hCi => ?_⟩
  · filter_upwards [h.1 i, g.1 i] with p h g using (h.const_smul c).add g
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h := fun n : ℕ × ℕ =>
        2 * (‖c‖ₑ ^ 2 * normSq ε k i C (φ n.1 - φ n.2) + normSq ε k i C (ψ n.1 - ψ n.2))) ?_
          (fun _ => zero_le) fun n => ?_
    · have := ENNReal.Tendsto.const_mul (a := 2) ((ENNReal.Tendsto.const_mul (a := ‖c‖ₑ ^ 2)
        (h.tendsto_normSq hC hCi) (.inr (by simp))).add (g.tendsto_normSq hC hCi)) (.inr (by simp))
      simpa using this
    · have h1 := (testSubmodule P).sub_mem (hφ n.1) (hφ n.2)
      have h2 := (testSubmodule P).sub_mem (hψ n.1) (hψ n.2)
      have := normSq_add_le (ε := ε) (k := k) (((testSubmodule P).smul_mem c h1).2.1 i)
        (h2.2.1 i) hC hCi
      rw [normSq_smul (h1.2.1 i) hC hCi] at this
      rwa [show c • φ n.1 + ψ n.1 - (c • φ n.2 + ψ n.2) =
        c • (φ n.1 - φ n.2) + (ψ n.1 - ψ n.2) by rw [smul_sub]; abel]

/-- Images of combinations under a linear operator. -/
private theorem isImage_smul_add [CompactSpace M] (hD : ∀ φ ∈ testSections P, D φ ∈ testSections P)
    (hl : IsLinearMap ℝ fun φ : testSubmodule P => D φ) {u u' w w' : SectionClass A} (c : ℝ)
    (h : IsImage P ε D u w) (h' : IsImage P ε D u' w') :
    IsImage P ε D (c • u + u') (c • w + w') := by
  obtain ⟨v, v', φ, rfl, rfl, hφ, h1, h2⟩ := h
  obtain ⟨y, y', ψ, rfl, rfl, hψ, g1, g2⟩ := h'
  refine ⟨c • v + y, c • v' + y', fun n => c • φ n + ψ n, rfl, rfl, fun n =>
    (testSubmodule P).add_mem ((testSubmodule P).smul_mem c (hφ n)) (hψ n),
      tendsToIn_smul_add hφ hψ h1 g1, ?_⟩
  have h3 (n : ℕ) : D (c • φ n + ψ n) = c • D (φ n) + D (ψ n) := by
    have h4 := hl.map_add (c • ⟨φ n, hφ n⟩) ⟨ψ n, hψ n⟩
    have h5 := hl.map_smul c ⟨φ n, hφ n⟩
    exact h4.trans (congrArg (· + D (ψ n)) h5)
  simp only [h3]
  exact tendsToIn_smul_add (fun n => hD _ (hφ n)) (fun n => hD _ (hψ n)) h2 g2

/-- Smooth sections with compact support have the image that `D` gives them. -/
private theorem isImage_mk [CompactSpace M] {φ : ℝ → FramePair A} (hφ : φ ∈ testSections P) :
    IsImage P ε D (Submodule.Quotient.mk φ) (Submodule.Quotient.mk (D φ)) := by
  have key {k : ℕ} (ψ : ℝ → FramePair A) : TendsToIn ε k (fun _ => ψ) ψ :=
    tendsToIn_iff.2 ⟨fun i => .of_forall fun _ => tendsto_const_nhds, fun i C _ _ => by
      simp only [sub_self, normSq_zero, tendsto_const_nhds]⟩
  exact ⟨φ, D φ, fun _ => φ, rfl, rfl, fun _ => hφ, key _, key _⟩

/-- A solution of the equations of a framing is determined by its values. -/
private theorem eq_of_extend_eq [CompactSpace M]
    {b : SingularInstanton.Border (SectionClass A) (SectionClass A)}
    (hb : b.IsFraming (extend P ε D) (sobolevSpace P ε 1) (sobolevSpace P ε 0) (classForms A))
    {u u' : SectionClass A} (hu : u ∈ sobolevSpace P ε 1) (hu' : u' ∈ sobolevSpace P ε 1)
    (h : extend P ε D u = 0) (h' : extend P ε D u' = 0) (hQ : b.Q u = b.Q u') : u = u' := by
  have h1 := (hb.2.2.2.2 0 (sobolevSubmodule P ε 0).zero_mem (b.Q u)).unique (y₁ := (u, 0))
    (y₂ := (u', 0)) ⟨hu, by simp [SingularInstanton.Border.extend, h]⟩
      ⟨hu', by simp [SingularInstanton.Border.extend, h', hQ]⟩
  exact congrArg Prod.fst h1

/-- A linear operator with a framing is defined everywhere. -/
private theorem existsUnique_isImage [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
    (hx₀ : A.IsRegularPoint i x₀) (hD : ∀ φ ∈ testSections P, D φ ∈ testSections P)
    (hl : IsLinearMap ℝ fun φ : testSubmodule P => D φ)
    {b : SingularInstanton.Border (SectionClass A) (SectionClass A)}
    (hb : b.IsFraming (extend P ε D) (sobolevSpace P ε 1) (sobolevSpace P ε 0) (classForms A))
    {u : SectionClass A} (hu : u ∈ sobolevSpace P ε 1) : ∃! w, IsImage P ε D u w := by
  by_contra hne
  obtain ⟨φ, hφ, hi⟩ := exists_linearIndependent P hx₀
  have h0 (φ : testSubmodule P) : extend P ε D (u + testClass P ε 1 φ) = 0 := by
    refine dif_neg fun ⟨w, hw, hw'⟩ => hne ?_
    have h1 {u' w' : SectionClass A} (h : IsImage P ε D u' w') (c : ℝ) :
        IsImage P ε D (c • (testClass P ε 1 φ).1 + u') (c • Submodule.Quotient.mk (D φ) + w') :=
      isImage_smul_add hD hl c (isImage_mk φ.2) h
    refine ⟨(-1 : ℝ) • Submodule.Quotient.mk (D φ) + w, ?_, fun w' h' => ?_⟩
    · have := h1 hw (-1)
      rwa [neg_one_smul, add_comm u, neg_add_cancel_left] at this
    · have := h1 h' 1
      rw [one_smul, one_smul, add_comm _ u] at this
      rw [← hw' _ this]
      module
  let f : testSubmodule P →ₗ[ℝ] Fin b.n → ℝ :=
    { toFun := fun φ => b.Q (testClass P ε 1 φ)
      map_add' := fun φ ψ => by
        rw [map_add]
        exact hb.2.2.1 _ (testClass P ε 1 φ).2 _ (testClass P ε 1 ψ).2
      map_smul' := fun c φ => by
        rw [map_smul]
        exact hb.2.2.2.1 c _ (testClass P ε 1 φ).2 }
  have hf (φ : testSubmodule P) (h : f φ = 0) :
      (Submodule.Quotient.mk φ.1 : SectionClass A) = 0 := by
    have hu' : extend P ε D u = 0 := dif_neg hne
    refine left_eq_add.1 (eq_of_extend_eq hb hu ((sobolevSubmodule P ε 1).add_mem hu
      (testClass P ε 1 φ).2) hu' (h0 φ) ?_)
    exact (add_zero _).symm.trans ((congrArg (b.Q u + ·) h).symm.trans
      (hb.2.2.1 _ hu _ (testClass P ε 1 φ).2).symm)
  have h2 : LinearIndependent ℝ fun n => f ⟨φ n, hφ n⟩ := by
    rw [linearIndependent_iff'] at hi ⊢
    intro s c hc
    refine hi s c ?_
    have h3 := hf (∑ n ∈ s, c n • ⟨φ n, hφ n⟩) (by simpa using hc)
    have h4 : ((∑ n ∈ s, c n • ⟨φ n, hφ n⟩ : testSubmodule P) : ℝ → FramePair A) =
        ∑ n ∈ s, c n • φ n := by
      rw [AddSubmonoidClass.coe_finsetSum]
      rfl
    rw [h4] at h3
    exact (map_sum (nullPaths A).mkQ _ _).symm.trans h3
  exact Infinite.not_finite h2.finite

/-- **Only Fredholm operators have orientations**: if the determinant line of a linear operator on
smooth sections has an orientation, then for all small weights its extension to the Sobolev spaces
is linear, and its kernel and cokernel have finite dimension. -/
theorem finiteDimensional_ker_and_coker [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
    (hx₀ : A.IsRegularPoint i x₀) (hD : ∀ φ ∈ testSections P, D φ ∈ testSections P)
    (hl : IsLinearMap ℝ fun φ : testSubmodule P => D φ) (o : DetOrientation P D) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ T : sobolevSubmodule P ε 1 →ₗ[ℝ] sobolevSubmodule P ε 0,
      (∀ u, (T u : SectionClass A) = extend P ε D u) ∧ FiniteDimensional ℝ T.ker ∧
        FiniteDimensional ℝ (sobolevSubmodule P ε 0 ⧸ T.range) := by
  obtain ⟨⟨b, hb⟩, rfl⟩ := Quot.exists_rep o
  filter_upwards [hb.2] with ε hε
  have huniq (u : sobolevSubmodule P ε 1) : ∃! w, IsImage P ε D u w :=
    existsUnique_isImage hx₀ hD hl hε u.2
  have himg (u : sobolevSubmodule P ε 1) : IsImage P ε D u (extend P ε D u) := by
    rw [extend, dif_pos (huniq u)]
    exact (huniq u).choose_spec.1
  have h0 : IsImage P ε D 0 0 := by
    have := isImage_mk (ε := ε) (D := D) (testSubmodule P).zero_mem
    rwa [show D 0 = 0 from hl.map_zero] at this
  obtain ⟨T, hT⟩ : ∃ T : sobolevSubmodule P ε 1 →ₗ[ℝ] sobolevSubmodule P ε 0,
      ∀ u, (T u : SectionClass A) = extend P ε D u :=
    ⟨{  toFun := fun u => ⟨extend P ε D u, by
          obtain ⟨v, v', φ, -, h, hφ, -, h'⟩ := himg u
          exact ⟨v', fun n => D (φ n), h, fun n => hD _ (hφ n), h'⟩⟩
        map_add' := fun u v => Subtype.ext ((huniq (u + v)).unique (himg _) (by
          have := isImage_smul_add hD hl 1 (himg u) (himg v)
          rwa [one_smul, one_smul] at this))
        map_smul' := fun c u => Subtype.ext ((huniq (c • u)).unique (himg _) (by
          have := isImage_smul_add hD hl c (himg u) h0
          rwa [add_zero, add_zero] at this)) }, fun _ => rfl⟩
  obtain ⟨hψ, -, hadd, hsmul, hsol⟩ := id hε
  refine ⟨T, hT, finiteDimensional_of_border (ψ := fun j => ⟨(classBorder b).ψ j, hψ j⟩)
    { toFun := fun u => (classBorder b).Q u
      map_add' := fun u v => hadd _ u.2 _ v.2
      map_smul' := fun c u => hsmul c _ u.2 } (fun u h h' => ?_) fun y => ?_⟩
  · have h1 : extend P ε D u = 0 := by rw [← hT, h]; rfl
    have h2 : extend P ε D 0 = 0 := (hT 0).symm.trans (congrArg Subtype.val (map_zero T))
    have h3 : (classBorder b).Q 0 = 0 := by
      have := hsmul 0 0 (sobolevSubmodule P ε 1).zero_mem
      rwa [zero_smul, zero_smul] at this
    exact Subtype.ext (eq_of_extend_eq hε u.2 (sobolevSubmodule P ε 1).zero_mem h1 h2
      (h'.trans h3.symm))
  · obtain ⟨⟨u, p⟩, ⟨hu, hx⟩, -⟩ := hsol y y.2 0
    refine ⟨⟨u, hu⟩, p, Subtype.ext (Eq.trans ?_ (congrArg Prod.fst hx))⟩
    simp [hT, SingularInstanton.Border.extend]

/-- The extension of the operator zero is zero. -/
private theorem extend_zero (ε : ℝ) (u : SectionClass A) : extend P ε (fun _ => 0) u = 0 := by
  unfold extend
  split_ifs with h
  · obtain ⟨v, v', φ, -, hv', -, -, h1⟩ := h.choose_spec.1
    rw [← hv']
    refine (Submodule.Quotient.mk_eq_zero _).2 fun i => ?_
    filter_upwards [h1.1 i] with p hp
    exact tendsto_nhds_unique hp tendsto_const_nhds
  · rfl

/-- **An operator without orientations**: zero is not a Fredholm operator. -/
theorem isEmpty_zero [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
    (hx₀ : A.IsRegularPoint i x₀) : IsEmpty (DetOrientation P fun _ => 0) := by
  refine ⟨fun o => ?_⟩
  obtain ⟨ε, T, hT, h, -⟩ := (finiteDimensional_ker_and_coker hx₀
    (fun _ _ => (testSubmodule P).zero_mem)
      ⟨fun _ _ => (add_zero 0).symm, fun c _ => (smul_zero c).symm⟩ o).exists
  obtain ⟨φ, hφ, hi⟩ := exists_linearIndependent P hx₀
  have h1 (u) : u ∈ T.ker := Subtype.ext ((hT u).trans (extend_zero (P := P) ε u.1))
  have h2 : LinearIndependent ℝ fun n => (⟨testClass P ε 1 ⟨φ n, hφ n⟩, h1 _⟩ : T.ker) :=
    LinearIndependent.of_comp ((sobolevSubmodule P ε 1).subtype ∘ₗ T.ker.subtype) hi
  exact Infinite.not_finite h2.finite

end Fredholm

/-- **The twisted 3-torus**: the operator of the flat connection is invertible, and the empty basis
of its kernel gives an orientation. -/
theorem exists_isGivenByKernel_torus : ∃ o : DetOrientation circleConnection.bundle
    (endOperator axisField ([] : Perturbation _ univ dualCircle) circleConnection.spin
      circleConnection.form), o.IsGivenByKernel Fin.elim0 :=
  ⟨_, fun j => j.elim0, _, ⟨GaugeAnalysis.TorusFraming.isFraming_circleConnection, rfl⟩, rfl, rfl,
    zero_lt_one.trans_eq Matrix.det_isEmpty.symm⟩

/-- **An operator with a kernel of dimension one** over the cylinder on the twisted 3-torus: the
multiple `a φ` of a solution gives an orientation `o` if and only if `a` is positive. -/
theorem exists_isGivenByKernel_smul_iff_torus :
    ∃ (D : (ℝ → FramePair TorusModel.atlas) → ℝ → FramePair TorusModel.atlas)
      (o : DetOrientation circleConnection.bundle D) (φ : ℝ → FramePair TorusModel.atlas),
      ∀ a : ℝ, o.IsGivenByKernel (fun _ : Fin 1 => a • φ) ↔ 0 < a := by
  have h0 := isCylinderOperator_endOperator GaugeAnalysis.TwistedTorus.isOriented_atlas
    (fun _ => convex_ball _ _) axisField (π := []) (L := circleConnection.spin)
      circleConnection.isConnection
  obtain ⟨i, x, hx, -⟩ := TorusModel.atlas.exists_chart 0
  obtain ⟨φ, hφ, hi⟩ := exists_linearIndependent circleConnection.bundle
    ⟨hx, not_not.1 fun h => (TorusModel.atlas.chart_mem_iff i x hx).2 h⟩
  obtain ⟨D, r, h, -, h1⟩ := exists_isGivenByKernel_smul_iff h0
    GaugeAnalysis.TorusFraming.isFraming_circleConnection (φ := ⟨φ 0, hφ 0⟩) (hi.ne_zero 0)
  exact ⟨D, _, φ 0, h1⟩

variable (P : BifoldBundle baseAtlas) (D : (ℝ → FramePair baseAtlas) → ℝ → FramePair baseAtlas)

/-- Over the space with no points the determinant line of each operator has two orientations. -/
theorem card_void : Nat.card (DetOrientation P D) = 2 := by
  refine DetOrientation.card_eq_two (isLinearOn_void P D) (isFraming_voidBorder P D) fun c hc => ?_
  obtain ⟨s, hs, h⟩ := exists_hasRelSign_void hc
  obtain rfl | rfl := Int.isUnit_iff.1 hs
  exacts [.inl (h.symm (isLinearOn_void P D)), .inr (h.symm (isLinearOn_void P D))]

/-- There the kernel is zero, and its empty basis gives one orientation. -/
theorem existsUnique_void : ∃! o : DetOrientation P D,
    o.IsGivenByKernel (Fin.elim0 : Fin 0 → ℝ → FramePair baseAtlas) := by
  refine ⟨Quot.mk _ ⟨voidBorder, isFraming_voidBorder P D⟩, ⟨fun j => j.elim0, voidBorder,
    ⟨_, rfl⟩, rfl, rfl, zero_lt_one.trans_eq Matrix.det_isEmpty.symm⟩, fun o h => ?_⟩
  obtain ⟨-, b, hb, hm, -⟩ := h
  exact (eq_voidBorder hb.1 hm ▸ hb).eq ⟨_, rfl⟩

end InstantonFloer.Admissible.DeterminantLineSanity

end
