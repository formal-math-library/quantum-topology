import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler
import Canon.Lemmas.Bordism.Higher.TangentSpace
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Images
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Alexander
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Fibres
import Canon.Lemmas.Geometry.Conifold.Basic
import Canon.Lemmas.Manifold.Propagator.OneForms
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.LeftInverse
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.Natural
import Canon.Lemmas.Symplectic.HamiltonianFlow
import Canon.Models.SymplecticPlane
import Canon.SymplecticKhovanov.Invariant.Data
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.RingTheory.AlgebraTower

/-!
# Tests of the symplectic geometry of Kähler submanifolds of a Hermitian space
-/

noncomputable section

namespace EmbeddedKahler.Sanity

open Set EmbeddedKahler Filter Topology
open scoped ContDiff InnerProductSpace Manifold Matrix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem symplecticForm_self (v : E) : symplecticForm v v = 0 := by
  change (RCLike.im (⟪v, v⟫_ℂ)) = 0
  exact inner_self_im v

theorem symplecticForm_self_I (v : E) : symplecticForm v (Complex.I • v) = ‖v‖ ^ 2 := by
  have h := inner_self_eq_norm_sq (𝕜 := ℂ) v
  have h' : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := h
  simp only [symplecticForm, inner_smul_right, Complex.mul_im, Complex.I_re, Complex.I_im, h']
  ring

theorem symplecticForm_one_I : symplecticForm (1 : ℂ) Complex.I = 1 := by
  simp [symplecticForm]

theorem symplecticForm_plane (v w : ℂ) :
    symplecticForm v w = v.re * w.im - v.im * w.re := by
  simp [symplecticForm, Complex.mul_im]; ring

theorem symplecticForm_swap (v w : E) : symplecticForm w v = -symplecticForm v w := by
  rw [symplecticForm, symplecticForm, ← inner_conj_symm w v, Complex.conj_im]

theorem symplecticForm_add_left (v v' w : E) :
    symplecticForm (v + v') w = symplecticForm v w + symplecticForm v' w := by
  simp [symplecticForm, inner_add_left]

theorem symplecticForm_I_I (v w : E) :
    symplecticForm (Complex.I • v) (Complex.I • w) = symplecticForm v w := by
  simp [symplecticForm, inner_smul_left, inner_smul_right]

/-- The primitive has differential `ω`: it is linear in the point, so this is its antisymmetric
part. -/
theorem liouvilleForm_exterior (v w : E) :
    liouvilleForm v w - liouvilleForm w v = symplecticForm v w := by
  simp only [liouvilleForm]; rw [symplecticForm_swap v w]; ring

theorem liouvilleForm_radial (y : E) : liouvilleForm y y = 0 := by
  simp [liouvilleForm, symplecticForm_self]

/-- The Liouville form at `y` is minus the differential of the potential `‖·‖² / 4` after the
complex structure: `-dᶜψ`. -/
theorem liouvilleForm_dc (y v : E) :
    liouvilleForm y v = -((⟪y, Complex.I • v⟫_ℂ).re / 2) := by
  simp [liouvilleForm, symplecticForm, inner_smul_right, neg_div]

theorem liouvilleForm_one_I : liouvilleForm (1 : ℂ) Complex.I = 1 / 2 := by
  simp [liouvilleForm, symplecticForm_one_I]

theorem liouvilleForm_I_one : liouvilleForm Complex.I (1 : ℂ) = -1 / 2 := by
  simp [liouvilleForm, symplecticForm]

theorem liouvilleForm_double : liouvilleForm (1 : ℂ) Complex.I * 2 = 1 := by
  rw [liouvilleForm_one_I]; norm_num

/-- The point `p + i q` of `ℂ⁴` for a pair `(q, p)` of vectors of `ℝ⁴`. -/
def phasePoint (x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℂ (Fin 4) :=
  WithLp.toLp 2 fun k => ⟨x.2 k, x.1 k⟩

/-- **The cotangent bundle of the three-sphere**: in the coordinates `p + i q` of `ℂ⁴` the
symplectic form is its canonical form `dp ∧ dq`, and the Liouville form restricts to its form
`p dq`. -/
theorem liouvilleForm_phasePoint (x v w : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    symplecticForm (phasePoint v) (phasePoint w) = ConifoldTransition.canonicalForm x ![v, w] ∧
      (v ∈ ConifoldTransition.cotangentSphereTangent x →
        liouvilleForm (phasePoint x) (phasePoint v) =
          ConifoldTransition.liouvilleOneForm x ![v]) := by
  have h (a b : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
      symplecticForm (phasePoint a) (phasePoint b) = ⟪a.2, b.1⟫_ℝ - ⟪a.1, b.2⟫_ℝ := by
    simp [symplecticForm, phasePoint, PiLp.inner_apply, Fin.sum_univ_four]
    ring
  have h' : ConifoldTransition.liouvilleOneForm x ![v] = ⟪x.2, v.1⟫_ℝ := by
    simp [ConifoldTransition.liouvilleOneForm]
  refine ⟨by rw [h, ConifoldTransition.canonicalForm_apply, real_inner_comm w.2], fun hv => ?_⟩
  rw [liouvilleForm, h, h']
  linarith [hv.2, real_inner_comm x.2 v.1]

theorem tangent_univ (y : E) : tangent (univ : Set E) y = ⊤ := by
  simp [tangent]

/-- A function constant on a set has a differential that kills its tangent spaces. -/
theorem tangent_le_ker {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {Y : Set E} {y : E}
    {g : E → G} {g' : E →L[ℝ] G} (hg : HasFDerivAt g g' y) (h : ∀ x ∈ Y, g x = g y) :
    tangent Y y ≤ LinearMap.ker g'.toLinearMap := by
  refine Submodule.span_le.2 fun v hv => ?_
  have hm := hg.hasFDerivWithinAt.mapsTo_tangent_cone (s := Y) hv
  have hmono : tangentConeAt ℝ (g '' Y) (g y) ⊆ tangentConeAt ℝ {g y} (g y) :=
    tangentConeAt_mono fun z ⟨x, hx, hz⟩ => hz ▸ h x hx
  have hacc : ¬ AccPt (g y) (Filter.principal ({g y} : Set G)) := fun hP => by
    obtain ⟨z, hz, hne⟩ := accPt_iff_nhds.1 hP univ Filter.univ_mem
    exact hne hz.2
  have h0 : tangentConeAt ℝ {g y} (g y) ⊆ {(0 : G)} := tangentConeAt_subset_zero hacc
  simpa using h0 (hmono hm)

/-- The velocity of a curve in a set is tangent to it. -/
theorem velocity_mem_tangent {Y : Set E} {c : ℝ → E} {v : E} {t : ℝ} (hc : HasDerivAt c v t)
    (h : ∀ r, c r ∈ Y) : v ∈ tangent Y (c t) := by
  have hm := hc.hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone (s := univ)
    (show (1 : ℝ) ∈ tangentConeAt ℝ univ t by simp)
  refine Submodule.subset_span (tangentConeAt_mono ?_ (by simpa using hm))
  rintro _ ⟨r, -, rfl⟩; exact h r

section Derivatives

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {Y : Set E} {f : E → E} {y v : E}

/-- Functions that agree on a subset have the same derivative on its tangent spaces. -/
theorem eq_of_mem_tangent {k k' : E → G} {A A' : E →L[ℝ] G} (hk : HasFDerivWithinAt k A Y y)
    (hk' : HasFDerivWithinAt k' A' Y y) (h : k =ᶠ[𝓝[Y] y] k') (hy : y ∈ Y) (hv : v ∈ tangent Y y) :
    A v = A' v := by
  have h1 : tangent Y y ≤ LinearMap.eqLocus A.toLinearMap A'.toLinearMap := Submodule.span_le.2
    (hk.unique_on (hk'.congr_of_eventuallyEq h (h.self_of_nhdsWithin hy)))
  exact h1 hv

theorem fderivWithin_of_mem_tangent {k : E → G} {k' : E →L[ℝ] G} (hk : HasFDerivWithinAt k k' Y y)
    (hy : y ∈ Y) (hv : v ∈ tangent Y y) : fderivWithin ℝ k Y y v = k' v :=
  eq_of_mem_tangent hk.differentiableWithinAt.hasFDerivWithinAt hk .rfl hy hv

/-- A map of an open set to a subset has its derivatives in the tangent spaces of the latter. -/
theorem fderiv_mem_tangent {U : Set E} (hU : IsOpen U) (hy : y ∈ U) (hf : DifferentiableAt ℝ f y)
    (hm : MapsTo f U Y) (v : E) : fderiv ℝ f y v ∈ tangent Y (f y) := by
  have h := hf.hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone (s := U)
    (show v ∈ tangentConeAt ℝ U y by simp [tangentConeAt_of_mem_nhds (hU.mem_nhds hy)])
  exact Submodule.subset_span (tangentConeAt_mono hm.image_subset h)

end Derivatives

theorem tangent_singleton (y : E) : tangent {y} y = ⊥ :=
  le_bot_iff.1 <| (tangent_le_ker (hasFDerivAt_id (𝕜 := ℝ) y) (fun _ hx => hx)).trans
    (by intro v hv; simpa using hv)

theorem tangent_realLine : tangent (range ((↑) : ℝ → ℂ)) 0 ≠ ⊤ := by
  intro h
  have hI := tangent_le_ker (Complex.imCLM.hasFDerivAt (x := (0 : ℂ)))
    (Y := range ((↑) : ℝ → ℂ)) (by rintro _ ⟨r, rfl⟩; simp)
    (h ▸ Submodule.mem_top (x := Complex.I))
  simp at hI

section SymplecticSubmanifolds

theorem tangent_of_isOpen {Y : Set E} (h : IsOpen Y) {y : E} (hy : y ∈ Y) : tangent Y y = ⊤ := by
  simp [tangent, tangentConeAt_of_mem_nhds (h.mem_nhds hy)]

/-- A submanifold with complex tangent spaces is symplectic. -/
theorem isSymplecticSubmanifold_of_complex [FiniteDimensional ℂ E] {Y : Set E} {d : ℕ}
    (hd : HigherBord.IsSubmanifold d Y)
    (h : ∀ y ∈ Y, ∀ v ∈ tangent Y y, Complex.I • v ∈ tangent Y y) : IsSymplecticSubmanifold Y :=
  ⟨inferInstance, ⟨d, hd⟩, fun y hy v hv h0 => by
    simpa [symplecticForm_self_I] using h0 _ (h y hy v hv)⟩

theorem isSymplecticSubmanifold_of_isOpen [FiniteDimensional ℂ E] {Y : Set E} (h : IsOpen Y) :
    IsSymplecticSubmanifold Y :=
  isSymplecticSubmanifold_of_complex (d := Module.finrank ℝ E)
    (fun _ hy => ⟨0, fun _ => 0, zero_add _, contDiff_const,
      fun _ => ⟨0, Subsingleton.elim _ _⟩, Y, h, hy, by ext; simp⟩)
    fun _ hy _ _ => tangent_of_isOpen h hy ▸ Submodule.mem_top

/-- The dimension is finite: Hilbert space is excluded. -/
theorem not_isSymplecticSubmanifold_hilbertSpace :
    ¬ IsSymplecticSubmanifold (univ : Set (lp (fun _ : ℕ => ℂ) 2)) := fun h => by
  have := h.finiteDimensional
  let b : HilbertBasis ℕ ℂ (lp (fun _ : ℕ => ℂ) 2) := ⟨LinearIsometryEquiv.refl ℂ _⟩
  exact not_finite_iff_infinite.2 inferInstance b.orthonormal.linearIndependent.finite

/-- The form vanishes on the real line of the plane. -/
theorem not_isSymplecticSubmanifold_realLine :
    ¬ IsSymplecticSubmanifold (range ((↑) : ℝ → ℂ)) := fun h => by
  have hle := tangent_le_ker (Complex.imCLM.hasFDerivAt (x := ((0 : ℝ) : ℂ)))
    (Y := range ((↑) : ℝ → ℂ)) (by rintro _ ⟨r, rfl⟩; simp)
  have h1 : (1 : ℂ) ∈ tangent (range ((↑) : ℝ → ℂ)) ((0 : ℝ) : ℂ) :=
    velocity_mem_tangent (hasDerivAt_id (0 : ℝ)).ofReal_comp fun r => ⟨r, rfl⟩
  exact one_ne_zero (h.nondegenerate _ ⟨0, rfl⟩ 1 h1 fun w hw => by
    simpa [symplecticForm] using hle hw)

/-- A closed disc has the tangent spaces of the plane but is no submanifold. -/
theorem not_isSymplecticSubmanifold_closedBall :
    ¬ IsSymplecticSubmanifold (Metric.closedBall (0 : ℂ) 1) := fun h => by
  obtain ⟨d, hd⟩ := h.exists_isSubmanifold
  obtain ⟨c, F, -, hF, hs, U, hU, h1, hFU⟩ := hd 1 (by simp)
  -- the equation vanishes in the disc, so its derivative does, also at the boundary
  have h0 : fderiv ℝ F 1 = 0 := by
    have hcl : (1 : ℂ) ∈ closure (U ∩ Metric.ball 0 1) := hU.inter_closure
      ⟨h1, by rw [closure_ball _ one_ne_zero]; simp⟩
    refine (isClosed_singleton.preimage (hF.continuous_fderiv (by simp))).closure_subset_iff.2
      (fun z hz => ?_) hcl
    have he : F =ᶠ[nhds z] fun _ => 0 := by
      filter_upwards [(hU.inter Metric.isOpen_ball).mem_nhds hz] with w hw
      exact (hFU.subset ⟨Metric.ball_subset_closedBall hw.2, hw.1⟩).1
    exact he.fderiv_eq.trans (fderiv_const_apply _)
  have hsub : U ⊆ Metric.closedBall 0 1 := fun z hz => (hFU.superset ⟨by
    obtain ⟨a, ha⟩ := hs (F z)
    simpa [h0, eq_comm] using ha, hz⟩).1
  have hint := interior_maximal hsub hU h1
  rw [interior_closedBall _ one_ne_zero] at hint
  simp at hint

/-- One complex equation, regular at its zeros, describes a surface in `ℂ²`. -/
theorem isSubmanifold_zeros {g : EuclideanSpace ℂ (Fin 2) → ℂ} (hg : ContDiff ℝ ∞ g)
    (hs : ∀ p, g p = 0 → Function.Surjective (fderiv ℝ g p)) :
    HigherBord.IsSubmanifold 2 {p | g p = 0} := fun p hp => by
  let e : ℂ →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.pi ![Complex.reCLM, Complex.imCLM]
  have he : Function.Surjective e := fun a => ⟨⟨a 0, a 1⟩, by funext k; fin_cases k <;> simp [e]⟩
  refine ⟨2, e ∘ g, ?_, e.contDiff.comp hg, ?_, univ, isOpen_univ, mem_univ p, ?_⟩
  · rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin 2))]; simp
  · rw [(e.hasFDerivAt.comp p (hg.differentiable (by simp) p).hasFDerivAt).fderiv]
    exact he.comp (hs p hp)
  · ext q
    simp [e, funext_iff, Fin.forall_fin_two, Complex.ext_iff]

/-- The real planes `w = c z̄` of `ℂ²`: for `c = 0` a complex line, for `c = ± 1` a Lagrangian
plane, otherwise symplectic planes that are not complex. -/
theorem isSymplecticSubmanifold_conjGraph_iff (c : ℝ) :
    IsSymplecticSubmanifold {p : EuclideanSpace ℂ (Fin 2) | p 1 = c * starRingEnd ℂ (p 0)} ↔
      c ^ 2 ≠ 1 := by
  let ℓ : EuclideanSpace ℂ (Fin 2) →L[ℝ] ℂ := (EuclideanSpace.proj 1).restrictScalars ℝ -
    c • (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp ((EuclideanSpace.proj 0).restrictScalars ℝ)
  have hℓ : ∀ p, ℓ p = p 1 - c * starRingEnd ℂ (p 0) := fun p => by simp [ℓ]
  have hY : ∀ p, p ∈ {p : EuclideanSpace ℂ (Fin 2) | p 1 = c * starRingEnd ℂ (p 0)} ↔ ℓ p = 0 :=
    fun p => by rw [hℓ, sub_eq_zero]; rfl
  set Y := {p : EuclideanSpace ℂ (Fin 2) | p 1 = c * starRingEnd ℂ (p 0)}
  have hT : ∀ p ∈ Y, ∀ v, v ∈ tangent Y p ↔ ℓ v = 0 := fun p hp v => by
    refine ⟨fun hv => tangent_le_ker ℓ.hasFDerivAt (fun x hx => ?_) hv, fun hv => ?_⟩
    · rw [(hY x).1 hx, (hY p).1 hp]
    · have h1 : HasDerivAt (fun r : ℝ => p + r • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
      simpa using velocity_mem_tangent h1 fun r => (hY _).2 (by simp [(hY p).1 hp, hv])
  have hω : ∀ v w, ℓ v = 0 → ℓ w = 0 →
      symplecticForm v w = (1 - c ^ 2) * (starRingEnd ℂ (v 0) * w 0).im := fun v w hv hw => by
    rw [hℓ, sub_eq_zero] at hv hw
    simp [symplecticForm, PiLp.inner_apply, Fin.sum_univ_two, hv, hw]
    ring
  constructor
  · intro h hc
    have h0 : ℓ !₂[1, (c : ℂ)] = 0 := by simp [hℓ]
    have h1 := h.nondegenerate 0 ((hY 0).2 (map_zero ℓ)) _ ((hT 0 ((hY 0).2 (map_zero ℓ)) _).2 h0)
      fun w hw => by rw [hω _ _ h0 ((hT 0 ((hY 0).2 (map_zero ℓ)) w).1 hw), hc]; simp
    simpa using congrArg (fun p => p.ofLp 0) h1
  · have hs : Function.Surjective ℓ := fun z => ⟨!₂[0, z], by simp [hℓ]⟩
    have hd := isSubmanifold_zeros ℓ.contDiff fun p _ => by rw [ℓ.fderiv]; exact hs
    refine fun hc => ⟨inferInstance, ⟨2, fun p hp => ?_⟩, fun p hp v hv h => ?_⟩
    · have hYℓ : Y = {p | ℓ p = 0} := Set.ext hY
      rw [hYℓ] at hp ⊢
      exact hd p hp
    · have hv' := (hT p hp v).1 hv
      have hw : ℓ !₂[Complex.I * v 0, c * starRingEnd ℂ (Complex.I * v 0)] = 0 := by simp [hℓ]
      have h1 := h _ ((hT p hp _).2 hw)
      rw [hω _ _ hv' hw] at h1
      have h2 : v 0 = 0 := by
        have h3 := (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 hc.symm)
        have h4 : (starRingEnd ℂ (v 0) * (Complex.I * v 0)).im = Complex.normSq (v 0) := by
          simp [Complex.normSq_apply, Complex.mul_im, Complex.mul_re]
        exact Complex.normSq_eq_zero.1 (h4.symm.trans (by simpa using h3))
      rw [hℓ, h2] at hv'
      ext k
      fin_cases k
      exacts [h2, by simpa using hv']

/-- Symplectic submanifolds have even dimension. -/
theorem even_finrank_tangent {Y : Set E} (h : IsSymplecticSubmanifold Y) {y : E} (hy : y ∈ Y) :
    Even (Module.finrank ℝ (tangent Y y)) := by
  have := h.finiteDimensional
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  let b := Module.finBasis ℝ (tangent Y y)
  let M : Matrix (Fin _) (Fin _) ℝ := Matrix.of fun i j => symplecticForm (b i : E) (b j)
  have hM : Mᵀ = -M := by
    ext i j
    exact symplecticForm_swap _ _
  have hdet : M.det ≠ 0 := fun h0 => by
    obtain ⟨a, ha, hMa⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    have h1 : ((Complex.imCLM.comp ((innerSL ℂ ((∑ i, a i • b i : tangent Y y) : E)).restrictScalars
        ℝ)).toLinearMap ∘ₗ (tangent Y y).subtype) = 0 := b.ext fun j => by
      have h2 := congrFun hMa j
      simp only [Matrix.vecMul, dotProduct, M, Matrix.of_apply, symplecticForm] at h2
      simpa [sum_inner, inner_smul_left, ← Complex.coe_smul] using h2
    have h3 := h.nondegenerate y hy _ (∑ i, a i • b i : tangent Y y).2 fun w hw =>
      LinearMap.congr_fun h1 ⟨w, hw⟩
    exact ha (funext fun i => Fintype.linearIndependent_iff.1 b.linearIndependent a
      (Subtype.ext h3) i)
  by_contra hodd
  have h4 := congrArg Matrix.det hM
  rw [Matrix.det_transpose, Matrix.det_neg, Fintype.card_fin,
    (Nat.not_even_iff_odd.1 hodd).neg_one_pow] at h4
  exact hdet (by linarith)

end SymplecticSubmanifolds

section Dimension

/-- On a submanifold it is the tangent space that the local equations define. -/
theorem tangent_eq_tangentSpace [FiniteDimensional ℂ E] {d : ℕ} {Y : Set E}
    (hY : HigherBord.IsSubmanifold d Y) {y : E} (hy : y ∈ Y) :
    tangent Y y = HigherBord.tangentSpace Y y := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have := FiniteDimensional.complete ℝ E
  obtain ⟨c, F, -, hF⟩ := hY y hy
  rw [tangent, ← HigherBord.coe_tangentSpace_eq_tangentConeAt hF hy, Submodule.span_eq]

/-- The tangent spaces of a submanifold have its dimension. -/
theorem finrank_tangent [FiniteDimensional ℂ E] {d : ℕ} {Y : Set E}
    (hY : HigherBord.IsSubmanifold d Y) {y : E} (hy : y ∈ Y) :
    Module.finrank ℝ (tangent Y y) = d := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  rw [tangent_eq_tangentSpace hY hy]
  exact HigherBord.finrank_tangentSpace hY hy

/-- The form vanishes on a point of the plane, which does not have half the dimension. -/
theorem not_isCompactExactLagrangian_point :
    ¬ IsCompactExactLagrangian (univ : Set ℂ) {0} := fun h => by
  obtain ⟨d, hd, h2⟩ := h.exists_isSubmanifold
  have h1 := finrank_tangent hd (mem_singleton 0)
  rw [tangent_singleton, finrank_bot] at h1
  have h3 := h2 0 (mem_singleton 0)
  rw [tangent_univ, finrank_top, Complex.finrank_real_complex, ← h1] at h3
  omega

end Dimension

section Circles

/-- The circle of radius `r` about the origin of `ℂ`, as a curve. -/
theorem hasDerivAt_circle (r t : ℝ) :
    HasDerivAt (fun a : ℝ => (r : ℂ) * Complex.exp (a * Complex.I))
      (Complex.I * ((r : ℂ) * Complex.exp (t * Complex.I))) t := by
  have h := (((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).cexp).const_mul (r : ℂ)
  exact h.congr_deriv (by simp; ring)

theorem mem_sphere_circle {r : ℝ} (hr : 0 ≤ r) (a : ℝ) :
    (r : ℂ) * Complex.exp (a * Complex.I) ∈ Metric.sphere (0 : ℂ) r := by
  simp [Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hr]

theorem I_mul_mem_tangent_sphere {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    Complex.I * ((r : ℂ) * Complex.exp (t * Complex.I)) ∈
      tangent (Metric.sphere (0 : ℂ) r) ((r : ℂ) * Complex.exp (t * Complex.I)) :=
  velocity_mem_tangent (c := fun a : ℝ => (r : ℂ) * Complex.exp (a * Complex.I))
    (hasDerivAt_circle r t) (mem_sphere_circle hr)

/-- A circle in the plane is a compact Lagrangian curve on which the primitive is not exact. -/
theorem not_isCompactExactLagrangian_circle :
    ¬ IsCompactExactLagrangian (univ : Set ℂ) (Metric.sphere (0 : ℂ) 1) := by
  intro h
  obtain ⟨f, hf, hdf⟩ := h.exists_primitive
  have hder : ∀ t : ℝ, HasDerivAt (fun a : ℝ => f ((1 : ℝ) * Complex.exp (a * Complex.I)))
      (1 / 2) t := fun t => by
    have h1 := ((hf.differentiable (by simp)).differentiableAt.hasFDerivAt).comp_hasDerivAt t
      (hasDerivAt_circle 1 t)
    refine h1.congr_deriv ?_
    rw [hdf _ (mem_sphere_circle zero_le_one t) _ (I_mul_mem_tangent_sphere zero_le_one t)]
    have := symplecticForm_self_I ((1 : ℝ) * Complex.exp (t * Complex.I) : ℂ)
    simp only [smul_eq_mul] at this
    rw [liouvilleForm, this, norm_mul, Complex.norm_exp_ofReal_mul_I]
    norm_num
  have hc : ∀ t : ℝ, f ((1 : ℝ) * Complex.exp (t * Complex.I)) - t / 2 =
      f ((1 : ℝ) * Complex.exp ((0 : ℝ) * Complex.I)) - 0 / 2 := fun t => by
    have hd : ∀ a : ℝ, HasDerivAt (fun a : ℝ =>
        f ((1 : ℝ) * Complex.exp (a * Complex.I)) - a / 2) 0 a := fun a => by
      exact ((hder a).sub ((hasDerivAt_id a).div_const 2)).congr_deriv (by norm_num)
    exact is_const_of_deriv_eq_zero (fun a => (hd a).differentiableAt) (fun a => (hd a).deriv) t 0
  have h := hc (2 * Real.pi)
  rw [show Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 by
    push_cast; exact Complex.exp_two_pi_mul_I] at h
  simp at h

theorem not_isCompactExactLagrangian_realLine :
    ¬ IsCompactExactLagrangian (univ : Set ℂ) (range ((↑) : ℝ → ℂ)) := by
  intro h
  obtain ⟨C, hC⟩ := h.isCompact.isBounded.exists_norm_le
  have := hC _ ⟨|C| + 1, rfl⟩
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at this
  linarith [le_abs_self C]

end Circles

section Quadric

open Complex in
/-- The affine conic `z² + w² = 1` in `ℂ²`, a complex curve. -/
def conic : Set (EuclideanSpace ℂ (Fin 2)) :=
  {p | p 0 ^ 2 + p 1 ^ 2 = 1}

/-- Its real points. -/
def realCircle : Set (EuclideanSpace ℂ (Fin 2)) :=
  {p | p ∈ conic ∧ (p 0).im = 0 ∧ (p 1).im = 0}

/-- The real and imaginary parts of the coordinates. -/
def coord (i : Fin 2) : EuclideanSpace ℂ (Fin 2) →L[ℝ] ℂ :=
  (EuclideanSpace.proj i).restrictScalars ℝ

theorem coord_apply (i : Fin 2) (p : EuclideanSpace ℂ (Fin 2)) : coord i p = p i := rfl

/-- Three real equations of the circle. -/
def circleEquations (p : EuclideanSpace ℂ (Fin 2)) : Fin 3 → ℝ :=
  ![(coord 0 p).re ^ 2 + (coord 1 p).re ^ 2 - 1, (coord 0 p).im, (coord 1 p).im]

theorem circleEquations_eq_zero {p : EuclideanSpace ℂ (Fin 2)} :
    circleEquations p = 0 ↔ p ∈ realCircle := by
  constructor
  · intro h
    have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
    simp [circleEquations, coord_apply] at h0 h1 h2
    refine ⟨?_, h1, h2⟩
    apply Complex.ext <;> simp [pow_two, Complex.mul_re, Complex.mul_im, h1, h2]
    linarith
  · rintro ⟨hp, h1, h2⟩
    have h0 := congrArg Complex.re (show p 0 ^ 2 + p 1 ^ 2 = 1 from hp)
    simp [pow_two, Complex.mul_re, h1, h2] at h0
    funext k; fin_cases k <;> simp [circleEquations, coord_apply, h1, h2, pow_two]
    linarith

/-- The differential of the equations. -/
def circleDifferential (p : EuclideanSpace ℂ (Fin 2)) :
    EuclideanSpace ℂ (Fin 2) →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi ![(2 * (p 0).re) • Complex.reCLM.comp (coord 0) +
    (2 * (p 1).re) • Complex.reCLM.comp (coord 1),
    Complex.imCLM.comp (coord 0), Complex.imCLM.comp (coord 1)]

theorem hasFDerivAt_circleEquations (p : EuclideanSpace ℂ (Fin 2)) :
    HasFDerivAt circleEquations (circleDifferential p) p := by
  refine hasFDerivAt_pi.2 fun k => ?_
  have h0 : ∀ i, HasFDerivAt (fun q => (coord i q).re) (Complex.reCLM.comp (coord i)) p :=
    fun i => (Complex.reCLM.comp (coord i)).hasFDerivAt
  have h1 : ∀ i, HasFDerivAt (fun q => (coord i q).im) (Complex.imCLM.comp (coord i)) p :=
    fun i => (Complex.imCLM.comp (coord i)).hasFDerivAt
  fin_cases k
  · refine ((((h0 0).pow 2).add ((h0 1).pow 2)).sub_const 1).congr_fderiv ?_
    simp [coord_apply]
  · exact h1 0
  · exact h1 1

theorem circleDifferential_surjective {p : EuclideanSpace ℂ (Fin 2)} (hp : p ∈ realCircle) :
    Function.Surjective (circleDifferential p) := by
  intro y
  have h0 := congrArg Complex.re (show p 0 ^ 2 + p 1 ^ 2 = 1 from hp.1)
  simp [pow_two, Complex.mul_re, hp.2.1, hp.2.2] at h0
  refine ⟨!₂[⟨y 0 * (p 0).re / 2, y 1⟩, ⟨y 0 * (p 1).re / 2, y 2⟩], ?_⟩
  funext k; fin_cases k <;> simp [circleDifferential, coord_apply]
  linear_combination (y 0) * h0

/-- The unit vector along the circle. -/
def circleVelocity (p : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  !₂[-p 1, p 0]

theorem tangent_realCircle_le {p : EuclideanSpace ℂ (Fin 2)} (hp : p ∈ realCircle) :
    tangent realCircle p ≤ Submodule.span ℝ {circleVelocity p} := by
  intro v hv
  have hk := tangent_le_ker (hasFDerivAt_circleEquations p)
    (fun x hx => by rw [circleEquations_eq_zero.2 hx, circleEquations_eq_zero.2 hp]) hv
  have h := LinearMap.mem_ker.1 hk
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
  simp [circleDifferential, coord_apply] at h0 h1 h2
  have hu := congrArg Complex.re (show p 0 ^ 2 + p 1 ^ 2 = 1 from hp.1)
  simp [pow_two, Complex.mul_re, hp.2.1, hp.2.2] at hu
  refine Submodule.mem_span_singleton.2 ⟨(p 0).re * (v 1).re - (p 1).re * (v 0).re, ?_⟩
  ext i
  fin_cases i <;> apply Complex.ext <;>
    simp [circleVelocity, hp.2.1, hp.2.2, h1, h2]
  · linear_combination (v 0).re * hu - (p 0).re / 2 * h0
  · linear_combination (v 1).re * hu - (p 1).re / 2 * h0

/-- A complex angle moves a point of the conic inside the conic. -/
theorem conic_tangent_eq {p : EuclideanSpace ℂ (Fin 2)} (hp : p ∈ conic) :
    tangent conic p =
      (Submodule.span ℂ {circleVelocity p}).restrictScalars ℝ := by
  refine le_antisymm (fun v hv => ?_) (fun v hv => ?_)
  · let g : EuclideanSpace ℂ (Fin 2) → ℂ := fun q => coord 0 q ^ 2 + coord 1 q ^ 2
    have hg : HasFDerivAt g ((2 * p 0) • coord 0 + (2 * p 1) • coord 1) p := by
      refine (((coord 0).hasFDerivAt.pow 2).add ((coord 1).hasFDerivAt.pow 2)).congr_fderiv ?_
      ext q
      simp [coord_apply]
    have hk := tangent_le_ker hg (fun x (hx : x 0 ^ 2 + x 1 ^ 2 = 1) => by
      change x 0 ^ 2 + x 1 ^ 2 = p 0 ^ 2 + p 1 ^ 2
      rw [hx]; exact (show p 0 ^ 2 + p 1 ^ 2 = 1 from hp).symm) hv
    have h : 2 * p 0 * v 0 + 2 * p 1 * v 1 = 0 := by
      simpa [coord_apply] using LinearMap.mem_ker.1 hk
    have hu : p 0 ^ 2 + p 1 ^ 2 = 1 := hp
    refine Submodule.mem_span_singleton.2 ⟨p 0 * v 1 - p 1 * v 0, ?_⟩
    ext i
    fin_cases i <;> simp [circleVelocity]
    · linear_combination v 0 * hu - p 0 / 2 * h
    · linear_combination v 1 * hu - p 1 / 2 * h
  · obtain ⟨z, rfl⟩ := Submodule.mem_span_singleton.1 hv
    have hu : p 0 ^ 2 + p 1 ^ 2 = 1 := hp
    let c : ℝ → EuclideanSpace ℂ (Fin 2) := fun a =>
      Complex.cos ((a : ℂ) * z) • p + Complex.sin ((a : ℂ) * z) • circleVelocity p
    have hc : ∀ a, c a ∈ conic := fun a => by
      show (c a) 0 ^ 2 + (c a) 1 ^ 2 = 1
      simp [c, circleVelocity]
      linear_combination (p 0 ^ 2 + p 1 ^ 2) * Complex.cos_sq_add_sin_sq ((a : ℂ) * z) + hu
    have hz : HasDerivAt (fun a : ℝ => (a : ℂ) * z) z 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const z
    have h := (((Complex.hasDerivAt_cos _).comp (0 : ℝ) hz).smul_const p).add
      (((Complex.hasDerivAt_sin _).comp (0 : ℝ) hz).smul_const (circleVelocity p))
    simp at h
    have hv' : HasDerivAt c (z • circleVelocity p) 0 := h
    have hmem := velocity_mem_tangent hv' hc
    simpa [c] using hmem

theorem circleVelocity_ne_zero {p : EuclideanSpace ℂ (Fin 2)} (hp : p ∈ conic) :
    circleVelocity p ≠ 0 := by
  intro h
  have h0 : -p 1 = 0 := by simpa [circleVelocity] using congrArg (fun q => q.ofLp 0) h
  have h1 : p 0 = 0 := by simpa [circleVelocity] using congrArg (fun q => q.ofLp 1) h
  have hu : p 0 ^ 2 + p 1 ^ 2 = 1 := hp
  rw [h1, neg_eq_zero.1 h0] at hu
  simp at hu

/-- The conic is a complex curve, so it is symplectic. -/
theorem isSymplecticSubmanifold_conic :
    IsSymplecticSubmanifold {p : EuclideanSpace ℂ (Fin 2) | p 0 ^ 2 + p 1 ^ 2 = 1} := by
  change IsSymplecticSubmanifold conic
  let g : EuclideanSpace ℂ (Fin 2) → ℂ := fun q => coord 0 q ^ 2 + coord 1 q ^ 2 - 1
  have hg : ∀ p, HasFDerivAt g ((2 * p 0) • coord 0 + (2 * p 1) • coord 1) p := fun p => by
    refine ((((coord 0).hasFDerivAt.pow 2).add
      ((coord 1).hasFDerivAt.pow 2)).sub_const 1).congr_fderiv ?_
    ext q
    simp [coord_apply]
  have hz : conic = {p | g p = 0} := Set.ext fun p => by simp [g, conic, coord_apply, sub_eq_zero]
  refine isSymplecticSubmanifold_of_complex (d := 2) ?_ fun p hp v hv => ?_
  · rw [hz]
    refine isSubmanifold_zeros ((((coord 0).contDiff.pow 2).add ((coord 1).contDiff.pow 2)).sub
      contDiff_const) fun p hp z => ⟨!₂[z * p 0 / 2, z * p 1 / 2], ?_⟩
    have hp' : p 0 ^ 2 + p 1 ^ 2 = 1 := hz.superset hp
    rw [(hg p).fderiv]
    simp [coord_apply]
    linear_combination z * hp'
  · rw [conic_tangent_eq hp] at hv ⊢
    exact Submodule.smul_mem _ Complex.I hv

/-- The form has to be nondegenerate at every point: on the surface `w = z̄²` it is so near the
origin but vanishes where `|z| = 1 / 2`. -/
theorem not_isSymplecticSubmanifold_conjSquare :
    ¬ IsSymplecticSubmanifold
      {p : EuclideanSpace ℂ (Fin 2) | p 1 = starRingEnd ℂ (p 0) ^ 2} := fun h => by
  set Y := {p : EuclideanSpace ℂ (Fin 2) | p 1 = starRingEnd ℂ (p 0) ^ 2}
  let c : ℝ → EuclideanSpace ℂ (Fin 2) := fun t => !₂[(t : ℂ), (t : ℂ) ^ 2]
  have hc : ∀ t, c t ∈ Y := fun t => by simp [c, Y]
  have hT : ∀ w ∈ tangent Y (c (1 / 2)), w 1 = starRingEnd ℂ (w 0) := fun w hw => by
    have hg := (coord 1).hasFDerivAt.sub
      (((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (coord 0)).hasFDerivAt.pow 2) (x := c (1 / 2))
    have h1 := LinearMap.mem_ker.1 (tangent_le_ker hg (fun x (hx : x 1 = _) => by
      simp [coord_apply, hx, c, map_ofNat]) hw)
    simpa [coord_apply, c, sub_eq_zero, map_ofNat] using h1
  have hv : (!₂[1, 1] : EuclideanSpace ℂ (Fin 2)) ∈ tangent Y (c (1 / 2)) := by
    have h1 := (hasDerivAt_id (1 / 2 : ℝ)).ofReal_comp
    have h2 := (h1.smul_const (!₂[1, 0] : EuclideanSpace ℂ (Fin 2))).add
      ((h1.pow 2).smul_const (!₂[0, 1] : EuclideanSpace ℂ (Fin 2)))
    have h3 : HasDerivAt c !₂[1, 1] (1 / 2) := by
      refine (h2.congr_of_eventuallyEq (.of_forall fun t => ?_)).congr_deriv ?_ <;>
        ext i <;> fin_cases i <;> simp [c]
    exact velocity_mem_tangent h3 hc
  have h1 := h.nondegenerate _ (hc (1 / 2)) _ hv fun w hw => by
    simp [symplecticForm, PiLp.inner_apply, Fin.sum_univ_two, hT w hw]
  simpa using congrArg (fun p => p.ofLp 0) h1

/-- The real points of the conic are a compact exact Lagrangian circle. -/
theorem isCompactExactLagrangian_realCircle :
    IsCompactExactLagrangian {p : EuclideanSpace ℂ (Fin 2) | p 0 ^ 2 + p 1 ^ 2 = 1}
      {p : EuclideanSpace ℂ (Fin 2) |
        p 0 ^ 2 + p 1 ^ 2 = 1 ∧ (p 0).im = 0 ∧ (p 1).im = 0} := by
  change IsCompactExactLagrangian conic realCircle
  refine ⟨isSymplecticSubmanifold_conic, fun p hp => hp.1, ?_, ⟨1, fun p hp => ?_, fun p hp => ?_⟩,
    fun p hp v hv w hw => ?_, fun _ => 0, contDiff_const, fun p hp v hv => ?_⟩
  · have heq : realCircle = circleEquations ⁻¹' {0} :=
      Set.ext fun p => circleEquations_eq_zero.symm
    refine Metric.isCompact_of_isClosed_isBounded (heq ▸ isClosed_singleton.preimage ?_) ?_
    · exact continuous_iff_continuousAt.2 fun p => (hasFDerivAt_circleEquations p).continuousAt
    · refine Metric.isBounded_closedBall.subset (show realCircle ⊆ Metric.closedBall 0 1 from ?_)
      intro p hp
      have hu := congrArg Complex.re (show p 0 ^ 2 + p 1 ^ 2 = 1 from hp.1)
      simp [pow_two, Complex.mul_re, hp.2.1, hp.2.2] at hu
      simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, Complex.sq_norm, Complex.normSq,
        hp.2.1, hp.2.2, hu]
  · refine ⟨3, circleEquations, ?_, ?_, ?_, univ, isOpen_univ, trivial, ?_⟩
    · rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin 2))]; simp
    · have : ∀ i, ContDiff ℝ ∞ (fun q => (coord i q).re) := fun i =>
        (Complex.reCLM.comp (coord i)).contDiff
      have h' : ∀ i, ContDiff ℝ ∞ (fun q => (coord i q).im) := fun i =>
        (Complex.imCLM.comp (coord i)).contDiff
      refine contDiff_pi.2 fun k => ?_
      fin_cases k
      · exact (((this 0).pow 2).add ((this 1).pow 2)).sub contDiff_const
      · exact h' 0
      · exact h' 1
    · rw [(hasFDerivAt_circleEquations p).fderiv]; exact circleDifferential_surjective hp
    · ext q; simp [circleEquations_eq_zero]
  · rw [conic_tangent_eq hp.1]
    change Module.finrank ℝ ↥(Submodule.span ℂ {circleVelocity p}) = 2 * 1
    rw [← Module.finrank_mul_finrank ℝ ℂ, Complex.finrank_real_complex,
      finrank_span_singleton (circleVelocity_ne_zero hp.1)]
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (tangent_realCircle_le hp hv)
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 (tangent_realCircle_le hp hw)
    simp [symplecticForm, circleVelocity, PiLp.inner_apply, Fin.sum_univ_two, hp.2.1, hp.2.2]
  · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (tangent_realCircle_le hp hv)
    simp [liouvilleForm, symplecticForm, circleVelocity, PiLp.inner_apply, Fin.sum_univ_two,
      hp.2.1, hp.2.2]

/-- The form vanishes on the real plane of `ℂ²`, so its unit circle is no Lagrangian of it. -/
theorem not_isCompactExactLagrangian_realPlane :
    ¬ IsCompactExactLagrangian {p : EuclideanSpace ℂ (Fin 2) | (p 0).im = 0 ∧ (p 1).im = 0}
      {p : EuclideanSpace ℂ (Fin 2) |
        p 0 ^ 2 + p 1 ^ 2 = 1 ∧ (p 0).im = 0 ∧ (p 1).im = 0} := by
  set Y := {p : EuclideanSpace ℂ (Fin 2) | (p 0).im = 0 ∧ (p 1).im = 0}
  intro h
  have h0 : ∀ i, ∀ w ∈ tangent Y 0, (w i).im = 0 := fun i w hw =>
    tangent_le_ker (Complex.imCLM.comp (coord i)).hasFDerivAt (fun x (hx : x ∈ Y) => by
      fin_cases i
      exacts [by simpa [coord_apply] using hx.1, by simpa [coord_apply] using hx.2]) hw
  have hc : HasDerivAt (fun r : ℝ => r • (!₂[1, 0] : EuclideanSpace ℂ (Fin 2))) !₂[1, 0] 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (!₂[1, 0] : EuclideanSpace ℂ (Fin 2))
  have h1 : (!₂[1, 0] : EuclideanSpace ℂ (Fin 2)) ∈ tangent Y 0 := by
    simpa using velocity_mem_tangent hc fun r => show _ ∈ Y by simp [Y]
  have h2 := h.isSymplecticSubmanifold.nondegenerate 0 (by simp [Y]) _ h1 fun w hw => by
    simp [symplecticForm, PiLp.inner_apply, Fin.sum_univ_two, h0 0 w hw]
  simpa using congrArg (fun p => p.ofLp 0) h2

/-- The circle of the points `(cos (t + i a), sin (t + i a))` runs around the conic parallel to the
real one.  The Liouville form has the value `-sinh (2 a) / 2` on its velocity: it is not exact. -/
theorem not_isCompactExactLagrangian_parallelCircle {a : ℝ} (ha : a ≠ 0) :
    ¬ IsCompactExactLagrangian {p : EuclideanSpace ℂ (Fin 2) | p 0 ^ 2 + p 1 ^ 2 = 1}
      (range fun t : ℝ =>
        !₂[Complex.cos (t + a * Complex.I), Complex.sin (t + a * Complex.I)]) := fun h => by
  obtain ⟨f, hf, hθ⟩ := h.exists_primitive
  let c : ℝ → EuclideanSpace ℂ (Fin 2) := fun t =>
    !₂[Complex.cos (t + a * Complex.I), Complex.sin (t + a * Complex.I)]
  have hc : ∀ t : ℝ, HasDerivAt c
      !₂[-Complex.sin (t + a * Complex.I), Complex.cos (t + a * Complex.I)] t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) + a * Complex.I) 1 t :=
      (hasDerivAt_id t).ofReal_comp.add_const _
    have h2 := (((Complex.hasDerivAt_cos _).comp t h1).smul_const
      (!₂[1, 0] : EuclideanSpace ℂ (Fin 2))).add
        (((Complex.hasDerivAt_sin _).comp t h1).smul_const (!₂[0, 1] : EuclideanSpace ℂ (Fin 2)))
    refine (h2.congr_of_eventuallyEq (.of_forall fun t => ?_)).congr_deriv ?_ <;>
      ext i <;> fin_cases i <;> simp [c]
  have key : ∀ t, HasDerivAt (fun t => f (c t)) (-Real.sinh (2 * a) / 2) t := fun t => by
    refine ((hf.differentiable (by simp) (c t)).hasFDerivAt.comp_hasDerivAt t (hc t)).congr_deriv ?_
    rw [hθ (c t) (mem_range_self t) _ (velocity_mem_tangent (hc t) mem_range_self)]
    have h1 := congrArg Complex.im
      (Complex.sin_sub (starRingEnd ℂ (t + a * Complex.I)) (t + a * Complex.I))
    have h2 : starRingEnd ℂ (t + a * Complex.I) - (t + a * Complex.I) =
        ((-(2 * a) : ℝ) : ℂ) * Complex.I := by simp; ring
    rw [h2, Complex.sin_mul_I, ← Complex.ofReal_sinh, Complex.im_ofReal_mul, Complex.I_im, mul_one,
      Real.sinh_neg, Complex.sin_conj, Complex.cos_conj] at h1
    simp only [Complex.sub_im, Complex.mul_im, Complex.conj_re, Complex.conj_im] at h1
    simp [liouvilleForm, symplecticForm, PiLp.inner_apply, Fin.sum_univ_two, c]
    linarith
  have hd : ∀ t : ℝ, HasDerivAt (fun t => f (c t) + Real.sinh (2 * a) / 2 * t) 0 t := fun t =>
    ((key t).add ((hasDerivAt_id t).const_mul (Real.sinh (2 * a) / 2))).congr_deriv (by ring)
  have h0 := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv)
    (2 * Real.pi) 0
  have hc2 : c (2 * Real.pi) = c 0 := by
    ext i
    fin_cases i <;> simp [c, add_comm (2 * (Real.pi : ℂ)), Complex.cos_add_two_pi,
      Complex.sin_add_two_pi]
  rw [hc2] at h0
  have h1 : Real.sinh (2 * a) = 0 := by
    have := Real.pi_ne_zero
    have h2 : Real.sinh (2 * a) * Real.pi = 0 := by linarith
    simpa [this] using h2
  exact ha (by simpa using Real.sinh_eq_zero.1 h1)

/-- The complex rotations of the conic. -/
def rotation (a : ℂ) (p : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  !₂[Complex.cos a * p 0 - Complex.sin a * p 1, Complex.sin a * p 0 + Complex.cos a * p 1]

theorem mapsTo_rotation (a : ℂ) : MapsTo (rotation a) conic conic :=
  fun p (hp : p 0 ^ 2 + p 1 ^ 2 = 1) => by
    change (Complex.cos a * p 0 - Complex.sin a * p 1) ^ 2 +
      (Complex.sin a * p 0 + Complex.cos a * p 1) ^ 2 = 1
    linear_combination hp + (p 0 ^ 2 + p 1 ^ 2) * Complex.sin_sq_add_cos_sq a

theorem rotation_rotation_neg (a : ℂ) (p : EuclideanSpace ℂ (Fin 2)) :
    rotation a (rotation (-a) p) = p := by
  have h := Complex.sin_sq_add_cos_sq a
  ext i
  fin_cases i
  · simp [rotation]
    linear_combination p 0 * h
  · simp [rotation]
    linear_combination p 1 * h

theorem hasDerivAt_rotation (θ : ℝ) (p : EuclideanSpace ℂ (Fin 2)) (s : ℝ) :
    HasDerivAt (fun r : ℝ => rotation (r * θ) p) ((θ : ℂ) • circleVelocity (rotation (s * θ) p))
      s := by
  have h1 : HasDerivAt (fun r : ℝ => (r * θ : ℂ)) θ s := by
    simpa using (hasDerivAt_id s).ofReal_comp.mul_const (θ : ℂ)
  have h2 := (((Complex.hasDerivAt_cos _).scomp s h1).smul_const p).add
    (((Complex.hasDerivAt_sin _).scomp s h1).smul_const (circleVelocity p))
  refine (h2.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun r => ?_)
  · ext i
    fin_cases i <;> simp [rotation, circleVelocity] <;> ring
  · ext i
    fin_cases i <;> simp [rotation, circleVelocity] <;> ring

end Quadric

section Exactness

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {d : ℕ} {L : Set E} {x y v : E}

variable [FiniteDimensional ℂ E]

/-- The Liouville form as a function of the point. -/
def liouvilleCLM (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] : E →L[ℝ] E →L[ℝ] ℝ :=
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  LinearMap.toContinuousLinearMap
    { toFun := fun y => (1 / 2 : ℝ) • Complex.imCLM.comp ((innerSL ℂ y).restrictScalars ℝ)
      map_add' := fun y y' => by ext; simp
      map_smul' := fun c y => by
        ext
        simp [← Complex.coe_smul]
        ring }

theorem liouvilleCLM_apply (y v : E) : liouvilleCLM E y v = liouvilleForm y v := by
  simp [liouvilleCLM, liouvilleForm, symplecticForm]
  ring

/-- The symplectic form is the exterior derivative of the Liouville form. -/
theorem extDeriv_liouvilleForm (y v w : E) :
    extDeriv (fun z => ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1) (liouvilleCLM E z)) y
      ![v, w] = symplecticForm v w := by
  let α : E →L[ℝ] E [⋀^Fin 1]→L[ℝ] ℝ := (ContinuousAlternatingMap.ofSubsingletonLIE
    (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp (liouvilleCLM E)
  have h : ∀ u, HasFDerivAt (fun z => liouvilleForm z u) ((liouvilleCLM E).flip u) y := fun u =>
    ((liouvilleCLM E).flip u).hasFDerivAt.congr_of_eventuallyEq
      (.of_forall fun z => (liouvilleCLM_apply z u).symm)
  refine (extDeriv_apply α.differentiableAt _).trans ?_
  simp [Fin.sum_univ_two, α, Fin.removeNth, liouvilleCLM_apply, (h _).fderiv]
  rw [← sub_eq_add_neg, liouvilleForm_exterior]

/-- Near each of its points the Liouville form of a submanifold on which the symplectic form
vanishes has a primitive. -/
theorem exists_local_primitive (hL : HigherBord.IsSubmanifold d L)
    (h0 : ∀ y ∈ L, ∀ v ∈ tangent L y, ∀ w ∈ tangent L y, symplecticForm v w = 0) (hx : x ∈ L) :
    ∃ (B : Set E) (φ : E → ℝ), IsOpen B ∧ x ∈ B ∧ ContDiffOn ℝ ∞ φ B ∧
      ∀ y ∈ B, y ∈ L → ∀ v ∈ tangent L y, fderiv ℝ φ y v = liouvilleForm y v := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  obtain ⟨U, q, hU, hxU, hq, hqL, hq1⟩ := SeidelSmith.exists_retraction_of_isSubmanifold hL hx
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU x hxU
  set B := Metric.ball x r
  have hqd : ∀ y ∈ U, DifferentiableAt ℝ q y := fun y hy =>
    (hq.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hy)
  have hq' : ContDiffOn ℝ ∞ (fderiv ℝ q) U := hq.fderiv_of_isOpen hU (by simp)
  let η : E → E →L[ℝ] ℝ := fun z => (liouvilleCLM E (q z)).comp (fderiv ℝ q z)
  have hη : ContDiffOn ℝ ∞ η B :=
    (((liouvilleCLM E).contDiff.comp_contDiffOn hq).clm_comp hq').mono hrU
  have hs : ∀ a ∈ B, ∀ u w, fderiv ℝ η a u w = fderiv ℝ η a w u := fun a ha u w => by
    have haU := hrU ha
    have h1 : HasFDerivAt η _ a := ((liouvilleCLM E).hasFDerivAt.comp a
      (hqd a haU).hasFDerivAt).clm_comp (((hq'.differentiableOn (by simp)).differentiableAt
        (hU.mem_nhds haU)).hasFDerivAt)
    have h2 := (hq.contDiffAt (hU.mem_nhds haU)).isSymmSndFDerivAt
      (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top) u w
    have h3 := h0 _ (hqL haU) _ (fderiv_mem_tangent hU haU (hqd a haU) hqL u) _
      (fderiv_mem_tangent hU haU (hqd a haU) hqL w)
    have h4 := h0 _ (hqL haU) _ (fderiv_mem_tangent hU haU (hqd a haU) hqL w) _
      (fderiv_mem_tangent hU haU (hqd a haU) hqL u)
    rw [h1.fderiv]
    simp [h2, liouvilleCLM_apply, liouvilleForm, h3, h4]
  obtain ⟨φ, hφ⟩ := (convex_ball x r).exists_forall_hasFDerivAt_of_fderiv_symmetric
    Metric.isOpen_ball (hη.differentiableOn (by simp)) hs
  refine ⟨B, φ, Metric.isOpen_ball, Metric.mem_ball_self hr,
    (contDiffOn_infty_iff_fderiv_of_isOpen Metric.isOpen_ball).2
      ⟨fun a ha => (hφ a ha).differentiableAt.differentiableWithinAt,
        hη.congr fun a ha => (hφ a ha).fderiv⟩, fun y hy hyL v hv => ?_⟩
  rw [(hφ y hy).fderiv]
  have h1 : fderiv ℝ q y v = v := eq_of_mem_tangent
    (hqd y (hrU hy)).hasFDerivAt.hasFDerivWithinAt (hasFDerivWithinAt_id (𝕜 := ℝ) y L) (by
      filter_upwards [inter_mem_nhdsWithin L (hU.mem_nhds (hrU hy))] with z hz
      exact hq1 z hz.2 hz.1) hyL hv
  simp only [η, ContinuousLinearMap.comp_apply, h1, hq1 y (hrU hy) hyL, liouvilleCLM_apply]

/-- Functions with the same derivatives on the tangent spaces of a submanifold differ near each of
its points by a constant. -/
theorem eventually_sub_eq (hL : HigherBord.IsSubmanifold d L) {B B' : Set E} {φ φ' : E → ℝ}
    (hB : IsOpen B) (hB' : IsOpen B') (hφ : ContDiffOn ℝ ∞ φ B) (hφ' : ContDiffOn ℝ ∞ φ' B')
    (h : ∀ y ∈ B, y ∈ B' → y ∈ L → ∀ v ∈ tangent L y, fderiv ℝ φ y v = fderiv ℝ φ' y v)
    (hxB : x ∈ B) (hxB' : x ∈ B') (hx : x ∈ L) :
    ∀ᶠ y in 𝓝[L] x, φ y - φ' y = φ x - φ' x := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  obtain ⟨U, q, hU, hxU, hq, hqL, hq1⟩ := SeidelSmith.exists_retraction_of_isSubmanifold hL hx
  have hU' : IsOpen (U ∩ q ⁻¹' (B ∩ B')) := hq.continuousOn.isOpen_inter_preimage hU (hB.inter hB')
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU' x
    ⟨hxU, by rw [mem_preimage, hq1 x hxU hx]; exact ⟨hxB, hxB'⟩⟩
  have hd : ∀ z ∈ Metric.ball x r, HasFDerivAt (fun z => φ (q z) - φ' (q z)) 0 z := fun z hz => by
    have hzU := hrU hz
    have h1 := ((hq.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hzU.1))
    have h2 := ((hφ.differentiableOn (by simp)).differentiableAt
      (hB.mem_nhds hzU.2.1)).hasFDerivAt.comp z h1.hasFDerivAt
    have h3 := ((hφ'.differentiableOn (by simp)).differentiableAt
      (hB'.mem_nhds hzU.2.2)).hasFDerivAt.comp z h1.hasFDerivAt
    refine (h2.sub h3).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [h _ hzU.2.1 hzU.2.2 (hqL hzU.1) _ (fderiv_mem_tangent hU hzU.1 h1 hqL v)]
  filter_upwards [inter_mem_nhdsWithin L (Metric.ball_mem_nhds x hr)] with y hy
  have h4 := (convex_ball x r).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (fderivWithin_of_isOpen Metric.isOpen_ball hz).trans (hd z hz).fderiv) hy.2
    (Metric.mem_ball_self hr)
  simpa only [hq1 y (hrU hy.2).1 hy.1, hq1 x hxU hx] using h4

/-- Submanifolds are locally path connected. -/
theorem locallyPathConnectedSpace (hL : HigherBord.IsSubmanifold d L) :
    LocallyPathConnectedSpace L := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  refine ⟨fun x => hasBasis_self.2 fun N hN => ?_⟩
  obtain ⟨U, q, hU, hxU, hq, hqL, hq1⟩ := SeidelSmith.exists_retraction_of_isSubmanifold hL x.2
  obtain ⟨W, hW, hWN⟩ := mem_nhds_induced Subtype.val x N |>.1 hN
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 (inter_mem (hU.mem_nhds hxU)
    ((hq.continuousOn.continuousAt (hU.mem_nhds hxU)).preimage_mem_nhds
      (by rwa [hq1 x hxU x.2])))
  let p : Metric.ball (x : E) r → L := fun z => ⟨q z, hqL (hrU z.2).1⟩
  have hp : Continuous p := (continuousOn_iff_continuous_domRestrict.1
    (hq.continuousOn.mono fun z hz => (hrU hz).1)).subtype_mk _
  have := isPathConnected_iff_pathConnectedSpace.1 ((convex_ball (x : E) r).isPathConnected
    (Metric.nonempty_ball.2 hr))
  refine ⟨range p, Filter.mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds
    (Metric.ball_mem_nhds (x : E) hr)) fun y hy => ⟨⟨y, hy⟩, Subtype.ext (hq1 y (hrU hy).1 y.2)⟩,
    isPathConnected_range hp, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact hWN (hrU z.2).2

open AlgebraicTopology in
/-- **Exactness is automatic when the first homology is finite**: a compact connected Lagrangian
with this property, the middle dimensional sphere of a fibre for instance, is exact. -/
theorem isCompactExactLagrangian_of_finite_homology {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {Y L : Set E} (hY : IsSymplecticSubmanifold Y)
    (hLY : L ⊆ Y) (hc : IsCompact L) {d : ℕ} (hL : HigherBord.IsSubmanifold d L)
    (hd : ∀ y ∈ L, Module.finrank ℝ (tangent Y y) = 2 * d)
    (h0 : ∀ y ∈ L, ∀ v ∈ tangent L y, ∀ w ∈ tangent L y, symplecticForm v w = 0)
    [PathConnectedSpace L] [Finite (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of L))] : IsCompactExactLagrangian Y L := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have := locallyPathConnectedSpace hL
  choose! B φ hB hxB hφ hφL using fun x (hx : x ∈ L) => exists_local_primitive hL h0 hx
  have hdiff : ∀ x ∈ L, ∀ x' ∈ L, ∀ y : L, (y : E) ∈ B x → (y : E) ∈ B x' →
      ∀ᶠ z : L in 𝓝 y, φ x z - φ x' z = φ x y - φ x' y := fun x hx x' hx' y hy hy' => by
    have h1 := eventually_sub_eq hL (hB x hx) (hB x' hx') (hφ x hx) (hφ x' hx')
      (fun z hz hz' hzL v hv => (hφL x hx z hz hzL v hv).trans (hφL x' hx' z hz' hzL v hv).symm)
      hy hy' y.2
    rwa [nhdsWithin_eq_map_subtype_coe y.2] at h1
  let c : L → L → Multiplicative ℝ := fun x y => .ofAdd (φ x y - φ x x)
  have hcc : IsLocalCocycle c :=
    { self := fun x => by simp [c]
      trans := fun x => by
        filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
          ((hB x x.2).mem_nhds (hxB x x.2))] with y hy
        filter_upwards [hdiff x x.2 y y.2 y hy (hxB y y.2)] with z hz
        simp only [c, ← ofAdd_add]
        congr 1
        linarith }
  obtain ⟨x₀⟩ := (inferInstance : Nonempty L)
  obtain ⟨g, hg⟩ := hcc.exists_potential x₀ (FundamentalGroup.eq_one_of_finite_homology x₀ _)
  -- near every point of the space some smooth function agrees with the potential on `L`
  obtain ⟨f, hf⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, E) (n := ⊤)
    (t := fun y => {a : ℝ | ∀ h : y ∈ L, a = (g ⟨y, h⟩).toAdd}) (fun y a ha b hb s t _ _ hst h => by
      rw [smul_eq_mul, smul_eq_mul, ha h, hb h, ← add_mul, hst, one_mul]) fun x => by
    by_cases hx : x ∈ L
    · have h1 := hg ⟨x, hx⟩
      rw [nhds_subtype, eventually_comap] at h1
      refine ⟨_, inter_mem h1 ((hB x hx).mem_nhds (hxB x hx)),
        fun y => (g ⟨x, hx⟩).toAdd + (φ x y - φ x x),
        (contDiffOn_const.add (((hφ x hx).mono inter_subset_right).sub
          contDiffOn_const)).contMDiffOn, fun y hy h => ?_⟩
      exact (congrArg Multiplicative.toAdd (hy.1 ⟨y, h⟩ rfl)).symm
    · exact ⟨Lᶜ, hc.isClosed.isOpen_compl.mem_nhds hx, fun _ => 0, contMDiffOn_const,
        fun y hy h => (hy h).elim⟩
  have hfs : ContDiff ℝ ∞ f := f.contMDiff.contDiff
  refine ⟨hY, hLY, hc, ⟨d, hL, hd⟩, h0, f, hfs, fun y hy v hv => ?_⟩
  rw [← hφL y hy y (hxB y hy) hy v hv]
  have h2 : HasFDerivAt (fun z => (g ⟨y, hy⟩).toAdd + (φ y z - φ y y)) (fderiv ℝ (φ y) y) y :=
    ((((hφ y hy).differentiableOn (by simp)).differentiableAt
      ((hB y hy).mem_nhds (hxB y hy))).hasFDerivAt.sub_const _).const_add _
  refine eq_of_mem_tangent (hfs.differentiable (by simp) y).hasFDerivAt.hasFDerivWithinAt
    h2.hasFDerivWithinAt ?_ hy hv
  rw [nhdsWithin_eq_map_subtype_coe hy, EventuallyEq, eventually_map]
  filter_upwards [hg ⟨y, hy⟩] with z hz
  exact (hf z z.2).trans (congrArg Multiplicative.toAdd hz)

/-- A function that is smooth on a submanifold agrees on a compact subset with a smooth function of
the whole space. -/
theorem exists_contDiff_eqOn {Y K : Set E} (hY : HigherBord.IsSubmanifold d Y) (hK : IsCompact K)
    (hKY : K ⊆ Y) {h : E → G} (hh : ContDiffOn ℝ ∞ h Y) :
    ∃ f : E → G, ContDiff ℝ ∞ f ∧ EqOn f h K := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  obtain ⟨f, hf⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, E) (n := ⊤)
    (t := fun y => {a : G | y ∈ K → a = h y}) (fun y a ha b hb s t _ _ hst hy => by
      rw [ha hy, hb hy, ← add_smul, hst, one_smul]) fun x => by
    by_cases hx : x ∈ K
    · obtain ⟨U, q, hU, hxU, hq, hqY, hq1⟩ :=
        SeidelSmith.exists_retraction_of_isSubmanifold hY (hKY hx)
      exact ⟨U, hU.mem_nhds hxU, h ∘ q, (hh.comp hq hqY).contMDiffOn, fun y hy hyK => by
        rw [Function.comp_apply, hq1 y hy (hKY hyK)]⟩
    · exact ⟨Kᶜ, hK.isClosed.isOpen_compl.mem_nhds hx, fun _ => 0, contMDiffOn_const,
        fun y hy h => (hy h).elim⟩
  exact ⟨f, f.contMDiff.contDiff, fun y hy => hf y hy⟩

/-- The union of two disjoint compact exact Lagrangians is one. -/
theorem isCompactExactLagrangian_union {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {Y L L' : Set E} (h : IsCompactExactLagrangian Y L) (h' : IsCompactExactLagrangian Y L')
    (hd : Disjoint L L') : IsCompactExactLagrangian Y (L ∪ L') := by
  rcases L.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · rwa [empty_union]
  rcases L'.eq_empty_or_nonempty with rfl | ⟨y', hy'⟩
  · rwa [union_empty]
  have := h.isSymplecticSubmanifold.finiteDimensional
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  obtain ⟨D, hD⟩ := h.isSymplecticSubmanifold.exists_isSubmanifold
  obtain ⟨d, hL, hd1⟩ := h.exists_isSubmanifold
  obtain ⟨d', hL', hd2⟩ := h'.exists_isSubmanifold
  obtain rfl : d = d' := by
    have h1 := hd1 y hy
    have h2 := hd2 y' hy'
    rw [finrank_tangent hD (h.subset hy)] at h1
    rw [finrank_tangent hD (h'.subset hy')] at h2
    omega
  -- near the points of one part the union is that part
  have hloc : ∀ {A B : Set E}, IsClosed B → Disjoint A B → ∀ y ∈ A,
      ∃ U, IsOpen U ∧ y ∈ U ∧ (A ∪ B) ∩ U = A ∩ U := fun {A B} hB hAB y hy =>
    ⟨Bᶜ, hB.isOpen_compl, disjoint_left.1 hAB hy, by ext z; simp; tauto⟩
  have hT : ∀ {A B : Set E}, IsClosed B → Disjoint A B → ∀ y ∈ A, tangent (A ∪ B) y = tangent A y :=
    fun {A B} hB hAB y hy => by
      obtain ⟨U, hU, hyU, h1⟩ := hloc hB hAB y hy
      have h2 : ∀ s : Set E, 𝓝[s ∩ U] y = 𝓝[s] y := fun s =>
        nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hyU))
      have h3 : 𝓝[A ∪ B] y = 𝓝[A] y := by rw [← h2, h1, h2]
      rw [tangent, tangent, tangentConeAt_congr h3]
  have hS : ∀ {A B : Set E}, IsClosed B → Disjoint A B → HigherBord.IsSubmanifold d A → ∀ y ∈ A,
      ∃ (c : ℕ) (F : E → Fin c → ℝ), c + d = Module.finrank ℝ E ∧
        HigherBord.IsLocalEquation (A ∪ B) y F := fun hB hAB hA y hy => by
    obtain ⟨U, hU, hyU, h1⟩ := hloc hB hAB y hy
    obtain ⟨c, F, hc, hF⟩ := hA y hy
    exact ⟨c, F, hc, hF.congr_inter hU hyU h1.symm⟩
  obtain ⟨f, hf, hfL⟩ := h.exists_primitive
  obtain ⟨f', hf', hfL'⟩ := h'.exists_primitive
  obtain ⟨χ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, E) (n := (⊤ : ℕ∞))
    h'.isCompact.isClosed h.isCompact.isClosed hd.symm
  have hχ : ContDiff ℝ ∞ χ := χ.contMDiff.contDiff
  refine ⟨h.isSymplecticSubmanifold, union_subset h.subset h'.subset,
    h.isCompact.union h'.isCompact, ⟨d, ?_, ?_⟩, ?_, fun y => χ y * f y + (1 - χ y) * f' y,
    (hχ.mul hf).add ((contDiff_const.sub hχ).mul hf'), ?_⟩
  · rintro y (hy | hy)
    · exact hS h'.isCompact.isClosed hd hL y hy
    · rw [union_comm]
      exact hS h.isCompact.isClosed hd.symm hL' y hy
  · rintro y (hy | hy)
    exacts [hd1 y hy, hd2 y hy]
  · rintro y (hy | hy) v hv w hw
    · rw [hT h'.isCompact.isClosed hd y hy] at hv hw
      exact h.symplecticForm_eq_zero y hy v hv w hw
    · rw [union_comm, hT h.isCompact.isClosed hd.symm y hy] at hv hw
      exact h'.symplecticForm_eq_zero y hy v hv w hw
  · rintro y (hy | hy) v hv
    · rw [hT h'.isCompact.isClosed hd y hy] at hv
      rw [← hfL y hy v hv]
      congr 1
      refine Filter.EventuallyEq.fderiv_eq ?_
      filter_upwards [eventually_nhdsSet_iff_forall.1 h1 y hy] with z hz
      simp [hz]
    · rw [union_comm, hT h.isCompact.isClosed hd.symm y hy] at hv
      rw [← hfL' y hy v hv]
      congr 1
      refine Filter.EventuallyEq.fderiv_eq ?_
      filter_upwards [eventually_nhdsSet_iff_forall.1 h0 y hy] with z hz
      simp [hz]

end Exactness

section CompactSupport

omit [InnerProductSpace ℂ E] in
/-- The condition is compact support, in Mathlib's sense, of the function on the product of the
time interval and the submanifold. -/
theorem hasCompactlySupportedPath_iff (Y : Set E) (H : ℝ → E → ℝ) :
    HasCompactlySupportedPath Y H ↔
      HasCompactSupport fun p : Icc (0 : ℝ) 1 × Y => H p.1 p.2 :=
  EmbeddedKahler.hasCompactlySupportedPath_iff Y H

omit [InnerProductSpace ℂ E] in
theorem hasCompactlySupportedPath_zero (Y : Set E) :
    HasCompactlySupportedPath Y fun (_ : ℝ) (_ : E) => 0 :=
  ⟨∅, empty_subset _, isCompact_empty, fun _ _ _ _ _ => rfl⟩

/-- A bump that moves along a line has compact support. -/
theorem hasCompactlySupportedPath_bump {c : ℂ} (b : ContDiffBump c) (v : ℂ) :
    HasCompactlySupportedPath univ fun s y => b (y - s * v) := by
  refine ⟨Metric.closedBall c (b.rOut + ‖v‖), subset_univ _, isCompact_closedBall _ _,
    fun s hs y _ hy => b.zero_of_le_dist ?_⟩
  have h1 : ‖(s : ℂ) * v‖ ≤ ‖v‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    exact mul_le_of_le_one_left (norm_nonneg v) hs.2
  have h2 : b.rOut + ‖v‖ < dist y c := not_le.1 hy
  have h3 : dist y c ≤ dist y (y - s * v) + dist (y - s * v) c := dist_triangle _ _ _
  rw [dist_self_sub_right] at h3
  linarith

/-- A bump that escapes to infinity as the time goes to zero has compact support at each time, but
not uniformly. -/
theorem not_hasCompactlySupportedPath_escape (b : ContDiffBump (1 : ℂ)) :
    ¬ HasCompactlySupportedPath univ fun s (y : ℂ) => b (s * y) := by
  rintro ⟨K, -, hK, h⟩
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  have hr : 0 < |R| + 1 := by positivity
  have h1 := h (|R| + 1)⁻¹ ⟨by positivity, inv_le_one_of_one_le₀ (by linarith [abs_nonneg R])⟩
    ((|R| + 1 : ℝ) : ℂ) (mem_univ _) fun hm => by
      have h2 := hR hm
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr.le] at h2
      linarith [le_abs_self R]
  beta_reduce at h1
  rw [← Complex.ofReal_mul, inv_mul_cancel₀ hr.ne', Complex.ofReal_one,
    b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)] at h1
  exact one_ne_zero h1

/-- A constant does not have compact support in an open disc. -/
theorem not_hasCompactlySupportedPath_disc :
    ¬ HasCompactlySupportedPath (Metric.ball (0 : ℂ) 1) fun _ _ => 1 := by
  rintro ⟨K, hKY, hK, h⟩
  have h1 : Metric.ball (0 : ℂ) 1 ⊆ K := fun y hy => by
    by_contra hyK
    exact one_ne_zero (h 0 ⟨le_rfl, zero_le_one⟩ y hy hyK)
  have h2 := (closure_minimal h1 hK.isClosed).trans hKY
  rw [closure_ball _ one_ne_zero] at h2
  simpa using h2 (show (1 : ℂ) ∈ Metric.closedBall 0 1 by simp)

end CompactSupport

section Flows

/-- The Hamiltonian vector of a function exists and is unique. -/
theorem existsUnique_hamiltonianVector {Y : Set E} (h : IsSymplecticSubmanifold Y) {y : E}
    (hy : y ∈ Y) (H : E → ℝ) :
    ∃! V, V ∈ tangent Y y ∧ ∀ w ∈ tangent Y y, symplecticForm V w = fderivWithin ℝ H Y y w := by
  have := h.finiteDimensional
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  let B : tangent Y y →ₗ[ℝ] Module.Dual ℝ (tangent Y y) := LinearMap.mk₂ ℝ
    (fun v w => symplecticForm (v : E) (w : E))
    (fun v v' w => by simp [symplecticForm, inner_add_left])
    (fun c v w => by simp [symplecticForm, ← Complex.coe_smul, inner_smul_left])
    (fun v w w' => by simp [symplecticForm, inner_add_right])
    (fun c v w => by simp [symplecticForm, ← Complex.coe_smul, inner_smul_right])
  have hi : Function.Injective B := (injective_iff_map_eq_zero B).2 fun v hv =>
    Subtype.ext (h.nondegenerate y hy v v.2 fun w hw => LinearMap.congr_fun hv ⟨w, hw⟩)
  obtain ⟨V, hV⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := ℝ)).symm).1 hi
    ((fderivWithin ℝ H Y y).toLinearMap ∘ₗ (tangent Y y).subtype)
  refine ⟨V, ⟨V.2, fun w hw => LinearMap.congr_fun hV ⟨w, hw⟩⟩, fun W hW => ?_⟩
  refine congrArg Subtype.val (hi (a₁ := ⟨W, hW.1⟩) (a₂ := V) (LinearMap.ext fun w => ?_))
  rw [hV]
  exact hW.2 w w.2

/-- Only the values on the submanifold matter. -/
theorem isExactHamiltonianIsotopy_congr {Y : Set E} {H H' : ℝ → E → ℝ} {Φ Φ' : ℝ → E → E}
    (h : IsExactHamiltonianIsotopy Y H Φ) (hH : ∀ s, EqOn (H' s) (H s) Y)
    (hΦ : ∀ s ∈ Icc (0 : ℝ) 1, EqOn (Φ' s) (Φ s) Y) : IsExactHamiltonianIsotopy Y H' Φ' := by
  refine ⟨h.isSymplecticSubmanifold, h.contDiffOn.congr fun p hp => hH p.1 hp.2, fun y hy => ?_,
    fun s hs => (h.bijOn s hs).congr (hΦ s hs).symm, fun y hy s hs => ?_⟩
  · rw [hΦ 0 (left_mem_Icc.2 zero_le_one) hy, h.map_zero y hy]
  · obtain ⟨V, hV, hd, hw⟩ := h.exists_velocity y hy s hs
    rw [hΦ s hs hy, fderivWithin_congr (hH s) (hH s ((h.bijOn s hs).mapsTo hy))]
    exact ⟨V, hV, hd.congr_of_mem (fun r hr => hΦ r hr hy) hs, hw⟩

/-- The function `c'(s) h(‖y‖²)` turns the spheres about the origin on which it is smooth: at the
time `s` a point `y` has turned by `-2 c(s) h'(‖y‖²)`. -/
theorem isExactHamiltonianIsotopy_driven [FiniteDimensional ℂ E] {c h : ℝ → ℝ} {U : Set ℝ}
    (hc : ContDiff ℝ ∞ c) (hc0 : c 0 = 0) (hU : IsOpen U) (hh : ContDiffOn ℝ ∞ h U) :
    IsExactHamiltonianIsotopy {y : E | ‖y‖ ^ 2 ∈ U} (fun s y => deriv c s * h (‖y‖ ^ 2))
      fun s y => Complex.exp ((c s * (-2 * deriv h (‖y‖ ^ 2)) : ℝ) * Complex.I) • y := by
  let Y : Set E := {y | ‖y‖ ^ 2 ∈ U}
  have hY : IsOpen Y := hU.preimage (continuous_norm.pow 2)
  let Φ : ℝ → E → E := fun a y =>
    Complex.exp ((a * (-2 * deriv h (‖y‖ ^ 2)) : ℝ) * Complex.I) • y
  have hnorm : ∀ a y, ‖Φ a y‖ = ‖y‖ := fun a y => by
    simp only [Φ, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hm : ∀ a, MapsTo (Φ a) Y Y := fun a y (hy : ‖y‖ ^ 2 ∈ U) => by
    change ‖Φ a y‖ ^ 2 ∈ U
    rwa [hnorm]
  have hinv : ∀ a y, Φ a (Φ (-a) y) = y := fun a y => by
    change Complex.exp ((a * (-2 * deriv h (‖Φ (-a) y‖ ^ 2)) : ℝ) * Complex.I) • Φ (-a) y = y
    rw [hnorm, smul_smul, ← Complex.exp_add]
    simp
  have hinv' : ∀ a y, Φ (-a) (Φ a y) = y := fun a y => by simpa using hinv (-a) y
  refine ⟨isSymplecticSubmanifold_of_isOpen hY,
    ((contDiff_infty_iff_deriv.1 hc).2.comp contDiff_fst).contDiffOn.mul
      (hh.comp ((contDiff_norm_sq ℂ).comp contDiff_snd).contDiffOn fun p hp => hp.2),
    fun y _ => by simp [hc0], fun s _ => ⟨hm (c s), (Function.LeftInverse.injective
      (hinv' (c s))).injOn, fun y hy => ⟨_, hm _ hy, hinv (c s) y⟩⟩, fun y hy s _ =>
      ⟨((deriv c s * (-2 * deriv h (‖y‖ ^ 2)) : ℝ) * Complex.I : ℂ) • Φ (c s) y,
        tangent_of_isOpen hY (hm (c s) hy) ▸ Submodule.mem_top, ?_, fun w _ => ?_⟩⟩
  · have h1 := (((hc.differentiable (by simp) s).hasDerivAt.mul_const
      (-2 * deriv h (‖y‖ ^ 2))).ofReal_comp.mul_const Complex.I).cexp.smul_const y
    refine h1.hasDerivWithinAt.congr_deriv ?_
    simp only [Φ, smul_smul]
    ring_nf
  · let _ : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
    have hhd : DifferentiableAt ℝ h (‖Φ (c s) y‖ ^ 2) :=
      (hh.contDiffAt (hU.mem_nhds (hm (c s) hy))).differentiableAt (by simp)
    have hd : HasFDerivAt (fun z : E => deriv c s * h (‖z‖ ^ 2))
        (deriv c s • deriv h (‖Φ (c s) y‖ ^ 2) • ((2 : ℕ) • innerSL ℝ (Φ (c s) y))) (Φ (c s) y) :=
      (HasDerivAt.comp_hasFDerivAt (Φ (c s) y) hhd.hasDerivAt
        (hasStrictFDerivAt_norm_sq (Φ (c s) y)).hasFDerivAt).const_mul _
    change symplecticForm _ w =
      fderivWithin ℝ (fun z : E => deriv c s * h (‖z‖ ^ 2)) Y (Φ (c s) y) w
    have hre : ⟪Φ (c s) y, w⟫_ℝ = (⟪Φ (c s) y, w⟫_ℂ).re := rfl
    rw [fderivWithin_of_isOpen hY (hm (c s) hy), hd.fderiv, hnorm]
    simp only [symplecticForm, inner_smul_left, smul_apply, innerSL_apply_apply, hre]
    simp
    ring

/-- On the open disc the function `1 / (1 - |z|²)` has a flow, though it does not extend to the
plane. -/
theorem isExactHamiltonianIsotopy_disc :
    IsExactHamiltonianIsotopy (Metric.ball (0 : ℂ) 1) (fun _ z => (1 - ‖z‖ ^ 2)⁻¹)
      fun s z => Complex.exp ((s * (-2 * ((1 - ‖z‖ ^ 2) ^ 2)⁻¹) : ℝ) * Complex.I) * z := by
  have hh : ContDiffOn ℝ ∞ (fun r : ℝ => (1 - r)⁻¹) (Iio 1) :=
    (contDiff_const.sub contDiff_id).contDiffOn.inv fun r hr => (sub_pos.2 hr).ne'
  have h := isExactHamiltonianIsotopy_driven (E := ℂ) contDiff_id rfl isOpen_Iio hh
  have hY : {z : ℂ | ‖z‖ ^ 2 ∈ Iio (1 : ℝ)} = Metric.ball 0 1 := by
    ext z
    simp [sq_lt_one_iff_abs_lt_one]
  rw [hY] at h
  refine isExactHamiltonianIsotopy_congr h (fun s z _ => by simp) fun s _ z hz => ?_
  have hz' : 1 - ‖z‖ ^ 2 ≠ 0 := (sub_pos.2 (hY.ge hz)).ne'
  have hd : deriv (fun r : ℝ => (1 - r)⁻¹) (‖z‖ ^ 2) = ((1 - ‖z‖ ^ 2) ^ 2)⁻¹ := by
    refine (((hasDerivAt_id (‖z‖ ^ 2)).const_sub 1).inv hz').deriv.trans ?_
    simp
  simp [hd]

/-- The flow of a function of compact support. -/
theorem isHamiltonianFlow_driven [FiniteDimensional ℂ E] {c h : ℝ → ℝ} (hc : ContDiff ℝ ∞ c)
    (hc0 : c 0 = 0) (hh : ContDiff ℝ ∞ h) (hs : HasCompactSupport h) :
    IsHamiltonianFlow (univ : Set E) (fun s y => deriv c s * h (‖y‖ ^ 2))
      fun s y => Complex.exp ((c s * (-2 * deriv h (‖y‖ ^ 2)) : ℝ) * Complex.I) • y := by
  refine ⟨by simpa using isExactHamiltonianIsotopy_driven (E := E) hc hc0 isOpen_univ hh.contDiffOn,
    ?_⟩
  have := FiniteDimensional.proper ℂ E
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨Metric.closedBall 0 (|R| + 1), subset_univ _, isCompact_closedBall _ _,
    fun s _ y _ hy => ?_⟩
  have hy' : |R| + 1 < ‖y‖ := by simpa using hy
  refine mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport fun hm => ?_)
  have h1 := hR hm
  rw [mem_closedBall_zero_iff, Real.norm_of_nonneg (sq_nonneg _)] at h1
  nlinarith [le_abs_self R, abs_nonneg R]

/-- A radial function of compact support turns the spheres about the origin with constant speed. -/
theorem isHamiltonianFlow_radial [FiniteDimensional ℂ E] {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hs : HasCompactSupport h) :
    IsHamiltonianFlow (univ : Set E) (fun _ y => h (‖y‖ ^ 2))
      fun s y => Complex.exp ((s * (-2 * deriv h (‖y‖ ^ 2)) : ℝ) * Complex.I) • y := by
  simpa using isHamiltonianFlow_driven (E := E) contDiff_id rfl hh hs

/-- On the plane a radial function turns the circles about the origin. -/
theorem isHamiltonianFlow_rotation (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    IsHamiltonianFlow (univ : Set ℂ) (fun _ y => h (‖y‖ ^ 2))
      fun s y => Complex.exp ((s * (-2 * deriv h (‖y‖ ^ 2)) : ℝ) * Complex.I) * y :=
  isHamiltonianFlow_radial hh hc

/-- The function at the time `s` counts, not that at the start: if it grows like `2 s`, then the
angles grow like `s²`. -/
theorem isHamiltonianFlow_accelerated (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h)
    (hc : HasCompactSupport h) :
    IsHamiltonianFlow (univ : Set ℂ) (fun s y => 2 * s * h (‖y‖ ^ 2))
      fun s y => Complex.exp ((s ^ 2 * (-2 * deriv h (‖y‖ ^ 2)) : ℝ) * Complex.I) * y := by
  simpa using isHamiltonianFlow_driven (E := ℂ) (contDiff_id.pow 2) (by simp) hh hc

/-- A function that does not depend on the time moves the points `a` times as fast after
multiplication by `a`. -/
theorem isHamiltonianFlow_slow {Y : Set E} {h : E → ℝ} {Φ : ℝ → E → E}
    (hΦ : IsHamiltonianFlow Y (fun _ => h) Φ) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    IsHamiltonianFlow Y (fun _ y => a * h y) fun s => Φ (a * s) := by
  have hm : MapsTo (fun s => a * s) (Icc (0 : ℝ) 1) (Icc 0 1) := fun s hs =>
    ⟨mul_nonneg ha.1 hs.1, mul_le_one₀ ha.2 hs.1 hs.2⟩
  have hh : DifferentiableOn ℝ h Y :=
    (hΦ.contDiffOn.comp (contDiff_prodMk_right (0 : ℝ)).contDiffOn fun z hz =>
      ⟨mem_univ _, hz⟩).differentiableOn (by simp)
  obtain ⟨K, hKY, hK, h0⟩ := hΦ.hasCompactlySupportedPath
  refine ⟨⟨hΦ.isSymplecticSubmanifold, contDiffOn_const.mul hΦ.contDiffOn, fun y hy => by
    rw [mul_zero, hΦ.map_zero y hy], fun s hs => hΦ.bijOn _ (hm hs), fun y hy s hs => ?_⟩,
    K, hKY, hK, fun s hs y hy hyK =>
      mul_eq_zero_of_right a (h0 s hs y hy hyK)⟩
  obtain ⟨V, hV, hd, hw⟩ := hΦ.exists_velocity y hy _ (hm hs)
  refine ⟨a • V, Submodule.smul_mem _ _ hV, hd.scomp s
    (by simpa using ((hasDerivAt_id s).const_mul a).hasDerivWithinAt) hm, fun w hw' => ?_⟩
  have hy' : Φ (a * s) y ∈ Y := (hΦ.bijOn _ (hm hs)).mapsTo hy
  rw [fderivWithin_of_mem_tangent ((hh _ hy').hasFDerivWithinAt.const_mul a) hy' hw']
  simp [← hw w hw', symplecticForm, ← Complex.coe_smul, inner_smul_left]

/-- Energy is conserved: a Hamiltonian that does not depend on the time is constant along its
flow. -/
theorem energy_eq {Y : Set E} {h : E → ℝ} {Φ : ℝ → E → E}
    (hΦ : IsExactHamiltonianIsotopy Y (fun _ => h) Φ) {y : E} (hy : y ∈ Y) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : h (Φ s y) = h y := by
  have hh : DifferentiableOn ℝ h Y :=
    (hΦ.contDiffOn.comp (contDiff_prodMk_right (0 : ℝ)).contDiffOn fun z hz =>
      ⟨mem_univ _, hz⟩).differentiableOn (by simp)
  have hd : ∀ r ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun r => h (Φ r y)) 0 (Icc 0 1) r := fun r hr => by
    obtain ⟨V, hV, hd, hw⟩ := hΦ.exists_velocity y hy r hr
    refine ((hh (Φ r y) ((hΦ.bijOn r hr).mapsTo hy)).hasFDerivWithinAt.comp_hasDerivWithinAt r hd
      fun t ht => (hΦ.bijOn t ht).mapsTo hy).congr_deriv ?_
    rw [← hw V hV, symplecticForm_self]
  have h1 := constant_of_derivWithin_zero (fun r hr => (hd r hr).differentiableWithinAt)
    (fun r hr => (hd r (Ico_subset_Icc_self hr)).derivWithin
      (uniqueDiffOn_Icc zero_lt_one r (Ico_subset_Icc_self hr))) s hs
  rw [h1, hΦ.map_zero y hy]

/-- The whole space turns about the origin along a quadratic function. -/
theorem isExactHamiltonianIsotopy_rotation [FiniteDimensional ℂ E] (θ : ℝ) :
    IsExactHamiltonianIsotopy (univ : Set E) (fun _ y => -θ / 2 * ‖y‖ ^ 2)
      fun s y => Complex.exp ((s * θ : ℝ) * Complex.I) • y := by
  have h := isExactHamiltonianIsotopy_driven (E := E) contDiff_id rfl isOpen_univ
    ((contDiff_const (c := -θ / 2)).mul contDiff_id).contDiffOn
  have hd : ∀ r : ℝ, deriv (fun x => -θ / 2 * x) r = -θ / 2 := fun r => by simp
  have hθ : -2 * (-θ / 2) = θ := by ring
  simpa only [deriv_id, id, one_mul, hd, hθ, mem_univ, ofPred_true] using h

/-- The translations move along the Hamiltonian vector field of `ω(v, ·)`. -/
theorem isExactHamiltonianIsotopy_translation [FiniteDimensional ℂ E] (v : E) :
    IsExactHamiltonianIsotopy (univ : Set E) (fun _ y => symplecticForm v y)
      fun s y => y + (s : ℂ) • v := by
  let k : E →L[ℝ] ℝ := Complex.imCLM.comp ((innerSL ℂ v).restrictScalars ℝ)
  refine ⟨isSymplecticSubmanifold_of_isOpen isOpen_univ, (k.contDiff.comp contDiff_snd).contDiffOn,
    fun y _ => by simp, fun s _ => ⟨mapsTo_univ _ _, (add_left_injective _).injOn,
      fun z _ => ⟨z - (s : ℂ) • v, mem_univ _, by simp⟩⟩, fun y _ s _ =>
    ⟨v, by simp [tangent_univ], ?_, fun w _ => by rw [fderivWithin_univ]; exact
      (congrArg (fun l => l w) k.fderiv).symm⟩⟩
  simpa using (((hasDerivAt_id s).ofReal_comp.smul_const v).const_add y).hasDerivWithinAt

/-- A one-parameter group of linear symplectic maps that preserve the submanifold is the flow of a
quadratic function. -/
theorem isExactHamiltonianIsotopy_linear {Y : Set E} (hY : IsSymplecticSubmanifold Y)
    {A : E →L[ℝ] E} (hA : ∀ v w, symplecticForm (A v) w = symplecticForm (A w) v)
    {u : ℝ → E → E} (h0 : ∀ y, u 0 y = y)
    (hu : ∀ y s, HasDerivAt (fun r => u r y) (A (u s y)) s) (huY : ∀ s, BijOn (u s) Y Y) :
    IsExactHamiltonianIsotopy Y (fun _ y => symplecticForm (A y) y / 2) u := by
  refine ⟨hY, ?_, fun y _ => h0 y, fun s _ => huY s, fun y hy s _ => ?_⟩
  · have h1 : ContDiff ℝ ∞ fun y : E => ⟪A y, y⟫_ℂ := A.contDiff.inner ℂ contDiff_id
    exact (((Complex.imCLM.contDiff.comp h1).div_const 2).comp contDiff_snd).contDiffOn
  · refine ⟨A (u s y), velocity_mem_tangent (c := fun r => u r y) (hu y s) fun r =>
      (huY r).mapsTo hy, (hu y s).hasDerivWithinAt, fun w hw => ?_⟩
    have h1 : HasFDerivAt (fun t => symplecticForm (A t) t) _ (u s y) :=
      Complex.imCLM.hasFDerivAt.comp (u s y) (A.hasFDerivAt.inner ℂ (hasFDerivAt_id (u s y)))
    have h2 := fderivWithin_of_mem_tangent (h1.mul_const (2 : ℝ)⁻¹).hasFDerivWithinAt
      ((huY s).mapsTo hy) hw
    simp only [← div_eq_mul_inv] at h2
    rw [h2]
    change symplecticForm (A (u s y)) w = (2 : ℝ)⁻¹ * (⟪A (u s y), w⟫_ℂ + ⟪A w, u s y⟫_ℂ).im
    rw [Complex.add_im]
    change _ = (2 : ℝ)⁻¹ * (symplecticForm (A (u s y)) w + symplecticForm (A w) (u s y))
    rw [hA w]
    ring

/-- The angular momentum. -/
theorem hasFDerivAt_momentum (p : EuclideanSpace ℂ (Fin 2)) :
    HasFDerivAt (fun p : EuclideanSpace ℂ (Fin 2) => symplecticForm (p 0) (p 1))
      (((p 0).re • Complex.imCLM.comp (coord 1) + (p 1).im • Complex.reCLM.comp (coord 0)) -
        ((p 0).im • Complex.reCLM.comp (coord 1) + (p 1).re • Complex.imCLM.comp (coord 0))) p := by
  have h : ∀ i (l : ℂ →L[ℝ] ℝ), HasFDerivAt (fun q => l (coord i q)) (l.comp (coord i)) p :=
    fun i l => (l.comp (coord i)).hasFDerivAt
  simp only [symplecticForm_plane]
  exact ((h 0 Complex.reCLM).mul (h 1 Complex.imCLM)).sub
    ((h 0 Complex.imCLM).mul (h 1 Complex.reCLM))

/-- The rotations of the conic by real angles are the flow of the angular momentum. -/
theorem isExactHamiltonianIsotopy_conicRotation (θ : ℝ) :
    IsExactHamiltonianIsotopy {p : EuclideanSpace ℂ (Fin 2) | p 0 ^ 2 + p 1 ^ 2 = 1}
      (fun _ p => θ * symplecticForm (p 0) (p 1)) fun s => rotation (s * θ) := by
  change IsExactHamiltonianIsotopy conic _ _
  have hb : ∀ s : ℝ, BijOn (rotation (s * θ)) conic conic := fun s =>
    BijOn.mk (mapsTo_rotation _) (fun p _ q _ h => by
      rw [← rotation_rotation_neg (-(s * θ)) p, ← rotation_rotation_neg (-(s * θ)) q, neg_neg, h])
      fun p hp => ⟨_, mapsTo_rotation _ hp, rotation_rotation_neg _ p⟩
  have h0 : ∀ p, rotation ((0 : ℝ) * θ) p = p := fun p => by
    ext i
    fin_cases i <;> simp [rotation]
  have hk : ContDiff ℝ ∞ fun p : EuclideanSpace ℂ (Fin 2) => θ * symplecticForm (p 0) (p 1) := by
    have h : ∀ i (l : ℂ →L[ℝ] ℝ), ContDiff ℝ ∞ fun q => l (coord i q) :=
      fun i l => (l.comp (coord i)).contDiff
    simp only [symplecticForm_plane]
    exact contDiff_const.mul (((h 0 Complex.reCLM).mul (h 1 Complex.imCLM)).sub
      ((h 0 Complex.imCLM).mul (h 1 Complex.reCLM)))
  refine ⟨isSymplecticSubmanifold_conic, (hk.comp contDiff_snd).contDiffOn, fun p _ => h0 p,
    fun s _ => hb s, fun p hp s _ => ⟨(θ : ℂ) • circleVelocity (rotation (s * θ) p), ?_, ?_, ?_⟩⟩
  · exact velocity_mem_tangent (Y := conic) (c := fun r : ℝ => rotation (r * θ) p)
      (hasDerivAt_rotation θ p s) fun r => mapsTo_rotation (r * θ) hp
  · exact (hasDerivAt_rotation θ p s).hasDerivWithinAt
  · intro w hw
    refine Eq.trans ?_ (fderivWithin_of_mem_tangent
      ((hasFDerivAt_momentum (rotation (s * θ) p)).const_mul θ).hasFDerivWithinAt
        (mapsTo_rotation _ hp) hw).symm
    generalize rotation (s * θ) p = q
    simp [symplecticForm, circleVelocity, PiLp.inner_apply, Fin.sum_univ_two, coord_apply]
    ring

/-- The imaginary part of the equation of the conic vanishes on it, so its flow is constant. -/
theorem isExactHamiltonianIsotopy_conic :
    IsExactHamiltonianIsotopy {p : EuclideanSpace ℂ (Fin 2) | p 0 ^ 2 + p 1 ^ 2 = 1}
      (fun _ p => (p 0 ^ 2 + p 1 ^ 2).im) fun _ p => p := by
  refine isExactHamiltonianIsotopy_congr (H := fun _ _ => 0) (Φ := fun _ p => p)
    ⟨isSymplecticSubmanifold_conic, contDiffOn_const, fun _ _ => rfl, fun _ _ => bijOn_id _,
      fun p _ s _ => ⟨0, zero_mem _, hasDerivWithinAt_const s _ p, fun w _ => by
        simp [symplecticForm]⟩⟩ (fun _ p hp => ?_) fun _ _ _ _ => rfl
  rw [show p 0 ^ 2 + p 1 ^ 2 = 1 from hp, Complex.one_im]

/-- On the whole space this is a symplectic structure, and an isotopy moves the points along the
Hamiltonian vector fields of the function. -/
theorem exists_symplecticForm [FiniteDimensional ℂ E] : ∃ σ : SymplecticForm 𝓘(ℝ, E) E,
    (∀ x v w : E, σ.toFun x ![v, w] = symplecticForm v w) ∧
      ∀ H Φ, IsExactHamiltonianIsotopy univ H Φ → ∀ y, ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun r => Φ r y) (σ.hamiltonianVectorField (H s) (Φ s y)) (Icc 0 1) s := by
  have h0 : ∀ v : E, (∀ w, symplecticForm v w = 0) → v = 0 := fun v hv => by
    simpa [symplecticForm_self_I] using hv (Complex.I • v)
  let σ : SymplecticForm 𝓘(ℝ, E) E := Canon.Models.SymplecticPlane.constForm
    (extDeriv (fun z => ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1) (liouvilleCLM E z))
      0)
    fun v hv => h0 v fun w => (extDeriv_liouvilleForm 0 v w).symm.trans (hv w)
  have hσ : ∀ x v w : E, σ.toFun x ![v, w] = symplecticForm v w := fun _ => extDeriv_liouvilleForm 0
  refine ⟨σ, hσ, fun H Φ hΦ y s hs => ?_⟩
  obtain ⟨V, -, hd, hw⟩ := hΦ.exists_velocity y (mem_univ y) s hs
  have hw' : ∀ w : E, symplecticForm V w =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (H s) (Φ s y) : E →L[ℝ] ℝ) w := fun w => by
    rw [mfderiv_eq_fderiv, ← fderivWithin_univ]
    exact hw w (by simp [tangent_univ])
  have hV : ∃ V, ∀ w, σ.toFun (Φ s y) ![V, w] = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (H s) (Φ s y) w :=
    ⟨V, fun w => (hσ _ V w).trans (hw' w)⟩
  have h1 : ∀ U : E, (∀ w, symplecticForm U w = symplecticForm V w) → U = V := fun U hU =>
    sub_eq_zero.1 (h0 _ fun w => by
      simpa [symplecticForm, inner_sub_left, sub_eq_zero] using hU w)
  rwa [SymplecticForm.hamiltonianVectorField, dif_pos hV, h1 hV.choose fun w =>
    (hσ _ _ w).symm.trans ((hV.choose_spec w).trans (hw' w).symm)]

/-- A flow starts at the identity. -/
theorem not_isExactHamiltonianIsotopy_start :
    ¬ IsExactHamiltonianIsotopy (univ : Set ℂ) (fun _ _ => 0) (fun _ y => y + 1) := fun h => by
  simpa using h.map_zero 0 (mem_univ _)

/-- The points of a half plane leave it along some translations and do not fill it after others. -/
theorem not_isExactHamiltonianIsotopy_halfPlane :
    ¬ IsExactHamiltonianIsotopy {z : ℂ | 0 < z.re} (fun _ y => symplecticForm 1 y)
      (fun s y => y + s) := fun h => by
  obtain ⟨z, hz, h1⟩ := (h.bijOn 1 (right_mem_Icc.2 zero_le_one)).surjOn
    (show (1 / 2 : ℂ) ∈ {z : ℂ | 0 < z.re} by norm_num)
  have h2 := congrArg Complex.re h1
  norm_num at h2
  linarith [show 0 < z.re from hz]

/-- The function is smooth: `x |x|` has a continuous derivative, which shears the plane, but no
second one. -/
theorem not_isExactHamiltonianIsotopy_shear :
    ¬ IsExactHamiltonianIsotopy (univ : Set ℂ) (fun _ z => z.re * |z.re|)
      (fun s z => z - (2 * s * |z.re| : ℝ) * Complex.I) := fun h => by
  have h0 := h.contDiffOn
  rw [univ_prod_univ, contDiffOn_univ] at h0
  have h1 : ContDiff ℝ ∞ fun x : ℝ => x * |x| :=
    h0.comp (contDiff_const.prodMk Complex.ofRealCLM.contDiff : ContDiff ℝ ∞ fun x : ℝ =>
      ((0 : ℝ), (x : ℂ)))
  have h2 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x * |x|) (2 * |x|) x :=
    hasDerivAt_of_hasDerivAt_of_ne' (x := 0) (fun x hx => by
      refine ((hasDerivAt_id x).mul (hasDerivAt_abs hx)).congr_deriv ?_
      simp [two_mul]) (by fun_prop) (by fun_prop)
  have h3 := (contDiff_infty_iff_deriv.1 h1).2.differentiable (by simp) 0
  rw [funext fun x => (h2 x).deriv] at h3
  exact not_differentiableAt_abs_zero (by simpa using h3.const_mul (1 / 2))

/-- The function is smooth in the time, too: translations that stop for a moment with a kink of the
speed are no Hamiltonian isotopy. -/
theorem not_isExactHamiltonianIsotopy_kink :
    ¬ IsExactHamiltonianIsotopy (univ : Set ℂ) (fun s y => 2 * |s - 1 / 2| * symplecticForm 1 y)
      (fun s y => y + ((s - 1 / 2) * |s - 1 / 2| + 1 / 4 : ℝ)) := fun h => by
  have h0 := h.contDiffOn
  rw [univ_prod_univ, contDiffOn_univ] at h0
  have h1 : ContDiff ℝ ∞ fun s : ℝ => 2 * |s + 1 / 2 - 1 / 2| * symplecticForm 1 Complex.I :=
    h0.comp ((contDiff_id.add contDiff_const).prodMk contDiff_const :
      ContDiff ℝ ∞ fun s : ℝ => (s + 1 / 2, Complex.I))
  have h2 := h1.differentiable (by simp) 0
  simp only [add_sub_cancel_right, symplecticForm_one_I, mul_one] at h2
  exact not_differentiableAt_abs_zero (by simpa using h2.const_mul (1 / 2))

/-- On the real line, where the form vanishes, every motion would be a flow of zero. -/
theorem not_isExactHamiltonianIsotopy_realLine :
    ¬ IsExactHamiltonianIsotopy (range ((↑) : ℝ → ℂ)) (fun _ _ => 0) (fun s y => y + s) := fun h =>
  not_isSymplecticSubmanifold_realLine h.isSymplecticSubmanifold

/-- The function of the translations does not have compact support. -/
theorem not_isHamiltonianFlow_translation :
    ¬ IsHamiltonianFlow (univ : Set ℂ) (fun _ y => symplecticForm 1 y) (fun s y => y + s) := by
  intro h
  obtain ⟨K, -, hK, h0⟩ := h.hasCompactlySupportedPath
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  have hr : 0 < |R| + 1 := by positivity
  have h1 := h0 0 ⟨le_rfl, zero_le_one⟩ (((|R| + 1 : ℝ) : ℂ) * Complex.I) (mem_univ _) fun hm => by
    have h2 := hR hm
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.le] at h2
    linarith [le_abs_self R]
  simp only [symplecticForm_plane] at h1
  simp at h1
  linarith

end Flows

section Isotopy

/-- The isotopy is one of subsets of `Y`: outside it nothing is related. -/
theorem not_areHamiltonianIsotopic_outside :
    ¬ AreHamiltonianIsotopic (Metric.ball (0 : ℂ) 1) {2} {2} := fun h => by
  simpa using h.1 (mem_singleton 2)

/-- Both subsets lie in `Y`: a point outside is related to none inside, whatever a flow does off
`Y`. -/
theorem not_areHamiltonianIsotopic_inside :
    ¬ AreHamiltonianIsotopic (Metric.ball (0 : ℂ) 1) {2} {0} := fun h => by
  simpa using h.1 (mem_singleton 2)

/-- A Hamiltonian with compact support can move a point: `h(‖y‖²)` rotates the circle of
radius one by `-2 h'(1)`. -/
theorem areHamiltonianIsotopic_move :
    AreHamiltonianIsotopic (univ : Set ℂ) {1} {-1} := by
  let b : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hd : deriv (fun r => Real.pi / 2 * r * b r) 1 = Real.pi / 2 := by
    have he : (fun r => Real.pi / 2 * r * b r) =ᶠ[nhds (1 : ℝ)] fun r => Real.pi / 2 * r := by
      filter_upwards [b.eventuallyEq_one] with r hr
      simp [show b r = 1 from hr]
    rw [he.deriv_eq]; simp
  refine ⟨subset_univ _, _, _, isHamiltonianFlow_radial (h := fun r => Real.pi / 2 * r * b r)
    ((contDiff_const.mul contDiff_id).mul b.contDiff) b.hasCompactSupport.mul_left, ?_⟩
  rw [image_singleton, norm_one, one_pow, hd]
  norm_num
  ring_nf
  simp [Complex.exp_neg, Complex.exp_pi_mul_I]

theorem not_areHamiltonianIsotopic_pair :
    ¬ AreHamiltonianIsotopic (univ : Set ℂ) {0} {0, 1} := by
  rintro ⟨-, H, Φ, -, h⟩
  rw [image_singleton] at h
  have h0 : (0 : ℂ) ∈ ({Φ 1 0} : Set ℂ) := h ▸ Or.inl rfl
  have h1 : (1 : ℂ) ∈ ({Φ 1 0} : Set ℂ) := h ▸ Or.inr rfl
  exact zero_ne_one (h0.trans h1.symm)

/-- A flow with compactly supported Hamiltonian fixes the points far from the support: for a
cutoff `ψ` that vanishes on a ball around it, `ψ` is constant along every trajectory. -/
theorem exists_fixed_far {H : ℝ → ℂ → ℝ} {Φ : ℝ → ℂ → ℂ}
    (hΦ : IsHamiltonianFlow (univ : Set ℂ) H Φ) :
    ∃ R : ℝ, ∀ y, R < ‖Φ 1 y‖ → Φ 1 y = y := by
  obtain ⟨K, -, hK, hH⟩ := hΦ.hasCompactlySupportedPath
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  refine ⟨|R| + 1, fun y hy => ?_⟩
  have hnot : ∀ z : ℂ, R < ‖z‖ → z ∉ K := fun z hz hm => not_le.2 hz (by simpa using hR hm)
  have hV : ∀ s ∈ Icc (0 : ℝ) 1, ∃ V, HasDerivWithinAt (fun r => Φ r y) V (Icc 0 1) s ∧
      (R < ‖Φ s y‖ → V = 0) := fun s hs => by
    obtain ⟨V, -, hd, hw⟩ := hΦ.exists_velocity y (mem_univ _) s hs
    refine ⟨V, hd, fun hz => ?_⟩
    have he : H s =ᶠ[nhds (Φ s y)] fun _ => 0 :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hz)
        fun z hz' => hH s hs z (mem_univ _) (hnot z hz')
    have h0 := hw (Complex.I • V) (by simp [tangent_univ])
    rw [fderivWithin_univ, he.fderiv_eq, fderiv_fun_const, symplecticForm_self_I] at h0
    simpa using h0
  let ψ : ℂ → ℝ := fun z => Real.smoothTransition (‖z‖ ^ 2 - R ^ 2)
  have hψ : ContDiff ℝ ∞ ψ :=
    Real.smoothTransition.contDiff.comp ((contDiff_norm_sq ℂ).sub contDiff_const)
  have hconst : ∀ s ∈ Icc (0 : ℝ) 1, ψ (Φ s y) = ψ (Φ 0 y) := by
    have hd : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun r => ψ (Φ r y)) 0 (Icc 0 1) s := fun s hs => by
      obtain ⟨V, hVd, hV0⟩ := hV s hs
      have hc := ((hψ.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivWithinAt
        s hVd)
      refine hc.congr_deriv ?_
      rcases lt_or_ge R ‖Φ s y‖ with hlt | hle
      · simp [hV0 hlt]
      · have h0 : ψ (Φ s y) = 0 :=
          Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg (Φ s y)])
        rw [IsLocalMin.fderiv_eq_zero (Filter.Eventually.of_forall fun z => by
          rw [h0]; exact Real.smoothTransition.nonneg _)]
        rfl
    intro s hs
    exact constant_of_derivWithin_zero (fun r hr => (hd r hr).differentiableWithinAt)
      (fun r hr => (hd r (Ico_subset_Icc_self hr)).derivWithin
        (uniqueDiffOn_Icc zero_lt_one r (Ico_subset_Icc_self hr))) s hs
  have h1 : ψ (Φ 1 y) = 1 := Real.smoothTransition.one_of_one_le (by
    nlinarith [abs_nonneg R, sq_abs R, mul_self_nonneg R])
  have hfar : ∀ s ∈ Icc (0 : ℝ) 1, R < ‖Φ s y‖ := fun s hs => by
    by_contra hle
    have h0 : ψ (Φ s y) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg (Φ s y), not_lt.1 hle])
    rw [hconst s hs, ← hconst 1 ⟨zero_le_one, le_rfl⟩, h1] at h0
    exact one_ne_zero h0
  have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun r => Φ r y) 0 (Icc 0 1) s := fun s hs => by
    obtain ⟨V, hVd, hV0⟩ := hV s hs
    rwa [hV0 (hfar s hs)] at hVd
  rw [constant_of_derivWithin_zero (fun r hr => (hd r hr).differentiableWithinAt)
    (fun r hr => (hd r (Ico_subset_Icc_self hr)).derivWithin
      (uniqueDiffOn_Icc zero_lt_one r (Ico_subset_Icc_self hr))) 1 ⟨zero_le_one, le_rfl⟩]
  exact hΦ.map_zero y (mem_univ _)

/-- Compact support is needed: the translation by `i` moves the real line to a parallel one, to
which it is not Hamiltonian isotopic. -/
theorem not_areHamiltonianIsotopic_parallel :
    ¬ AreHamiltonianIsotopic (univ : Set ℂ) (range ((↑) : ℝ → ℂ))
      (range fun x : ℝ => (x : ℂ) + Complex.I) := by
  rintro ⟨-, H, Φ, hΦ, hL⟩
  obtain ⟨R, hR⟩ := exists_fixed_far hΦ
  obtain ⟨l, ⟨a, rfl⟩, hl⟩ : ((|R| + 1 : ℝ) : ℂ) + Complex.I ∈ Φ 1 '' range ((↑) : ℝ → ℂ) :=
    hL ▸ mem_range_self _
  have hfix := hR a (by
    rw [hl]
    refine lt_of_lt_of_le ?_ (Complex.abs_re_le_norm _)
    simp [abs_of_pos (show (0 : ℝ) < |R| + 1 by positivity)]
    linarith [le_abs_self R])
  simpa [hl] using congrArg Complex.im hfix

end Isotopy

section Symplectomorphisms

variable {Y : Set E} {f g : E → E}

theorem isExactSymplectomorphism_id (hY : IsSymplecticSubmanifold Y) :
    IsExactSymplectomorphism Y id := by
  have h : ∀ y ∈ Y, ∀ v ∈ tangent Y y, fderivWithin ℝ id Y y v = v := fun y hy v hv =>
    fderivWithin_of_mem_tangent (hasFDerivWithinAt_id y Y) hy hv
  refine ⟨hY, contDiffOn_id, ⟨id, ⟨fun _ _ => rfl, fun _ _ => rfl⟩, contDiffOn_id⟩,
    fun y hy v hv w hw => by rw [h y hy v hv, h y hy w hw], ⟨fun _ => 0, contDiffOn_const,
      fun y hy v hv => ?_⟩, bijOn_id Y⟩
  rw [h y hy v hv, fderivWithin_of_mem_tangent (hasFDerivWithinAt_const (0 : ℝ) y Y) hy hv]
  simp

/-- Exact symplectomorphisms are closed under composition. -/
theorem isExactSymplectomorphism_comp (hg : IsExactSymplectomorphism Y g)
    (hf : IsExactSymplectomorphism Y f) : IsExactSymplectomorphism Y (g ∘ f) :=
  hg.comp hf

/-- The inverse of an exact symplectomorphism is one. -/
theorem exists_inverse_isExactSymplectomorphism (hf : IsExactSymplectomorphism Y f) :
    ∃ g, InvOn g f Y Y ∧ IsExactSymplectomorphism Y g :=
  hf.exists_symm.imp fun _ h => h.symm

/-- Exact symplectomorphisms carry compact exact Lagrangians to compact exact Lagrangians. -/
theorem isCompactExactLagrangian_image {L : Set E} (hf : IsExactSymplectomorphism Y f)
    (h : IsCompactExactLagrangian Y L) : IsCompactExactLagrangian Y (f '' L) := by
  have := h.isSymplecticSubmanifold.finiteDimensional
  obtain ⟨D, hD⟩ := h.isSymplecticSubmanifold.exists_isSubmanifold
  obtain ⟨d, hL, hd⟩ := h.exists_isSubmanifold
  obtain ⟨g, hg, hgs⟩ := hf.exists_inverse
  obtain ⟨k, hk, hkf⟩ := hf.exists_primitive
  obtain ⟨l, hl, hlL⟩ := h.exists_primitive
  have hm := hf.bijOn.mapsTo
  have hgm : MapsTo g Y Y := fun z hz => by
    obtain ⟨y, hy, rfl⟩ := hf.bijOn.surjOn hz
    rwa [hg.1 hy]
  obtain ⟨F, hF, hFf⟩ := exists_contDiff_eqOn hD h.isCompact h.subset hf.contDiffOn
  have hT : ∀ y, tangent L y ≤ tangent Y y := fun y =>
    Submodule.span_mono (tangentConeAt_mono h.subset)
  have hFd : ∀ y ∈ L, ∀ v ∈ tangent L y, fderiv ℝ F y v = fderivWithin ℝ f Y y v :=
    fun y hy v hv => eq_of_mem_tangent (hF.differentiable (by simp) y).hasFDerivAt.hasFDerivWithinAt
      ((hf.contDiffOn.differentiableOn (by simp) y (h.subset hy)).hasFDerivWithinAt.mono h.subset)
      hFf.eventuallyEq_nhdsWithin hy hv
  obtain ⟨hFL, hFT⟩ := FurtherTheory.SymplecticKhovanov.isSubmanifold_image h.isCompact hL hF
    (fun y hy y' hy' he => hf.bijOn.injOn (h.subset hy) (h.subset hy')
      ((hFf hy).symm.trans (he.trans (hFf hy')))) fun y hy v hv h0 =>
    h.isSymplecticSubmanifold.nondegenerate y (h.subset hy) v (hT y hv) fun w hw => by
      rw [← hf.symplecticForm_map y (h.subset hy) v (hT y hv) w hw, ← hFd y hy v hv, h0]
      simp [symplecticForm]
  obtain ⟨p, hp, hpf⟩ := exists_contDiff_eqOn hD (h.isCompact.image_of_continuousOn
    (hf.contDiffOn.continuousOn.mono h.subset)) ((image_mono h.subset).trans hm.image_subset)
    ((hl.contDiffOn.add hk).comp hgs hgm)
  rw [← hFf.image_eq]
  refine ⟨h.isSymplecticSubmanifold, ?_, h.isCompact.image hF.continuous, ⟨d, hFL, ?_⟩, ?_, p, hp,
    ?_⟩
  · rw [hFf.image_eq]
    exact (image_mono h.subset).trans hm.image_subset
  · rintro _ ⟨y, hy, rfl⟩
    rw [hFf hy, finrank_tangent hD (hm (h.subset hy)), ← finrank_tangent hD (h.subset hy), hd y hy]
  · rintro _ ⟨y, hy, rfl⟩ v hv w hw
    rw [hFT y hy] at hv hw
    obtain ⟨v, hv, rfl⟩ := hv
    obtain ⟨w, hw, rfl⟩ := hw
    simp only [ContinuousLinearMap.coe_coe]
    rw [hFd y hy v hv, hFd y hy w hw, hf.symplecticForm_map y (h.subset hy) v (hT y hv) w (hT y hw)]
    exact h.symplecticForm_eq_zero y hy v hv w hw
  · rintro _ ⟨y, hy, rfl⟩ v hv
    rw [hFT y hy] at hv
    obtain ⟨v, hv, rfl⟩ := hv
    have h1 : EqOn (p ∘ F) (l + k) L := fun z hz => by
      have h2 := hpf (mem_image_of_mem f hz)
      simpa [hFf hz, hg.1 (h.subset hz)] using h2
    have h2 := eq_of_mem_tangent ((hp.differentiable (by simp) (F y)).hasFDerivAt.comp y
      (hF.differentiable (by simp) y).hasFDerivAt).hasFDerivWithinAt
      ((hl.differentiable (by simp) y).hasFDerivAt.hasFDerivWithinAt.add
        ((hk.differentiableOn (by simp) y (h.subset hy)).hasFDerivWithinAt.mono h.subset))
      h1.eventuallyEq_nhdsWithin hy hv
    have h3 := hkf y (h.subset hy) v (hT y hv)
    simp only [ContinuousLinearMap.coe_coe]
    simp only [ContinuousLinearMap.comp_apply, add_apply, hlL y hy v hv, ← h3] at h2
    rw [h2, hFf hy, hFd y hy v hv]
    ring

theorem isExactSymplectomorphism_translation [FiniteDimensional ℂ E] (v : E) :
    IsExactSymplectomorphism (univ : Set E) (fun y => y + v) := by
  refine ⟨isSymplecticSubmanifold_of_isOpen isOpen_univ,
    (contDiff_id.add contDiff_const).contDiffOn, ⟨fun y => y - v, ⟨fun y _ => by simp,
      fun y _ => by simp⟩, (contDiff_id.sub contDiff_const).contDiffOn⟩, ?_, ?_,
    mapsTo_univ _ _, (add_left_injective v).injOn, fun z _ => ⟨z - v, mem_univ _, by simp⟩⟩
  · intro y _ a _ b _; simp [fderivWithin_univ]
  · let k : E →L[ℝ] ℝ := (1 / 2 : ℝ) • Complex.imCLM.comp ((innerSL ℂ v).restrictScalars ℝ)
    refine ⟨k, k.contDiff.contDiffOn, fun y _ w _ => ?_⟩
    rw [fderivWithin_univ, fderivWithin_univ, k.fderiv]
    simp [k, liouvilleForm, symplecticForm, inner_add_left]; ring

/-- A unitary map that preserves a symplectic submanifold is an exact symplectomorphism of it. -/
theorem isExactSymplectomorphism_unitary (hY : IsSymplecticSubmanifold Y) (u : E ≃ₗᵢ[ℂ] E)
    (hu : u '' Y = Y) : IsExactSymplectomorphism Y u := by
  let U (u : E ≃ₗᵢ[ℂ] E) : E →L[ℝ] E :=
    u.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  have hd : ∀ y ∈ Y, ∀ v ∈ tangent Y y, fderivWithin ℝ u Y y v = u v := fun y hy v hv =>
    fderivWithin_of_mem_tangent (U u).hasFDerivAt.hasFDerivWithinAt hy hv
  have h : ∀ v w, symplecticForm (u v) (u w) = symplecticForm v w := fun v w =>
    congrArg Complex.im (u.inner_map_map v w)
  refine ⟨hY, (U u).contDiff.contDiffOn, ⟨u.symm, ⟨fun y _ => u.symm_apply_apply y,
    fun y _ => u.apply_symm_apply y⟩, (U u.symm).contDiff.contDiffOn⟩, fun y hy v hv w hw => by
      rw [hd y hy v hv, hd y hy w hw, h], ⟨fun _ => 0, contDiffOn_const, fun y hy v hv => by
        simp [hd y hy v hv, liouvilleForm, h]⟩, fun y hy => hu.subset (mem_image_of_mem u hy),
    u.injective.injOn, hu.superset⟩

/-- Only the values on the submanifold matter. -/
theorem isExactSymplectomorphism_congr (hf : IsExactSymplectomorphism Y f) (h : EqOn g f Y) :
    IsExactSymplectomorphism Y g :=
  hf.congr h.symm

/-- On the line `w = 0` of `ℂ²` the map `(z, w) ↦ (-z, 2 w)` preserves the form, but not on the
whole space. -/
theorem isExactSymplectomorphism_line :
    IsExactSymplectomorphism {p : EuclideanSpace ℂ (Fin 2) | p 1 = 0}
      fun p => !₂[-p 0, 2 * p 1] := by
  have hY : IsSymplecticSubmanifold {p : EuclideanSpace ℂ (Fin 2) | p 1 = 0} := by
    simpa using (isSymplecticSubmanifold_conjGraph_iff 0).2 (by norm_num)
  refine isExactSymplectomorphism_congr (isExactSymplectomorphism_unitary hY
    (LinearIsometryEquiv.neg ℂ) (Subset.antisymm ?_ fun p hp => ⟨-p, ?_, ?_⟩)) fun p hp => ?_
  · rintro _ ⟨p, hp, rfl⟩
    simpa using hp
  · simpa using hp
  · simp
  · have h1 : p 1 = 0 := hp
    ext i
    fin_cases i <;> simp [h1]

theorem not_isExactSymplectomorphism_conj :
    ¬ IsExactSymplectomorphism (univ : Set ℂ) (starRingEnd ℂ) := by
  intro h
  have hd : fderivWithin ℝ (starRingEnd ℂ) univ 0 = (Complex.conjCLE : ℂ →L[ℝ] ℂ) := by
    rw [fderivWithin_univ]
    exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.fderiv
  have h' := h.symplecticForm_map 0 (mem_univ _) 1 (by simp [tangent_univ]) Complex.I
    (by simp [tangent_univ])
  rw [hd] at h'
  norm_num [symplecticForm] at h'

/-- Doubling multiplies the form by four. -/
theorem not_isExactSymplectomorphism_scale :
    ¬ IsExactSymplectomorphism (univ : Set ℂ) (fun y => (2 : ℂ) * y) := by
  intro h
  have hd : fderivWithin ℝ (fun y : ℂ => (2 : ℂ) * y) univ 0 =
      ((ContinuousLinearMap.mul ℝ ℂ) 2) := by
    rw [fderivWithin_univ]
    exact ((ContinuousLinearMap.mul ℝ ℂ) 2).hasFDerivAt.fderiv
  have h' := h.symplecticForm_map 0 (mem_univ _) 1 (by simp [tangent_univ]) Complex.I
    (by simp [tangent_univ])
  rw [hd] at h'
  norm_num [symplecticForm] at h'

/-- Symplectomorphisms are smooth: the shear by `x |x|` keeps areas and has a continuous derivative,
but no second one. -/
theorem not_isExactSymplectomorphism_shear :
    ¬ IsExactSymplectomorphism (univ : Set ℂ) fun z => z + (z.re * |z.re| : ℝ) * Complex.I :=
  fun h => by
  have h0 : ContDiff ℝ ∞ fun x : ℝ => x * |x| := by
    simpa [Function.comp_def] using Complex.imCLM.contDiff.comp
      ((contDiffOn_univ.1 h.contDiffOn).comp Complex.ofRealCLM.contDiff)
  have h1 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x * |x|) (2 * |x|) x :=
    hasDerivAt_of_hasDerivAt_of_ne' (x := 0) (fun x hx => by
      refine ((hasDerivAt_id x).mul (hasDerivAt_abs hx)).congr_deriv ?_
      simp [two_mul]) (by fun_prop) (by fun_prop)
  have h2 := (contDiff_infty_iff_deriv.1 h0).2.differentiable (by simp) 0
  rw [funext fun x => (h1 x).deriv] at h2
  exact not_differentiableAt_abs_zero (by simpa using h2.const_mul (1 / 2))

/-- A translation of a half plane into itself is not onto. -/
theorem not_isExactSymplectomorphism_halfPlane :
    ¬ IsExactSymplectomorphism {z : ℂ | 0 < z.re} (fun z => z + 1) := fun h => by
  obtain ⟨z, hz, h1⟩ := h.bijOn.surjOn (show (1 / 2 : ℂ) ∈ {z : ℂ | 0 < z.re} by norm_num)
  have h2 := congrArg Complex.re h1
  norm_num at h2
  linarith [show 0 < z.re from hz]

/-- On the real line, where the form vanishes, every diffeomorphism would preserve it. -/
theorem not_isExactSymplectomorphism_realLine :
    ¬ IsExactSymplectomorphism (range ((↑) : ℝ → ℂ)) (fun y => (2 : ℂ) * y) := fun h =>
  not_isSymplecticSubmanifold_realLine h.isSymplecticSubmanifold

/-- The annulus `1 < |z|² < 3` is turned inside out by a map that keeps areas and takes `|z|²` to
`4 - |z|²`.  It preserves the form, but it changes the areas that the circles about the origin
enclose: it is not exact. -/
theorem not_isExactSymplectomorphism_annulus :
    ¬ IsExactSymplectomorphism {z : ℂ | 1 < ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 < 3}
      (fun z => √((4 - ‖z‖ ^ 2) / ‖z‖ ^ 2) * starRingEnd ℂ z) := by
  set Y := {z : ℂ | 1 < ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 < 3}
  set f : ℂ → ℂ := fun z => √((4 - ‖z‖ ^ 2) / ‖z‖ ^ 2) * starRingEnd ℂ z
  intro h
  obtain ⟨k, hk, hkf⟩ := h.exists_primitive
  let c : ℝ → ℂ := fun a => (√2 : ℝ) * Complex.exp (a * Complex.I)
  have hn : ∀ a, ‖c a‖ ^ 2 = 2 := fun a => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, mul_one,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.sq_sqrt zero_le_two]
  have hcY : ∀ a, c a ∈ Y := fun a => by
    show 1 < ‖c a‖ ^ 2 ∧ ‖c a‖ ^ 2 < 3
    rw [hn]; norm_num
  have hfc : ∀ a, f (c a) = (√2 : ℝ) * Complex.exp ((-a : ℝ) * Complex.I) := fun a => by
    simp only [f, hn]
    norm_num [c, ← Complex.exp_conj]
  have key : ∀ t : ℝ, HasDerivAt (fun a => k (c a)) (-2) t := fun t => by
    have hct : HasDerivAt c (Complex.I * c t) t := hasDerivAt_circle √2 t
    have hmem : Complex.I * c t ∈ tangent Y (c t) := velocity_mem_tangent hct hcY
    have hfd : fderivWithin ℝ f Y (c t) (Complex.I * c t) = -(Complex.I * f (c t)) := by
      have h1 := ((h.contDiffOn.differentiableOn (by simp)) (c t)
        (hcY t)).hasFDerivWithinAt.comp_hasDerivAt t hct (Filter.Eventually.of_forall hcY)
      have h2 : HasDerivAt (fun a : ℝ => (√2 : ℝ) * Complex.exp ((-a : ℝ) * Complex.I))
          (-(Complex.I * f (c t))) t := by
        rw [hfc]
        exact ((hasDerivAt_circle √2 (-t)).scomp t (hasDerivAt_neg t)).congr_deriv (by simp)
      exact h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall hfc))
    have h1 := ((hk.differentiableOn (by simp)) (c t) (hcY t)).hasFDerivWithinAt.comp_hasDerivAt
      t hct (Filter.Eventually.of_forall hcY)
    refine h1.congr_deriv ?_
    rw [← hkf _ (hcY t) _ hmem, hfd]
    have e1 := symplecticForm_self_I (f (c t))
    have e2 := symplecticForm_self_I (c t)
    have hf : ‖f (c t)‖ ^ 2 = 2 := by
      rw [hfc, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, mul_one,
        Real.norm_of_nonneg (Real.sqrt_nonneg 2), Real.sq_sqrt zero_le_two]
    have hneg : symplecticForm (f (c t)) (-(Complex.I * f (c t))) =
        -symplecticForm (f (c t)) (Complex.I • f (c t)) := by simp [symplecticForm]
    rw [smul_eq_mul] at e2
    rw [liouvilleForm, liouvilleForm, hneg, e1, e2, hf, hn]
    norm_num
  have hd : ∀ a : ℝ, HasDerivAt (fun a : ℝ => k (c a) + 2 * a) 0 a := fun a =>
    ((key a).add ((hasDerivAt_id a).const_mul (2 : ℝ))).congr_deriv (by norm_num)
  have h0 := is_const_of_deriv_eq_zero (fun a => (hd a).differentiableAt) (fun a => (hd a).deriv)
    (2 * Real.pi) 0
  have hc2 : c (2 * Real.pi) = c 0 := by
    simp [c]
  rw [hc2] at h0
  linarith [Real.pi_pos]

end Symplectomorphisms

section Library

/-- The whole space is the regular fibre of the map to a point. -/
theorem isRegularFibre_univ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    SeidelSmith.IsRegularFibre (fun _ : E => (0 : Fin 0 → ℂ)) univ :=
  ⟨contDiff_const, differentiable_const _, fun _ _ _ => ⟨0, Subsingleton.elim _ _⟩,
    fun _ => by simp⟩

/-- The conic is a regular fibre. -/
theorem isRegularFibre_conic :
    SeidelSmith.IsRegularFibre (fun p : EuclideanSpace ℂ (Fin 2) => p 0 ^ 2 + p 1 ^ 2 - 1)
      conic := by
  have hd : ∀ p : EuclideanSpace ℂ (Fin 2),
      HasFDerivAt (fun p : EuclideanSpace ℂ (Fin 2) => p 0 ^ 2 + p 1 ^ 2 - 1)
        ((2 * p 0) • (EuclideanSpace.proj 0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ) +
          (2 * p 1) • (EuclideanSpace.proj 1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ)) p := fun p => by
    have h : ∀ i, HasFDerivAt (fun q : EuclideanSpace ℂ (Fin 2) => q i)
      (EuclideanSpace.proj i : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ) p := fun i =>
        (EuclideanSpace.proj i : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).hasFDerivAt
    refine ((((h 0).pow 2).add ((h 1).pow 2)).sub_const 1).congr_fderiv ?_
    ext q
    simp
  refine ⟨?_, fun p => (hd p).differentiableAt, fun p hp z =>
    ⟨!₂[z * p 0 / 2, z * p 1 / 2], ?_⟩, fun p => by simp [conic, sub_eq_zero]⟩
  · exact (((coord 0).contDiff.pow 2).add ((coord 1).contDiff.pow 2)).sub contDiff_const
  · rw [(hd p).fderiv]
    have hp' : p 0 ^ 2 + p 1 ^ 2 = 1 := hp
    simp
    linear_combination z * hp'

/-- Hamiltonian isotopy is an equivalence relation of subsets. -/
theorem areHamiltonianIsotopic_equivalence {Y : Set E} (hY : IsSymplecticSubmanifold Y) :
    Equivalence fun L L' : {L : Set E // L ⊆ Y} => AreHamiltonianIsotopic Y L L' :=
  ⟨fun L => .refl hY L.2, fun h => h.symm, fun h h' => h.trans h'⟩

/-- Hamiltonian isotopy is an equivalence relation of the exact symplectomorphisms of a symplectic
submanifold. -/
theorem areHamiltonianIsotopicMaps_equivalence {Y : Set E} :
    Equivalence fun f f' : {f : E → E // IsExactSymplectomorphism Y f} =>
      AreHamiltonianIsotopicMaps Y f f' :=
  ⟨fun f => .refl f.2, fun h => h.symm, fun h h' => h.trans h'⟩

/-- Only the values on the submanifold matter. -/
theorem areHamiltonianIsotopicMaps_of_eqOn {Y : Set E} {f f' : E → E}
    (hf : IsExactSymplectomorphism Y f) (h : EqOn f f' Y) : AreHamiltonianIsotopicMaps Y f f' :=
  (AreHamiltonianIsotopicMaps.refl hf).congr (fun _ _ => rfl) h

/-- Isotopic maps carry a compact subset to isotopic ones. -/
theorem areHamiltonianIsotopic_image {Y L : Set E} {f f' : E → E}
    (h : AreHamiltonianIsotopicMaps Y f f') (hL : IsCompact L) (hLY : L ⊆ Y) :
    AreHamiltonianIsotopic Y (f '' L) (f' '' L) :=
  h.image hL hLY

section RegularFibres

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] {G : E → W}
  {Y : Set E} (hG : SeidelSmith.IsRegularFibre G Y) {H : ℝ → E → ℝ} {Φ Φ' : ℝ → E → E}
include hG

/-- Regular fibres are symplectic. -/
theorem isSymplecticSubmanifold_regularFibre : IsSymplecticSubmanifold Y :=
  hG.isSymplecticSubmanifold

/-- A time dependent function of compact support has a flow. -/
theorem exists_isHamiltonianFlow (hH : ContDiffOn ℝ ∞ (Function.uncurry H) (univ ×ˢ Y))
    (hc : HasCompactlySupportedPath Y H) : ∃ Φ, IsHamiltonianFlow Y H Φ := by
  obtain ⟨K, hKY, hK, h0⟩ := id hc
  obtain ⟨F, hF, hFH⟩ := hG.exists_extension hH
  obtain ⟨Φ, -, hΦ⟩ := hG.exists_family_isHamiltonianFlow (P := ℝ) (H := fun _ s y => F (s, y))
    (hF.comp contDiff_snd) hK hKY fun _ s hs y hy hyK => (hFH s y hy).trans (h0 s hs y hy hyK)
  exact ⟨Φ 0, (hΦ 0).toIsExactHamiltonianIsotopy.congr hH fun s _ y hy => (hFH s y hy).symm, hc⟩

/-- A function has only one flow. -/
theorem eqOn_of_isExactHamiltonianIsotopy (hΦ : IsExactHamiltonianIsotopy Y H Φ)
    (hΦ' : IsExactHamiltonianIsotopy Y H Φ') {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    EqOn (Φ s) (Φ' s) Y := fun y hy => by
  obtain ⟨K, hK, hΦ, hKH⟩ := hG.exists_contDiff_hamiltonian hΦ
  replace hΦ' := hΦ'.congr hK.contDiffOn fun r _ => hKH r
  exact hG.eqOn_of_isSolution hK (contDiff_const (c := 1))
    (fun r hr => ⟨(hΦ.bijOn r hr).mapsTo hy, by
      simpa using hG.hasDerivWithinAt_flow hK hΦ hy hr⟩)
    (fun r hr => ⟨(hΦ'.bijOn r hr).mapsTo hy, by
      simpa using hG.hasDerivWithinAt_flow hK hΦ' hy hr⟩)
    ((hΦ.map_zero y hy).trans (hΦ'.map_zero y hy).symm) hs

/-- A flow of compact support fixes all points outside a compact subset. -/
theorem exists_isCompact_fixed (hΦ : IsHamiltonianFlow Y H Φ) :
    ∃ K ⊆ Y, IsCompact K ∧ ∀ y ∈ Y, y ∉ K → Φ 1 y = y := by
  obtain ⟨K, hKY, hK, h0⟩ := hΦ.hasCompactlySupportedPath
  obtain ⟨F, hF, hΦ', hFH⟩ := hG.exists_contDiff_hamiltonian hΦ.toIsExactHamiltonianIsotopy
  refine ⟨K, hKY, hK, fun y hy hyK => hG.eqOn_of_isSolution hF (contDiff_const (c := 1))
    (g := fun _ => y) (fun s hs => ⟨(hΦ.bijOn s hs).mapsTo hy, ?_⟩) (fun s hs => ⟨hy, ?_⟩)
    (hΦ.map_zero y hy) (right_mem_Icc.2 zero_le_one)⟩
  · simpa using hG.hasDerivWithinAt_flow hF hΦ' hy hs
  · have h1 : F s =ᶠ[𝓝[Y] y] fun _ => (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds hyK)] with z hz hzK
      exact (hFH s hz).trans (h0 s hs z hz hzK)
    have h2 : SeidelSmith.hamiltonianField G y (fderiv ℝ (F s) y) = 0 := by
      rw [SeidelSmith.hamiltonianField_congr (ℓ' := 0) fun w hw => ?_, map_zero]
      simpa using hG.fderiv_apply_congr (F := F s) (F' := fun _ => (0 : ℝ))
        ((hF.comp (contDiff_prodMk_right s)).differentiable (by simp) y) (differentiableAt_const _)
        h1 hy hw
    simpa [h2] using hasDerivWithinAt_const s (Icc (0 : ℝ) 1) y

/-- Hamiltonian flows consist of exact symplectomorphisms. -/
theorem isExactSymplectomorphism_flow (hΦ : IsExactHamiltonianIsotopy Y H Φ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : IsExactSymplectomorphism Y (Φ s) :=
  hG.isExactSymplectomorphism_flow hΦ hs

/-- Exact symplectomorphisms that differ by a Hamiltonian flow of the submanifold are isotopic, also
if its function does not have compact support. -/
theorem areHamiltonianIsotopicMaps_of_flow {f f' : E → E} (hf : IsExactSymplectomorphism Y f)
    (hΦ : IsExactHamiltonianIsotopy Y H Φ) (h1 : ∀ y ∈ Y, Φ 1 (f y) = f' y) :
    AreHamiltonianIsotopicMaps Y f f' :=
  hG.areHamiltonianIsotopicMaps_of_flow hf hΦ h1

/-- Isotopy is compatible with composition, so the classes of exact symplectomorphisms form a
group. -/
theorem areHamiltonianIsotopicMaps_comp {f f' g g' : E → E}
    (hf : AreHamiltonianIsotopicMaps Y f f') (hg : AreHamiltonianIsotopicMaps Y g g') :
    AreHamiltonianIsotopicMaps Y (g ∘ f) (g' ∘ f') :=
  hG.areHamiltonianIsotopicMaps_comp hf hg

/-- An isotopy of compact support changes an exact symplectomorphism on a compact subset only. -/
theorem exists_isCompact_eq {f f' : E → E} (hf : IsExactSymplectomorphism Y f)
    (hΦ : IsHamiltonianFlow Y H Φ) (h1 : ∀ y ∈ Y, Φ 1 (f y) = f' y) :
    ∃ K ⊆ Y, IsCompact K ∧ ∀ y ∈ Y, y ∉ K → f y = f' y := by
  obtain ⟨K, hKY, hK, hΦK⟩ := exists_isCompact_fixed hG hΦ
  obtain ⟨g, hgY, hinv, hg⟩ := hf.exists_mapsTo_inverse
  refine ⟨g '' K, (hgY.mono_left hKY).image_subset,
    hK.image_of_continuousOn (hg.continuousOn.mono hKY), fun y hy hyK => ?_⟩
  rw [← h1 y hy, hΦK _ (hf.bijOn.mapsTo hy) fun h2 => hyK ⟨_, h2, hinv.1 hy⟩]

end RegularFibres

section Maps

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- A rotation of the whole space, performed after an exact symplectomorphism; it moves points
arbitrarily far from the origin. -/
theorem areHamiltonianIsotopicMaps_rotation {f : E → E} (hf : IsExactSymplectomorphism univ f)
    (θ : ℝ) : AreHamiltonianIsotopicMaps univ f fun y => Complex.exp (θ * Complex.I) • f y :=
  areHamiltonianIsotopicMaps_of_flow isRegularFibre_univ hf (isExactHamiltonianIsotopy_rotation θ)
    fun _ _ => by simp

/-- The half turn of the plane is isotopic to the identity, though it fixes no point but the
origin. -/
theorem areHamiltonianIsotopicMaps_neg :
    AreHamiltonianIsotopicMaps (univ : Set ℂ) id fun y => -y := by
  simpa [Complex.exp_pi_mul_I] using areHamiltonianIsotopicMaps_rotation
    (isExactSymplectomorphism_id (isSymplecticSubmanifold_of_isOpen (E := ℂ) isOpen_univ)) Real.pi

/-- A translation, performed after an exact symplectomorphism. -/
theorem areHamiltonianIsotopicMaps_translation {f : E → E} (hf : IsExactSymplectomorphism univ f)
    (v : E) : AreHamiltonianIsotopicMaps univ f fun y => f y + v :=
  areHamiltonianIsotopicMaps_of_flow isRegularFibre_univ hf
    (isExactHamiltonianIsotopy_translation v) fun _ _ => by simp

/-- No isotopy of compact support ends at a translation of the plane. -/
theorem exists_flow_ne_translation {H : ℝ → ℂ → ℝ} {Φ : ℝ → ℂ → ℂ}
    (hΦ : IsHamiltonianFlow (univ : Set ℂ) H Φ) : ∃ z, Φ 1 z ≠ z + 1 := by
  by_contra! h
  obtain ⟨K, -, hK, h1⟩ := exists_isCompact_fixed isRegularFibre_univ hΦ
  obtain ⟨z, hz⟩ := (ne_univ_iff_exists_notMem K).1 hK.ne_univ
  simpa using (h z).symm.trans (h1 z (mem_univ z) hz)

/-- The conic turns by real angles along a Hamiltonian isotopy. -/
theorem areHamiltonianIsotopicMaps_conicRotation (θ : ℝ) :
    AreHamiltonianIsotopicMaps {p : EuclideanSpace ℂ (Fin 2) | p 0 ^ 2 + p 1 ^ 2 = 1} id
      (rotation θ) :=
  areHamiltonianIsotopicMaps_of_flow isRegularFibre_conic
    (isExactSymplectomorphism_id isSymplecticSubmanifold_conic)
    (isExactHamiltonianIsotopy_conicRotation θ) fun _ _ => by simp

/-- **Isotopies of the whole fibre:** on the manifolds of the source, the fibres of the slice over
distinct points, two exact symplectomorphisms are isotopic exactly if they differ by one isotopy of
the whole fibre, the flow of a function with any support, and exactly if a path of exact
symplectomorphisms leads from one to the other that is given by isotopies of compact support on the
compact subsets. -/
theorem areHamiltonianIsotopicMaps_fibre_tfae {n : ℕ} (hn : 1 ≤ n) {μ : Fin (2 * n) → ℂ}
    (hμ : Function.Injective μ) {f f' : SymplecticKhovanov.Slice n → SymplecticKhovanov.Slice n}
    (hf : IsExactSymplectomorphism (SymplecticKhovanov.fibre n μ) f)
    (hf' : IsExactSymplectomorphism (SymplecticKhovanov.fibre n μ) f') :
    List.TFAE [AreHamiltonianIsotopicMaps (SymplecticKhovanov.fibre n μ) f f',
      ∃ (H : ℝ → SymplecticKhovanov.Slice n → ℝ) (Φ : ℝ → _ → SymplecticKhovanov.Slice n),
        IsExactHamiltonianIsotopy (SymplecticKhovanov.fibre n μ) H Φ ∧
          ∀ y ∈ SymplecticKhovanov.fibre n μ, Φ 1 (f y) = f' y,
      ∃ Ψ : ℝ → SymplecticKhovanov.Slice n → SymplecticKhovanov.Slice n,
        EqOn (Ψ 0) f (SymplecticKhovanov.fibre n μ) ∧
        EqOn (Ψ 1) f' (SymplecticKhovanov.fibre n μ) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, IsExactSymplectomorphism (SymplecticKhovanov.fibre n μ) (Ψ s)) ∧
        ∀ K ⊆ SymplecticKhovanov.fibre n μ, IsCompact K →
          ∃ (H : ℝ → SymplecticKhovanov.Slice n → ℝ) (Φ : ℝ → _ → SymplecticKhovanov.Slice n),
            IsHamiltonianFlow (SymplecticKhovanov.fibre n μ) H Φ ∧
              ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, Φ s (f y) = Ψ s y] := by
  have hT := SeidelSmith.Transport.isTameFamily_fibreEquation hn
  have hG := hT.isRegularFibre hμ
  rw [← SeidelSmith.Transport.level_fibreEquation hn μ] at hf hf' ⊢
  tfae_have 2 → 3 := fun ⟨H, Φ, hΦ, h1⟩ => by
    refine ⟨fun s => Φ s ∘ f, fun y hy => hΦ.map_zero _ (hf.bijOn.mapsTo hy), h1,
      fun s hs => (hG.isExactSymplectomorphism_flow hΦ hs).comp hf, fun K hKY hK => ?_⟩
    obtain ⟨H', Φ', hΦ', h2⟩ := hG.exists_compact_flow hΦ
      (hK.image_of_continuousOn (hf.contDiffOn.continuousOn.mono hKY))
      ((image_mono hKY).trans hf.bijOn.mapsTo.image_subset)
    exact ⟨H', Φ', hΦ', fun s hs y hy => h2 _ (mem_image_of_mem f hy) s hs⟩
  tfae_have 3 → 1 := fun ⟨Ψ, _, h1, _, hK⟩ => ⟨hf, hf', fun K hKY hKc => by
    obtain ⟨H, Φ, hΦ, h2⟩ := hK K hKY hKc
    exact ⟨H, Φ, hΦ, fun y hy => (h2 1 (right_mem_Icc.2 zero_le_one) y hy).trans (h1 (hKY hy))⟩⟩
  tfae_have 1 → 2 := fun h => ((hT.areHamiltonianIsotopicMaps_iff hμ).1 h).2
  tfae_finish

/-- Two points do not move along isotopies. -/
theorem eq_of_isExactHamiltonianIsotopy_pair {H : ℝ → ℂ → ℝ} {Φ : ℝ → ℂ → ℂ}
    (hΦ : IsExactHamiltonianIsotopy ({1, -1} : Set ℂ) H Φ) {y : ℂ} (hy : y ∈ ({1, -1} : Set ℂ)) :
    Φ 1 y = y := by
  have h := isPreconnected_Icc.constant_of_mapsTo (f := fun s => Φ s y)
    (toFinite ({1, -1} : Set ℂ)).isDiscrete (fun s hs => by
      obtain ⟨V, -, hV, -⟩ := hΦ.exists_velocity y hy s hs
      exact hV.continuousWithinAt) (fun s hs => (hΦ.bijOn s hs).mapsTo hy)
    (right_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one)
  exact h.trans (hΦ.map_zero y hy)

/-- The exchange of two points of the plane is an exact symplectomorphism of the pair. -/
theorem isExactSymplectomorphism_exchange :
    IsExactSymplectomorphism ({1, -1} : Set ℂ) fun z => -z := by
  have hG : SeidelSmith.IsRegularFibre (fun z : ℂ => z ^ 2 - 1) {1, -1} := by
    have hd : ∀ z : ℂ, HasDerivAt (fun z : ℂ => z ^ 2 - 1) (2 * z) z := fun z => by
      simpa using ((hasDerivAt_id z).pow 2).sub_const 1
    refine ⟨(contDiff_id.pow 2).sub contDiff_const, fun z => (hd z).differentiableAt,
      fun z hz w => ⟨w / (2 * z), ?_⟩, fun z => by simp [sub_eq_zero]⟩
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz
    rw [(hd z).hasFDerivAt.fderiv]
    simp [hz0]
  refine isExactSymplectomorphism_unitary hG.isSymplecticSubmanifold (LinearIsometryEquiv.neg ℂ) ?_
  simp [image_pair, pair_comm]

/-- The exchange is isotopic to itself. -/
theorem areHamiltonianIsotopicMaps_exchange :
    AreHamiltonianIsotopicMaps ({1, -1} : Set ℂ) (fun z => -z) fun z => -z :=
  .refl isExactSymplectomorphism_exchange

/-- It is not isotopic to the identity, although a half turn of the plane exchanges the points: the
isotopy is one of the submanifold. -/
theorem not_areHamiltonianIsotopicMaps_exchange :
    IsExactSymplectomorphism ({1, -1} : Set ℂ) (fun z => -z) ∧
      ¬ AreHamiltonianIsotopicMaps ({1, -1} : Set ℂ) id fun z => -z := by
  refine ⟨isExactSymplectomorphism_exchange, fun h => ?_⟩
  obtain ⟨H, Φ, hΦ, h⟩ := h.2.2 _ subset_rfl (toFinite _).isCompact
  have h1 := (eq_of_isExactHamiltonianIsotopy_pair hΦ.toIsExactHamiltonianIsotopy
    (mem_insert 1 _)).symm.trans (h 1 (mem_insert 1 _))
  norm_num at h1

/-- Doubling is no symplectomorphism, so it is isotopic to no map, not even to itself. -/
theorem not_areHamiltonianIsotopicMaps_double (f : ℂ → ℂ) :
    ¬ AreHamiltonianIsotopicMaps univ (fun y => (2 : ℂ) * y) f ∧
      ¬ AreHamiltonianIsotopicMaps univ f fun y => (2 : ℂ) * y :=
  ⟨fun h => not_isExactSymplectomorphism_scale h.1,
    fun h => not_isExactSymplectomorphism_scale h.2.1⟩

/-- On every compact subset of a half plane a translation into the half plane is a Hamiltonian
isotopy, but it is isotopic to no map, as it is not onto. -/
theorem not_areHamiltonianIsotopicMaps_shift (f : ℂ → ℂ) :
    ¬ AreHamiltonianIsotopicMaps {z : ℂ | 0 < z.re} f (fun z => z + 1) ∧
      ¬ AreHamiltonianIsotopicMaps {z : ℂ | 0 < z.re} (fun z => z + 1) f := by
  have h : ¬ IsExactSymplectomorphism {z : ℂ | 0 < z.re} fun z => z + 1 := fun h => by
    obtain ⟨z, hz, h1⟩ := h.bijOn.surjOn (show (1 / 2 : ℂ) ∈ {z : ℂ | 0 < z.re} by norm_num)
    have h2 := congrArg Complex.re h1
    have hz' : 0 < z.re := hz
    norm_num at h2
    linarith
  exact ⟨fun h' => h h'.2.1, fun h' => h h'.1⟩

/-- A continuous function whose exponential is one is constant. -/
theorem eq_of_exp_eq_one {f : ℝ → ℂ} (hf : Continuous f) (h : ∀ t, Complex.exp (f t) = 1)
    (a b : ℝ) : f a = f b := by
  choose n hn using fun t => Complex.exp_eq_one_iff.1 (h t)
  have hc : Continuous n := by
    refine Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2 ?_
    refine ((Complex.continuous_im.comp hf).div_const (2 * Real.pi)).congr fun t => ?_
    simp [hn, Real.pi_ne_zero]
  rw [hn, hn, PreconnectedSpace.constant inferInstance hc]

/-- The winding number of a loop of nonzero numbers does not change along a homotopy. -/
theorem winding_eq {F : ℝ × ℝ → ℂ} (hF : Continuous F) (h0 : ∀ p, F p ≠ 0)
    (hper : ∀ s, F (s, 2 * Real.pi) = F (s, 0)) {m n : ℤ}
    (hm : ∀ t : ℝ, F (0, t) = Complex.exp (m * t * Complex.I))
    (hn : ∀ t : ℝ, F (1, t) = Complex.exp (n * t * Complex.I)) : m = n := by
  have : ContractibleSpace (univ : Set (ℝ × ℝ)) := convex_univ.contractibleSpace univ_nonempty
  obtain ⟨L, hL, hLF⟩ := Complex.exists_continuousOn_eqOn_exp_comp (X := ℝ × ℝ) (U := univ)
    (inferInstanceAs (SimplyConnectedSpace (univ : Set (ℝ × ℝ)))) isOpen_univ hF.continuousOn
    (by simpa using h0)
  replace hL := continuousOn_univ.1 hL
  replace hLF : ∀ p, Complex.exp (L p) = F p := fun p => hLF (mem_univ p)
  have key : ∀ (s : ℝ) (k : ℤ), (∀ t : ℝ, F (s, t) = Complex.exp (k * t * Complex.I)) →
      L (s, 2 * Real.pi) - L (s, 0) = k * (2 * Real.pi) * Complex.I := fun s k hk => by
    have h := eq_of_exp_eq_one (f := fun t => L (s, t) - k * t * Complex.I) (by fun_prop)
      (fun t => by rw [Complex.exp_sub, hLF, hk, div_self (Complex.exp_ne_zero _)]) (2 * Real.pi) 0
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, sub_zero] at h
    rw [← h]
    push_cast
    ring
  have h := eq_of_exp_eq_one (f := fun s => L (s, 2 * Real.pi) - L (s, 0)) (by fun_prop)
    (fun s => by rw [Complex.exp_sub, hLF, hLF, hper, div_self (h0 _)]) 0 1
  simp only [key 0 m hm, key 1 n hn] at h
  have h1 := congrArg Complex.im h
  simp [Real.pi_ne_zero] at h1
  exact h1

/-- **Not all exact symplectomorphisms are isotopic:** the reflection `(p₀, p₁) ↦ (p₀, -p₁)` of the
conic turns its real circle around, so it is not isotopic to the identity. -/
theorem not_areHamiltonianIsotopicMaps_reflection :
    IsExactSymplectomorphism {p : EuclideanSpace ℂ (Fin 2) | p 0 ^ 2 + p 1 ^ 2 = 1}
        (fun p => !₂[p 0, -p 1]) ∧
      ¬ AreHamiltonianIsotopicMaps {p : EuclideanSpace ℂ (Fin 2) | p 0 ^ 2 + p 1 ^ 2 = 1} id
        fun p => !₂[p 0, -p 1] := by
  refine ⟨?_, fun h => ?_⟩
  · let u : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 2) :=
      LinearIsometryEquiv.piLpCongrRight 2 ![.refl ℂ ℂ, .neg ℂ]
    have hu : ∀ p, u p = !₂[p 0, -p 1] := fun p => by
      ext i
      fin_cases i <;> simp [u]
    refine isExactSymplectomorphism_congr (isExactSymplectomorphism_unitary
      isSymplecticSubmanifold_conic u (Subset.antisymm ?_ fun p hp => ⟨u p, ?_, ?_⟩))
      fun p _ => (hu p).symm
    · rintro _ ⟨p, hp, rfl⟩
      simpa [hu] using hp
    · simpa [hu] using hp
    · ext i
      fin_cases i <;> simp [hu]
  · have hL := isCompactExactLagrangian_realCircle
    obtain ⟨H, Φ, hΦ, h1⟩ := h.2.2 realCircle hL.subset hL.isCompact
    replace hΦ := hΦ.toIsExactHamiltonianIsotopy
    let c : ℝ → EuclideanSpace ℂ (Fin 2) := fun t => !₂[Complex.cos t, Complex.sin t]
    have hcL : ∀ t, c t ∈ realCircle := fun t =>
      ⟨by simp [c, conic], by simp [c, ← Complex.ofReal_cos], by simp [c, ← Complex.ofReal_sin]⟩
    let q : ℝ × ℝ → EuclideanSpace ℂ (Fin 2) := fun p =>
      Φ (projIcc 0 1 zero_le_one p.1) (c p.2)
    have hq : ∀ p, q p ∈ conic := fun p =>
      (hΦ.bijOn _ (projIcc 0 1 zero_le_one p.1).2).mapsTo (hcL p.2).1
    have hc : Continuous c := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i
      exacts [Complex.continuous_cos.comp Complex.continuous_ofReal,
        Complex.continuous_sin.comp Complex.continuous_ofReal])
    have hΦc := (isRegularFibre_conic.contDiffOn_flow hΦ).continuousOn
    have hqc : Continuous q := hΦc.comp_continuous ((continuous_subtype_val.comp
      ((continuous_projIcc (h := zero_le_one)).comp continuous_fst)).prodMk
        (hc.comp continuous_snd)) fun p => ⟨(projIcc 0 1 zero_le_one p.1).2, (hcL p.2).1⟩
    have h3 := winding_eq (F := fun p => q p 0 + Complex.I * q p 1) (by fun_prop)
      (fun p h => ?_) (fun s => ?_) (m := 1) (n := -1) (fun t => ?_) fun t => ?_
    · omega
    · have h3 : q p 0 ^ 2 + q p 1 ^ 2 = 1 := hq p
      refine zero_ne_one (α := ℂ) ?_
      linear_combination (q p 0 - Complex.I * q p 1) * -h + h3 - q p 1 ^ 2 * Complex.I_sq
    · simp [q, c]
    · simp [q, c, hΦ.map_zero _ (hcL t).1, Complex.exp_mul_I, mul_comm Complex.I]
    · have h3 : Φ 1 (c t) = !₂[c t 0, -c t 1] := h1 _ (hcL t)
      simp only [q, projIcc_right, h3]
      rw [Int.cast_neg, Int.cast_one, neg_one_mul, Complex.exp_mul_I, Complex.cos_neg,
        Complex.sin_neg, mul_comm Complex.I]
      simp [c]

end Maps

section Slice

open SymplecticKhovanov FurtherProofs.SeidelSmith Polynomial

variable {n : ℕ}

/-- Conjugation of the blocks of the slice by the diagonal matrix with the entries `1` and
`exp (i θ)`. -/
def turn (θ : ℝ) (y : Slice n) : Slice n :=
  ⟨WithLp.toLp 2 fun p => Complex.exp (((p.2.2 : ℕ) - (p.2.1 : ℕ) : ℂ) * θ * Complex.I) * y.1 p,
    fun i hi => by simpa using y.2 i hi⟩

theorem turn_apply (θ : ℝ) (y : Slice n) (p : Fin n × Fin 2 × Fin 2) : (turn θ y).1 p =
    Complex.exp (((p.2.2 : ℕ) - (p.2.1 : ℕ) : ℂ) * θ * Complex.I) * y.1 p := rfl

/-- The turns preserve the fibres. -/
theorem bijOn_turn (θ : ℝ) (μ : Fin (2 * n) → ℂ) : BijOn (turn θ) (fibre n μ) (fibre n μ) := by
  have hm : ∀ θ : ℝ, MapsTo (turn θ) (fibre n μ) (fibre n μ) := fun θ y hy => by
    have ht : ∀ a b, tail (turn θ y) a b = C (Complex.exp
        (((b : ℕ) - (a : ℕ) : ℂ) * θ * Complex.I)) * tail y a b := fun a b => by
      simp [tail, turn_apply, Finset.mul_sum, C_mul_monomial]
    have he := congrArg (C (R := ℂ)) (Complex.exp_add (θ * Complex.I) (-(θ * Complex.I)))
    refine Eq.trans ?_ hy
    rw [charpoly_sliceMatrix, charpoly_sliceMatrix, Matrix.det_fin_two, Matrix.det_fin_two]
    simp [blockPolynomial, ht] at he ⊢
    linear_combination -tail y 0 1 * tail y 1 0 * he
  have hinv : ∀ (θ : ℝ) (y : Slice n), turn (-θ) (turn θ y) = y := fun θ y => by
    ext p
    rw [turn_apply, turn_apply, ← mul_assoc, ← Complex.exp_add]
    simp
  exact InvOn.bijOn (f' := turn (-θ)) ⟨fun y _ => hinv θ y, fun y _ => by
    simpa using hinv (-θ) y⟩ (hm θ) (hm (-θ))

/-- The turns are a Hamiltonian isotopy of the fibres over distinct points. -/
theorem isExactHamiltonianIsotopy_turn (hn : 1 ≤ n) {μ : Fin (2 * n) → ℂ}
    (hμ : Function.Injective μ) (θ : ℝ) :
    ∃ H, IsExactHamiltonianIsotopy (fibre n μ) H fun s => turn (s * θ) := by
  let A : Slice n →L[ℂ] Slice n := LinearMap.toContinuousLinearMap
    { toFun := fun y => ⟨WithLp.toLp 2 fun p =>
        ((p.2.2 : ℕ) - (p.2.1 : ℕ) : ℂ) * Complex.I * y.1 p, fun i hi => by simp⟩
      map_add' := fun y z => by ext p; simp [mul_add]
      map_smul' := fun c y => by ext p; simp; ring }
  have hA : ∀ y p, (A y).1 p = ((p.2.2 : ℕ) - (p.2.1 : ℕ) : ℂ) * Complex.I * y.1 p :=
    fun _ _ => rfl
  have hA3 : ∀ y, A (A (A y)) = -A y := fun y => by
    ext ⟨i, a, b⟩
    simp only [hA, Submodule.coe_neg, PiLp.neg_apply]
    fin_cases a <;> fin_cases b <;> simp [← mul_assoc]
  have ht : ∀ (t : ℝ) y, turn t y = y + Real.sin t • A y + (1 - Real.cos t) • A (A y) :=
    fun t y => by
      have h1 : ∀ (r : ℝ) (z : Slice n) p, (r • z).1 p = r * z.1 p := fun r z p => by simp
      have h2 : Complex.exp (-(t * Complex.I)) = Complex.cos t - Complex.sin t * Complex.I := by
        rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, neg_mul,
          sub_eq_add_neg]
      ext ⟨i, a, b⟩
      simp only [turn_apply, Submodule.coe_add, PiLp.add_apply, h1, hA]
      fin_cases a <;> fin_cases b <;> simp [Complex.exp_mul_I, h2]
      · linear_combination (Complex.cos t - 1) * y.1 (i, 0, 1) * Complex.I_sq
      · linear_combination (Complex.cos t - 1) * y.1 (i, 1, 0) * Complex.I_sq
  have hY : IsSymplecticSubmanifold (fibre n μ) := by
    rw [← SeidelSmith.Transport.level_fibreEquation hn μ]
    exact ((SeidelSmith.Transport.isTameFamily_fibreEquation hn).isRegularFibre
      hμ).isSymplecticSubmanifold
  refine ⟨_, isExactHamiltonianIsotopy_linear hY (A := θ • A.restrictScalars ℝ) (fun v w => ?_)
    (fun y => by simp [ht]) (fun y s => ?_) fun s => bijOn_turn _ μ⟩
  · have h1 : ⟪A v, w⟫_ℂ = -⟪v, A w⟫_ℂ := by
      simp only [Submodule.coe_inner, PiLp.inner_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hA, hA]
      simp
      ring
    have h2 : ∀ v w, symplecticForm ((θ • A.restrictScalars ℝ) v) w = θ * (⟪A v, w⟫_ℂ).im :=
      fun v w => (congrArg Complex.im (inner_smul_left (A v) w (θ : ℂ))).trans (by
        rw [Complex.conj_ofReal, Complex.im_ofReal_mul])
    rw [h2, h2, h1, Complex.neg_im, ← inner_conj_symm v, Complex.conj_im, neg_neg]
  · simp only [ht]
    have h1 := (Real.hasDerivAt_sin (s * θ)).comp s ((hasDerivAt_id s).mul_const θ)
    have h2 := (Real.hasDerivAt_cos (s * θ)).comp s ((hasDerivAt_id s).mul_const θ)
    refine (((h1.smul_const (A y)).const_add y).add
      ((h2.const_sub 1).smul_const (A (A y)))).congr_deriv ?_
    change _ = θ • A (y + Real.sin (s * θ) • A y + (1 - Real.cos (s * θ)) • A (A y))
    rw [map_add, map_add, ← Complex.coe_smul (Real.sin _), ← Complex.coe_smul (1 - _), map_smul,
      map_smul, hA3, Complex.coe_smul, Complex.coe_smul]
    module

/-- On the manifolds of the source the turns are isotopic to the identity. -/
theorem areHamiltonianIsotopicMaps_turn (hn : 1 ≤ n) {μ : Fin (2 * n) → ℂ}
    (hμ : Function.Injective μ) (θ : ℝ) : AreHamiltonianIsotopicMaps (fibre n μ) id (turn θ) := by
  have hG := (SeidelSmith.Transport.isTameFamily_fibreEquation hn).isRegularFibre hμ
  rw [SeidelSmith.Transport.level_fibreEquation hn μ] at hG
  obtain ⟨H, hH⟩ := isExactHamiltonianIsotopy_turn hn hμ θ
  exact areHamiltonianIsotopicMaps_of_flow hG (isExactSymplectomorphism_id
    hH.isSymplecticSubmanifold) hH fun _ _ => by simp

/-- The half turn moves points of every fibre that are arbitrarily far from the origin. -/
theorem exists_turn_ne (hn : 1 ≤ n) (μ : Fin (2 * n) → ℂ) (R : ℝ) :
    ∃ y ∈ fibre n μ, R < ‖y‖ ∧ turn Real.pi y ≠ y := by
  let f : Fin (2 * n) → ℂ := fun k => μ k - (∑ j, μ j) / (2 * n)
  let P : Finset (Fin (2 * n)) → ℂ[X] := fun s => ∏ k ∈ s, (X - C (f k))
  have hf : ∑ k, f k = 0 := by
    have : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    simp [f]
    field_simp
    simp
  obtain ⟨s, -, hs⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin (2 * n)))) (n := n) (by simp; omega)
  have hs' : sᶜ.card = n := by rw [Finset.card_compl, hs, Fintype.card_fin]; omega
  have hd : ∀ s : Finset (Fin (2 * n)), s.card = n → (X ^ n - P s).degree < (n : WithBot ℕ) :=
    fun s hs => by
      have h1 := monic_prod_X_sub_C f s
      have h2 : (P s).degree = n := by
        rw [degree_eq_natDegree h1.ne_zero, natDegree_finsetProd_X_sub_C_eq_card, hs]
      have h3 := degree_sub_lt_left ((degree_X_pow n).trans h2.symm) (monic_X_pow n).ne_zero
        ((monic_X_pow n).trans h1.symm)
      rwa [degree_X_pow] at h3
  have hc : ∀ s : Finset (Fin (2 * n)), s.card = n →
      (X ^ n - P s).coeff (n - 1) = ∑ k ∈ s, f k := fun s hs => by
    have h1 := prod_X_sub_C_coeff_card_pred s f (by omega)
    rw [hs] at h1
    rw [coeff_sub, coeff_X_pow, if_neg (by omega), zero_sub, h1, neg_neg]
  -- the characteristic polynomial of an upper triangular matrix of blocks
  obtain ⟨y, hy⟩ := exists_tail_eq (n := n)
    (T := !![X ^ n - P s, C ((|R| + 1 : ℝ) : ℂ); 0, X ^ n - P sᶜ]) (fun a b => by
      fin_cases a <;> fin_cases b
      · exact hd s hs
      · exact degree_C_le.trans_lt (by exact_mod_cast hn)
      · simp
      · exact hd _ hs') (by
        simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          hc s hs, hc _ hs']
        exact (Finset.sum_add_sum_compl s f).trans hf)
  have h1 : y.1 (⟨n - 1, by omega⟩, 0, 1) = ((|R| + 1 : ℝ) : ℂ) := by
    rw [← coeff_tail y 0 1 ⟨n - 1, by omega⟩, hy]
    simp
  refine ⟨y, ?_, ?_, fun h => ?_⟩
  · change (sliceMatrix y).charpoly = P Finset.univ
    rw [charpoly_sliceMatrix, Matrix.det_fin_two]
    simp [blockPolynomial, hy]
    exact Finset.prod_mul_prod_compl s _
  · have h2 := PiLp.norm_apply_le y.1 (⟨n - 1, by omega⟩, 0, 1)
    rw [h1, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h2
    exact ((le_abs_self R).trans_lt (lt_add_one _)).trans_le h2
  · have h2 := congrArg (fun z : Slice n => z.1 (⟨n - 1, by omega⟩, 0, 1)) h
    simp only [turn_apply, h1] at h2
    refine Complex.ofReal_ne_zero.2 (by positivity : |R| + 1 ≠ 0) (self_eq_neg.1 (h2.symm.trans ?_))
    simp [Complex.exp_pi_mul_I]

/-- **The isotopy depends on the compact subset:** a monodromy that is followed by the half turn of
the fibre is a monodromy of the same path.  The two are isotopic, but no isotopy of compact support
leads from one to the other on the whole fibre. -/
theorem exists_isMonodromy_turn (hn : 1 ≤ n) {γ : ℝ → Fin (2 * n) → ℂ}
    (hγ : Function.Injective (γ 0)) {f : Slice n → Slice n}
    (hf : IsMonodromy (fun s => fibre n (γ s)) f) :
    ∃ f', IsMonodromy (fun s => fibre n (γ s)) f' ∧
      AreHamiltonianIsotopicMaps (fibre n (γ 0)) f f' ∧
        ∀ H Φ, IsHamiltonianFlow (fibre n (γ 0)) H Φ → ∃ y ∈ fibre n (γ 0), Φ 1 (f y) ≠ f' y := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hG := (SeidelSmith.Transport.isTameFamily_fibreEquation hn).isRegularFibre hγ
  rw [SeidelSmith.Transport.level_fibreEquation hn (γ 0)] at hG
  obtain ⟨H, hH⟩ := isExactHamiltonianIsotopy_turn hn hγ Real.pi
  have hπ : ∀ y : Slice n, turn (1 * Real.pi) y = turn Real.pi y := fun y => by rw [one_mul]
  refine ⟨fun y => turn (1 * Real.pi) (f y), ⟨hf.1,
    (hG.isExactSymplectomorphism_flow hH h1).comp hf.2.1, fun R => ?_⟩,
    areHamiltonianIsotopicMaps_of_flow hG hf.2.1 hH fun _ _ => rfl, fun H' Φ hΦ => ?_⟩
  · obtain ⟨c, σ, U, H', Ψ, hc, hU, hΨ, hUΨ⟩ := hf.2.2 R
    have hK : IsCompact (fibre n (γ 0) ∩ Metric.closedBall 0 R) :=
      (isCompact_closedBall _ _).inter_left hG.isClosed
    obtain ⟨H₁, Θ, hΘ, hΘ1⟩ := hG.exists_compact_flow hH (hK.image_of_continuousOn
      (hf.2.1.contDiffOn.continuousOn.mono inter_subset_left))
      ((image_mono inter_subset_left).trans hf.2.1.bijOn.mapsTo.image_subset)
    obtain ⟨H₂, Φ, hΦ, hΦ1⟩ := hΨ.exists_concat hΘ
    exact ⟨c, σ, U, H₂, Φ, hc, hU, hΦ, fun y hy => by
      rw [hΦ1, hUΨ y hy, hΘ1 _ (mem_image_of_mem f hy) 1 h1]⟩
  · by_contra! h
    obtain ⟨L, hLY, hL, hfL⟩ := exists_isCompact_eq hG hf.2.1 hΦ h
    obtain ⟨R, hR⟩ := (hL.image_of_continuousOn
      (hf.2.1.contDiffOn.continuousOn.mono hLY)).isBounded.subset_closedBall 0
    obtain ⟨z, hz, hzR, hne⟩ := exists_turn_ne hn (γ 0) R
    obtain ⟨y, hy, rfl⟩ := hf.2.1.bijOn.surjOn hz
    exact hne ((hπ _).symm.trans (hfL y hy fun hyL =>
      absurd (mem_closedBall_zero_iff.1 (hR (mem_image_of_mem f hyL))) (not_le.2 hzR)).symm)

end Slice

/-- The real circle of the conic is Hamiltonian isotopic to other compact exact Lagrangians: the
real part of a coordinate moves it. -/
theorem exists_areHamiltonianIsotopic_realCircle :
    ∃ L ≠ {p : EuclideanSpace ℂ (Fin 2) | p 0 ^ 2 + p 1 ^ 2 = 1 ∧ (p 0).im = 0 ∧ (p 1).im = 0},
      IsCompactExactLagrangian {p : EuclideanSpace ℂ (Fin 2) | p 0 ^ 2 + p 1 ^ 2 = 1} L ∧
      AreHamiltonianIsotopic {p : EuclideanSpace ℂ (Fin 2) | p 0 ^ 2 + p 1 ^ 2 = 1}
        {p : EuclideanSpace ℂ (Fin 2) | p 0 ^ 2 + p 1 ^ 2 = 1 ∧ (p 0).im = 0 ∧ (p 1).im = 0} L := by
  change ∃ L ≠ realCircle, IsCompactExactLagrangian conic L ∧
    AreHamiltonianIsotopic conic realCircle L
  let b : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let H : EuclideanSpace ℂ (Fin 2) → ℝ := fun p => b (‖p‖ ^ 2) * (coord 0 p).re
  have hH : ContDiff ℝ ∞ H := (b.contDiff.comp (contDiff_norm_sq ℂ)).mul
    (Complex.reCLM.comp (coord 0)).contDiff
  have hc : HasCompactlySupportedPath conic fun _ => H := by
    refine ⟨conic ∩ Metric.closedBall 0 2, inter_subset_left,
      (isCompact_closedBall _ _).inter_left isRegularFibre_conic.isClosed, fun _ _ p hp hpK =>
        mul_eq_zero_of_left (b.zero_of_le_dist ?_) _⟩
    have h1 : 2 < ‖p‖ := not_le.1 fun h2 => hpK ⟨hp, by simpa using h2⟩
    refine le_trans ?_ (le_abs_self _)
    norm_num
    nlinarith
  obtain ⟨Φ, hΦ⟩ := exists_isHamiltonianFlow isRegularFibre_conic (H := fun _ => H)
    (hH.comp contDiff_snd).contDiffOn hc
  have hL : IsCompactExactLagrangian conic realCircle := isCompactExactLagrangian_realCircle
  by_contra! hno
  have hΦL : ∀ a ∈ Icc (0 : ℝ) 1, Φ a '' realCircle = realCircle := fun a ha => by
    by_contra hne
    exact hno _ hne (isCompactExactLagrangian_image (isExactSymplectomorphism_flow
      isRegularFibre_conic hΦ.toIsExactHamiltonianIsotopy ha) hL)
        ⟨hL.subset, _, _, isHamiltonianFlow_slow hΦ ha, by simp⟩
  let y : EuclideanSpace ℂ (Fin 2) := !₂[0, 1]
  have hy : y ∈ realCircle := by simp [y, realCircle, conic]
  obtain ⟨V, -, hd, hw⟩ := hΦ.exists_velocity y hy.1 0 ⟨le_rfl, zero_le_one⟩
  rw [hΦ.map_zero y hy.1] at hw
  have hV : V ∈ tangent realCircle y := by
    have h1 := hd.hasFDerivWithinAt.mapsTo_tangent_cone (mem_tangentConeAt_of_segment_subset
      (segment_eq_Icc zero_le_one).subset)
    rw [hΦ.map_zero y hy.1] at h1
    refine Submodule.subset_span (tangentConeAt_mono ?_ (by simpa using h1))
    rintro _ ⟨r, hr, rfl⟩
    exact (hΦL r hr).subset (mem_image_of_mem _ hy)
  have hw1 : circleVelocity y ∈ tangent realCircle y := by
    have h0 : rotation 0 y = y := by
      ext i
      fin_cases i <;> simp [rotation]
    have h1 := velocity_mem_tangent (Y := realCircle) (c := fun r : ℝ => rotation (r * (1 : ℝ)) y)
      (hasDerivAt_rotation 1 y 0) fun r => ⟨mapsTo_rotation _ hy.1, by
        simp [rotation, y, ← Complex.ofReal_sin], by simp [rotation, y, ← Complex.ofReal_cos]⟩
    simpa [h0] using h1
  have h1 := hw _ (Submodule.span_mono (tangentConeAt_mono hL.subset) hw1)
  have he : H =ᶠ[𝓝 y] Complex.reCLM.comp (coord 0) := by
    have hy1 : Tendsto (fun p : EuclideanSpace ℂ (Fin 2) => ‖p‖ ^ 2) (𝓝 y) (𝓝 1) :=
      (continuous_norm.pow 2).tendsto' _ _ (by simp [y, EuclideanSpace.norm_eq])
    filter_upwards [hy1.eventually b.eventuallyEq_one] with p hp
    simp [H, hp]
  rw [hL.symplecticForm_eq_zero y hy V hV _ hw1, fderivWithin_of_mem_tangent
    ((Complex.reCLM.comp (coord 0)).hasFDerivAt.congr_of_eventuallyEq he).hasFDerivWithinAt hy.1
    (Submodule.span_mono (tangentConeAt_mono hL.subset) hw1)] at h1
  simp [y, circleVelocity, coord_apply] at h1

/-- Circles of the same radius are Hamiltonian isotopic. -/
theorem areHamiltonianIsotopic_circles (c c' : ℂ) (r : ℝ) :
    AreHamiltonianIsotopic (univ : Set ℂ) (Metric.sphere c r) (Metric.sphere c' r) := by
  have h := areHamiltonianIsotopic_image
    (areHamiltonianIsotopicMaps_translation (isExactSymplectomorphism_id
      (isSymplecticSubmanifold_of_isOpen isOpen_univ)) (c' - c)) (isCompact_sphere c r)
        (subset_univ _)
  rw [image_id] at h
  convert h using 1
  ext z
  simp [mem_sphere_iff_norm, show z + (c - c') - c = z - c' by ring]

/-- A circle about the origin is not Hamiltonian isotopic to a larger one: an isotopy keeps the area
that it encloses. -/
theorem not_areHamiltonianIsotopic_circles {r r' : ℝ} (hr : 0 < r) (hr' : r < r') :
    ¬ AreHamiltonianIsotopic (univ : Set ℂ) (Metric.sphere 0 r) (Metric.sphere 0 r') := by
  rintro ⟨-, H, Φ, hΦ, hL⟩
  have h := isExactSymplectomorphism_flow isRegularFibre_univ hΦ.toIsExactHamiltonianIsotopy
    (right_mem_Icc.2 zero_le_one)
  obtain ⟨k, hk, hkΦ⟩ := h.exists_primitive
  have hr0 : 0 < r' := hr.trans hr'
  let c : ℝ → ℂ := fun a => (r : ℂ) * Complex.exp (a * Complex.I)
  have hc : ∀ t, HasDerivAt c (Complex.I * c t) t := hasDerivAt_circle r
  have hn : ∀ t, ‖Φ 1 (c t)‖ = r' := fun t => by
    simpa using hL.subset (mem_image_of_mem (Φ 1) (mem_sphere_circle hr.le t))
  have hΦd : Differentiable ℝ (Φ 1) := fun y =>
    ((contDiffOn_univ.1 h.contDiffOn).differentiable (by simp)) y
  have hkd : Differentiable ℝ k := fun y =>
    ((contDiffOn_univ.1 hk).differentiable (by simp)) y
  -- the velocity of the image of the circle
  let V : ℝ → ℂ := fun t => fderiv ℝ (Φ 1) (c t) (Complex.I * c t)
  have hγ : ∀ t, HasDerivAt (fun a => Φ 1 (c a)) (V t) t := fun t =>
    (hΦd (c t)).hasFDerivAt.comp_hasDerivAt t (hc t)
  have hkγ : ∀ t, HasDerivAt (fun a => k (c a)) (liouvilleForm (Φ 1 (c t)) (V t) - r ^ 2 / 2) t :=
    fun t => by
      refine ((hkd (c t)).hasFDerivAt.comp_hasDerivAt t (hc t)).congr_deriv ?_
      have h1 := hkΦ (c t) (mem_univ _) (Complex.I * c t) (by simp [tangent_univ])
      have h2 := symplecticForm_self_I (c t)
      rw [mem_sphere_zero_iff_norm.1 (mem_sphere_circle hr.le t), smul_eq_mul] at h2
      rw [fderivWithin_univ, fderivWithin_univ, show liouvilleForm (c t) _ = r ^ 2 / 2 by
        rw [liouvilleForm, h2]] at h1
      exact h1.symm
  -- the angle of the image, up to a constant
  let u : ℝ → ℝ := fun t => 2 * (k (c t) + r ^ 2 / 2 * t) / r' ^ 2
  have hu : ∀ t, HasDerivAt u (symplecticForm (Φ 1 (c t)) (V t) / r' ^ 2) t := fun t => by
    refine ((((hkγ t).add ((hasDerivAt_id t).const_mul (r ^ 2 / 2))).const_mul 2).div_const
      (r' ^ 2)).congr_deriv ?_
    rw [liouvilleForm]
    ring
  have hV : ∀ t, V t = (symplecticForm (Φ 1 (c t)) (V t) / r' ^ 2 : ℝ) * Complex.I * Φ 1 (c t) :=
    fun t => by
      have h1 := (hγ t).norm_sq
      simp only [hn] at h1
      have h2 := h1.unique (hasDerivAt_const t (r' ^ 2))
      have h3 := congrArg (· ^ 2) (hn t)
      simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im] at h2
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h3
      have h4 := div_mul_cancel₀ (symplecticForm (Φ 1 (c t)) (V t)) (pow_ne_zero 2 hr0.ne')
      rw [symplecticForm_plane] at h4 ⊢
      generalize ((Φ 1 (c t)).re * (V t).im - (Φ 1 (c t)).im * (V t).re) / r' ^ 2 = q at h4 ⊢
      apply Complex.ext <;> refine mul_right_cancel₀ (pow_ne_zero 2 hr0.ne') ?_ <;>
        simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
      · linear_combination (Φ 1 (c t)).re / 2 * h2 - (V t).re * h3 + (Φ 1 (c t)).im * h4
      · linear_combination (Φ 1 (c t)).im / 2 * h2 - (V t).im * h3 - (Φ 1 (c t)).re * h4
  have hw : ∀ t, HasDerivAt (fun a => Φ 1 (c a) * Complex.exp (-(u a * Complex.I))) 0 t :=
      fun t => by
    refine ((hγ t).mul ((hu t).ofReal_comp.mul_const Complex.I).neg.cexp).congr_deriv ?_
    nth_rewrite 1 [hV t]
    ring
  have h0 := is_const_of_deriv_eq_zero (fun a => (hw a).differentiableAt) (fun a => (hw a).deriv)
    (2 * Real.pi) 0
  have hc2 : c (2 * Real.pi) = c 0 := by simp [c]
  have hne : Φ 1 (c 0) ≠ 0 := fun h1 => by simpa [h1, hr0.ne] using hn 0
  rw [hc2] at h0
  obtain ⟨n, hn'⟩ := Complex.exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ hne h0)
  have h1 : r ^ 2 = -n * r' ^ 2 := by
    have h2 : u (2 * Real.pi) = u 0 - n * (2 * Real.pi) := by
      have h3 := congrArg Complex.im hn'
      simp at h3
      linarith
    simp only [u, hc2] at h2
    refine mul_right_cancel₀ Real.pi_ne_zero ?_
    have h3 := pow_ne_zero 2 hr0.ne'
    field_simp at h2
    linear_combination h2 / 2
  have h2 : r ^ 2 < r' ^ 2 := by gcongr
  have h3 : 0 < r ^ 2 := by positivity
  rcases le_or_gt n (-1) with hn1 | hn1
  · have h4 : (n : ℝ) ≤ -1 := by exact_mod_cast hn1
    nlinarith
  · have h4 : (0 : ℝ) ≤ n := by exact_mod_cast (by omega : 0 ≤ n)
    nlinarith [mul_nonneg h4 (sq_nonneg r')]

/-- The real circle of the conic is not Hamiltonian isotopic to a parallel one. -/
theorem not_areHamiltonianIsotopic_parallelCircle {a : ℝ} (ha : a ≠ 0) :
    ¬ AreHamiltonianIsotopic {p : EuclideanSpace ℂ (Fin 2) | p 0 ^ 2 + p 1 ^ 2 = 1}
      {p : EuclideanSpace ℂ (Fin 2) | p 0 ^ 2 + p 1 ^ 2 = 1 ∧ (p 0).im = 0 ∧ (p 1).im = 0}
      (range fun t : ℝ =>
        !₂[Complex.cos (t + a * Complex.I), Complex.sin (t + a * Complex.I)]) := by
  rintro ⟨-, H, Φ, hΦ, hL⟩
  refine not_isCompactExactLagrangian_parallelCircle ha (hL ▸ isCompactExactLagrangian_image
    (isExactSymplectomorphism_flow isRegularFibre_conic hΦ.toIsExactHamiltonianIsotopy
      (right_mem_Icc.2 zero_le_one)) isCompactExactLagrangian_realCircle)

/-- The rotations of the conic by imaginary angles carry its real circle to parallel ones: they are
not Hamiltonian isotopic to the identity. -/
theorem not_areHamiltonianIsotopicMaps_imaginaryRotation {a : ℝ} (ha : a ≠ 0) :
    ¬ AreHamiltonianIsotopicMaps {p : EuclideanSpace ℂ (Fin 2) | p 0 ^ 2 + p 1 ^ 2 = 1} id
      (rotation (a * Complex.I)) := fun h => by
  have h1 := isCompactExactLagrangian_realCircle
  have h2 := areHamiltonianIsotopic_image h h1.isCompact h1.subset
  rw [image_id] at h2
  refine not_areHamiltonianIsotopic_parallelCircle ha ((congrArg _ (Subset.antisymm ?_ ?_)).mp h2)
  · rintro _ ⟨p, ⟨hp, h0, h1⟩, rfl⟩
    obtain ⟨t, ht⟩ := (Complex.norm_eq_one_iff ⟨(p 0).re, (p 1).re⟩).1 (by
      have h3 := congrArg Complex.re hp
      simp [pow_two, h0, h1] at h3
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
      rwa [one_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply])
    have ht0 : p 0 = Complex.cos t := by
      apply Complex.ext
      · simpa [Complex.exp_ofReal_mul_I_re, ← Complex.ofReal_cos] using
          (congrArg Complex.re ht).symm
      · simp [h0, ← Complex.ofReal_cos]
    have ht1 : p 1 = Complex.sin t := by
      apply Complex.ext
      · simpa [Complex.exp_ofReal_mul_I_im, ← Complex.ofReal_sin] using
          (congrArg Complex.im ht).symm
      · simp [h1, ← Complex.ofReal_sin]
    refine ⟨t, ?_⟩
    ext i
    fin_cases i
    · simp [rotation, Complex.cos_add, ht0, ht1]; ring
    · simp [rotation, Complex.sin_add, ht0, ht1]; ring
  · rintro _ ⟨t, rfl⟩
    refine ⟨!₂[Complex.cos t, Complex.sin t], ⟨by simp, ?_, ?_⟩, ?_⟩
    · simp [← Complex.ofReal_cos]
    · simp [← Complex.ofReal_sin]
    · ext i
      fin_cases i
      · simp [rotation, Complex.cos_add]; ring
      · simp [rotation, Complex.sin_add]; ring

end Library

end EmbeddedKahler.Sanity

end
