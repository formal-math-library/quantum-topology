/-
Tests for the perturbative Chern-Simons graph integrals.
-/
import Canon.Gauge.AdjointForm.Sanity
import Canon.Gauge.LoopContribution
import Canon.Jacobi.ConfigurationSeries.Sanity
import Canon.Lemmas.Checks.LoopContribution
import Canon.Lemmas.Gauge.GraphForm
import Canon.Lemmas.Gauge.TrivialUnitsBundle
import Canon.Lemmas.Jacobi.IntegralOverConfigurations
import Canon.Lemmas.FurtherNotions.Propagator.NotAcyclic
import Canon.Lemmas.FurtherNotions.Propagator.Reversal
import Canon.Lemmas.FurtherNotions.SelfLoops.Amplitude
import Canon.Lemmas.FurtherNotions.TorusConfigurations
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.AmplitudeExample
import Canon.Lemmas.StatementNotions.AxelrodSinger.DiagonalValues
import Canon.Lemmas.StatementNotions.AxelrodSinger.TwoVertices
import Canon.Lemmas.StatementNotions.AxelrodSinger.ZeroContraction
import Canon.Lemmas.Topology.FiberBundle.PrincipalBundle
import Canon.Manifold.ConfigurationExtension.Sanity
import Canon.Models.FurtherNotions.GraphNamings.Integral
import Mathlib.Analysis.Quaternion
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tests for the graph integrals of perturbative Chern–Simons theory

* Forms: for the quaternions and the kernel `Σ dxᵢ ∧ dyᵢ` times the identity the form of the theta
  graph is `24 · 6` on standard frames; the forms of an abelian group vanish; a kernel too singular
  at the diagonal has forms that do not extend.  The form is the same in every orthonormal basis
  and, for an equivariant kernel, at all points of the fibres.
* Sums: for a kernel that changes sign when its points are exchanged the sum is `Σ_Γ Z_Γ / |Aut Γ|`
  over the isomorphism classes, in order one minus a twelfth of the integral of the theta graph and
  minus an eighth of that of the dumbbell.  For a constant kernel over the flat three-torus these
  integrals are `-48` and `64`, so the sum is `-4`.
* Values at equal points: this kernel has itself as its smooth part, and a part that is symmetric in
  the indices of the Lie algebra does not count; the value of a propagator is the antisymmetric part
  of its smooth part on the diagonal.
* The contribution is unique, any one propagator gives it, and reversing the orientation multiplies
  it by `(-1)^l`.  Over a framed manifold it exists, and it is the amplitude of Axelrod and Singer,
  with their sign and factor; an edge from a vertex to itself carries the self-loop contraction.
* Examples: for an abelian group the contribution can only be zero, and it is zero around the
  acyclic connection of the half twisted bundle of the three-torus; a connection that is not acyclic
  has a propagator, but no contribution, and an inner product that is not invariant has none either.
  For the unit quaternions there are contributions of order one that depend on the metric, and one
  to which the dumbbell contributes.
-/

noncomputable section

namespace Gauge.LoopContributionSanity

open Module Jacobi Jacobi.Diagram Jacobi.ConfigurationSeriesSanity
open Jacobi.ConfigurationIntegralSanity hiding dumbbell dumbbellSlots
open scoped Manifold ContDiff Quaternion Topology

/-- Euclidean three-space. -/
abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The real part of `x star y`. -/
def pairing : LinearMap.BilinForm ℝ ℍ := innerₗ ℍ

/-- The number of a coordinate of the quaternions. -/
def place : Fin (finrank ℝ ℍ) ≃ Fin 4 := finCongr Quaternion.finrank_eq_four

/-- The basis `1, i, j, k`. -/
def units4 : Basis (Fin 4) ℝ ℍ := QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1)

/-- The same basis, numbered by the dimension. -/
def unitsBasis : Basis (Fin (finrank ℝ ℍ)) ℝ ℍ := units4.reindex place.symm

theorem units4_parts (i : Fin 4) :
    (units4 i).re = ![1, 0, 0, 0] i ∧ (units4 i).imI = ![0, 1, 0, 0] i ∧
      (units4 i).imJ = ![0, 0, 1, 0] i ∧ (units4 i).imK = ![0, 0, 0, 1] i := by
  have hr : ∀ (z : ℍ) (i : Fin 4), units4.repr z i = ![z.re, z.imI, z.imJ, z.imK] i :=
    fun _ _ => rfl
  have h : ∀ j, ![(units4 i).re, (units4 i).imI, (units4 i).imJ, (units4 i).imK] j =
      if i = j then 1 else 0 :=
    fun j => by rw [← hr, units4.repr_self, Finsupp.single_apply]
  fin_cases i <;> exact ⟨h 0, h 1, h 2, h 3⟩

theorem pairing_basis (a b : Fin (finrank ℝ ℍ)) :
    pairing (unitsBasis a) (unitsBasis b) = if a = b then 1 else 0 := by
  obtain ⟨i, rfl⟩ := place.symm.surjective a
  obtain ⟨j, rfl⟩ := place.symm.surjective b
  simp only [unitsBasis, Basis.reindex_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
    EmbeddingLike.apply_eq_iff_eq, pairing, innerₗ_apply_apply, Quaternion.inner_def]
  fin_cases i <;> fin_cases j <;> simp [units4_parts]

/-- The structure constants of the quaternions, as integers. -/
def bracketInt (a b c : Fin 4) : ℤ :=
  if (a, b, c) = (1, 2, 3) ∨ (a, b, c) = (2, 3, 1) ∨ (a, b, c) = (3, 1, 2) then 2
  else if (a, b, c) = (1, 3, 2) ∨ (a, b, c) = (3, 2, 1) ∨ (a, b, c) = (2, 1, 3) then -2 else 0

theorem structureConstant_units (a b c : Fin (finrank ℝ ℍ)) :
    structureConstant 𝓘(ℝ, ℍ) (G := ℍˣ) pairing unitsBasis a b c =
      bracketInt (place a) (place b) (place c) := by
  have h : structureConstant 𝓘(ℝ, ℍ) (G := ℍˣ) pairing unitsBasis a b c =
      inner ℝ (unitsBasis a) (unitsBasis b * unitsBasis c - unitsBasis c * unitsBasis b) :=
    congrArg (fun z : ℍ => pairing (unitsBasis a) z)
      (Units.lie_eq_mul_sub_mul (R := ℍ) (unitsBasis b) (unitsBasis c))
  rw [h, Quaternion.inner_def]
  simp only [unitsBasis, Basis.reindex_apply, Equiv.symm_symm]
  generalize place a = i, place b = j, place c = k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [units4_parts, bracketInt] <;> norm_num

section Kernel

variable {M : Type} [TopologicalSpace M] [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M]
  {P : PrincipalBundle.{0} ℍˣ M}

/-- The kernel `β` times the identity of the Lie algebra. -/
def diagonalKernel (β : M × M → (R3 × R3) [⋀^Fin 2]→L[ℝ] ℝ) (p q : P.E) :
    (R3 × R3) [⋀^Fin 2]→L[ℝ] (ℍ →L[ℝ] ℍ →L[ℝ] ℝ) :=
  (ContinuousLinearMap.toSpanSingleton ℝ
    (innerSL ℝ : ℍ →L[ℝ] ℍ →L[ℝ] ℝ)).compContinuousAlternatingMap
    (β (P.proj p, P.proj q))

omit [IsManifold (𝓡 3) ∞ M] in
theorem kernelComponent_diagonal (β : M × M → (R3 × R3) [⋀^Fin 2]→L[ℝ] ℝ) {q : M → P.E}
    (hq : ∀ x, P.proj (q x) = x) (ξ ζ : ℍ) (z : M × M) (v : Fin 2 → R3 × R3) :
    kernelComponent (diagonalKernel β) q ξ ζ z v = β z v * pairing ξ ζ := by
  show (diagonalKernel β (q z.1) (q z.2) v) ξ ζ = _
  simp [diagonalKernel, hq, pairing]
  exact Or.inl rfl

/-- The sum over the colourings of the theta graph of the products of structure constants. -/
def colourSum (π : Equiv.Perm (Fin 3)) : ℤ :=
  ∑ f : Fin 3 → Fin 4, ∑ g : Fin 3 → Fin 4,
    if ∀ i, f i = g (π i) then
      bracketInt (f 0) (f 1) (f 2) * bracketInt (g 0) (g 1) (g 2) else 0

theorem colourSum_values : colourSum 1 = 24 ∧ colourSum (Equiv.swap 1 2) = -24 := by
  decide +kernel

theorem tailSlots_joined : ∀ π : Equiv.Perm (Fin 3),
    (joined π).tailSlots = Finset.univ.image fun i => ((0 : Fin 2), i) := by decide +kernel

/-- A colouring of the slots of two vertices, as two triples. -/
def colours : (Fin 2 × Fin 3 → Fin (finrank ℝ ℍ)) ≃ (Fin 3 → Fin 4) × (Fin 3 → Fin 4) where
  toFun c := (fun i => place (c (0, i)), fun i => place (c (1, i)))
  invFun p h := place.symm (if h.1 = 0 then p.1 h.2 else p.2 h.2)
  left_inv c := by
    funext ⟨v, i⟩
    fin_cases v <;> simp
  right_inv p := by simp

omit [IsManifold (𝓡 3) ∞ M] in
theorem graphForm_joined (π : Equiv.Perm (Fin 3)) (β : M × M → (R3 × R3) [⋀^Fin 2]→L[ℝ] ℝ)
    {q : M → P.E} (hq : ∀ x, P.proj (q x) = x) (x : Fin 2 → M)
    (w : Fin 2 × Fin 3 → Fin 2 → R3) :
    graphForm 𝓘(ℝ, ℍ) (joined π) pairing unitsBasis (diagonalKernel β) q x w =
      colourSum π * (joined π).edgeWedge (fun _ => β) x w := by
  have he : ∀ c : Fin 2 × Fin 3 → Fin (finrank ℝ ℍ),
      (joined π).edgeWedge (fun h => kernelComponent (diagonalKernel β) q (unitsBasis (c h))
        (unitsBasis (c ((joined π).slotPair h)))) x w =
      (if ∀ i, place (c (0, i)) = place (c (1, π i)) then (1 : ℝ) else 0) *
        (joined π).edgeWedge (fun _ => β) x w := by
    intro c
    simp only [edgeWedge, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    refine (congrArg (fun r : ℝ => _ * (_ * r)) ((Finset.prod_congr rfl fun h _ =>
      (kernelComponent_diagonal β hq _ _ _ _).trans (congrArg (_ * ·) (pairing_basis _ _))).trans
        Finset.prod_mul_distrib)).trans ?_
    rw [Finset.prod_boole]
    have hiff : (∀ h ∈ (joined π).tailSlots, c h = c ((joined π).slotPair h)) ↔
        ∀ i, place (c (0, i)) = place (c (1, π i)) := by
      simp [tailSlots_joined, slotPair_joined, joinedSlots]
    simp only [hiff]
    split_ifs <;> simp only [mul_one, one_mul, zero_mul, mul_zero]; rfl
  simp only [graphForm, he, ← mul_assoc, ← Finset.sum_mul, Fin.prod_univ_two,
    structureConstant_units]
  congr 1
  rw [colourSum]
  push_cast
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv colours _ _ fun c => ?_
  simp [colours]

/-- Value: on standard frames the form of the theta graph of the quaternions for the kernel
`Σ dxᵢ ∧ dyᵢ` times the identity is `24 · 6`, with either cyclic order at the second vertex. -/
theorem graphForm_theta_value {P : PrincipalBundle.{0} ℍˣ R3} {q : R3 → P.E}
    (hq : ∀ x, P.proj (q x) = x) (x : Fin 2 → R3) :
    graphForm 𝓘(ℝ, ℍ) (joined 1) pairing unitsBasis (diagonalKernel coordinateForm) q x
        (fun a t => slotVector t standardFrame a) = 144 ∧
      graphForm 𝓘(ℝ, ℍ) (joined (Equiv.swap 1 2)) pairing unitsBasis
        (diagonalKernel coordinateForm) q x (fun a t => slotVector t standardFrame a) = 144 := by
  refine ⟨(graphForm_joined 1 _ hq x _).trans ?_,
    (graphForm_joined (Equiv.swap 1 2) _ hq x _).trans ?_⟩
  · rw [colourSum_values.1]
    exact (congrArg _ (density_theta x)).trans (by norm_num)
  · rw [colourSum_values.2]
    exact (congrArg _ (density_theta_reversed x)).trans (by norm_num)

theorem connected_joined (π : Equiv.Perm (Fin 3)) : (joined π).Connected := by
  have h : (joined π).Linked (Sum.inl 0) (Sum.inl 1) :=
    Relation.ReflTransGen.single ⟨Sum.inl (0, 0), rfl, rfl⟩
  refine ⟨⟨Sum.inl 0⟩, ?_⟩
  have key : ∀ a : Fin 2 ⊕ Empty, (joined π).Linked (Sum.inl 0) a := by
    rintro (v | e)
    · fin_cases v
      · exact Linked.refl _ _
      · exact h
    · exact e.elim
  exact fun a b => (key a).symm.trans (key b)

end Kernel

section Abelian

variable {M : Type} [TopologicalSpace M] [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M]
  {P : PrincipalBundle.{0} ℝˣ M}

omit [IsManifold (𝓡 3) ∞ M] in
theorem graphForm_real {m : ℕ} (D : Diagram (Fin (m + 1)) Empty) (B : LinearMap.BilinForm ℝ ℝ)
    (b : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ)
    (L : P.E → P.E → (R3 × R3) [⋀^Fin 2]→L[ℝ] (ℝ →L[ℝ] ℝ →L[ℝ] ℝ)) (q : M → P.E) :
    graphForm 𝓘(ℝ, ℝ) D B b L q = fun _ _ => 0 := by
  funext x w
  have h : ∀ i j k, structureConstant 𝓘(ℝ, ℝ) (G := ℝˣ) B b i j k = 0 := fun i j k =>
    (congrArg (fun z : ℝ => B (b i) z) (Units.lie_real_eq_zero _ _)).trans (map_zero _)
  exact Finset.sum_eq_zero fun c _ =>
    mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (m + 1))) (h _ _ _)) _

/-- Example: the forms of an abelian group extend, being zero. -/
theorem extends_graphForm_real [T2Space M] {m : ℕ} (D : Diagram (Fin (m + 1)) Empty)
    (B : LinearMap.BilinForm ℝ ℝ) (b : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ)
    (L : P.E → P.E → (R3 × R3) [⋀^Fin 2]→L[ℝ] (ℝ →L[ℝ] ℝ →L[ℝ] ℝ)) (q : M → P.E) :
    Manifold.ExtendsToCompactification (graphForm 𝓘(ℝ, ℝ) D B b L q) := by
  rw [graphForm_real]
  exact Manifold.ConfigurationExtensionSanity.extendsToCompactification_zero

end Abelian

/-! ### A kernel too singular at the diagonal -/

/-- The constant form `Σ dxᵢ ∧ dyᵢ` on the pairs of vectors. -/
def pairForm : (R3 × R3) [⋀^Fin 2]→L[ℝ] ℝ :=
  ∑ i : Fin 3, ContinuousMultilinearMap.alternatization
    ((ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin 2) ℝ).compContinuousLinearMap
      ![(EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ R3 R3),
        (EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ R3 R3)])

/-- The form `Σ dxᵢ ∧ dyᵢ` divided by the fourth power of the distance. -/
def singularForm (z : R3 × R3) : (R3 × R3) [⋀^Fin 2]→L[ℝ] ℝ :=
  (‖z.1 - z.2‖ ^ 4)⁻¹ • pairForm

theorem edgeWedge_singular (t : ℝ) (x : Fin 2 → R3) :
    (joined 1).edgeWedge (fun _ => singularForm) x
        (fun a i => t • slotVector i standardFrame a) =
      6 * ((‖x 0 - x 1‖ ^ 4)⁻¹ * t ^ 2) ^ 3 := by
  rw [← density_theta x]
  simp only [configurationDensity, edgeWedge]
  rw [mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [mul_assoc]
  congr 1
  have hc : (((‖x 0 - x 1‖ ^ 4)⁻¹ * t ^ 2) ^ 3 : ℝ) =
      ∏ h ∈ (joined 1).tailSlots, (‖x h.1 - x ((joined 1).slotPair h).1‖ ^ 4)⁻¹ * t ^ 2 := by
    rw [tails_theta]
    simp [slotPair_joined, joinedSlots]
    ring
  rw [hc, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun h _ => ?_
  show (‖x h.1 - x ((joined 1).slotPair h).1‖ ^ 4)⁻¹ *
      coordinateForm (x h.1, x ((joined 1).slotPair h).1) _ = _
  rw [coordinateForm_apply]
  refine Eq.trans ?_ (congrArg (fun r : ℝ => r * _) (coordinateForm_apply _ _ _ _ _)).symm
  simp only [PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

open Manifold.ConfigurationExtensionSanity in
/-- Non-example: a kernel of order `‖x - y‖⁻⁴` does not give forms that extend. -/
theorem not_extends_graphForm_singular :
    ¬ Manifold.ExtendsToCompactification (graphForm 𝓘(ℝ, ℍ) (joined 1) pairing unitsBasis
      (diagonalKernel (P := PrincipalBundle.trivial R3 ℍˣ) singularForm)
      fun x => ((x, 1) : R3 × ℍˣ)) := by
  intro h
  have hli : LinearIndependent ℝ frameVector := by
    refine LinearIndependent.of_comp pairCoordinates.toLinearMap ?_
    rw [show (⇑pairCoordinates.toLinearMap ∘ frameVector) = fun j => Pi.basisFun ℝ _ j from
      funext fun j => by simp [pairCoordinates_frameVector]]
    exact (Pi.basisFun ℝ (Fin 2 × Fin 3)).linearIndependent
  let b : Basis (Fin 2 × Fin 3) ℝ (Fin 2 → R3) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp [Module.finrank_pi_fintype])
  have hb : ⇑b = frameVector := coe_basisOfLinearIndependentOfCardEqFinrank hli _
  let D : ℝ := b.det fun a i => slotVector i standardFrame a
  have hw := halfWidth_pos
  let C : ℝ := 144 * ((2 * halfWidth) ^ 12)⁻¹
  have key : ∀ t > 0, graphForm 𝓘(ℝ, ℍ) (joined 1) pairing unitsBasis
      (diagonalKernel (P := PrincipalBundle.trivial R3 ℍˣ) singularForm)
      (fun x => ((x, 1) : R3 × ℍˣ)) (Manifold.stratumDisplacement (sample t))
      (fun j i => frameFactor t j • frameVector j i) * D = C * (t ^ 10)⁻¹ := by
    intro t ht
    have hx : Function.Injective (Manifold.stratumDisplacement (sample t)) := by
      have h01 : Manifold.stratumDisplacement (sample t) 0 ≠
          Manifold.stratumDisplacement (sample t) 1 := by
        rw [← sub_ne_zero, sample_sub]
        simp [hw.ne', ht.ne']
      intro i j he
      fin_cases i <;> fin_cases j <;> simp_all
    obtain ⟨η, hη⟩ : ∃ η : (Fin 2 → R3) [⋀^(Fin 2 × Fin 3)]→ₗ[ℝ] ℝ, ∀ w,
        graphForm 𝓘(ℝ, ℍ) (joined 1) pairing unitsBasis
          (diagonalKernel (P := PrincipalBundle.trivial R3 ℍˣ) singularForm)
          (fun x => ((x, 1) : R3 × ℍˣ)) (Manifold.stratumDisplacement (sample t)) w = η w :=
      h.1 _ hx
    have he : ∀ w : Fin 2 × Fin 3 → Fin 2 → R3,
        η w = η frameVector * b.det w := fun w => by
      have := congrArg (fun f : (Fin 2 → R3) [⋀^(Fin 2 × Fin 3)]→ₗ[ℝ] ℝ => f w)
        (η.eq_smul_basis_det b)
      simpa [hb] using this
    have hstd : η (fun a i => slotVector i standardFrame a) =
        144 * ((2 * halfWidth * t) ^ 12)⁻¹ := by
      have hs := edgeWedge_singular 1 (Manifold.stratumDisplacement (sample t))
      simp only [one_smul] at hs
      refine ((hη _).symm.trans (graphForm_joined (P := PrincipalBundle.trivial R3 ℍˣ) 1
        singularForm (fun _ => rfl) _ _)).trans ?_
      refine (congrArg (fun r : ℝ => ((colourSum 1 : ℤ) : ℝ) * r) hs).trans ?_
      rw [colourSum_values.1, sample_sub, norm_smul, PiLp.norm_single, norm_one, Real.norm_eq_abs,
        abs_of_pos (show 0 < 2 * halfWidth * t by positivity)]
      push_cast
      field_simp
      ring
    have hfr : η (fun j i => frameFactor t j • frameVector j i) = t ^ 2 * η frameVector := by
      refine (η.map_smul_univ (frameFactor t) frameVector).trans ?_
      simp [Fintype.prod_prod_type, Fin.prod_univ_two, Fin.prod_univ_three, frameFactor]
      left
      ring
    rw [he (fun a i => slotVector i standardFrame a)] at hstd
    refine (congrArg (· * D) ((hη _).trans hfr)).trans ?_
    rw [mul_assoc, hstd]
    simp only [C]
    field_simp
  have hD : D ≠ 0 := by
    intro hD
    have h1 := key 1 one_pos
    rw [hD, mul_zero] at h1
    exact (show (0 : ℝ) < C * (1 ^ 10)⁻¹ by positivity).ne h1
  refine not_extendsToCompactification_of_tendsto (fun j => j) ?_ h
  have htop : Filter.Tendsto (fun t : ℝ => C * |D|⁻¹ * (t ^ 10)⁻¹) (𝓝[>] (0 : ℝ)) Filter.atTop := by
    refine Filter.Tendsto.const_mul_atTop (by positivity)
      (Filter.Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩))
    · refine (Continuous.tendsto' (by fun_prop) _ _ ?_).mono_left nhdsWithin_le_nhds
      simp
    · exact eventually_nhdsWithin_of_forall fun t (ht : 0 < t) =>
        Set.mem_Ioi.2 (by positivity)
  refine htop.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [eq_div_iff hD |>.2 (key t ht), abs_div, abs_of_pos (show 0 < C * (t ^ 10)⁻¹ by positivity)]
  ring

/-- Non-example: so the forms of a kernel that singular do not all extend. -/
theorem not_forall_extends_graphForm_singular :
    ¬ (∀ D : Diagram (Fin 2) Empty, D.Connected → D.HasNoLoop →
      ∀ b : Basis (Fin (finrank ℝ ℍ)) ℝ ℍ, (∀ i j, pairing (b i) (b j) = if i = j then 1 else 0) →
      ∀ q : R3 → (PrincipalBundle.trivial R3 ℍˣ).E,
        (∀ x, (PrincipalBundle.trivial R3 ℍˣ).proj (q x) = x) →
          Manifold.ExtendsToCompactification (graphForm 𝓘(ℝ, ℍ) D pairing b
            (diagonalKernel (P := PrincipalBundle.trivial R3 ℍˣ) singularForm) q)) := fun h =>
  not_extends_graphForm_singular (h (joined 1) (connected_joined 1) (hasNoLoop_joined 1) unitsBasis
    pairing_basis (fun x => ((x, 1) : R3 × ℍˣ)) fun _ => rfl)

/-! ### The choices of a basis and of points in the fibres, and the weight -/

section Weight

open MulOpposite

variable {M : Type} [TopologicalSpace M] [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : PrincipalBundle.{0} G M} {B : LinearMap.BilinForm ℝ E}
  {L : P.E → P.E → (R3 × R3) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)} {q : M → P.E}
  {m : ℕ} {D : Diagram (Fin m) Empty} {b b' : Basis (Fin (finrank ℝ E)) ℝ E}

/-- The basis `b` is orthonormal for `B`. -/
abbrev IsOrthonormal (B : LinearMap.BilinForm ℝ E) (b : Basis (Fin (finrank ℝ E)) ℝ E) : Prop :=
  ∀ i j, B (b i) (b j) = if i = j then 1 else 0

variable (I L) in
/-- The kernel `L` is equivariant under the group in both points. -/
abbrev IsEquivariant : Prop :=
  ∀ (a c : G) (p p' : P.E) (v : Fin 2 → R3 × R3) (ξ ζ : E),
    L (op a • p) (op c • p') v ξ ζ =
      L p p' v (LieGroup.adjoint I G a ξ) (LieGroup.adjoint I G c ζ)

variable (I G B D b) in
/-- The weight of a graph: the sum over the colourings of its edges by basis vectors of the products
of the structure constants at the vertices. -/
abbrev weight : ℝ :=
  ∑ c : Fin m × Fin 3 → Fin (finrank ℝ E), if ∀ s, c s = c (D.slotPair s) then
    ∏ v : Fin m, structureConstant I (G := G) B b (c (v, 0)) (c (v, 1)) (c (v, 2)) else 0

omit [IsManifold (𝓡 3) ∞ M] in
/-- Property: the form of a graph is the same in every orthonormal basis. -/
theorem graphForm_orthonormal_indep (hB : ∀ x y, B x y = B y x)
    (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
    (hb' : ∀ i j, B (b' i) (b' j) = if i = j then 1 else 0) :
    graphForm I D B b L q = graphForm I D B b' L q :=
  graphForm_eq_of_orthonormal hB hb hb'

omit [IsManifold (𝓡 3) ∞ M] in
/-- Property: for an invariant inner product and an equivariant kernel the form of a graph is the
same at all points of the fibres. -/
theorem graphForm_fibre_indep (hB : ∀ x y, B x y = B y x)
    (hinv : IsInvariantUnderAdjointAction I G B) (hL : IsEquivariant I L)
    (hb : IsOrthonormal B b) (hq : ∀ x, P.proj (q x) = x)
    {q' : M → P.E} (hq' : ∀ x, P.proj (q' x) = x) :
    graphForm I D B b L q' = graphForm I D B b L q := by
  choose a ha using fun x => P.exists_smul_eq ((hq x).trans (hq' x).symm)
  rw [← funext ha]
  exact graphForm_eq_of_fibre_change hB hinv hL hb a

omit [IsManifold (𝓡 3) ∞ M] [FiniteDimensional ℝ E] in
/-- Property: for a scalar form times the inner product the form of any graph is the density of
the scalar form times the weight, the sum over the colourings of its edges of the products of the
structure constants. -/
theorem graphForm_factorises (hb : IsOrthonormal B b)
    {β : (z : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) z [⋀^Fin 2]→L[ℝ] ℝ}
    (hL : ∀ ξ ζ z u, kernelComponent L q ξ ζ z u = β z u * B ξ ζ) (x : Fin m → M)
    (w : Fin m × Fin 3 → Fin m → R3) :
    graphForm I D B b L q x w = weight I G B D b * D.edgeWedge (fun _ => β) x w :=
  graphForm_eq_colourWeight_mul hb hL x w

/-- Property: the weight changes sign when the cyclic order at one vertex is reversed. -/
theorem weight_antisymmetric {D' : Diagram (Fin m) Empty} (v : Fin m)
    (hD : ∀ s, D'.slotPair (Equiv.swap (v, 1) (v, 2) s) =
      Equiv.swap (v, 1) (v, 2) (D.slotPair s)) :
    weight I G B D' b = -weight I G B D b :=
  colourWeight_antisymm v hD

/-- Property: the relation of `I`, `H` and `X` between the contractions along one edge. -/
theorem weight_ihx (hB : ∀ x y, B x y = B y x)
    (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0) (a c d f : Fin (finrank ℝ E)) :
    ∑ e, (structureConstant I (G := G) B b a c e * structureConstant I (G := G) B b e d f +
      structureConstant I (G := G) B b a d e * structureConstant I (G := G) B b e f c +
      structureConstant I (G := G) B b a f e * structureConstant I (G := G) B b e c d) = 0 :=
  sum_structureConstant_ihx hB hb a c d f

variable [T2Space M] [CompactSpace M] {o : _root_.Manifold.Orientation (𝓡 3) M}

/-- Property: one orthonormal basis and one choice of points in the fibres give the integral. -/
theorem isGraphIntegral_of_choice (hB : ∀ x y, B x y = B y x)
    (hinv : IsInvariantUnderAdjointAction I G B) (hL : IsEquivariant I L)
    (hb : IsOrthonormal B b) (hq : ∀ x, P.proj (q x) = x) {r : ℝ}
    (h : IsIntegralOverConfigurations o
      (fun x u => graphForm I D B b L q x fun a t => slotVector t u a) r) :
    IsGraphIntegral I o D B L r := by
  refine ⟨⟨b, hb⟩, fun b' hb' q' hq' => ?_⟩
  rwa [graphForm_fibre_indep hB hinv hL hb' hq hq', graphForm_orthonormal_indep hB hb' hb]

end Weight

/-! ### The sum over the graphs of one kernel -/

section KernelSum

open FurtherNotions.GraphNamings

variable {M : Type} [TopologicalSpace M] [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [CompactSpace M]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : PrincipalBundle.{0} G M} {o : _root_.Manifold.Orientation (𝓡 3) M}
  {B : LinearMap.BilinForm ℝ E}
  {L : P.E → P.E → (R3 × R3) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)} {l : ℕ}

omit [FiniteDimensional ℝ E] in
/-- Property: a kernel has at most one sum over the graphs. -/
theorem isKernelLoopSum_unique {r r' : ℝ} (h : IsKernelLoopSum I o B L l r)
    (h' : IsKernelLoopSum I o B L l r') : r = r' := by
  obtain ⟨J, hJ, rfl⟩ := h
  obtain ⟨J', hJ', rfl⟩ := h'
  exact congrArg (_ * ·) (finsum_mem_congr rfl fun D hD =>
    StatementNotions.AxelrodSinger.isGraphIntegral_unique (hJ D hD) (hJ' D hD))

variable (L) in
/-- The kernel `L` changes sign when its two points are exchanged; at a pair of equal points this is
asked on vectors tangent to the diagonal. -/
abbrev IsSkew : Prop :=
  (∀ p p' : P.E, P.proj p ≠ P.proj p' → ∀ (v : Fin 2 → R3 × R3) (ξ ζ : E),
    L p' p (fun i => (v i).swap) ζ ξ = -L p p' v ξ ζ) ∧
  ∀ (p : P.E) (v w : R3) (ξ ζ : E),
    L p p ![(v, v), (w, w)] ζ ξ = -L p p ![(v, v), (w, w)] ξ ζ

variable (I o B L) in
/-- The number `r` is the sum `Σ_Γ Z_Γ / |Aut Γ|` for the kernel `L` over the isomorphism classes of
connected trivalent graphs with `2l` vertices, for `Z_Γ` the integral with the sign `(-1)^l`. -/
def IsSumOverClasses (l : ℕ) (r : ℝ) : Prop :=
  ∃ (S : Finset (Diagram (Fin (2 * l)) Empty)) (Z : Diagram (Fin (2 * l)) Empty → ℝ),
    IsListOfClasses S ∧ (∀ D ∈ S, IsGraphIntegral I o D B L ((-1) ^ l * Z D)) ∧
      r = ∑ D ∈ S, Z D / automorphismCount D

/-- Property: for such a kernel the sum is that of formula (39) over the isomorphism classes. -/
theorem isKernelLoopSum_iff_isSumOverClasses (hB : ∀ x y, B x y = B y x)
    (hinv : IsInvariantUnderAdjointAction I G B) (hL : IsSkew L) {r : ℝ} :
    IsKernelLoopSum I o B L l r ↔ IsSumOverClasses I o B L l r := by
  have h := fun (S : Finset (Diagram (Fin (2 * l)) Empty)) hS =>
    isKernelLoopSum_iff_classes (o := o) (S := S) hB hinv hL.1 hL.2 hS r
  refine ⟨fun hr => ?_, fun ⟨S, Z, hS, hZ⟩ => (h S hS).2 ⟨Z, hZ⟩⟩
  obtain ⟨S, hS⟩ := exists_isListOfClasses (2 * l)
  obtain ⟨Z, hZ⟩ := (h S hS).1 hr
  exact ⟨S, Z, hS, hZ⟩

/-- Value: the theta graph has twelve automorphisms, the dumbbell eight. -/
theorem automorphismCount_values : automorphismCount (joined 1) = 12 ∧
    automorphismCount dumbbell = 8 := by
  have h : ∀ D : Diagram (Fin 2) Empty, automorphismCount D = (Finset.univ.filter
      fun e : Equiv.Perm (Fin 2 × Fin 3) => (∃ σ : Equiv.Perm (Fin 2), ∀ h, (e h).1 = σ h.1) ∧
        ∀ h, D.slotPair (e h) = e (D.slotPair h)).card := fun D => by
    classical
    rw [automorphismCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine congrArg Finset.card (Finset.ext fun e => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  rw [h, h]
  decide +kernel

theorem isIsomorphic_joined {D : Diagram (Fin 2) Empty} (hD : D.HasNoLoop) :
    IsIsomorphic (joined 1) D := by
  obtain ⟨π, rfl⟩ : D ∈ Set.range joined := by
    rw [← loopless_eq_thetas.1]
    exact hD
  refine ⟨slotRenaming 1 ![1, π], mem_renamings_iff.2 ⟨_, _, rfl⟩, ?_⟩
  rintro ⟨v, i⟩
  fin_cases v <;> simp [slotPair_joined, joinedSlots]

theorem isIsomorphic_dumbbell {D : Diagram (Fin 2) Empty} (hD : ¬ D.HasNoLoop) :
    IsIsomorphic dumbbell D := by
  have key : ∀ f : Equiv.Perm (Fin 2 × Fin 3), (∀ h, f (f h) = h) → (∀ h, f h ≠ h) →
      (¬ ∀ h, (f h).1 ≠ h.1) → ∃ τ : Fin 2 → Equiv.Perm (Fin 3), ∀ h : Fin 2 × Fin 3,
        f (h.1, τ h.1 h.2) = ((dumbbellSlots h).1, τ (dumbbellSlots h).1 (dumbbellSlots h).2) := by
    decide +kernel
  obtain ⟨τ, hτ⟩ := key D.slotPair (StatementNotions.AxelrodSinger.slotPair_slotPair D)
    (StatementNotions.AxelrodSinger.slotPair_ne D) fun h => hD ((hasNoLoop_iff_slotPair D).2 h)
  exact ⟨slotRenaming 1 τ, mem_renamings_iff.2 ⟨_, _, rfl⟩, hτ⟩

theorem joined_ne_dumbbell : joined 1 ≠ dumbbell := fun h =>
  not_hasNoLoop_dumbbell (h ▸ hasNoLoop_joined 1)

open Classical in
/-- Value: up to isomorphism the connected trivalent graphs with two vertices are the theta graph
and the dumbbell. -/
theorem isListOfClasses_two : IsListOfClasses {joined 1, dumbbell} := by
  refine ⟨fun D _ => StatementNotions.AxelrodSinger.connected_two D, fun D _ => ?_⟩
  by_cases hD : D.HasNoLoop
  · refine ⟨joined 1, ⟨by simp, isIsomorphic_joined hD⟩, fun D' ⟨h, h'⟩ => ?_⟩
    obtain rfl | rfl : D' = joined 1 ∨ D' = dumbbell := by simpa using h
    exacts [rfl, (not_hasNoLoop_dumbbell (h'.symm.hasNoLoop hD)).elim]
  · refine ⟨dumbbell, ⟨by simp, isIsomorphic_dumbbell hD⟩, fun D' ⟨h, h'⟩ => ?_⟩
    obtain rfl | rfl : D' = joined 1 ∨ D' = dumbbell := by simpa using h
    exacts [(hD (h'.hasNoLoop (hasNoLoop_joined 1))).elim, rfl]

/-- Value: in order one the sum is minus a twelfth of the integral of the theta graph and minus an
eighth of that of the dumbbell. -/
theorem isKernelLoopSum_one (hB : ∀ x y, B x y = B y x)
    (hinv : IsInvariantUnderAdjointAction I G B) (hL : IsSkew L) {t d : ℝ}
    (ht : IsGraphIntegral I o (joined 1) B L t)
    (hd : IsGraphIntegral I o dumbbell B L d) :
    IsKernelLoopSum I o B L 1 (-(t / 12 + d / 8)) := by
  classical
  refine (isKernelLoopSum_iff_classes (l := 1) hB hinv hL.1 hL.2 isListOfClasses_two _).2
    ⟨fun D => if D.HasNoLoop then -t else -d, fun D hD => ?_, ?_⟩
  · obtain rfl | rfl : D = joined 1 ∨ D = dumbbell := by simpa using hD
    · simpa [hasNoLoop_joined 1] using ht
    · simpa [not_hasNoLoop_dumbbell] using hd
  · rw [Finset.sum_pair joined_ne_dumbbell]
    simp only [if_pos (hasNoLoop_joined 1), if_neg not_hasNoLoop_dumbbell]
    rw [show automorphismCount (m := 2 * 1) (joined 1) = 12 from automorphismCount_values.1,
      show automorphismCount (m := 2 * 1) dumbbell = 8 from automorphismCount_values.2]
    push_cast
    ring

end KernelSum

/-! ### The values at pairs of equal points -/

section DiagonalValue

variable {M : Type} [TopologicalSpace M] [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : PrincipalBundle.{0} G M}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {N : Type} [TopologicalSpace N]
  {J : ModelWithCorners ℝ F N} [ChartedSpace N P.E] [IsManifold J ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I J} {Θ : P.flatConnections I J hP}
  {L S : P.E → P.E → (R3 × R3) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}

/-- Property: a part of the kernel that is symmetric in the indices of the Lie algebra does not
count, however singular it is at the diagonal. -/
theorem hasDiagonalValue_iff_of_sub_symmetric
    (hS : ∀ p q, P.proj p ≠ P.proj q → ∀ v ξ ζ,
      L p q v ξ ζ - S p q v ξ ζ = L p q v ζ ξ - S p q v ζ ξ)
    (h0 : ∀ p, L p p = S p p) : HasDiagonalValue Θ L ↔ HasDiagonalValue Θ S := by
  refine forall₅_congr fun U s hs x hx => forall₄_congr fun v w ξ ζ => ?_
  rw [h0]
  refine Filter.tendsto_congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hs.1.mem_nhds hx)] with y hy hyU
  have h := hS (s x) (s y) (by
    rw [(hs.2.2 x hx).1, (hs.2.2 y hyU).1]
    exact fun he => hy he.symm)
  dsimp only
  linarith [h ![(v, tangentCoordChange (𝓡 3) x y y v), (w, tangentCoordChange (𝓡 3) x y y w)] ξ ζ]

end DiagonalValue

/-! ### A kernel on the three-torus for which both graphs of order one count -/

section Torus

open FurtherNotions.GraphNamings

/-- The sum over the colourings of the slots of two vertices, as one over pairs of permutations. -/
theorem sum_colourings (X : (Fin 2 × Fin 3 → Fin 4) → ℝ) :
    ∑ c : Fin 2 × Fin 3 → Fin 4, (∏ v, (bracketInt (c (v, 0)) (c (v, 1)) (c (v, 2)) : ℝ)) * X c =
      4 * ∑ p : Fin 2 → Equiv.Perm (Fin 3), (∏ v, ((Equiv.Perm.sign (p v) : ℤ) : ℝ)) *
        X fun h => (p h.1 h.2).succ := by
  have h1 : ∀ p : Equiv.Perm (Fin 3), bracketInt (p 0).succ (p 1).succ (p 2).succ =
      2 * (Equiv.Perm.sign p : ℤ) := by decide
  have h2 : ∀ a b c : Fin 4, bracketInt a b c ≠ 0 → ∃ p : Equiv.Perm (Fin 3),
      (p 0).succ = a ∧ (p 1).succ = b ∧ (p 2).succ = c := by decide
  rw [Finset.mul_sum]
  refine (Fintype.sum_of_injective (fun (p : Fin 2 → Equiv.Perm (Fin 3)) (h : Fin 2 × Fin 3) =>
    (p h.1 h.2).succ) (fun p p' h => funext fun v => Equiv.ext fun i =>
      Fin.succ_injective _ (congrFun h (v, i))) _ _ (fun c hc => ?_) fun p => ?_).symm
  · refine mul_eq_zero_of_left (by_contra fun hne => hc ?_) _
    have hne' := Finset.prod_ne_zero_iff.1 hne
    choose p hp using fun v => h2 _ _ _ (Int.cast_ne_zero.1 (hne' v (Finset.mem_univ v)))
    refine ⟨p, funext fun ⟨v, i⟩ => ?_⟩
    fin_cases i
    exacts [(hp v).1, (hp v).2.1, (hp v).2.2]
  · simp only [h1, Fin.prod_univ_two]
    push_cast
    ring

/-- The wedge product of two linear forms. -/
def wedge (ℓ m : R3 × R3 →L[ℝ] ℝ) : (R3 × R3) [⋀^Fin 2]→L[ℝ] ℝ :=
  _root_.Manifold.wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousAlternatingMap.ofSubsingleton ℝ (R3 × R3) ℝ 0 ℓ)
    (ContinuousAlternatingMap.ofSubsingleton ℝ (R3 × R3) ℝ 0 m)

theorem wedge_apply (ℓ m : R3 × R3 →L[ℝ] ℝ) (u v : R3 × R3) :
    wedge ℓ m ![u, v] = ℓ u * m v - ℓ v * m u := by
  simp [wedge, _root_.Manifold.wedgeOneAt, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    Fin.sum_univ_two, Fin.removeNth]
  ring

/-- A coordinate of the first of two vectors. -/
def left (i : Fin 3) : R3 × R3 →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ R3 R3)

/-- A coordinate of the second of two vectors. -/
def right (i : Fin 3) : R3 × R3 →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ R3 R3)

/-- The coordinate of a quaternion. -/
def coord (i : Fin 4) : ℍ →L[ℝ] ℝ := innerSL ℝ (units4 i)

theorem coord_units (i : Fin 4) (a : Fin (finrank ℝ ℍ)) :
    coord i (unitsBasis a) = if i = place a then 1 else 0 := by
  have := pairing_basis (place.symm i) a
  simp only [unitsBasis, Basis.reindex_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
    Equiv.symm_apply_eq] at this
  simpa [unitsBasis, coord, pairing] using this

set_option maxSynthPendingDepth 3 in
/-- The kernel `dx₁ ∧ dy₁` on `i ⊗ i` and `dx₂ ∧ dx₃ + dy₂ ∧ dy₃` on `j ⊗ k - k ⊗ j`. -/
def mixedForm : (R3 × R3) [⋀^Fin 2]→L[ℝ] (ℍ →L[ℝ] ℍ →L[ℝ] ℝ) :=
  (ContinuousLinearMap.toSpanSingleton ℝ
      ((coord 1).smulRight (coord 1))).compContinuousAlternatingMap (wedge (left 0) (right 0)) +
    (ContinuousLinearMap.toSpanSingleton ℝ
      ((coord 2).smulRight (coord 3) - (coord 3).smulRight (coord 2))).compContinuousAlternatingMap
        (wedge (left 1) (left 2) + wedge (right 1) (right 2))

set_option maxSynthPendingDepth 3 in
theorem mixedForm_apply (v w : R3 × R3) (ξ ζ : ℍ) : mixedForm ![v, w] ξ ζ =
    (v.1 0 * w.2 0 - w.1 0 * v.2 0) * (coord 1 ξ * coord 1 ζ) +
      ((v.1 1 * w.1 2 - w.1 1 * v.1 2) + (v.2 1 * w.2 2 - w.2 1 * v.2 2)) *
        (coord 2 ξ * coord 3 ζ - coord 3 ξ * coord 2 ζ) := by
  have h : mixedForm ![v, w] ξ ζ = wedge (left 0) (right 0) ![v, w] * (coord 1 ξ * coord 1 ζ) +
      (wedge (left 1) (left 2) ![v, w] + wedge (right 1) (right 2) ![v, w]) *
        (coord 2 ξ * coord 3 ζ - coord 3 ξ * coord 2 ζ) := by
    simp [mixedForm]
  rw [h, wedge_apply, wedge_apply, wedge_apply]
  simp [left, right]

/-- The value of the kernel on the basis vectors `a` and `b`, as an integer. -/
def mixedInt (a b : Fin 4) (u u' v v' : Fin 3 → ℤ) : ℤ :=
  if a = 1 ∧ b = 1 then u 0 * v' 0 - v 0 * u' 0
  else if a = 2 ∧ b = 3 then u 1 * v 2 - v 1 * u 2 + (u' 1 * v' 2 - v' 1 * u' 2)
  else if a = 3 ∧ b = 2 then -(u 1 * v 2 - v 1 * u 2 + (u' 1 * v' 2 - v' 1 * u' 2)) else 0

theorem mixedForm_units (a b : Fin (finrank ℝ ℍ)) (v w : R3 × R3) (u u' t t' : Fin 3 → ℤ)
    (hu : ∀ i, v.1 i = u i) (hu' : ∀ i, v.2 i = u' i) (ht : ∀ i, w.1 i = t i)
    (ht' : ∀ i, w.2 i = t' i) :
    mixedForm ![v, w] (unitsBasis a) (unitsBasis b) = mixedInt (place a) (place b) u u' t t' := by
  rw [mixedForm_apply]
  simp only [coord_units, hu, hu', ht, ht', mixedInt]
  generalize place a = i, place b = j
  fin_cases i <;> fin_cases j <;> simp

/-- The sum in the form of the graph with the pairing `s` for this kernel, as an integer. -/
def mixedSum (s : Fin 2 × Fin 3 → Fin 2 × Fin 3) : ℤ :=
  ∑ p : Fin 2 → Equiv.Perm (Fin 3), if ∀ h, p (s h).1 (s h).2 = Equiv.swap 1 2 (p h.1 h.2) then
    (∏ v, (Equiv.Perm.sign (p v) : ℤ)) * ∑ σ : Equiv.Perm (Fin 2 × Fin 3),
      (Equiv.Perm.sign σ : ℤ) * ∏ h ∈ Finset.univ.filter (fun h => toLex h < toLex (s h)),
        mixedInt (p h.1 h.2).succ (p (s h).1 (s h).2).succ (component h.1 (σ h))
          (component (s h).1 (σ h)) (component h.1 (σ (s h))) (component (s h).1 (σ (s h)))
    else 0

theorem mixedSum_values : mixedSum (joinedSlots 1) = -96 ∧ mixedSum dumbbellSlots = 128 := by
  decide +kernel

variable {M : Type} [TopologicalSpace M] [ChartedSpace R3 M] {P : PrincipalBundle.{0} ℍˣ M}

theorem graphForm_mixed {D : Diagram (Fin 2) Empty} {s : Fin 2 × Fin 3 → Fin 2 × Fin 3}
    (hs : ⇑D.slotPair = s) (hss : ∀ h, s (s h) = h) (q : M → P.E) (x : Fin 2 → M) :
    graphForm 𝓘(ℝ, ℍ) D pairing unitsBasis (fun _ _ => mixedForm) q x
      (fun a t => slotVector t standardFrame a) =
        4 * ((2 : ℝ) ^ D.tailSlots.card)⁻¹ * mixedSum s := by
  let X : (Fin 2 × Fin 3 → Fin 4) → ℝ := fun c => ((2 : ℝ) ^ D.tailSlots.card)⁻¹ *
    ∑ σ : Equiv.Perm (Fin 2 × Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ h ∈ D.tailSlots,
      (mixedInt (c h) (c (s h)) (component h.1 (σ h))
          (component (s h).1 (σ h)) (component h.1 (σ (s h))) (component (s h).1 (σ (s h))) : ℝ)
  have h1 : graphForm 𝓘(ℝ, ℍ) D pairing unitsBasis (fun _ _ => mixedForm) q x
      (fun a t => slotVector t standardFrame a) =
      ∑ c : Fin 2 × Fin 3 → Fin 4,
        (∏ v, (bracketInt (c (v, 0)) (c (v, 1)) (c (v, 2)) : ℝ)) * X c := by
    refine Fintype.sum_equiv ((Equiv.refl _).arrowCongr place) _ _ fun c => ?_
    simp only [structureConstant_units]
    refine congrArg₂ (· * ·) rfl ?_
    simp only [edgeWedge, X, hs]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun h _ => ?_
    exact mixedForm_units _ _ _ _ _ _ _ _ (slotVector_standardFrame _ _)
      (slotVector_standardFrame _ _) (slotVector_standardFrame _ _) (slotVector_standardFrame _ _)
  rw [h1, sum_colourings, mul_assoc]
  congr 1
  simp only [mixedSum, X]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs with hp
  · rw [mul_left_comm, hs.symm]
    rfl
  · rw [mul_zero]
    refine mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ =>
      mul_eq_zero_of_right _ ?_))
    obtain ⟨h, hh, hne⟩ : ∃ h ∈ D.tailSlots, p (s h).1 (s h).2 ≠ Equiv.swap 1 2 (p h.1 h.2) := by
      push Not at hp
      obtain ⟨h, hne⟩ := hp
      by_cases hm : h ∈ D.tailSlots
      · exact ⟨h, hm, hne⟩
      · refine ⟨s h, ?_, fun e => hne ?_⟩
        · rwa [← hs, StatementNotions.AxelrodSinger.slotPair_mem_tailSlots]
        · rw [hss] at e
          rw [e, Equiv.swap_apply_self]
    refine Finset.prod_eq_zero hh (Int.cast_eq_zero.2 ?_)
    have key : ∀ a b : Fin 3, b ≠ Equiv.swap 1 2 a → ¬ (a.succ = 1 ∧ b.succ = 1) ∧
        ¬ (a.succ = 2 ∧ b.succ = 3) ∧ ¬ (a.succ = 3 ∧ b.succ = 2) := by decide
    obtain ⟨h1, h2, h3⟩ := key _ _ hne
    rw [mixedInt, if_neg h1, if_neg h2, if_neg h3]

/-- The same kernel at all pairs of points of the flat three-torus. -/
def torusKernel (_ _ : (PrincipalBundle.trivial (Manifold.FlatTorus 3) ℍˣ).E) :
    (R3 × R3) [⋀^Fin 2]→L[ℝ] (ℍ →L[ℝ] ℍ →L[ℝ] ℝ) :=
  mixedForm

theorem isSkew_torusKernel : IsSkew torusKernel := by
  refine ⟨fun p p' _ v ξ ζ => ?_, fun p v w ξ ζ => ?_⟩
  · have hv : v = ![v 0, v 1] := by
      funext i
      fin_cases i <;> rfl
    have hs : (fun i => (v i).swap) = ![(v 0).swap, (v 1).swap] := by
      funext i
      fin_cases i <;> rfl
    rw [torusKernel, torusKernel, hs, hv, mixedForm_apply, mixedForm_apply]
    simp
    ring
  · rw [torusKernel, mixedForm_apply, mixedForm_apply]
    ring

theorem isGraphIntegral_torusKernel {D : Diagram (Fin 2) Empty} {r : ℝ}
    (h : ∀ (q : Manifold.FlatTorus 3 → (PrincipalBundle.trivial (Manifold.FlatTorus 3) ℍˣ).E)
      (x : Fin 2 → Manifold.FlatTorus 3), graphForm 𝓘(ℝ, ℍ) D pairing unitsBasis torusKernel q x
        (fun a t => slotVector t standardFrame a) = r) :
    IsGraphIntegral 𝓘(ℝ, ℍ) (Manifold.FlatTorus.orientation 3) D pairing torusKernel r :=
  ⟨⟨unitsBasis, pairing_basis⟩, fun b hb q _ =>
    FurtherNotions.isIntegralOverConfigurations_flatTorus_const fun x _ => by
      rw [graphForm_orthonormal_indep (fun x y => real_inner_comm y x) hb pairing_basis]
      exact h q x⟩

/-- Value: over the flat three-torus, for the constant kernel `dx₁ ∧ dy₁` on `i ⊗ i` plus
`dx₂ ∧ dx₃ + dy₂ ∧ dy₃` on `j ⊗ k - k ⊗ j`, the six named theta graphs have the integral `-48`, the
nine named dumbbells `64`, and the sum over the graphs of order one is `48 / 12 - 64 / 8 = -4`. -/
theorem isKernelLoopSum_torus :
    (∀ D : Diagram (Fin 2) Empty, ∃ r : ℝ, (D.HasNoLoop → r = -48) ∧ (¬ D.HasNoLoop → r = 64) ∧
      IsGraphIntegral 𝓘(ℝ, ℍ) (Manifold.FlatTorus.orientation 3) D pairing torusKernel r) ∧
    IsKernelLoopSum 𝓘(ℝ, ℍ) (Manifold.FlatTorus.orientation 3) pairing torusKernel 1 (-4) := by
  have hB : ∀ x y, pairing x y = pairing y x := fun x y => real_inner_comm y x
  have ht : IsGraphIntegral 𝓘(ℝ, ℍ) (Manifold.FlatTorus.orientation 3) (joined 1) pairing
      torusKernel (-48) := isGraphIntegral_torusKernel fun q x => by
    refine (graphForm_mixed (funext (slotPair_joined 1)) (joinedSlots_joinedSlots 1) q x).trans ?_
    rw [mixedSum_values.1, show (joined 1).tailSlots.card = 3 by decide +kernel]
    norm_num
  have hd : IsGraphIntegral 𝓘(ℝ, ℍ) (Manifold.FlatTorus.orientation 3) dumbbell pairing
      torusKernel 64 := isGraphIntegral_torusKernel fun q x => by
    refine (graphForm_mixed (s := dumbbellSlots) rfl dumbbellSlots_dumbbellSlots q x).trans ?_
    rw [mixedSum_values.2, show dumbbell.tailSlots.card = 3 by decide +kernel]
    norm_num
  refine ⟨fun D => ?_, ?_⟩
  · by_cases hD : D.HasNoLoop
    · exact ⟨_, fun _ => rfl, fun h => (h hD).elim, isGraphIntegral_of_isIsomorphic hB
        AdjointFormSanity.isAdInvariant_quaternionInner isSkew_torusKernel.1 isSkew_torusKernel.2
        (isIsomorphic_joined hD) ht⟩
    · exact ⟨_, fun h => (hD h).elim, fun _ => rfl, isGraphIntegral_of_isIsomorphic hB
        AdjointFormSanity.isAdInvariant_quaternionInner isSkew_torusKernel.1 isSkew_torusKernel.2
        (isIsomorphic_dumbbell hD) hd⟩
  · have h := isKernelLoopSum_one hB AdjointFormSanity.isAdInvariant_quaternionInner
      isSkew_torusKernel ht hd
    rwa [show -(-48 / 12 + 64 / 8 : ℝ) = -4 by norm_num] at h

attribute [local instance] PrincipalBundle.trivialChartedSpace PrincipalBundle.isManifold_trivial

/-- Example: this kernel has no singular part, and for the product connection its values at equal
points are those of its smooth part. -/
theorem hasDiagonalValue_torusKernel :
    HasDiagonalValue (FurtherNotions.Propagator.productConnection (Manifold.FlatTorus 3) 𝓘(ℝ, ℍ) ℍˣ)
      torusKernel := by
  intro U s _ x _ v w ξ ζ
  refine tendsto_const_nhds.congr' ?_
  have hx : ∀ᶠ y in 𝓝[≠] x, y ∈ (extChartAt (𝓡 3) x).source :=
    nhdsWithin_le_nhds (extChartAt_source_mem_nhds x)
  filter_upwards [hx] with y hy
  rw [Manifold.FlatTorus.tangentCoordChange_eq_id hy (mem_extChartAt_source y)]
  simp only [torusKernel, mixedForm_apply, ContinuousLinearMap.id_apply]
  ring

open Classical in
/-- Non-example: with the value zero at equal points it does not have this property. -/
theorem not_hasDiagonalValue_zero :
    ¬ HasDiagonalValue (FurtherNotions.Propagator.productConnection (Manifold.FlatTorus 3) 𝓘(ℝ, ℍ) ℍˣ)
      fun p q => if (PrincipalBundle.trivial (Manifold.FlatTorus 3) ℍˣ).proj p =
        (PrincipalBundle.trivial (Manifold.FlatTorus 3) ℍˣ).proj q then 0 else torusKernel p q := by
  intro h
  let x : Manifold.FlatTorus 3 := Manifold.FlatTorus.proj 0
  have := StatementNotions.AxelrodSinger.neBot_punctured_nhds x
  have hs := FurtherNotions.Propagator.isParallelSection_const (M := Manifold.FlatTorus 3)
    (I := 𝓘(ℝ, ℍ)) (1 : ℍˣ)
  let ξ : ℍ := unitsBasis (place.symm 2)
  let ζ : ℍ := unitsBasis (place.symm 3)
  have h1 := h Set.univ _ hs x (Set.mem_univ x) (EuclideanSpace.single 1 1)
    (EuclideanSpace.single 2 1) ξ ζ
  have h2 := hasDiagonalValue_torusKernel Set.univ _ hs x (Set.mem_univ x)
    (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1) ξ ζ
  have h3 := tendsto_nhds_unique h1 (h2.congr' ?_)
  · dsimp only at h3
    rw [if_pos rfl] at h3
    simp [torusKernel, mixedForm_apply, coord_units, ξ, ζ] at h3
    norm_num at h3
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact congrArg (fun T : (R3 × R3) [⋀^Fin 2]→L[ℝ] (ℍ →L[ℝ] ℍ →L[ℝ] ℝ) =>
      (T _ ξ ζ - T _ ζ ξ) / 2) (if_neg fun e => hy e.symm).symm

open Classical in
/-- The form `dx₂ ∧ dx₃` times the inner product at distinct points of the flat three-torus, and
zero at equal points. -/
def symmetricKernel (p q : (PrincipalBundle.trivial (Manifold.FlatTorus 3) ℍˣ).E) :
    (R3 × R3) [⋀^Fin 2]→L[ℝ] (ℍ →L[ℝ] ℍ →L[ℝ] ℝ) :=
  if (PrincipalBundle.trivial (Manifold.FlatTorus 3) ℍˣ).proj p =
      (PrincipalBundle.trivial (Manifold.FlatTorus 3) ℍˣ).proj q then 0 else
    (ContinuousLinearMap.toSpanSingleton ℝ
      (innerSL ℝ : ℍ →L[ℝ] ℍ →L[ℝ] ℝ)).compContinuousAlternatingMap (wedge (left 1) (left 2))

/-- Example: so its smooth part at equal points is zero, which is not its limit there. -/
theorem hasDiagonalValue_symmetricKernel :
    HasDiagonalValue (FurtherNotions.Propagator.productConnection (Manifold.FlatTorus 3) 𝓘(ℝ, ℍ) ℍˣ)
      symmetricKernel := by
  refine (hasDiagonalValue_iff_of_sub_symmetric (S := fun _ _ => 0) (fun p q h v ξ ζ => ?_)
    fun p => if_pos rfl).2 fun U s _ x _ v w ξ ζ => ?_
  · rw [symmetricKernel, if_neg h]
    simp
    exact Or.inl (real_inner_comm ζ ξ)
  · simpa using tendsto_const_nhds

end Torus

/-! ### The contribution around a flat connection -/

section Notion

variable {M : Type} [TopologicalSpace M] [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [CompactSpace M]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : PrincipalBundle.{0} G M}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {N : Type} [TopologicalSpace N]
  {J : ModelWithCorners ℝ F N} [ChartedSpace N P.E] [IsManifold J ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I J} {Θ : P.flatConnections I J hP}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ R3 (fun x : M => TangentSpace (𝓡 3) x)}
  {o : _root_.Manifold.Orientation (𝓡 3) M} {B : LinearMap.BilinForm ℝ E}
  {L : P.E → P.E → (R3 × R3) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)} {l : ℕ} {r r' : ℝ}

omit [FiniteDimensional ℝ E] in
/-- Property: the contribution is determined by the connection, the metric, the orientation and
the inner product. -/
theorem isLoopContribution_unique (h : IsLoopContribution Θ g o B l r)
    (h' : IsLoopContribution Θ g o B l r') : r = r' := by
  obtain ⟨-, -, ⟨L, hL, hd⟩, hall⟩ := h
  exact isKernelLoopSum_unique (hall L hL hd) (h'.2.2.2 L hL hd)

omit [FiniteDimensional ℝ E] in
/-- Property: reversing the orientation of the manifold multiplies the contribution of order `l` by
`(-1)^l`, as changing the sign of the level does. -/
theorem isLoopContribution_neg_orientation :
    IsLoopContribution Θ g (-o) B l ((-1) ^ l * r) ↔ IsLoopContribution Θ g o B l r :=
  FurtherNotions.Propagator.isLoopContribution_neg_orientation

variable (Θ g o B L) in
/-- The connection `Θ` is acyclic and `L` is a propagator with its smooth part at equal points. -/
structure IsPropagatorOf : Prop where
  isAcyclic : IsAcyclic Θ
  isPropagatorKernel : IsPropagatorKernel Θ g o B L
  hasDiagonalValue : HasDiagonalValue Θ L

variable [T2Space G] [CompactSpace G]

/-- Property: the sum over the graphs of any one propagator is the contribution. -/
theorem isLoopContribution_iff_isKernelLoopSum (h : IsPropagatorOf Θ g o B L) :
    IsLoopContribution Θ g o B l r ↔ IsKernelLoopSum I o B L l r :=
  FurtherNotions.SelfLoops.isLoopContribution_iff_isKernelLoopSum h.1 h.2 h.3

/-- Property: a propagator changes sign when its two points are exchanged. -/
theorem isSkew_of_isPropagatorOf (h : IsPropagatorOf Θ g o B L) : IsSkew L :=
  ⟨fun _ _ hp v ξ ζ => AxelrodSinger.kernel_swap_eq_neg h.2 (fun _ hψ =>
    (AxelrodSinger.existsUnique_isTwistedLaplacian ⟨⟨h.2.1.1.eq⟩, h.2.1.2⟩ h.1 hψ).exists) hp v ξ ζ,
    h.3.antisymm⟩

/-- Property: so the contribution is the sum of formula (39) over the isomorphism classes of
connected trivalent graphs. -/
theorem isLoopContribution_iff_isSumOverClasses (h : IsPropagatorOf Θ g o B L) :
    IsLoopContribution Θ g o B l r ↔ IsSumOverClasses I o B L l r :=
  (isLoopContribution_iff_isKernelLoopSum h).trans
    (isKernelLoopSum_iff_isSumOverClasses h.2.1.1.eq h.2.1.2.2 (isSkew_of_isPropagatorOf h))

/-- Value: the contribution of order one is minus a twelfth of the integral of the theta graph and
minus an eighth of that of the dumbbell. -/
theorem isLoopContribution_one (h : IsPropagatorOf Θ g o B L) {t d : ℝ}
    (ht : IsGraphIntegral I o (joined 1) B L t) (hd : IsGraphIntegral I o dumbbell B L d) :
    IsLoopContribution Θ g o B 1 (-(t / 12 + d / 8)) :=
  (isLoopContribution_iff_isKernelLoopSum h).2
    (isKernelLoopSum_one h.2.1.1.eq h.2.1.2.2 (isSkew_of_isPropagatorOf h) ht hd)

end Notion

section Framed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G] {B : LinearMap.BilinForm ℝ E}

/-- The flat connection of `X`. -/
abbrev connectionOf (X : FramedFlatBundle 𝓘(ℝ, E) G) :
    X.bundle.flatConnections 𝓘(ℝ, E) (𝓡 X.dim) X.isSmooth :=
  ⟨X.form, X.mem_connections, X.isFlat⟩

/-- The metrics of the manifold of `X`. -/
abbrev MetricOf (X : FramedFlatBundle 𝓘(ℝ, E) G) : Type :=
  Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ R3
    (fun x : X.manifold.carrier => TangentSpace (𝓡 3) x)

variable {X : FramedFlatBundle 𝓘(ℝ, E) G} [ConnectedSpace X.manifold.carrier] {g : MetricOf X}

/-- Example: around an acyclic flat connection over a connected framed manifold there is a
propagator that carries its smooth part at pairs of equal points. -/
theorem exists_isPropagatorOf
    (hB : B.IsSymm ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧ IsInvariantUnderAdjointAction 𝓘(ℝ, E) G B)
    (hX : IsAcyclic (connectionOf X)) :
    ∃ L, IsPropagatorOf (connectionOf X) g X.manifold.orientation B L := by
  obtain ⟨L, hL, hd⟩ := (StatementNotions.AxelrodSinger.exists_isGraphIntegral X hB hX g).1
  exact ⟨L, hX, hL, hd⟩

/-- Property: at a pair of equal points a propagator with the smooth part `ρ` on the diagonal has to
carry the part of `ρ` that is antisymmetric in the indices of the Lie algebra. -/
theorem hasDiagonalValue_iff
    {L : X.bundle.E → X.bundle.E → (R3 × R3) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
    {ρ : X.bundle.E → R3 [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
    (hX : IsAcyclic (connectionOf X))
    (hL : IsPropagatorKernel (connectionOf X) g X.manifold.orientation B L)
    (hρ : StatementNotions.HasSmoothPartOnDiagonal (connectionOf X) B L ρ) :
    HasDiagonalValue (connectionOf X) L ↔ ∀ p v w ξ ζ,
      L p p ![(v, v), (w, w)] ξ ζ = (ρ p ![v, w] ξ ζ - ρ p ![v, w] ζ ξ) / 2 := by
  have hB := hL.1.1.eq
  obtain ⟨τ, hτ, L₀, ρ₀, hp, heq⟩ := StatementNotions.AxelrodSinger.exists_isPolarKernel_eq
    ⟨⟨hB⟩, hL.1.2⟩ X hX hL
  have h0 := StatementNotions.AxelrodSinger.antisymm_of_hasSmoothPartOnDiagonal hp hB heq hρ
  simp only [h0]
  refine ⟨fun h p v w ξ ζ =>
    StatementNotions.AxelrodSinger.eq_of_hasDiagonalValue hp hB h heq p v w ξ ζ,
    fun h U s hs x hx v w ξ ζ => ?_⟩
  rw [h]
  refine (StatementNotions.AxelrodSinger.tendsto_antisymmetric hp hB hs hx v w ξ ζ).congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hs.1.mem_nhds hx)] with y hy hyU
  rw [heq (s x) (s y) (by rw [(hs.2.2 x hx).1, (hs.2.2 y hyU).1]; exact fun he => hy he.symm)]

/-- Property: around an acyclic flat connection over a connected framed manifold there is exactly
one contribution of every positive order. -/
theorem existsUnique_isLoopContribution
    (hB : B.IsSymm ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧ IsInvariantUnderAdjointAction 𝓘(ℝ, E) G B)
    (hX : IsAcyclic (connectionOf X)) (l : ℕ) :
    ∃! r, IsLoopContribution (connectionOf X) g X.manifold.orientation B (l + 1) r :=
  StatementNotions.AxelrodSinger.existsUnique_isLoopContribution X hB hX g (Nat.le_add_left 1 l)

/-- Property: it is the amplitude `I_l^conn` of Axelrod and Singer of the connected graphs with
`l + 1` loops, with their sign and their factor `c_{V,I}`. -/
theorem isConnectedAmplitude_iff_isLoopContribution
    (hB : B.IsSymm ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧ IsInvariantUnderAdjointAction 𝓘(ℝ, E) G B)
    (hX : IsAcyclic (connectionOf X)) {l : ℕ} {r : ℝ} :
    StatementNotions.IsConnectedAmplitude (connectionOf X) g X.manifold.orientation B (l + 1) r ↔
      IsLoopContribution (connectionOf X) g X.manifold.orientation B l r :=
  FurtherNotions.SelfLoops.isConnectedAmplitude_iff_isLoopContribution rfl hX hB

/-- Property: an edge from a vertex to itself carries the self-loop contraction `J`: a propagator
gives the contribution when `J` is twice the antisymmetric part of its values at equal points. -/
theorem isLoopContribution_iff_of_isSelfLoopContraction
    {L : X.bundle.E → X.bundle.E → (R3 × R3) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
    {J : X.bundle.E → R3 [⋀^Fin 2]→L[ℝ] (E [⋀^Fin 2]→L[ℝ] ℝ)}
    (hX : IsAcyclic (connectionOf X))
    (hL : IsPropagatorKernel (connectionOf X) g X.manifold.orientation B L)
    (hJ : IsSelfLoopContraction (connectionOf X) B L J)
    (hd : ∀ p v w ξ ζ, L p p ![(v, v), (w, w)] ξ ζ - L p p ![(v, v), (w, w)] ζ ξ =
      J p ![v, w] ![ξ, ζ]) {l : ℕ} {r : ℝ} :
    IsLoopContribution (connectionOf X) g X.manifold.orientation B l r ↔
      IsKernelLoopSum 𝓘(ℝ, E) X.manifold.orientation B L l r :=
  FurtherNotions.SelfLoops.isLoopContribution_iff_of_isSelfLoopContraction rfl hX hL hJ hd

end Framed

section AbelianContribution

variable {M : Type} [TopologicalSpace M] [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [CompactSpace M] {P : PrincipalBundle.{0} ℝˣ M}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) 𝓘(ℝ, ℝ) I'} (Θ : P.flatConnections 𝓘(ℝ, ℝ) I' hP)
  (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ R3 (fun x : M => TangentSpace (𝓡 3) x))
  (o : _root_.Manifold.Orientation (𝓡 3) M) (B : LinearMap.BilinForm ℝ ℝ)

/-- Non-example: for an abelian group no number other than zero is a contribution. -/
theorem not_isLoopContribution_real (l : ℕ) {r : ℝ} (hr : r ≠ 0) :
    ¬ IsLoopContribution Θ g o B (l + 1) r := by
  rintro ⟨-, -, ⟨L, hL, hd⟩, hall⟩
  obtain ⟨J, hJ, rfl⟩ := hall L hL hd
  choose q hq using P.surjective_proj
  refine hr (mul_eq_zero_of_right _ (finsum_mem_of_eqOn_zero fun D hD => ?_))
  obtain ⟨b, hb⟩ := (hJ D hD).1
  refine ((hJ D hD).2 b hb q hq).unique (isIntegralOverConfigurations_zero fun x u => ?_)
  exact congrFun (congrFun (graphForm_real (m := 2 * l + 1) D B b L q) x) _

end AbelianContribution

section NotInvariant

/-- The inner product of the quaternions with the weight two on the last coordinate. -/
def weightedPairing : LinearMap.BilinForm ℝ ℍ :=
  pairing + (LinearMap.mul ℝ ℝ).compl₁₂ (pairing (units4 3)) (pairing (units4 3))

theorem weightedPairing_apply (x y : ℍ) :
    weightedPairing x y = x.re * y.re + x.imI * y.imI + x.imJ * y.imJ + 2 * (x.imK * y.imK) := by
  simp [weightedPairing, pairing, Quaternion.inner_def, units4_parts]
  ring

/-- It is symmetric and positive. -/
theorem isSymm_weightedPairing :
    weightedPairing.IsSymm ∧ ∀ x, x ≠ 0 → 0 < weightedPairing x x := by
  refine ⟨⟨fun x y => by simp [weightedPairing_apply, mul_comm]⟩, fun x hx => ?_⟩
  have h : 0 < inner ℝ x x := real_inner_self_pos.2 hx
  rw [Quaternion.inner_def] at h
  simp at h
  rw [weightedPairing_apply]
  nlinarith [mul_self_nonneg x.imK]

variable {M : Type} [TopologicalSpace M] [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
  [CompactSpace M] {P : PrincipalBundle.{0} ℍˣ M}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) 𝓘(ℝ, ℍ) I'} (Θ : P.flatConnections 𝓘(ℝ, ℍ) I' hP)
  (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ R3 (fun x : M => TangentSpace (𝓡 3) x))
  (o : _root_.Manifold.Orientation (𝓡 3) M)

/-- Non-example: for an inner product that is not invariant under the adjoint action there is no
contribution. -/
theorem not_isLoopContribution_weightedPairing (l : ℕ) (r : ℝ) :
    ¬ IsLoopContribution Θ g o weightedPairing l r := by
  intro h
  have hz : (1 + units4 1 : ℍ) ≠ 0 := fun h0 => by
    simpa [units4_parts] using congrArg (fun z : ℍ => z.re) h0
  have hu : @id ℍ (LieGroup.adjoint 𝓘(ℝ, ℍ) ℍˣ (Units.mk0 _ hz) (units4 2)) = units4 3 := by
    refine (LieGroup.adjoint_units_apply (Units.mk0 _ hz) (units4 2)).trans ?_
    rw [Units.mul_inv_eq_iff_eq_mul]
    ext <;> simp [units4_parts]
  have h1 : weightedPairing (units4 3) (units4 3) = weightedPairing (units4 2) (units4 2) :=
    (congrArg₂ (fun a b : ℍ => weightedPairing a b) hu hu).symm.trans
      (h.1.2.2 (Units.mk0 _ hz) (units4 2) (units4 2))
  simp [weightedPairing_apply, units4_parts] at h1

end NotInvariant

section EmptyManifold

/-- The trivial bundle of the units of `ℝ` over the manifold without points. -/
abbrev emptyBundle : PrincipalBundle.{0} ℝˣ Empty :=
  PrincipalBundle.trivial Empty ℝˣ

/-- The atlas without charts. -/
local instance emptyChartedSpace : ChartedSpace R3 Empty := ChartedSpace.empty R3 Empty

local instance emptyIsManifold : IsManifold (𝓡 3) ∞ Empty := IsManifold.empty _

/-- The charts of the product. -/
local instance emptyBundleChartedSpace : ChartedSpace (ModelProd R3 ℝ) emptyBundle.E :=
  inferInstanceAs (ChartedSpace (ModelProd R3 ℝ) (Empty × ℝˣ))

local instance emptyBundleIsManifold : IsManifold ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞ emptyBundle.E :=
  inferInstanceAs (IsManifold ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞ (Empty × ℝˣ))

theorem isInvariant_mul_real :
    IsInvariantUnderAdjointAction 𝓘(ℝ, ℝ) ℝˣ (LinearMap.mul ℝ ℝ) := fun g x y => by
  have h : ∀ z : ℝ, @id ℝ (LieGroup.adjoint 𝓘(ℝ, ℝ) ℝˣ g z) = z := fun z =>
    (LieGroup.adjoint_units_apply g z).trans
      (by rw [mul_comm (g : ℝ) z, mul_assoc, Units.mul_inv, mul_one])
  exact congrArg₂ (fun a b : ℝ => a * b) (h x) (h y)

/-- Value: over the manifold without points, for the units of `ℝ` with the product, the
contribution of every positive order exists and is zero, and no other number is one. -/
theorem isLoopContribution_empty_iff
    (hP : emptyBundle.IsSmooth (𝓡 3) 𝓘(ℝ, ℝ) ((𝓡 3).prod 𝓘(ℝ, ℝ)))
    (Θ : emptyBundle.flatConnections 𝓘(ℝ, ℝ) ((𝓡 3).prod 𝓘(ℝ, ℝ)) hP)
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ R3 (fun x : Empty => TangentSpace (𝓡 3) x))
    (o : _root_.Manifold.Orientation (𝓡 3) Empty) (l : ℕ) (r : ℝ) :
    IsLoopContribution Θ g o (LinearMap.mul ℝ ℝ) (l + 1) r ↔ r = 0 := by
  refine ⟨fun h => by_contra fun hr => not_isLoopContribution_real Θ g o _ l hr h, ?_⟩
  rintro rfl
  have hB : (LinearMap.mul ℝ ℝ : LinearMap.BilinForm ℝ ℝ).IsSymm ∧
      (∀ x : ℝ, x ≠ 0 → 0 < LinearMap.mul ℝ ℝ x x) ∧
        IsInvariantUnderAdjointAction 𝓘(ℝ, ℝ) ℝˣ (LinearMap.mul ℝ ℝ) :=
    ⟨⟨fun x y => mul_comm x y⟩, fun x hx => mul_self_pos.2 hx, isInvariant_mul_real⟩
  refine ⟨hB, ⟨fun η _ _ => funext fun p => (p : Empty × ℝˣ).1.elim, fun k η _ _ => ⟨0,
      ⟨fun _ p => (p : Empty × ℝˣ).1.elim, fun _ _ _ x => x.elim⟩, fun _ _ _ x => x.elim⟩⟩,
    ⟨fun _ _ => 0, ⟨hB, fun _ _ p => (p : Empty × ℝˣ).1.elim, fun _ _ _ _ _ _ p₀ => p₀.1.elim,
      fun _ _ _ _ _ _ _ _ p => (p : Empty × ℝˣ).1.elim⟩, fun _ _ _ x => x.elim⟩, fun L _ _ => ?_⟩
  have h1 : finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  refine ⟨fun _ => 0, fun D _ => ⟨⟨(Basis.singleton (Fin 1) ℝ).reindex (finCongr h1.symm),
    fun i j => ?_⟩, fun b _ q _ => isIntegralOverConfigurations_zero fun x u => ?_⟩, by simp⟩
  · rw [if_pos (Fin.ext (by omega))]
    simp
  · exact congrFun (congrFun (graphForm_real (m := 2 * l + 1) D _ b L q) x) _

end EmptyManifold

section Sphere

/-- The three-sphere. -/
abbrev S3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The trivial bundle of a group of dimension zero over the three-sphere. -/
abbrev pointBundle : PrincipalBundle.{0} (Fin 0 → ℝ)ˣ S3 :=
  PrincipalBundle.trivial S3 (Fin 0 → ℝ)ˣ

/-- The charts of the product. -/
local instance pointBundleChartedSpace : ChartedSpace (ModelProd R3 (Fin 0 → ℝ)) pointBundle.E :=
  inferInstanceAs (ChartedSpace (ModelProd R3 (Fin 0 → ℝ)) (S3 × (Fin 0 → ℝ)ˣ))

local instance pointBundleIsManifold :
    IsManifold ((𝓡 3).prod 𝓘(ℝ, Fin 0 → ℝ)) ∞ pointBundle.E :=
  inferInstanceAs (IsManifold ((𝓡 3).prod 𝓘(ℝ, Fin 0 → ℝ)) ∞ (S3 × (Fin 0 → ℝ)ˣ))

theorem isSmooth_pointBundle :
    pointBundle.IsSmooth (𝓡 3) 𝓘(ℝ, Fin 0 → ℝ) ((𝓡 3).prod 𝓘(ℝ, Fin 0 → ℝ)) :=
  ⟨contMDiff_fst (M := S3) (N := (Fin 0 → ℝ)ˣ),
    fun b => ⟨{ toOpenPartialHomeomorph :=
                  (Homeomorph.refl (S3 × (Fin 0 → ℝ)ˣ)).toOpenPartialHomeomorph
                baseSet := Set.univ
                open_baseSet := isOpen_univ
                source_eq := rfl
                target_eq := by simp
                proj_toFun := fun _ _ => rfl }, Set.mem_univ b, fun _ _ _ => rfl,
      contMDiffOn_id (M := S3 × (Fin 0 → ℝ)ˣ), contMDiffOn_id (M := S3 × (Fin 0 → ℝ)ˣ)⟩,
    ((contMDiff_fst.comp contMDiff_fst).prodMk
      ((contMDiff_snd.comp contMDiff_fst).mul contMDiff_snd) :
      ContMDiff (((𝓡 3).prod 𝓘(ℝ, Fin 0 → ℝ)).prod 𝓘(ℝ, Fin 0 → ℝ))
        ((𝓡 3).prod 𝓘(ℝ, Fin 0 → ℝ)) ∞
        fun x : (S3 × (Fin 0 → ℝ)ˣ) × (Fin 0 → ℝ)ˣ => (x.1.1, x.1.2 * x.2))⟩

theorem zero_mem_flatConnections :
    (0 : ∀ p : pointBundle.E, TangentSpace ((𝓡 3).prod 𝓘(ℝ, Fin 0 → ℝ)) p →L[ℝ]
      GroupLieAlgebra 𝓘(ℝ, Fin 0 → ℝ) (Fin 0 → ℝ)ˣ) ∈
      pointBundle.flatConnections 𝓘(ℝ, Fin 0 → ℝ) ((𝓡 3).prod 𝓘(ℝ, Fin 0 → ℝ))
        isSmooth_pointBundle := by
  refine ⟨⟨?_, fun a p v => ?_, fun p ξ => ?_⟩, fun p v w => ?_⟩
  · exact contMDiff_const (c := (0 : Fin 0 → ℝ))
  all_goals exact funext fun i => i.elim0

/-- Example: over the three-sphere, for a group of dimension zero, the flat connection is acyclic
and the contribution of every positive order exists and is zero. -/
theorem isLoopContribution_sphere_zero
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ R3 (fun x : S3 => TangentSpace (𝓡 3) x))
    (o : _root_.Manifold.Orientation (𝓡 3) S3) (B : LinearMap.BilinForm ℝ (Fin 0 → ℝ)) (l : ℕ) :
    IsLoopContribution (⟨0, zero_mem_flatConnections⟩ :
      pointBundle.flatConnections 𝓘(ℝ, Fin 0 → ℝ) ((𝓡 3).prod 𝓘(ℝ, Fin 0 → ℝ))
        isSmooth_pointBundle) g o B (l + 1) 0 := by
  have hB : LinearMap.IsSymm B ∧ (∀ x, x ≠ 0 → 0 < B x x) ∧
      IsInvariantUnderAdjointAction 𝓘(ℝ, Fin 0 → ℝ) (Fin 0 → ℝ)ˣ B :=
    ⟨⟨fun x y => by simp [Subsingleton.elim x y]⟩, fun x hx => absurd (Subsingleton.elim x 0) hx,
      fun a x y => congrArg₂ (fun u v => B u v) (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
  refine ⟨hB, ⟨fun η _ _ => funext fun p => ?_, fun k η _ _ =>
      ⟨0, ⟨fun a p v => ?_, fun U s _ x₀ => ?_⟩, fun U s _ x _ => ?_⟩⟩, ⟨fun _ _ => 0, ?_, ?_⟩, ?_⟩
  · ext v i
    exact i.elim0
  · exact funext fun i => i.elim0
  · refine (contDiff_const (c := (0 : R3 [⋀^Fin k]→L[ℝ] (Fin 0 → ℝ)))).contDiffOn.congr
      fun z _ => ?_
    ext v i
    exact i.elim0
  · ext v i
    exact i.elim0
  · refine ⟨hB, fun _ _ _ _ _ _ _ => rfl, fun U W s t _ _ p₀ => ?_, ?_⟩
    · refine (contDiffOn_const (c := 0)).congr fun z _ => ?_
      ext v a b
      rfl
    · intro k φ ψ η _ _ _ _ p ξ v q _
      rw [show B (η p v) ξ = 0 by
        rw [show η p v = (0 : Fin 0 → ℝ) from Subsingleton.elim _ _, map_zero,
          LinearMap.zero_apply]]
      exact isIntegralOverConfigurations_zero fun y u => by simp [kernelPairing]
  · exact fun U s _ x _ v w ξ ζ => by simpa using tendsto_const_nhds
  · intro L _ _
    have he : IsEmpty (Fin (finrank ℝ (Fin 0 → ℝ))) := by
      rw [finrank_fin_fun]
      infer_instance
    refine ⟨fun _ => 0, fun D _ => ⟨⟨finBasis ℝ _, fun i => isEmptyElim i⟩, fun b _ q _ =>
      isIntegralOverConfigurations_zero fun x u => ?_⟩, by simp⟩
    have : IsEmpty (Fin (2 * (l + 1)) × Fin 3 → Fin (finrank ℝ (Fin 0 → ℝ))) :=
      ⟨fun c => he.false (c (⟨0, by omega⟩, 0))⟩
    exact Finset.sum_of_isEmpty _

end Sphere

/-! ### The half twisted bundle of the three-torus -/

section HalfTwist

/-- On a line all bilinear forms are symmetric. -/
theorem bilinear_comm {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (hV : finrank ℝ V = 1)
    (T : V →L[ℝ] V →L[ℝ] ℝ) (ξ ζ : V) : T ξ ζ = T ζ ξ := by
  obtain ⟨e, -, he⟩ := finrank_eq_one_iff'.1 hV
  obtain ⟨a, rfl⟩ := he ξ
  obtain ⟨b, rfl⟩ := he ζ
  simp only [map_smul, smul_apply, smul_eq_mul]
  ring

open HalfTwistTorus StatementNotions.AxelrodSinger in
/-- For the isometries of the circle a propagator has smooth part zero. -/
theorem exists_hasDiagonalValue {P : PrincipalBundle.{0} CircleFlip (Manifold.FlatTorus 3)}
    {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]
    {hP : P.IsSmooth (𝓡 3) groupModel I'} {Θ : P.flatConnections groupModel I' hP}
    {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ R3
      (fun x : Manifold.FlatTorus 3 => TangentSpace (𝓡 3) x)}
    {o : _root_.Manifold.Orientation (𝓡 3) (Manifold.FlatTorus 3)}
    {L : P.E → P.E → (R3 × R3) [⋀^Fin 2]→L[ℝ] (R1 × E₀ →L[ℝ] R1 × E₀ →L[ℝ] ℝ)}
    (hL : IsPropagatorKernel Θ g o adInnerForm L) :
    ∃ L', IsPropagatorKernel Θ g o adInnerForm L' ∧ HasDiagonalValue Θ L' := by
  refine ⟨withDiagonal groupModel L 0, isPropagatorKernel_congr hL (withDiagonal_equivariant hL.2.1)
    fun p q h => withDiagonal_of_ne h, fun U s _ x _ v w ξ ζ => ?_⟩
  rw [withDiagonal_self fun _ _ _ _ _ => rfl]
  refine tendsto_const_nhds.congr fun y => Eq.symm ?_
  exact (congrArg (· / 2) (sub_eq_zero.2 (bilinear_comm (by simp) _ ξ ζ))).trans (zero_div 2)

open HalfTwistTorus in
/-- Example: over the three-torus, for the isometries of the circle, the connection is acyclic, a
propagator that is not zero exists and the contribution of every positive order exists and is
zero, the Lie algebra being abelian. -/
theorem isLoopContribution_halfTwistTorus (l : ℕ) :
    IsLoopContribution connection (Manifold.FlatTorus.metric 3) (Manifold.FlatTorus.orientation 3)
        adInnerForm (l + 1) 0 ∧
      ∃ L, IsPropagatorKernel connection (Manifold.FlatTorus.metric 3)
        (Manifold.FlatTorus.orientation 3) adInnerForm L ∧ L ≠ 0 := by
  obtain ⟨L, hL, hne⟩ := AdjointFormSanity.exists_isPropagatorKernel_halfTwistTorus.2
  refine ⟨⟨hL.1, HalfTwistTorus.isAcyclic_connection, exists_hasDiagonalValue hL, fun L' _ _ =>
    ⟨fun _ => 0, fun D _ => ⟨?_, fun b _ q _ => isIntegralOverConfigurations_zero fun x u => ?_⟩,
      by simp⟩⟩, L, hL, hne⟩
  · have hd : finrank ℝ (R1 × E₀) = 1 := by simp
    have : Unique (Fin (finrank ℝ (R1 × E₀))) := (finCongr hd).unique
    have hv : ((EuclideanSpace.single (0 : Fin 1) (1 : ℝ), 0) : R1 × E₀) ≠ 0 := fun h =>
      one_ne_zero (α := ℝ) (by
        simpa using congrArg (fun w : R1 × E₀ => w.1 0) h)
    refine ⟨FiniteDimensional.basisSingleton _ hd _ hv, fun i j => ?_⟩
    rw [if_pos (Subsingleton.elim i j), FiniteDimensional.basisSingleton_apply,
      FiniteDimensional.basisSingleton_apply, adInnerForm_apply]
    simp
  · have hs : ∀ i j k, structureConstant HalfTwistTorus.groupModel
        (G := HalfTwistTorus.CircleFlip) adInnerForm b i j k = 0 := fun i j k =>
      (congrArg (fun z : R1 × E₀ => adInnerForm (b i) z)
        (HalfTwistTorus.lie_eq_zero _ _)).trans (map_zero _)
    exact Finset.sum_eq_zero fun c _ => mul_eq_zero_of_left
      (Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin (2 * (l + 1)))) (hs _ _ _)) _

attribute [local instance] PrincipalBundle.trivialChartedSpace PrincipalBundle.isManifold_trivial

open HalfTwistTorus in
local instance continuousMul_circleFlip : ContinuousMul CircleFlip :=
  (topologicalGroup_of_lieGroup groupModel ∞).toContinuousMul

open HalfTwistTorus in
/-- The connections of the trivial bundle of this group over the three-torus. -/
abbrev TorusConnection : Type :=
  (PrincipalBundle.trivial (Manifold.FlatTorus 3) CircleFlip).flatConnections groupModel
    ((𝓡 3).prod groupModel) (PrincipalBundle.isSmooth_trivial (𝓡 3) groupModel _ _)

open HalfTwistTorus in
/-- Non-example: on the trivial bundle of this group there is a flat connection with a propagator
whose sums over the graphs are zero, and no number is its contribution: it is not acyclic. -/
theorem exists_not_isLoopContribution (l : ℕ) :
    ∃ (Θ : TorusConnection) (L : _), HasDiagonalValue Θ L ∧
      IsPropagatorKernel Θ (Manifold.FlatTorus.metric 3) (Manifold.FlatTorus.orientation 3)
        adInnerForm L ∧
      IsKernelLoopSum groupModel (Manifold.FlatTorus.orientation 3) adInnerForm L (l + 1) 0 ∧
      ∀ r, ¬ IsLoopContribution Θ (Manifold.FlatTorus.metric 3) (Manifold.FlatTorus.orientation 3)
        adInnerForm (l + 1) r := by
  obtain ⟨⟨L, hL⟩, h0, h⟩ := FurtherNotions.Propagator.torus_not_isLoopContribution l
  obtain ⟨L', hL', hd⟩ := exists_hasDiagonalValue hL
  exact ⟨_, L', hd, hL', h0 L' hL', h⟩

end HalfTwist

/-! ### Contributions that depend on the metric -/

section Quaternions

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.lieGroup_infty_unitSphere Quaternion.lieGroup_three_unitSphere

/-- Example: over a rational homology sphere there is an acyclic flat connection of the group of
unit quaternions whose contribution of order one exists and depends on the metric; so it is not
always zero. -/
theorem exists_isLoopContribution_ne :
    ∃ (X : FramedFlatBundle (𝓡 3) (Metric.sphere (0 : ℍ) 1)) (B : LinearMap.BilinForm ℝ R3)
      (g g' : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ R3
        (fun x : X.manifold.carrier => TangentSpace (𝓡 3) x)) (r r' : ℝ),
      Manifold3.IsRationalHomologySphere (𝓡 3) X.manifold.carrier ∧ r ≠ r' ∧
      IsLoopContribution (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩ g
        X.manifold.orientation B 1 r ∧
      IsLoopContribution (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩ g'
        X.manifold.orientation B 1 r' := by
  obtain ⟨X, g, g', r, r', hX, h, h', hne⟩ := Checks.LoopContribution.exists_ne
  exact ⟨X, StatementNotions.Berger.bilin, g, g', r, r', hX, hne, h, h'⟩

/-- Example: over a quotient of the three-sphere there is a contribution of order one that is not
the sum over the graphs without an edge from a vertex to itself. -/
theorem exists_isLoopContribution_ne_looplessContribution :
    ∃ (X : FramedFlatBundle (𝓡 3) (Metric.sphere (0 : ℍ) 1)) (B : LinearMap.BilinForm ℝ R3)
      (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ R3
        (fun x : X.manifold.carrier => TangentSpace (𝓡 3) x)) (r r' : ℝ), r ≠ r' ∧
      IsLoopContribution (hP := X.isSmooth) ⟨X.form, X.mem_connections, X.isFlat⟩ g
        X.manifold.orientation B 1 r ∧
      FurtherNotions.SelfLoops.IsLooplessContribution (hP := X.isSmooth)
        ⟨X.form, X.mem_connections, X.isFlat⟩ g X.manifold.orientation B 1 r' := by
  obtain ⟨X, g, r, r', -, h, h', hne⟩ :=
    StatementNotions.Berger.exists_loopContribution_ne_looplessContribution
  exact ⟨X, StatementNotions.Berger.bilin, g, r, r', hne, h, h'⟩

end Quaternions

end Gauge.LoopContributionSanity

end
