import Canon.Algebra.Vertex.FreeBoson.ModularInvariantState
import Canon.Lemmas.ComplementaryLemmas.TorusState.Bracket
import Canon.Lemmas.ComplementaryLemmas.TorusState.GaussianEquation
import Canon.Lemmas.ComplementaryLemmas.TorusState.Partition
import Canon.Lemmas.ComplementaryLemmas.TorusState.Relation

noncomputable section

open Complex ConformalFieldTheory
open scoped Real

namespace FreeBoson

section AnySurface

variable {g : ℕ} {V V' X H : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [AddCommGroup H]
  {J : VertexOperator ℂ V} {Jb : VertexOperator ℂ V'} {c : BoundaryCoordinates X 1}
  {ι : H →+ H →+ ℤ} {loop : H → ℝ → X} {A B : Fin g → H}

/-- The current smeared against a function of `H⁰(Σ - Q)` annihilates the chiral states. -/
theorem ChiralStateFamily.apply_smear_of_mem (s : ChiralStateFamily J c ι loop A B) (p : Fin g → ℂ)
    {f : LaurentSeries ℂ} (hf : f ∈ RiemannSurface.laurentSubspace c) (v : V) :
    (s.state p : Module.Dual ℂ V) (VertexOperator.smear J f v) = 0 := by
  have h := (Submodule.mem_inf.1 (s.state p).2).1
  simp only [VertexOperator.vacuumSpace, VertexOperator.annihilatedStates, Submodule.mem_iInf] at h
  exact LinearMap.congr_fun (LinearMap.mem_ker.1 (h f hf)) v

/-- (7.108): the modes of `A_i` act by the loop momentum `p_i`. -/
theorem ChiralStateFamily.apply_smear_A (s : ChiralStateFamily J c ι loop A B) (p : Fin g → ℂ)
    {i : Fin g} {G : LaurentSeries ℂ}
    (hG : G ∈ RiemannSurface.integralCycleModes c ι loop (A i)) (v : V) :
    (s.state p : Module.Dual ℂ V) (VertexOperator.smear J G v) =
      p i * (s.state p : Module.Dual ℂ V) v := by
  have h := (Submodule.mem_inf.1 (s.state p).2).2
  simp only [Submodule.mem_iInf] at h
  exact LinearMap.congr_fun (Module.End.mem_eigenspace_iff.1 (h i G hG)) v

/-- The antiholomorphic current smeared against the conjugate of a function of `H⁰(Σ - Q)`
annihilates the antiholomorphic chiral states. -/
theorem AntichiralStateFamily.apply_smear_of_mem (s : AntichiralStateFamily Jb c ι loop A B)
    (p : Fin g → ℂ) {f : LaurentSeries ℂ} (hf : f ∈ RiemannSurface.laurentSubspace c) (v : V') :
    (s.state p : Module.Dual ℂ V') (VertexOperator.smear Jb (f.map (starRingEnd ℂ)) v) = 0 := by
  have h := (Submodule.mem_inf.1 (s.state p).2).1
  simp only [Submodule.mem_iInf] at h
  exact LinearMap.congr_fun (LinearMap.mem_ker.1 (h f hf)) v

/-- The conjugate modes of `A_i` act by the loop momentum `p̄_i`. -/
theorem AntichiralStateFamily.apply_smear_A (s : AntichiralStateFamily Jb c ι loop A B)
    (p : Fin g → ℂ) {i : Fin g} {G : LaurentSeries ℂ}
    (hG : G ∈ RiemannSurface.integralCycleModes c ι loop (A i)) (v : V') :
    (s.state p : Module.Dual ℂ V') (VertexOperator.smear Jb (G.map (starRingEnd ℂ)) v) =
      p i * (s.state p : Module.Dual ℂ V') v := by
  have h := (Submodule.mem_inf.1 (s.state p).2).2
  simp only [Submodule.mem_iInf] at h
  exact LinearMap.congr_fun (Module.End.mem_eigenspace_iff.1 (h i G hG)) v

/-- The coefficient of (7.109) is the bracket: if a mode `F` of `B_i` and a mode `G` of `A_i` satisfy
`a[F] a[G] - a[G] a[F] = κ` on the bras, then `κ = (2πi)⁻¹`. -/
theorem ChiralStateFamily.bracket_eq (s : ChiralStateFamily J c ι loop A B) {i : Fin g}
    {F G : LaurentSeries ℂ} (hF : F ∈ RiemannSurface.integralCycleModes c ι loop (B i))
    (hG : G ∈ RiemannSurface.integralCycleModes c ι loop (A i)) {κ : ℂ}
    (hκ : ∀ v, VertexOperator.smear J F (VertexOperator.smear J G v) -
      VertexOperator.smear J G (VertexOperator.smear J F v) = κ • v) : κ = (2 * π * I)⁻¹ := by
  obtain ⟨v, hv⟩ : ∃ v, (s.state 0 : Module.Dual ℂ V) v ≠ 0 := by
    by_contra! h
    exact s.state_ne_zero 0 (LinearMap.ext h)
  have h1 := congrArg (s.state 0 : Module.Dual ℂ V) (hκ v)
  have h2 : DifferentiableAt ℂ
      (fun t => (s.state (Function.update 0 i t) : Module.Dual ℂ V) v) (0 : ℂ) :=
    (s.differentiable v _).comp 0 (hasDerivAt_update 0 i 0).differentiableAt
  have h3 : (fun t => (s.state (Function.update 0 i t) : Module.Dual ℂ V)
      (VertexOperator.smear J G v)) =
        fun t => t * (s.state (Function.update 0 i t) : Module.Dual ℂ V) v := funext fun t => by
    rw [s.apply_smear_A _ hG, Function.update_self]
  rw [map_sub, s.smear_B 0 i F hF, h3, s.apply_smear_A 0 hG, Pi.zero_apply, zero_mul, sub_zero,
    ((hasDerivAt_id' (0 : ℂ)).fun_mul h2.hasDerivAt).deriv, one_mul, zero_mul, add_zero,
    map_smul, smul_eq_mul] at h1
  have h4 : Function.update (0 : Fin g → ℂ) i 0 = 0 := Function.update_eq_self i 0
  rw [h4] at h1
  exact (mul_right_cancel₀ hv h1).symm

/-- `F` is a combination of modes of the `A`-cycles with the coefficients `τ_j`, up to a function of
`H⁰(Σ - Q)` and a series without terms of degree `≤ 0`. On a surface with period matrix `τ` this is
so for a mode of `B_i` and `τ_ij`: the last series is the expansion at `Q` of the integral of the
normalised holomorphic form `ω_i`. -/
def IsPeriodRelation (c : BoundaryCoordinates X 1) (ι : H →+ H →+ ℤ) (loop : H → ℝ → X)
    (A : Fin g → H) (τ : Fin g → ℂ) (F : LaurentSeries ℂ) : Prop :=
  ∃ (G : Fin g → LaurentSeries ℂ) (f u : LaurentSeries ℂ),
    (∀ j, G j ∈ RiemannSurface.integralCycleModes c ι loop (A j)) ∧
      f ∈ RiemannSurface.laurentSubspace c ∧ (∀ n ≤ 0, u.coeff n = 0) ∧
        F = ∑ j, τ j • G j + f + u

/-- A current smeared against a series without terms of degree `≤ 0` annihilates a vacuum. -/
theorem smear_apply_vacuum {v : V} (hv : ∀ n : ℤ, 0 < n → VertexOperator.ncoeff J n v = 0)
    {u : LaurentSeries ℂ} (hu : ∀ n ≤ 0, u.coeff n = 0) : VertexOperator.smear J u v = 0 := by
  rw [ComplementaryLemmas.TorusState.smear_apply J u v (N := 1) (M := 1) (fun i hi => hu i (by omega))
    fun i hi => hv i (by omega)]
  simp

/-- **The vacuum component of a chiral state** is the Gaussian `exp(iπ p·τ·p)` of the period matrix,
for any genus. -/
theorem ChiralStateFamily.apply_vacuum (s : ChiralStateFamily J c ι loop A B)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : ∀ i, ∃ F ∈ RiemannSurface.integralCycleModes c ι loop (B i),
      IsPeriodRelation c ι loop A (τ i) F)
    {v : V} (hv : ∀ n : ℤ, 0 < n → VertexOperator.ncoeff J n v = 0) (p : Fin g → ℂ) :
    (s.state p : Module.Dual ℂ V) v =
      (s.state 0 : Module.Dual ℂ V) v * cexp (π * I * ∑ i, ∑ j, p i * τ i j * p j) := by
  have h := ComplementaryLemmas.eq_mul_exp_of_deriv_update (s.differentiable v)
    (T := fun i j => π * I * τ i j) (fun p i => ?_) p
  · rw [h, Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · obtain ⟨F, hF, G, f, u, hG, hf, hu, rfl⟩ := hτ i
    have h1 := s.smear_B p i _ hF v
    have h2 : VertexOperator.smear J (∑ j, τ i j • G j + f + u) v =
        ∑ j, τ i j • VertexOperator.smear J (G j) v + VertexOperator.smear J f v +
          VertexOperator.smear J u v := by
      have h3 : ComplementaryLemmas.TorusState.smearₗ J (∑ j, τ i j • G j + f + u) =
          ∑ j, τ i j • ComplementaryLemmas.TorusState.smearₗ J (G j) +
            ComplementaryLemmas.TorusState.smearₗ J f + ComplementaryLemmas.TorusState.smearₗ J u := by
        rw [map_add, map_add, map_sum]
        simp only [map_smul]
      refine (LinearMap.congr_fun h3 v).trans ?_
      rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.sum_apply]
      rfl
    rw [h2, smear_apply_vacuum hv hu, add_zero, map_add, s.apply_smear_of_mem p hf, add_zero,
      map_sum, eq_comm, inv_mul_eq_iff_eq_mul₀ Complex.two_pi_I_ne_zero] at h1
    rw [h1, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, s.apply_smear_A p (hG j), smul_eq_mul]
    ring

/-- **The vacuum component of an antiholomorphic chiral state** is the Gaussian `exp(-iπ p̄·τ̄·p̄)`,
for any genus. -/
theorem AntichiralStateFamily.apply_vacuum (s : AntichiralStateFamily Jb c ι loop A B)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : ∀ i, ∃ F ∈ RiemannSurface.integralCycleModes c ι loop (B i),
      IsPeriodRelation c ι loop A (τ i) F)
    {v : V'} (hv : ∀ n : ℤ, 0 < n → VertexOperator.ncoeff Jb n v = 0) (p : Fin g → ℂ) :
    (s.state p : Module.Dual ℂ V') v = (s.state 0 : Module.Dual ℂ V') v *
      cexp (-(π * I * ∑ i, ∑ j, p i * starRingEnd ℂ (τ i j) * p j)) := by
  have h := ComplementaryLemmas.eq_mul_exp_of_deriv_update (s.differentiable v)
    (T := fun i j => -(π * I * starRingEnd ℂ (τ i j))) (fun p i => ?_) p
  · rw [h, Finset.mul_sum, ← Finset.sum_neg_distrib]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  · obtain ⟨F, hF, G, f, u, hG, hf, hu, rfl⟩ := hτ i
    have h1 := s.smear_B p i _ hF v
    have h2 : VertexOperator.smear Jb ((∑ j, τ i j • G j + f + u).map (starRingEnd ℂ)) v =
        ∑ j, starRingEnd ℂ (τ i j) • VertexOperator.smear Jb ((G j).map (starRingEnd ℂ)) v +
          VertexOperator.smear Jb (f.map (starRingEnd ℂ)) v +
            VertexOperator.smear Jb (u.map (starRingEnd ℂ)) v := by
      have h3 : (∑ j, τ i j • G j + f + u).map (starRingEnd ℂ) =
          ∑ j, starRingEnd ℂ (τ i j) • (G j).map (starRingEnd ℂ) + f.map (starRingEnd ℂ) +
            u.map (starRingEnd ℂ) := by
        ext n
        simp [HahnSeries.coeff_sum]
      have h4 := congrArg (ComplementaryLemmas.TorusState.smearₗ Jb) h3
      rw [map_add, map_add, map_sum] at h4
      simp only [map_smul] at h4
      refine (LinearMap.congr_fun h4 v).trans ?_
      rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.sum_apply]
      rfl
    have h3 : ∀ n ≤ 0, (u.map (starRingEnd ℂ)).coeff n = 0 := fun n hn => by
      rw [HahnSeries.map_coeff, hu n hn, map_zero]
    rw [h2, smear_apply_vacuum hv h3, add_zero, map_add, s.apply_smear_of_mem p hf, add_zero,
      map_sum, eq_comm, neg_mul, neg_eq_iff_eq_neg,
      inv_mul_eq_iff_eq_mul₀ Complex.two_pi_I_ne_zero] at h1
    rw [h1, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, s.apply_smear_A p (hG j), smul_eq_mul]
    ring

/-- **The vacuum component of the modular-invariant state** is the classical partition function
`Z_cl(R) = Σ exp(iπ(p·τ·p - p̄·τ̄·p̄))` of the surface, up to the overall constants. -/
theorem modularInvariantState_vacuum (R : ℝ) (s : ChiralStateFamily J c ι loop A B)
    (sb : AntichiralStateFamily Jb c ι loop A B) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : ∀ i, ∃ F ∈ RiemannSurface.integralCycleModes c ι loop (B i),
      IsPeriodRelation c ι loop A (τ i) F)
    {x : V} (hx : ∀ n : ℤ, 0 < n → VertexOperator.ncoeff J n x = 0)
    {y : V'} (hy : ∀ n : ℤ, 0 < n → VertexOperator.ncoeff Jb n y = 0) :
    modularInvariantState R s sb x y =
      (s.state 0 : Module.Dual ℂ V) x * (sb.state 0 : Module.Dual ℂ V') y *
        classicalPartitionFunction R τ := by
  rw [modularInvariantState, classicalPartitionFunction, ← tsum_mul_left]
  refine tsum_congr fun p => ?_
  rw [s.apply_vacuum hτ hx, sb.apply_vacuum hτ hy, sub_eq_add_neg, Complex.exp_add]
  ring

/-- In genus zero there are no momenta: `|Σ⟩` is the product of two vacuum states. -/
theorem modularInvariantState_genus_zero {A B : Fin 0 → H} (R : ℝ)
    (s : ChiralStateFamily J c ι loop A B) (sb : AntichiralStateFamily Jb c ι loop A B) (x : V)
    (y : V') : modularInvariantState R s sb x y =
      (s.state 0 : Module.Dual ℂ V) x * (sb.state 0 : Module.Dual ℂ V') y := by
  unfold modularInvariantState
  rw [tsum_eq_single default fun b hb => absurd (Subsingleton.elim b default) hb]
  rw [Subsingleton.elim (fun i : Fin 0 => (((default : Fin 0 → momentumLattice R) i :
      ℝ × ℝ).1 : ℂ)) 0, Subsingleton.elim (fun i : Fin 0 => (((default : Fin 0 →
      momentumLattice R) i : ℝ × ℝ).2 : ℂ)) 0]

/-- Chiral states of momenta that differ at a cycle with a mode are different. -/
theorem ChiralStateFamily.state_ne_of_ne (s : ChiralStateFamily J c ι loop A B) {p p' : Fin g → ℂ}
    {i : Fin g} {G : LaurentSeries ℂ}
    (hG : G ∈ RiemannSurface.integralCycleModes c ι loop (A i)) (hp : p i ≠ p' i) :
    (s.state p : Module.Dual ℂ V) ≠ s.state p' := fun h =>
  s.state_ne_zero p <| LinearMap.ext fun v => by
    have h1 := s.apply_smear_A p hG v
    rw [h, s.apply_smear_A p' hG v, ← h] at h1
    simpa [sub_eq_zero, hp.symm] using sub_eq_zero.2 h1

end AnySurface

section SquareTorus

open ComplementaryLemmas.TorusState Manifold
open Manifold.SquareTorus (proj)

attribute [local instance] EynardOrantin.Torus.riemannSurface

/-- The classes `(1, 0)` and `(0, 1)` are a canonical homology basis of the torus. -/
theorem isSymplecticBasis_intersection :
    IsSymplecticBasis intersection (fun _ : Fin 1 => ((1, 0) : ℤ × ℤ)) fun _ => (0, 1) where
  linearIndependent := Fintype.linearIndependent_iff.2 fun a ha => by
    simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Sum.elim_inl,
      Sum.elim_inr, Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero,
      zero_add, Prod.mk_eq_zero] at ha
    rintro (i | i)
    · rw [Subsingleton.elim i default]
      exact ha.1
    · rw [Subsingleton.elim i default]
      exact ha.2
  span_eq_top := eq_top_iff.2 fun x _ => by
    have h1 := Submodule.smul_mem _ x.1 (Submodule.subset_span (R := ℤ) (s := Set.range
      (Sum.elim (fun _ : Fin 1 => ((1, 0) : ℤ × ℤ)) fun _ : Fin 1 => (0, 1))) ⟨.inl 0, rfl⟩)
    have h2 := Submodule.smul_mem _ x.2 (Submodule.subset_span (R := ℤ) (s := Set.range
      (Sum.elim (fun _ : Fin 1 => ((1, 0) : ℤ × ℤ)) fun _ : Fin 1 => (0, 1))) ⟨.inr 0, rfl⟩)
    simpa using add_mem h1 h2
  pairing_A_A _ _ := by simp [intersection_apply]
  pairing_B_B _ _ := by simp [intersection_apply]
  pairing_A_B i j := by simp [intersection_apply, Subsingleton.elim i j]

/-- **The chiral states of the free boson on the torus** `ℂ / (ℤ + iℤ)`, with the vacuum component
`exp(-πp²)`. -/
theorem exists_chiralStateFamily_torus (R : ℝ) (c : BoundaryCoordinates SquareTorus 1) (s : ℂ)
    (hs : s ≠ 0) (h0 : c.point 0 = 0) (hc : ∀ w, (c.coord 0).symm w = proj (s * w)) :
    ∃ F : ChiralStateFamily (current R) c intersection torusLoop
        (fun _ : Fin 1 => ((1, 0) : ℤ × ℤ)) fun _ => (0, 1),
      ∀ p, (F.state p : Module.Dual ℂ StateSpace) (vertexState 0) = cexp (-π * p 0 ^ 2) := by
  obtain ⟨S, hS0, hSd, hS1, hS⟩ := exists_chiralStates R hs h0 hc
  refine ⟨⟨isSymplecticBasis_intersection, fun m n => LinearMap.ext fun v => ?_,
    fun p => ⟨S (p 0), mem_chiralStates (hS1 _) fun i G hG v => ?_⟩,
    fun v => (hSd v).comp (differentiable_apply 0), fun p i F hF v => ?_, fun p h => ?_⟩,
    fun p => hS0 _⟩
  · refine (ncoeff_current_comm R m n v).trans ?_
    split_ifs <;> simp
  · rw [Subsingleton.elim i 0, hS _ G hG]
    simp
  · obtain rfl := Subsingleton.elim i 0
    rw [hS _ F hF]
    simp
  · have h2 := hS0 (p 0)
    have h3 : S (p 0) = 0 := h
    rw [h3] at h2
    exact Complex.exp_ne_zero _ h2.symm

/-- **The antiholomorphic chiral states of the free boson on the torus**. -/
theorem exists_antichiralStateFamily_torus (R : ℝ) (c : BoundaryCoordinates SquareTorus 1) (s : ℂ)
    (hs : s ≠ 0) (h0 : c.point 0 = 0) (hc : ∀ w, (c.coord 0).symm w = proj (s * w)) :
    ∃ F : AntichiralStateFamily (currentBar R) c intersection torusLoop
        (fun _ : Fin 1 => ((1, 0) : ℤ × ℤ)) fun _ => (0, 1),
      ∀ p, (F.state p : Module.Dual ℂ StateSpace) (vertexState 0) = cexp (-π * p 0 ^ 2) := by
  obtain ⟨S, hS0, hSd, hS1, hS⟩ := exists_antichiralStates R hs h0 hc
  refine ⟨⟨isSymplecticBasis_intersection, fun m n => LinearMap.ext fun v => ?_,
    fun p => ⟨S (p 0), mem_antichiralStates (hS1 _) fun i G hG v => ?_⟩,
    fun v => (hSd v).comp (differentiable_apply 0), fun p i F hF v => ?_, fun p h => ?_⟩,
    fun p => hS0 _⟩
  · refine (ncoeff_currentBar_comm R m n v).trans ?_
    split_ifs <;> simp
  · rw [Subsingleton.elim i 0, hS _ G hG]
    simp
  · obtain rfl := Subsingleton.elim i 0
    rw [hS _ F hF]
    simp
  · have h2 := hS0 (p 0)
    have h3 : S (p 0) = 0 := h
    rw [h3] at h2
    exact Complex.exp_ne_zero _ h2.symm

/-- The period matrix of the torus is `i`. -/
theorem exists_isPeriodRelation {c : BoundaryCoordinates SquareTorus 1} {s : ℂ} (hs : s ≠ 0)
    (h0 : c.point 0 = 0) (hc : ∀ w, (c.coord 0).symm w = proj (s * w)) (i : Fin 1) :
    ∃ F ∈ RiemannSurface.integralCycleModes c intersection torusLoop (0, 1),
      IsPeriodRelation c intersection torusLoop (fun _ : Fin 1 => (1, 0)) (!![I] i) F := by
  obtain ⟨F, hF⟩ := nonempty_integralCycleModes hs h0 hc (0, 1)
  obtain ⟨G, hG⟩ := nonempty_integralCycleModes hs h0 hc (1, 0)
  obtain ⟨f, hf, h⟩ := exists_eq_smul_add hs h0 hc hF hG
  refine ⟨F, hF, fun _ => G, f, HahnSeries.single 1 s, fun _ => hG, hf, fun n hn => ?_, ?_⟩
  · exact HahnSeries.coeff_single_of_ne (by omega)
  · rw [h]
    simp

/-- The vacuum is annihilated by the oscillators `a_n`, `ā_n` with `n > 0`. -/
theorem oscillatorMode_vertexState (osc : ℕ → ℕ ⊕ ℕ) (charge : ℤ × ℤ → ℝ) {n : ℤ} (hn : 0 < n) :
    oscillatorMode osc charge n (vertexState 0) = 0 := Finsupp.ext fun nm => by
  rw [oscillatorMode_apply, if_neg hn.not_gt, if_neg hn.ne', vertexState, Finsupp.single_apply]
  split_ifs <;> simp

/-- **The modular-invariant state of the torus**: its vacuum component is the classical partition
function of the boson on a circle of radius `R`, up to the overall constants. -/
theorem modularInvariantState_torus (R : ℝ) {c : BoundaryCoordinates SquareTorus 1} {s : ℂ}
    (hs : s ≠ 0) (h0 : c.point 0 = 0) (hc : ∀ w, (c.coord 0).symm w = proj (s * w))
    (F : ChiralStateFamily (current R) c intersection torusLoop
      (fun _ : Fin 1 => ((1, 0) : ℤ × ℤ)) fun _ => (0, 1))
    (Fb : AntichiralStateFamily (currentBar R) c intersection torusLoop
      (fun _ : Fin 1 => ((1, 0) : ℤ × ℤ)) fun _ => (0, 1)) :
    modularInvariantState R F Fb (vertexState 0) (vertexState 0) =
      (F.state 0 : Module.Dual ℂ StateSpace) (vertexState 0) *
        (Fb.state 0 : Module.Dual ℂ StateSpace) (vertexState 0) *
          classicalPartitionFunction R !![I] :=
  modularInvariantState_vacuum R F Fb (exists_isPeriodRelation hs h0 hc)
    (fun n hn => by
      rw [current, VertexOperator.ncoeff_of_coeff, mode]
      exact oscillatorMode_vertexState _ _ (by omega))
    fun n hn => by
      rw [currentBar, VertexOperator.ncoeff_of_coeff, modeBar]
      exact oscillatorMode_vertexState _ _ (by omega)

/-- **The modular-invariant state of the torus is not zero**: for `R ≠ 0` it is a convergent sum of
positive terms on the vacua. -/
theorem exists_modularInvariantState_torus_ne_zero {R : ℝ} (hR : R ≠ 0) :
    ∃ (c : BoundaryCoordinates SquareTorus 1) (F : ChiralStateFamily (current R) c intersection
      torusLoop (fun _ : Fin 1 => ((1, 0) : ℤ × ℤ)) fun _ => (0, 1))
      (Fb : AntichiralStateFamily (currentBar R) c intersection torusLoop
        (fun _ : Fin 1 => ((1, 0) : ℤ × ℤ)) fun _ => (0, 1)),
      modularInvariantState R F Fb (vertexState 0) (vertexState 0) =
        classicalPartitionFunction R !![I] ∧ classicalPartitionFunction R !![I] ≠ 0 := by
  obtain ⟨c, s, hs, h0, hc⟩ := exists_coordinates
  obtain ⟨F, hF⟩ := exists_chiralStateFamily_torus R c s hs h0 hc
  obtain ⟨Fb, hFb⟩ := exists_antichiralStateFamily_torus R c s hs h0 hc
  refine ⟨c, F, Fb, ?_, classicalPartitionFunction_I_ne_zero hR⟩
  rw [modularInvariantState_torus R hs h0 hc, hF, hFb]
  simp

end SquareTorus

end FreeBoson

end
