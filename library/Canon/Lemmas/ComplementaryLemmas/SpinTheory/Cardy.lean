/-
The open-closed spin theory whose boundary conditions are the free modules over `K[η]`.
-/
import Canon.AlgebraicTopology.TQFT.Spin
import Canon.Lemmas.ComplementaryLemmas.SpinTheory.EtaModule

/-!
# The open-closed spin theory over one point with an odd Ramond state

The closed states are `K` for the Neveu–Schwarz circle and `K` for the Ramond circle, with odd
Ramond states and the trace `x ↦ θ x`.  The boundary conditions are the free modules over `K[η]`
with `η` odd and `η ^ 2 = 1`, with the trace `f + g η ↦ c tr f`.  A Ramond state acts on a module
as the multiplication by `η`.  If `c ^ 2 = 2 θ`, then the Cardy conditions hold.

## Main definitions

* `ComplementaryLemmas.SpinTheory.etaBoundary`: the boundary conditions.
* `ComplementaryLemmas.SpinTheory.point`: the closed states.
* `ComplementaryLemmas.SpinTheory.etaMaps`: the maps between open and closed states.

## Main results

* `ComplementaryLemmas.SpinTheory.sum_dual_eq_sum_dual`: a sum over dual bases does not depend on them.
* `ComplementaryLemmas.SpinTheory.isCardy_etaMaps`: the Cardy conditions.
-/

open CategoryTheory Matrix

namespace ComplementaryLemmas.SpinTheory

section Dual

variable {K V W X : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup X] [Module K X]

/-- The sum of the values of a bilinear map on dual bases does not depend on the dual bases. -/
theorem sum_dual_eq_sum_dual {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (B : V →ₗ[K] W →ₗ[K] K) (u : Module.Basis ι K V) {w : ι → W}
    (huw : ∀ i j, B (u i) (w j) = if i = j then 1 else 0) {e : κ → V} {e' : κ → W}
    (he : ∀ y, ∑ k, B (e k) y • e' k = y) (F : V →ₗ[K] W →ₗ[K] X) :
    ∑ i, F (u i) (w i) = ∑ k, F (e k) (e' k) := by
  have hu : ∀ v, ∑ i, B v (w i) • u i = v := fun v => by
    have h : ∀ i, B v (w i) = u.repr v i := fun i => by
      conv_lhs => rw [← u.sum_repr v]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, huw, smul_eq_mul,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [h, u.sum_repr]
  calc ∑ i, F (u i) (w i) = ∑ i, ∑ k, B (e k) (w i) • F (u i) (e' k) :=
        Finset.sum_congr rfl fun i _ => by
          conv_lhs => rw [← he (w i)]
          simp only [map_sum, map_smul]
    _ = ∑ k, F (∑ i, B (e k) (w i) • u i) (e' k) := by
        rw [Finset.sum_comm]
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    _ = ∑ k, F (e k) (e' k) := by simp only [hu]

/-- A map with values in a category, composed with dual bases on both sides. -/
theorem sum_comp_comp_eq {O : Type*} [Category O] [Preadditive O] [Linear K O] {a b : O}
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] (t : (a ⟶ a) →ₗ[K] K)
    (u : Module.Basis ι K (a ⟶ b)) {w : ι → (b ⟶ a)}
    (huw : ∀ i j, t (u i ≫ w j) = if i = j then 1 else 0) {e : κ → (a ⟶ b)} {e' : κ → (b ⟶ a)}
    (he : ∀ y : b ⟶ a, ∑ k, t (e k ≫ y) • e' k = y) (g : (a ⟶ b) →ₗ[K] (a ⟶ b)) (ψ : b ⟶ b) :
    ∑ i, g (u i) ≫ ψ ≫ w i = ∑ k, g (e k) ≫ ψ ≫ e' k :=
  sum_dual_eq_sum_dual ((Linear.comp (S := K) a b a).compr₂ t) u huw he
    (((Linear.comp (S := K) a b a).compl₂ (Linear.leftComp K a ψ)).comp g)

end Dual

variable {K : Type*} [Field K]

/-- The closed states of a spin theory over one point: one Neveu–Schwarz state and one Ramond
state, with the trace `x ↦ θ x`.  The Ramond state is even if `ε = 1` and odd if `ε = -1`. -/
def point [NeZero (2 : K)] {θ ε : K} (hθ : θ ≠ 0) (hε : ε * ε = 1) : SpinClosedAlgebra K K K where
  traceMap := θ • LinearMap.id
  grading := ε • LinearMap.id
  pairing := LinearMap.mul K K
  finite_ns := inferInstance
  finite_r := inferInstance
  nondegenerate_ns := ⟨fun x h => by simpa [hθ] using h 1, fun x h => by simpa [hθ] using h 1⟩
  grading_grading x := by simp [← mul_assoc, hε]
  pairing_grading x y := by
    simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, LinearMap.mul_apply']
    linear_combination x * y * hε
  pairing_smul a x y := mul_assoc a x y
  pairing_smul_right a x y := mul_left_comm x a y
  pairing_assoc x y z := by simp only [LinearMap.mul_apply', smul_eq_mul]; ring
  pairing_comm x y := mul_comm x y
  nondegenerate_r := ⟨fun x h => by simpa [hθ] using h 1, fun x h => by simpa [hθ] using h 1⟩
  euler_eq := rfl

section Eta

/-- The matrix unit `E_{ij}` times `1` or `η`, as a morphism of modules over `K[η]`. -/
def etaUnit (a b : EtaModule K) : (Fin a.rank × Fin b.rank) × Bool → (a ⟶ b)
  | (p, false) => (single p.1 p.2 1, 0)
  | (p, true) => (0, single p.1 p.2 1)

/-- The unit `E_{ji}` times `1` or `η`, dual to `E_{ij}` times `1` or `η` for the trace `c tr`. -/
def etaDual (c : K) (a b : EtaModule K) (k : (Fin a.rank × Fin b.rank) × Bool) : b ⟶ a :=
  c⁻¹ • etaUnit b a (k.1.swap, k.2)

variable {a b : EtaModule K}

/-- A morphism between two matrix units is a matrix unit with a coefficient of the morphism. -/
theorem etaUnit_comp_comp (f : b ⟶ b) (p : Fin a.rank × Fin b.rank) (s : Bool) :
    etaUnit a b (p, s) ≫ f ≫ etaUnit b a (p.swap, s) =
      ((single p.1 p.1 (f.1 p.2 p.2), single p.1 p.1 (f.2 p.2 p.2)) :
        Matrix (Fin a.rank) (Fin a.rank) K × Matrix (Fin a.rank) (Fin a.rank) K) := by
  cases s <;> simp [etaUnit, EtaModule.comp_def, ← Matrix.mul_assoc, single_mul_mul_single]

/-- The two matrices of a morphism. -/
def coords (a b : EtaModule K) : (a ⟶ b) →ₗ[K]
    Matrix (Fin a.rank) (Fin b.rank) K × Matrix (Fin a.rank) (Fin b.rank) K :=
  (LinearMap.id : Matrix (Fin a.rank) (Fin b.rank) K × Matrix (Fin a.rank) (Fin b.rank) K →ₗ[K] _)

/-- A morphism is given by its two matrices. -/
theorem coords_injective (a b : EtaModule K) : Function.Injective (coords a b) := fun _ _ h => h

/-- The units and their duals are dual bases for the trace `f + g η ↦ c tr f`. -/
theorem sum_evenTrace_smul_etaDual {c : K} (hc : c ≠ 0) (y : b ⟶ a) :
    ∑ k, (c • EtaModule.evenTrace a) (etaUnit a b k ≫ y) • etaDual c a b k = y := by
  have h : ∀ k, coords b a ((c • EtaModule.evenTrace a) (etaUnit a b k ≫ y) • etaDual c a b k) =
      EtaModule.evenTrace a (etaUnit a b k ≫ y) • coords b a (etaUnit b a (k.1.swap, k.2)) :=
    fun k => by
      rw [etaDual, smul_smul, LinearMap.smul_apply, smul_eq_mul, mul_right_comm,
        mul_inv_cancel₀ hc, one_mul, map_smul]
  have h₀ : ∀ p, EtaModule.evenTrace a (etaUnit a b (p, false) ≫ y) = y.1 p.2 p.1 := fun p => by
    simp [EtaModule.evenTrace_apply, etaUnit, EtaModule.comp_def, trace_single_mul]
  have h₁ : ∀ p, EtaModule.evenTrace a (etaUnit a b (p, true) ≫ y) = y.2 p.2 p.1 := fun p => by
    simp [EtaModule.evenTrace_apply, etaUnit, EtaModule.comp_def, trace_single_mul]
  refine coords_injective b a ?_
  rw [map_sum, Finset.sum_congr rfl fun k _ => h k, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, h₀, h₁]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Prod.ext ?_ ?_
  · conv_rhs => rw [matrix_eq_sum_single (coords b a y).1]
    simp [coords, etaUnit, Prod.fst_sum]
  · conv_rhs => rw [matrix_eq_sum_single (coords b a y).2]
    simp [coords, etaUnit, Prod.snd_sum]

/-- The diagonal matrix units, with the diagonal entries of a matrix, sum up to its trace. -/
theorem sum_single_diag {m n : ℕ} (M : Matrix (Fin n) (Fin n) K) :
    ∑ p : Fin m × Fin n, single p.1 p.1 (M p.2 p.2) = M.trace • (1 : Matrix (Fin m) (Fin m) K) := by
  rw [Fintype.sum_prod_type]
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, single_apply, one_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
  split_ifs <;> simp_all [Matrix.trace]

/-- A morphism composed with the units and their duals. -/
theorem coords_etaUnit_comp_comp (c : K) (f : b ⟶ b) (k : (Fin a.rank × Fin b.rank) × Bool) :
    coords a a (etaUnit a b k ≫ f ≫ etaDual c a b k) =
      c⁻¹ • (single k.1.1 k.1.1 (f.1 k.1.2 k.1.2), single k.1.1 k.1.1 (f.2 k.1.2 k.1.2)) := by
  rw [etaDual, Linear.comp_smul, Linear.comp_smul, map_smul, etaUnit_comp_comp]
  rfl

/-- The sum of a morphism composed with the units and their duals. -/
theorem sum_etaUnit_comp_comp (c : K) (f : b ⟶ b) :
    ∑ k, etaUnit a b k ≫ f ≫ etaDual c a b k =
      (((2 * c⁻¹ * f.1.trace) • 1, (2 * c⁻¹ * f.2.trace) • 1) :
        Matrix (Fin a.rank) (Fin a.rank) K × Matrix (Fin a.rank) (Fin a.rank) K) := by
  refine coords_injective a a ?_
  rw [map_sum, Finset.sum_congr rfl fun k _ => coords_etaUnit_comp_comp c f k,
    Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, ← two_smul K, smul_smul]
  rw [← Finset.smul_sum]
  refine Prod.ext ?_ ?_
  · simp only [Prod.smul_fst, Prod.fst_sum, sum_single_diag, smul_smul]
    rfl
  · simp only [Prod.smul_snd, Prod.snd_sum, sum_single_diag, smul_smul]
    rfl

/-- With the sign of the parity of the units the sum is zero. -/
theorem sum_parity_etaUnit_comp_comp (c : K) (f : b ⟶ b) :
    ∑ k, EtaModule.parity a b (etaUnit a b k) ≫ f ≫ etaDual c a b k = 0 := by
  have h₀ : ∀ p, EtaModule.parity a b (etaUnit a b (p, false)) = etaUnit a b (p, false) :=
    fun p => Prod.ext rfl neg_zero
  have h₁ : ∀ p, EtaModule.parity a b (etaUnit a b (p, true)) = -etaUnit a b (p, true) :=
    fun p => Prod.ext neg_zero.symm rfl
  refine coords_injective a a ?_
  rw [map_sum, map_zero, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, h₀, h₁, Preadditive.neg_comp, map_neg, coords_etaUnit_comp_comp,
    neg_add_cancel, Finset.sum_const_zero]

/-- The action of the Neveu–Schwarz state `x` on a module: the multiplication by `x`. -/
def etaToNS (a : EtaModule K) : K →ₗ[K] (a ⟶ a) := LinearMap.toSpanSingleton K (a ⟶ a) (𝟙 a)

/-- The action of the Ramond state `x` on a module: the multiplication by `x η`. -/
def etaToR (a : EtaModule K) : K →ₗ[K] (a ⟶ a) :=
  LinearMap.toSpanSingleton K (a ⟶ a)
    (((0, 1) : Matrix (Fin a.rank) (Fin a.rank) K × Matrix (Fin a.rank) (Fin a.rank) K))

/-- The two matrices of the action of a Neveu–Schwarz state. -/
theorem coords_etaToNS (a : EtaModule K) (x : K) : coords a a (etaToNS a x) = (x • 1, 0) := by
  rw [etaToNS, LinearMap.toSpanSingleton_apply, map_smul]
  exact Prod.ext rfl (smul_zero x)

/-- The two matrices of the action of a Ramond state. -/
theorem coords_etaToR (a : EtaModule K) (x : K) : coords a a (etaToR a x) = (0, x • 1) := by
  rw [etaToR, LinearMap.toSpanSingleton_apply, map_smul]
  exact Prod.ext (smul_zero x) rfl

/-- The two matrices of a composite. -/
theorem coords_comp {a b d : EtaModule K} (f : a ⟶ b) (g : b ⟶ d) :
    coords a d (f ≫ g) = ((coords a b f).1 * (coords b d g).1 + (coords a b f).2 * (coords b d g).2,
      (coords a b f).1 * (coords b d g).2 + (coords a b f).2 * (coords b d g).1) :=
  rfl

/-- The parity changes the sign of the second matrix. -/
theorem coords_parity {a b : EtaModule K} (f : a ⟶ b) :
    coords a b (EtaModule.parity a b f) = ((coords a b f).1, -(coords a b f).2) :=
  rfl

variable [NeZero (2 : K)]

/-- The free modules over `K[η]`, `η` odd of square `1`, as the boundary conditions of a spin
theory, with the trace `f + g η ↦ c tr f`. -/
def etaBoundary {c : K} (hc : c ≠ 0) : SpinBoundaryCategory K (EtaModule K) where
  grading := EtaModule.parity
  traceMap a := c • EtaModule.evenTrace a
  finite := EtaModule.finite_hom
  grading_grading := EtaModule.parity_parity
  grading_comp := EtaModule.parity_comp
  traceMap_grading _ := rfl
  traceMap_comm f g := congrArg (c * ·) (EtaModule.evenTrace_comm f g)
  nondegenerate f h := EtaModule.eq_zero_of_evenTrace f fun g =>
    (mul_eq_zero.1 (h g)).resolve_left hc

/-- The maps between the closed states over a point with an odd Ramond state and the open states of
the free modules over `K[η]`: a Ramond state acts as `η`, and the maps back are adjoint. -/
def etaMaps {c θ : K} (hc : c ≠ 0) (hθ : θ ≠ 0) :
    (point hθ (neg_mul_neg (1 : K) 1 |>.trans (one_mul 1))).BoundaryMaps (etaBoundary hc) where
  toNS := etaToNS
  fromNS a := (c / θ) • EtaModule.evenTrace a
  toR := etaToR
  fromR a := (c / θ) • EtaModule.oddTrace a
  toNS_one a := one_smul K (𝟙 a)
  toNS_mul a x y := coords_injective a a (by
    simp [coords_comp, coords_etaToNS, smul_smul, mul_comm])
  toR_comp_toR a x y := coords_injective a a (by
    rw [coords_comp, coords_etaToR, coords_etaToR, coords_etaToNS]
    simp [point, smul_smul, mul_comm])
  toNS_comp_toR a x y := coords_injective a a (by
    simp [coords_comp, coords_etaToNS, coords_etaToR, smul_smul, mul_comm])
  grading_toNS a x := coords_injective a a (by
    refine (coords_parity _).trans ?_
    rw [coords_etaToNS, neg_zero])
  grading_toR a x := coords_injective a a (by
    refine (coords_parity _).trans ?_
    rw [coords_etaToR, coords_etaToR]
    simp [point])
  fromNS_grading a ψ := rfl
  fromR_grading a ψ := by
    change (c / θ) * (-ψ.2).trace = -1 * ((c / θ) * ψ.2.trace)
    rw [trace_neg]
    ring
  adjoint_ns a x ψ := by
    change c * (coords a a (etaToNS a x ≫ ψ)).1.trace = θ * (x * ((c / θ) * ψ.1.trace))
    rw [coords_comp, coords_etaToNS]
    simp only [smul_mul, one_mul, zero_mul, add_zero, trace_smul, smul_eq_mul]
    change c * (x * ψ.1.trace) = _
    field_simp
  adjoint_r a x ψ := by
    change c * (coords a a (etaToR a x ≫ ψ)).1.trace = θ * (x * ((c / θ) * ψ.2.trace))
    rw [coords_comp, coords_etaToR]
    simp only [smul_mul, one_mul, zero_mul, zero_add, trace_smul, smul_eq_mul]
    change c * (x * ψ.2.trace) = _
    field_simp
  central_ns {a b} x ψ := coords_injective a b (by
    simp [coords_comp, coords_etaToNS])
  central_r_even x ψ hx := by
    have h : x = 0 := by
      have h' : -1 * x = x := hx
      have h2 : 2 * x = 0 := by linear_combination -h'
      exact (mul_eq_zero.1 h2).resolve_left (NeZero.ne 2)
    simp [h]
  central_r_odd {a b} x ψ _ := coords_injective a b (by
    simp [coords_comp, coords_etaToR])

/-- The free modules over `K[η]` and the closed states over a point with an odd Ramond state form
an open-closed spin theory: if `c ^ 2 = 2 θ`, then the Cardy conditions hold. -/
theorem isCardy_etaMaps {c θ : K} (hc : c ≠ 0) (hθ : θ ≠ 0) (h : c ^ 2 = 2 * θ) :
    (etaMaps hc hθ).IsCardy := by
  intro a b n u w huw ψ
  have hsum := (sum_comp_comp_eq (c • EtaModule.evenTrace a) u huw
    (fun y => sum_evenTrace_smul_etaDual hc y) LinearMap.id ψ).trans (sum_etaUnit_comp_comp c ψ)
  have hpar := (sum_comp_comp_eq (c • EtaModule.evenTrace a) u huw
    (fun y => sum_evenTrace_smul_etaDual hc y) (EtaModule.parity a b) ψ).trans
      (sum_parity_etaUnit_comp_comp c ψ)
  have hcθ : c / θ = 2 * c⁻¹ := by
    field_simp
    linear_combination h
  have hns : coords a a ((etaMaps hc hθ).toNS a ((etaMaps hc hθ).fromNS b ψ)) =
      ((2 * c⁻¹ * ψ.1.trace) • 1, 0) := by
    rw [← hcθ]
    exact coords_etaToNS a _
  have hr : coords a a ((etaMaps hc hθ).toR a ((etaMaps hc hθ).fromR b ψ)) =
      (0, (2 * c⁻¹ * ψ.2.trace) • 1) := by
    rw [← hcθ]
    exact coords_etaToR a _
  have hzero : ∀ M : Matrix (Fin b.rank) (Fin b.rank) K, M = -M → M = 0 := fun M hM =>
    (smul_eq_zero.1 ((two_smul K M).trans (add_eq_zero_iff_eq_neg.2 hM))).resolve_left
      (NeZero.ne (2 : K))
  refine ⟨fun hψ => ?_, fun hψ => ?_⟩
  · have h₂ : ψ.2 = 0 := hzero _ (congrArg Prod.snd hψ).symm
    rw [h₂, trace_zero, mul_zero, zero_smul] at hr hsum
    exact ⟨coords_injective a a (hns.trans (congrArg (coords a a) hsum).symm),
      coords_injective a a (hr.trans (congrArg (coords a a) hpar).symm)⟩
  · have h₁ : ψ.1 = 0 := hzero _ (congrArg Prod.fst hψ)
    rw [h₁, trace_zero, mul_zero, zero_smul] at hns hsum
    exact ⟨coords_injective a a (hns.trans (congrArg (coords a a) hpar).symm),
      coords_injective a a (hr.trans (congrArg (coords a a) hsum).symm)⟩

end Eta

end ComplementaryLemmas.SpinTheory
