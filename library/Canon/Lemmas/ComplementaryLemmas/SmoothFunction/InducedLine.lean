import Canon.Lemmas.ComplementaryLemmas.SmoothFunction.TensorSpace
import Canon.NumberTheory.Automorphic.ArthurClassification.Local
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RingTheory.SimpleModule.Rank

/-!
# Representations induced from the whole group

If `P = G`, the representation `I_P^G(σ)` is `σ`. This is worked out for a character `σ`.
-/

open Matrix Matrix.GeneralLinearGroup
open scoped NNReal Topology ContDiff

noncomputable section

namespace ComplementaryLemmas

/-- The radical of a representation on a Hausdorff line is zero. -/
theorem radical_eq_bot_of_finrank_eq_one {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [T1Space V] (ρ : Representation ℂ G V) (h : Module.finrank ℂ V = 1) :
    ρ.radical = ⊥ := by
  have := isSimpleModule_iff_finrank_eq_one.2 h
  have := IsSimpleModule.nontrivial ℂ V
  refine le_bot_iff.1 (iInf₂_le (⊥ : Subrepresentation ρ) ⟨⟨fun h => ?_, ?_⟩, fun W hW _ => ?_⟩)
  · exact bot_ne_top (α := Submodule ℂ V) (congrArg Subrepresentation.toSubmodule h)
  · exact isClosed_singleton (x := (0 : V))
  · exact ((eq_bot_or_eq_top W.toSubmodule).resolve_right fun h =>
      hW.1 (Subrepresentation.toSubmodule_injective h)).le

section Character

variable {G M V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group M]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
  {i : M →* G} {U : Set G} {χ : M → ℂ} {σ : Representation ℂ M V}

/-- If `M → G` is onto, `U = 1` and `M` acts through a smooth character `c` of `G`, then evaluation
at `1` identifies the induced representation with this character. -/
theorem exists_induced_equiv {c : G →* ℂ} (hc : Continuous c) (hc' : IsSmoothFunction c)
    (hi : Function.Surjective i) (hU : U = {1}) (hσ : ∀ m v, χ m • σ m v = c (i m) • v) :
    ∃ e : Representation.inducedSpace i U χ σ ≃ₗ[ℂ] V,
      (∀ f, e f = f.1 1) ∧ ∀ h f, e (Representation.induced i U χ σ h f) = c h • e f := by
  have key : ∀ (f : Representation.inducedSpace i U χ σ) (g : G), f.1 g = c g • f.1 1 := by
    intro f g
    obtain ⟨m, rfl⟩ := hi g
    have := f.2.1 m 1 (hU ▸ rfl) 1
    rwa [mul_one, mul_one, hσ] at this
  refine ⟨{
    toFun := fun f => f.1 1
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    invFun := fun v => ⟨⟨fun g => c g • v, hc.smul continuous_const⟩, fun m u hu g => ?_, ?_⟩
    left_inv := fun f => Subtype.ext (ContinuousMap.ext fun g => (key f g).symm)
    right_inv := fun v => ?_ }, fun _ => rfl, fun h f => ?_⟩
  · obtain rfl : u = 1 := by rwa [hU] at hu
    change c (i m * 1 * g) • v = χ m • σ m (c g • v)
    rw [mul_one, map_mul, mul_smul, hσ]
  · refine ⟨fun n X g l => ?_, ?_⟩
    · simpa only [ContinuousMap.coe_mk, map_smul, smul_eq_mul, ContinuousLinearMap.id_apply] using
        (hc'.1 n X g (ContinuousLinearMap.id ℂ ℂ)).mul contDiff_const
    · obtain ⟨W, hW, h⟩ := hc'.2
      exact ⟨W, hW, fun K hK g k hk => congrArg (· • v) (h K hK g k hk)⟩
  · change c 1 • v = v
    rw [map_one, one_smul]
  · change f.1 (1 * h) = c h • f.1 1
    rw [one_mul, key]

end Character

/-- A tensor product of representations that act by characters acts by the product of the
characters. -/
theorem piTensor_eq_smul {ι : Type*} [Fintype ι] {G W : ι → Type*} [∀ i, Group (G i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)] {σ : ∀ i, Representation ℂ (G i) (W i)}
    {c : ∀ i, G i → ℂ} (h : ∀ i g v, σ i g v = c i g • v) (g : ∀ i, G i) (x : TensorSpace W) :
    Representation.piTensor σ g x = (∏ i, c i (g i)) • x := by
  refine TensorSpace.induction_on (p := fun x =>
    Representation.piTensor σ g x = (∏ i, c i (g i)) • x) x (fun r w => ?_) fun x y hx hy => ?_
  · rw [map_smul, smul_comm]
    refine congrArg (r • ·) ((PiTensorProduct.map_tprod _ w).trans ?_)
    simp only [h]
    exact MultilinearMap.map_smul_univ _ _ _
  · rw [map_add, hx, hy, smul_add]

section OneBlock

variable {R : Type*} [CommRing R] {κ : Fin 1 → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]

/-- For one block the Levi subgroup is the whole group. -/
theorem blockDiagonalHom_surjective : Function.Surjective (blockDiagonalHom (κ := κ) R) := by
  intro g
  have hmul : ∀ (A B : Matrix (Σ i, κ i) (Σ i, κ i) R) (i : Fin 1) (a b : κ i),
      (A * B) ⟨i, a⟩ ⟨i, b⟩ = ∑ c, A ⟨i, a⟩ ⟨i, c⟩ * B ⟨i, c⟩ ⟨i, b⟩ := fun A B i a b => by
    obtain rfl := Subsingleton.elim i 0
    rw [Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_one]
  have hone : ∀ (i : Fin 1) (a b : κ i),
      (1 : Matrix (Σ i, κ i) (Σ i, κ i) R) ⟨i, a⟩ ⟨i, b⟩ = (1 : Matrix (κ i) (κ i) R) a b :=
    fun i a b => by simp [Matrix.one_apply]
  refine ⟨fun i => ⟨Matrix.of fun a b => (g : Matrix (Σ i, κ i) (Σ i, κ i) R) ⟨i, a⟩ ⟨i, b⟩,
    Matrix.of fun a b => (↑g⁻¹ : Matrix (Σ i, κ i) (Σ i, κ i) R) ⟨i, a⟩ ⟨i, b⟩, ?_, ?_⟩, ?_⟩
  · ext a b
    rw [Matrix.mul_apply, ← hone, ← Units.mul_inv g, hmul]
    rfl
  · ext a b
    rw [Matrix.mul_apply, ← hone, ← Units.inv_mul g, hmul]
    rfl
  · refine Units.ext (Matrix.ext ?_)
    rintro ⟨i, a⟩ ⟨j, b⟩
    obtain rfl := Subsingleton.elim i j
    exact blockDiagonal'_apply_eq _ i a b

/-- For one block the unipotent radical is trivial. -/
theorem sigmaBlockUnipotent_eq : sigmaBlockUnipotent (κ := κ) R = {1} := by
  refine Set.ext fun u => ⟨fun hu => ?_, ?_⟩
  · exact Units.ext (Matrix.ext fun a b => hu.2 a b (Subsingleton.elim _ _))
  · rintro rfl
    exact ⟨Matrix.blockTriangular_one, fun _ _ _ => rfl⟩

/-- The determinant of a matrix with one block. -/
theorem det_blockDiagonalHom (m : ∀ i, GL (κ i) R) : det (blockDiagonalHom R m) = det (m 0) := by
  refine Units.ext ?_
  change Matrix.det (Matrix.blockDiagonal' fun i => (m i : Matrix (κ i) (κ i) R)) =
    Matrix.det (m 0 : Matrix (κ 0) (κ 0) R)
  rw [← Matrix.det_submatrix_equiv_self (Equiv.uniqueSigma κ).symm]
  refine congrArg _ (Matrix.ext fun a b => ?_)
  exact blockDiagonal'_apply_eq (fun i => (m i : Matrix (κ i) (κ i) R)) 0 a b

/-- For one block there is no twist. -/
theorem blockTwist_eq_one (abs : Rˣ →* ℝ≥0) {lam : Fin 1 → ℝ} (h : lam 0 = 0)
    (m : ∀ i, GL (κ i) R) : blockTwist abs lam m = 1 := by
  have h0 : Finset.Iio (0 : Fin 1) = ∅ := by decide
  simp [blockTwist, h, h0]

end OneBlock

end ComplementaryLemmas
