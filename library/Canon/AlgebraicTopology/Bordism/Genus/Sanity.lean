import Canon.AlgebraicTopology.Bordism.Genus
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Substitution

section

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial OnePoint PowerSeries Matrix Topology

local notation "I" => unitInterval

namespace BordismGenusSanity

theorem coeff_zero_expOf {A : Type*} [CommRing A] [Algebra ℚ A] (L : A⟦X⟧) :
    coeff 0 (Bordism.expOf L) = 1 := by
  simp only [Bordism.expOf, coeff_mk, zero_add, Finset.range_one, coeff_zero_eq_constantCoeff,
      map_pow, Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul]

theorem coeff_two_expOf {A : Type*} [CommRing A] [Algebra ℚ A] (L : A⟦X⟧) (h0 : coeff 0 L = 0)
    (h1 : coeff 1 L = 0) : coeff 2 (Bordism.expOf L) = coeff 2 L := by
  have hL2 : coeff 2 (L ^ 2) = 0 := by
    rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Finset.sum_range_succ, Finset.range_one,
        Finset.sum_singleton, h0, tsub_zero, zero_mul, h1, Nat.add_one_sub_one, mul_zero, add_zero,
        tsub_self]
  simp only [Bordism.expOf, Finset.sum_range_succ, coeff_mk, Finset.range_one,
      Finset.sum_singleton, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, coeff_one,
      OfNat.ofNat_ne_zero, ↓reduceIte, smul_zero, Nat.factorial_one, pow_one, one_smul, zero_add,
      Nat.factorial_two, Nat.cast_ofNat, hL2, add_zero]

theorem coeff_zero_ellipticLogSeries (ε : ℕ → ℚ) : coeff 0 (Bordism.ellipticLogSeries ε) = 0 := by
  simp only [Bordism.ellipticLogSeries, ne_eq, smul_add, coeff_mk, not_true_eq_false, Even.zero,
      and_true, ↓reduceIte]

theorem coeff_one_ellipticLogSeries (ε : ℕ → ℚ) : coeff 1 (Bordism.ellipticLogSeries ε) = 0 := by
  simp only [Bordism.ellipticLogSeries, ne_eq, smul_add, coeff_mk, one_ne_zero, not_false_eq_true,
      Nat.not_even_one, and_false, ↓reduceIte]

/-- The `x²` coefficient of the log: `G^ε₂ = -1/24 + Σ_N (Σ_{m∣N} ε(N/m) m) qᴺ`. -/
theorem coeff_coeff_two_ellipticLogSeries (ε : ℕ → ℚ) (N : ℕ) :
    coeff N (coeff 2 (Bordism.ellipticLogSeries ε)) =
      (if N = 0 then -1 / 24 else 0) + ∑ m ∈ N.divisors, ε (N / m) * m := by
  simp only [Bordism.ellipticLogSeries, coeff_mk]
  norm_num [coeff_C, bernoulli_two, Nat.factorial]
  split_ifs <;> norm_num

/-- A genus on a 4-manifold is `[x²]Q · p₁[M]`. -/
theorem genusOfSNumbers_one {R : Type*} [CommRing R] (Q : R⟦X⟧) (s : Nat.Partition 1 → ℤ) :
    Bordism.genusOfSNumbers Q s = coeff 2 Q * s default := by
  simp only [Bordism.genusOfSNumbers, Finset.univ_unique, Nat.Partition.partition_one_parts,
      Multiset.map_singleton, mul_one, Multiset.prod_singleton, Finset.sum_singleton]

/-- The `x²` coefficient of an elliptic characteristic series is that of its log. -/
theorem coeff_two_expOf_ellipticLogSeries (ε : ℕ → ℚ) :
    coeff 2 (Bordism.expOf (Bordism.ellipticLogSeries ε)) =
      coeff 2 (Bordism.ellipticLogSeries ε) :=
  coeff_two_expOf _ (coeff_zero_ellipticLogSeries ε) (coeff_one_ellipticLogSeries ε)

/-- The `qᴺ` coefficient of the genus of a 4-manifold with `p₁[M] = s`. -/
theorem coeff_genus_dim_four (ε : ℕ → ℚ) (s : ℤ) (N : ℕ) :
    coeff N (Bordism.genusOfSNumbers (Bordism.expOf (Bordism.ellipticLogSeries ε))
      (fun _ : Nat.Partition 1 => s)) =
      ((if N = 0 then -1 / 24 else 0) + ∑ m ∈ N.divisors, ε (N / m) * m) * s := by
  rw [genusOfSNumbers_one, coeff_two_expOf_ellipticLogSeries, ← map_intCast (C (R := ℚ)),
    coeff_mul_C, coeff_coeff_two_ellipticLogSeries]

/-- Every point of a geometric realization `|Y|` is a class `[y, u]`, `y ∈ Y_j`, `u ∈ Δʲ`. -/
theorem SimplicialObject.exists_coend_ι (Y : SimplicialObject TopCat.{0})
    (e : SimplicialObject.geometricRealization.obj Y) :
    ∃ j p, coend.ι ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj Y) j p = e := by
  obtain ⟨j, y, rfl⟩ := Concrete.colimit_exists_rep _ e
  rcases j with a | b
  · exact ⟨_, _, (ConcreteCategory.congr_hom
      (colimit.w _ (WalkingMultispan.Hom.fst a)) y).trans rfl⟩
  · exact ⟨b, y, rfl⟩

/-- `|g| [y, u] = [g y, u]`. -/
theorem SimplicialObject.geometricRealization_map_coend_ι {Y Y' : SimplicialObject TopCat.{0}}
    (g : Y ⟶ Y') (j : SimplexCategory)
    (p : (((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj Y).obj (op j)).obj j) :
    SimplicialObject.geometricRealization.map g
        (coend.ι ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj Y) j p) =
      coend.ι ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj Y') j
        (g.app (op j) p.1, p.2) :=
  ConcreteCategory.congr_hom
    (coend.ι_map ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).map g) j) p

/-- `B(∗, φ, g)([(m, s), u], t) = [(φ ∘ m, g(s, t)), u]` on representatives. -/
theorem MulAction.barRealizationProd_coend_ι {P Q R S K : Type} [Monoid P] [MulAction P Q]
    [TopologicalSpace P] [TopologicalSpace Q] [Monoid R] [MulAction R S] [TopologicalSpace R]
    [TopologicalSpace S] [TopologicalSpace K] [LocallyCompactSpace K] (φ : P →* R)
    (g : C(Q × K, S)) (hg : ∀ (m : P) (x : Q) (k : K), g (m • x, k) = φ m • g (x, k))
    (hφ : Continuous φ) (j : SimplexCategory) (p : (((SimplexCategory.realizationBifunctor
      (𝟭 SimplexCategory)).obj (MulAction.barSimplicial P Q)).obj (op j)).obj j) (t : K) :
    MulAction.barRealizationProd φ g hg hφ (coend.ι ((SimplexCategory.realizationBifunctor
      (𝟭 SimplexCategory)).obj (MulAction.barSimplicial P Q)) j p, t) =
      coend.ι ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj
        (MulAction.barSimplicial R S)) j (MulAction.barProdMap φ g hg hφ (op j) (p.1, t), p.2) :=
  congrArg (fun ψ : C(K, SimplicialObject.geometricRealization.obj
      (MulAction.barSimplicial R S)) => ψ t)
    (ConcreteCategory.congr_hom (coend.ι_desc _ _ j :
      coend.ι _ j ≫ MulAction.barRealizationCurry φ g hg hφ = _) p)

/-- A point `[e]` of the section `B(∗, G, ∞)` is the basepoint of `Th`. -/
theorem OrthogonalCoverModel.toThomSpace_eq_pt {n k : ℕ} (G : OrthogonalCoverModel n k) {e}
    (he : e ∈ Set.range (SimplicialObject.geometricRealization.map
      (MulAction.barSimplicialMap (MonoidHom.id G.carrier) continuous_id
        (.const PUnit.{1} (∞ : sphere n)) fun _ _ => rfl))) :
    G.toThomSpace e = G.thomSpace.pt :=
  Quot.sound ⟨e, he, rfl, rfl⟩

/-- Non-instance: no model of `O(2n+1)⟨k⟩`, `k > 0`, reaches `-1` (`det = -1`): `G` is
path-connected (`π₀G = 0`) and `O(2n+1)` is not; so `id : O(2n+1) → O(2n+1)` is not a model.
Catalogue: ht-def-string-bordism. -/
theorem OrthogonalCoverModel.toHom_ne_neg_one {n k : ℕ} (hk : 0 < k)
    (G : OrthogonalCoverModel (2 * n + 1) k) (g : G.carrier) :
    ((G.toHom g : Matrix.orthogonalGroup (Fin (2 * n + 1)) ℝ) :
      Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ) ≠ -1 := by
  intro hg
  obtain ⟨H⟩ := G.connected 0 hk ⟨ContinuousMap.const _ g, fun _ ⟨i, _⟩ => i.elim0⟩
  let x₀ : Fin 0 → unitInterval := fun i => i.elim0
  let f : unitInterval → ℝ := fun t =>
    ((G.toHom (H.toHomotopy (t, x₀)) : Matrix.orthogonalGroup (Fin (2 * n + 1)) ℝ) :
      Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ).det
  have hf : Continuous f := ((continuous_subtype_val.comp G.continuous_toHom).comp
    (H.toHomotopy.continuous.comp (continuous_id.prodMk continuous_const))).matrix_det
  have h0 : f 0 = -1 := by
    simp only [f, ContinuousMap.Homotopy.apply_zero, ContinuousMap.const_apply, hg, det_neg,
      det_one, Fintype.card_fin, mul_one]
    exact Odd.neg_one_pow ⟨n, rfl⟩
  have h1 : f 1 = 1 := by
    simp only [f, ContinuousMap.Homotopy.apply_one, ContinuousMap.const_apply, map_one,
      OneMemClass.coe_one, det_one]
  obtain ⟨t, ht⟩ := (isPreconnected_range hf).Icc_subset ⟨0, h0⟩ ⟨1, h1⟩
    (show (0 : ℝ) ∈ Set.Icc (-1) 1 by norm_num)
  exact (isUnit_det_of_left_inverse ((Matrix.mem_orthogonalGroup_iff' (Fin (2 * n + 1)) ℝ).mp
    (G.toHom (H.toHomotopy (t, x₀))).2)).ne_zero ht

/-- `O(n)` acts on `Sⁿ = ℝⁿ ∪ {∞}` by matrix multiplication on `ℝⁿ`.
Catalogue: ht-def-string-bordism. -/
theorem orthogonalGroup_smul_coe {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ) (v : Fin n → ℝ) :
    A • (v : sphere n) = ((A.1 *ᵥ v : Fin n → ℝ) : sphere n) :=
  rfl

/-- Degenerate case: the fibre inclusion sends `∞ ∈ Sⁿ` to the basepoint of `Th` (the section at
`∞` is collapsed).
Catalogue: ht-def-string-bordism. -/
theorem OrthogonalCoverModel.fibreInclusion_infty {n k : ℕ} (G : OrthogonalCoverModel n k) :
    G.fibreInclusion ∞ = G.thomSpace.pt :=
  OrthogonalCoverModel.toThomSpace_eq_pt G ⟨coend.ι ((SimplexCategory.realizationBifunctor
    (𝟭 SimplexCategory)).obj (MulAction.barSimplicial G.carrier PUnit.{1})) ⦋0⦌
      ((⟨(fun _ _ => 1, fun _ => PUnit.unit), fun _ _ _ => rfl, fun _ _ _ _ _ => mul_one 1,
        fun _ _ _ => rfl⟩ : MulAction.barSimplices G.carrier PUnit.{1} 0),
        (default : SimplexCategory.toTop.{0}.obj ⦋0⦌)), by
    erw [SimplicialObject.geometricRealization_map_coend_ι]
    rfl⟩

section Inhabitant

variable {n : ℕ}

/-- `SO(n) ⊆ O(n)`. -/
def specialOrthogonal (n : ℕ) : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ) where
  carrier := {A | (A : Matrix (Fin n) (Fin n) ℝ).det = 1}
  mul_mem' {A B} ha hb := by
    change ((A : Matrix (Fin n) (Fin n) ℝ) * B).det = 1
    rw [det_mul, ha, hb, one_mul]
  one_mem' := det_one
  inv_mem' {A} ha := by
    have h : ((A⁻¹ * A : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det = 1 :=
      by rw [inv_mul_cancel]; exact det_one
    rw [Submonoid.coe_mul, det_mul, show (A : Matrix (Fin n) (Fin n) ℝ).det = 1 from ha,
      mul_one] at h
    exact h

/-- The Householder reflection `1 - (2 / v ⬝ v) v vᵀ` (the identity for `v = 0`). -/
def householder (v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - (2 / (v ⬝ᵥ v)) • vecMulVec v v

theorem toEuclideanCLM_householder (v : Fin n → ℝ) :
    toEuclideanCLM (𝕜 := ℝ) (householder v) =
      (((ℝ ∙ (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n)))ᗮ.reflection :
        EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
          EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) := by
  ext x i
  simp only [householder, map_sub, map_one, map_smul, _root_.sub_apply, one_apply_eq_self,
      _root_.smul_apply, PiLp.sub_apply, PiLp.smul_apply, ofLp_toEuclideanCLM, smul_eq_mul,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
      RCLike.ofReal_real_eq_id, id_eq, neg_sub, nsmul_eq_mul, Nat.cast_ofNat, sub_right_inj]
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, mulVec, dotProduct, vecMulVec_apply]
  rw [Finset.mul_sum, Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem eq_of_toEuclideanCLM {A B : Matrix (Fin n) (Fin n) ℝ}
    (h : toEuclideanCLM (𝕜 := ℝ) A = toEuclideanCLM (𝕜 := ℝ) B) : A = B :=
  EquivLike.injective _ h

theorem householder_mem (v : Fin n → ℝ) : householder v ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [mem_orthogonalGroup_iff', ← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
  apply eq_of_toEuclideanCLM
  rw [map_mul, map_star, map_one, toEuclideanCLM_householder]
  exact Unitary.star_mul_self_of_mem (Unitary.linearIsometryEquiv.symm _).2

theorem householder_mul_self (v : Fin n → ℝ) : householder v * householder v = 1 := by
  apply eq_of_toEuclideanCLM
  rw [map_mul, map_one, toEuclideanCLM_householder]
  ext x : 1
  simp only [mul_apply_eq_comp, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, Submodule.reflection_reflection,
      one_apply_eq_self]

theorem householder_zero : householder (0 : Fin n → ℝ) = 1 := by
  simp only [householder, dotProduct_zero, div_zero, vecMulVec_zero, smul_zero, sub_zero]

theorem det_householder {v : Fin n → ℝ} (hv : v ≠ 0) : (householder v).det = -1 := by
  have hvv : v ⬝ᵥ v ≠ 0 := fun h => hv (dotProduct_self_eq_zero.1 h)
  have : householder v = 1 + replicateCol (Fin 1) (-(2 / (v ⬝ᵥ v)) • v) *
      replicateRow (Fin 1) v := by
    ext i j
    simp only [householder, Matrix.sub_apply, one_apply, Matrix.smul_apply, vecMulVec_apply,
        smul_eq_mul, sub_eq_add_neg, replicateCol, Pi.smul_apply, neg_mul, replicateRow,
        Matrix.add_apply, mul_apply, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
        of_apply, mul_assoc, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_singleton,
        one_smul]
  rw [this, det_one_add_mul_comm, det_unique]
  have h2 : ∑ i, v i * (2 / (v ⬝ᵥ v) * v i) = 2 := by
    simp_rw [mul_left_comm _ (2 / (v ⬝ᵥ v)), ← Finset.mul_sum]
    exact div_mul_cancel₀ _ hvv
  simp only [replicateRow, replicateCol, Pi.smul_apply, smul_eq_mul, neg_mul, Fin.default_eq_zero,
      Fin.isValue, Matrix.add_apply, one_apply_eq, mul_apply, of_apply, mul_neg,
      Finset.sum_neg_distrib, h2]
  norm_num

theorem continuous_householder {X : Type*} [TopologicalSpace X] {γ : X → Fin n → ℝ}
    (hγ : Continuous γ) (h : ∀ x, γ x ≠ 0) : Continuous fun x => householder (γ x) :=
  continuous_const.sub ((continuous_const.div (hγ.dotProduct hγ)
    fun x => fun h' => h x (dotProduct_self_eq_zero.1 h')).smul (hγ.matrix_vecMulVec hγ))

/-- Cartan–Dieudonné for matrices: every orthogonal matrix is a product of Householder
reflections. -/
theorem exists_list_householder (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    ∃ l : List (Fin n → ℝ), (A : Matrix (Fin n) (Fin n) ℝ) = (l.map householder).prod := by
  let E := EuclideanSpace ℝ (Fin n)
  have hA : toEuclideanCLM (𝕜 := ℝ) (A : Matrix (Fin n) (Fin n) ℝ) ∈ unitary (E →L[ℝ] E) := by
    have h1 : (A : Matrix (Fin n) (Fin n) ℝ)ᴴ * A = 1 := by
      rw [conjTranspose_eq_transpose_of_trivial]; exact (mem_orthogonalGroup_iff' _ _).1 A.2
    have h2 : (A : Matrix (Fin n) (Fin n) ℝ) * (A : Matrix (Fin n) (Fin n) ℝ)ᴴ = 1 := by
      rw [conjTranspose_eq_transpose_of_trivial]; exact (mem_orthogonalGroup_iff _ _).1 A.2
    rw [Unitary.mem_iff, ← map_star, ← map_mul, ← map_mul, star_eq_conjTranspose, h1, h2,
      map_one]
    exact ⟨rfl, rfl⟩
  let ψ : (E ≃ₗᵢ[ℝ] E) →* (E →L[ℝ] E) :=
    (unitary (E →L[ℝ] E)).subtype.comp Unitary.linearIsometryEquiv.symm.toMonoidHom
  obtain ⟨l, -, hl⟩ := (Unitary.linearIsometryEquiv ⟨_, hA⟩).reflections_generate_dim
  refine ⟨l.map WithLp.ofLp, eq_of_toEuclideanCLM ?_⟩
  have key : toEuclideanCLM (𝕜 := ℝ) (A : Matrix (Fin n) (Fin n) ℝ) =
      ψ (Unitary.linearIsometryEquiv ⟨_, hA⟩) := rfl
  rw [key, hl, map_list_prod, map_list_prod, List.map_map, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun v _ => ?_
  simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp, Submonoid.coe_subtype,
      MonoidHom.coe_coe, Function.comp_apply, Unitary.coe_symm_linearIsometryEquiv_apply,
      toEuclideanCLM_householder, WithLp.toLp_ofLp, ψ]

/-- Products of Householder reflections are joined to powers of one fixed reflection. -/
theorem exists_path_householder_prod (hn : 2 ≤ n) (l : List (Fin n → ℝ)) :
    ∃ (m : ℕ) (F : C(unitInterval, Matrix (Fin n) (Fin n) ℝ)),
      F 0 = (l.map householder).prod ∧ F 1 = householder (fun _ => 1) ^ m ∧
      ∀ t, F t ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧ (F t).det = (-1) ^ m := by
  induction l with
  | nil => exact ⟨0, .const _ 1, rfl, rfl, fun _ => ⟨one_mem _,
      by simp only [ContinuousMap.const_one, ContinuousMap.one_apply, det_one, pow_zero]⟩⟩
  | cons v l ih =>
    obtain ⟨m, F, h0, h1, hF⟩ := ih
    by_cases hv : v = 0
    · exact ⟨m, F, by simp only [h0, hv, List.map_cons, householder_zero, List.prod_cons, one_mul],
        h1, hF⟩
    have he : (fun _ => 1 : Fin n → ℝ) ≠ 0 := fun h =>
      one_ne_zero (congrFun h ⟨0, by omega⟩)
    have hrank : 1 < Module.rank ℝ (Fin n → ℝ) := by
      rw [rank_fin_fun]; exact_mod_cast hn
    have hj := (isPathConnected_compl_singleton_of_one_lt_rank hrank 0).joinedIn v hv _ he
    let γ := hj.somePath
    have hγ : ∀ t, γ t ≠ 0 := hj.somePath_mem
    refine ⟨m + 1, ⟨fun t => householder (γ t) * F t,
      (continuous_householder γ.continuous hγ).mul F.continuous⟩, ?_, ?_, fun t => ⟨?_, ?_⟩⟩
    · simp only [ContinuousMap.coe_mk, Path.source, h0, List.map_cons, List.prod_cons, γ]
    · simp only [ContinuousMap.coe_mk, Path.target, h1, pow_succ', γ]
    · exact mul_mem (householder_mem _) (hF t).1
    · simp only [ContinuousMap.coe_mk, det_mul, det_householder (hγ t), (hF t).2, neg_mul, one_mul,
        pow_succ']

theorem eq_one_of_lt_two (hn : n < 2) (A : specialOrthogonal n) : A = 1 := by
  have hA : ((A : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det = 1 := A.2
  apply Subtype.ext; apply Subtype.ext
  interval_cases n
  · exact Subsingleton.elim _ _
  · ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simpa only [Fin.isValue, OneMemClass.coe_one, one_apply_eq, det_unique,
        Fin.default_eq_zero] using hA

/-- `SO(n)` is path-connected. -/
theorem joined_one (A : specialOrthogonal n) : Joined A 1 := by
  rcases lt_or_ge n 2 with hn | hn
  · rw [eq_one_of_lt_two hn A]
  obtain ⟨l, hl⟩ := exists_list_householder (A : Matrix.orthogonalGroup (Fin n) ℝ)
  obtain ⟨m, F, h0, h1, hF⟩ := exists_path_householder_prod hn l
  have hA : ((A : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det = 1 := A.2
  have hm : ((-1 : ℝ)) ^ m = 1 := by rw [← (hF 0).2, h0, ← hl, hA]
  have h1' : F 1 = 1 := by
    obtain ⟨k, rfl⟩ := (neg_one_pow_eq_one_iff_even (by norm_num)).1 hm
    rw [h1, ← two_mul, pow_mul, sq, householder_mul_self, one_pow]
  refine ⟨{ toFun := fun t => ⟨⟨F t, (hF t).1⟩, (hF t).2.trans hm⟩
            continuous_toFun := (F.continuous.subtype_mk _).subtype_mk _
            source' := ?_
            target' := ?_ }⟩
  · exact Subtype.ext (Subtype.ext (h0.trans hl.symm))
  · exact Subtype.ext (Subtype.ext h1')

/-- `O(n)` is a topological group (inversion is the transpose). -/
instance isTopologicalGroup_orthogonalGroup :
    IsTopologicalGroup (Matrix.orthogonalGroup (Fin n) ℝ) where
  continuous_mul := ((continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  continuous_inv := (continuous_subtype_val.matrix_transpose.congr fun _ => rfl).subtype_mk _

/-- A continuous family of orthogonal matrices over a preconnected space with one member of
determinant `1` lies in `SO(n)`. -/
theorem det_eq_one_of_preconnected {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
    (f : C(Y, Matrix.orthogonalGroup (Fin n) ℝ)) (y₀ : Y)
    (h₀ : ((f y₀ : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det = 1) (y : Y) :
    ((f y : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
  let d : Y → ℝ := fun y => ((f y : Matrix.orthogonalGroup (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ).det
  have hd : Continuous d := (continuous_subtype_val.comp f.continuous).matrix_det
  have hsq : ∀ y, d y * d y = 1 := fun y => by
    have := congrArg det ((mem_orthogonalGroup_iff' _ _).1 (f y).2)
    rwa [det_mul, det_transpose, det_one] at this
  rcases mul_self_eq_one_iff.1 (hsq y) with h | h
  · exact h
  obtain ⟨z, hz⟩ := (isPreconnected_range hd).Icc_subset ⟨y, h⟩ ⟨y₀, h₀⟩
    (show (0 : ℝ) ∈ Set.Icc (-1) 1 by norm_num)
  have := hsq z
  rw [hz, zero_mul] at this
  exact absurd this zero_ne_one

/-- NDR data make a basepoint nondegenerate: `u : X → [0, ∞)` with `u⁻¹(0) = {x₀}` and a homotopy
`c` from the identity fixing `x₀` and ending at `x₀` on `u ≤ 1/2`. The extension of `(φ, H)` is
`φ(c(x, t/2u(x)))` for `t ≤ 2u(x)` and `H(t - 2u(x))` above. -/
theorem isWellPointed_of_contraction {X : Type u} [TopologicalSpace X] {x₀ : X} (u : C(X, ℝ))
    (hu : ∀ x, 0 ≤ u x) (hux₀ : u x₀ = 0) (hu0 : ∀ x, u x = 0 → x = x₀) (c : C(X × I, X))
    (hc0 : ∀ x, c (x, 0) = x) (hcx₀ : ∀ s, c (x₀, s) = x₀)
    (hc1 : ∀ x, u x ≤ 1 / 2 → c (x, 1) = x₀) : IsWellPointed x₀ := by
  intro Y _ φ H hH
  have hH0 : H (PUnit.unit, 0) = φ x₀ := hH _
  let F1 : X × I → Y := fun p =>
    φ (c (p.1, Set.projIcc 0 1 zero_le_one ((p.2 : ℝ) / (2 * u p.1))))
  let F2 : X × I → Y := fun p =>
    H (PUnit.unit, Set.projIcc 0 1 zero_le_one ((p.2 : ℝ) - 2 * u p.1))
  have hF2 : Continuous F2 :=
    H.continuous.comp (continuous_const.prodMk (continuous_projIcc.comp (by fun_prop)))
  have hF1 : ContinuousOn F1 {p | (p.2 : ℝ) ≤ 2 * u p.1} := by
    rintro ⟨x, t⟩ hp
    by_cases hup : u x = 0
    · obtain rfl := hu0 x hup
      refine ContinuousAt.continuousWithinAt ?_
      have hval : F1 (x, t) = φ x := congrArg φ (hcx₀ _)
      show Filter.Tendsto F1 _ _
      rw [hval]
      refine φ.continuous.continuousAt.tendsto.comp (Filter.tendsto_def.2 fun V hV => ?_)
      have hall : ∀ᶠ y in 𝓝 x, ∀ r ∈ (Set.univ : Set I), c (y, r) ∈ V :=
        isCompact_univ.eventually_forall_of_forall_eventually fun r _ =>
          c.continuous.continuousAt.preimage_mem_nhds (by rw [hcx₀]; exact hV)
      exact ((continuous_fst.tendsto (x, t)).eventually hall).mono fun q hq => hq _ trivial
    · refine ContinuousAt.continuousWithinAt ?_
      exact φ.continuous.continuousAt.comp (c.continuous.continuousAt.comp
        (continuousAt_fst.prodMk (continuous_projIcc.continuousAt.comp
          ((continuous_subtype_val.comp continuous_snd).continuousAt.div
            (continuous_const.mul (u.continuous.comp continuous_fst)).continuousAt
            (mul_ne_zero two_ne_zero hup)))))
  refine ⟨⟨fun p => if (p.2 : ℝ) ≤ 2 * u p.1 then F1 p else F2 p,
    continuous_if_le (continuous_subtype_val.comp continuous_snd)
      (continuous_const.mul (u.continuous.comp continuous_fst)) hF1 hF2.continuousOn ?_⟩,
    fun x => ?_, fun a t => ?_⟩
  · rintro ⟨x, t⟩ (h : (t : ℝ) = 2 * u x)
    by_cases hux : u x = 0
    · obtain rfl := hu0 x hux
      have ht : (t : ℝ) - 2 * u x = 0 := by rw [h, sub_self]
      show φ (c (x, _)) = H (PUnit.unit, Set.projIcc 0 1 zero_le_one ((t : ℝ) - 2 * u x))
      rw [hcx₀, ht, Set.projIcc_left]
      exact hH0.symm
    · have h1 : (t : ℝ) / (2 * u x) = 1 := by rw [h]; exact div_self (mul_ne_zero two_ne_zero hux)
      have ht : (t : ℝ) - 2 * u x = 0 := by rw [h, sub_self]
      have hle : u x ≤ 1 / 2 := by linarith [t.2.2]
      show φ (c (x, Set.projIcc 0 1 zero_le_one ((t : ℝ) / (2 * u x)))) =
        H (PUnit.unit, Set.projIcc 0 1 zero_le_one ((t : ℝ) - 2 * u x))
      rw [h1, ht, Set.projIcc_left, Set.projIcc_right]
      exact (congrArg φ (hc1 x hle)).trans hH0.symm
  · have h0 : ((0 : I) : ℝ) ≤ 2 * u x := by
      rw [Set.Icc.coe_zero]; exact mul_nonneg zero_le_two (hu x)
    show (if ((0 : I) : ℝ) ≤ 2 * u x then F1 (x, 0) else F2 (x, 0)) = φ x
    rw [if_pos h0]
    show φ (c (x, Set.projIcc 0 1 zero_le_one (((0 : I) : ℝ) / (2 * u x)))) = φ x
    rw [Set.Icc.coe_zero, zero_div, Set.projIcc_left]
    exact congrArg φ (hc0 x)
  · obtain rfl : a = PUnit.unit := rfl
    show (if (t : ℝ) ≤ 2 * u x₀ then F1 (x₀, t) else F2 (x₀, t)) = H (PUnit.unit, t)
    rw [hux₀, mul_zero]
    split_ifs with ht
    · obtain rfl : t = 0 := Subtype.ext (le_antisymm ht t.2.1)
      exact (congrArg φ (hcx₀ _)).trans hH0.symm
    · show H (PUnit.unit, Set.projIcc 0 1 zero_le_one ((t : ℝ) - 2 * u x₀)) = _
      rw [hux₀, mul_zero, sub_zero, Set.projIcc_val]

/-- `‖A - 1‖²`, the squared Frobenius distance of a matrix from `1`. -/
def distOneSq (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, (A i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j) ^ 2

theorem continuous_distOneSq : Continuous (distOneSq (n := n)) := by
  unfold distOneSq
  fun_prop

theorem distOneSq_nonneg (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ distOneSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem eq_one_of_distOneSq_eq_zero {A : Matrix (Fin n) (Fin n) ℝ} (h : distOneSq A = 0) :
    A = 1 := by
  ext i j
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => sq_nonneg _).1 h i (Finset.mem_univ _)
  have hij := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 hi j (Finset.mem_univ _)
  exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hij)

theorem distOneSq_one : distOneSq (1 : Matrix (Fin n) (Fin n) ℝ) = 0 :=
  Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
    rw [sub_self]; exact zero_pow two_ne_zero

/-- For `A` orthogonal and `0 ≤ μ ≤ 1`, `1 + μA` is invertible unless `μ = 1` and `A` has the
eigenvalue `-1`, which forces `‖A - 1‖² ≥ 4`. -/
theorem isUnit_det_one_add_smul {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ * A = 1) {μ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (h : μ = 1 → distOneSq A ≤ 1 / 2) :
    IsUnit (1 + μ • A).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv, hBv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  rw [add_mulVec, one_mulVec, smul_mulVec] at hBv
  have hv' : v = -(μ • (A *ᵥ v)) := eq_neg_of_add_eq_zero_left hBv
  have hnorm : (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ v := by
    calc (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = (v ᵥ* Aᵀ) ⬝ᵥ (A *ᵥ v) := by rw [vecMul_transpose]
      _ = v ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ v)) := (dotProduct_mulVec _ _ _).symm
      _ = v ⬝ᵥ v := by rw [mulVec_mulVec, hA, one_mulVec]
  have hvv : v ⬝ᵥ v ≠ 0 := fun h0 => hv (dotProduct_self_eq_zero.1 h0)
  have hsq : v ⬝ᵥ v = μ ^ 2 * (v ⬝ᵥ v) := by
    conv_lhs => rw [hv']
    rw [neg_dotProduct, dotProduct_neg, neg_neg, smul_dotProduct, dotProduct_smul, hnorm,
      smul_eq_mul, smul_eq_mul]
    ring
  have hμ : μ = 1 := by
    have h2 : μ ^ 2 = 1 := by
      have := mul_right_cancel₀ hvv (hsq.symm.trans (one_mul _).symm)
      exact this
    nlinarith
  have hd := h hμ
  rw [hμ, one_smul] at hv'
  have hAv : A *ᵥ v = -v := neg_eq_iff_eq_neg.1 hv'.symm
  have hrow : ∀ i, ∑ j, (A i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j) * v j = -2 * v i := by
    intro i
    have hi := congrFun hAv i
    simp only [mulVec, dotProduct, Pi.neg_apply] at hi
    simp only [sub_mul, Finset.sum_sub_distrib, hi, one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  have key : ∑ i, (-2 * v i) ^ 2 ≤ distOneSq A * ∑ j, v j ^ 2 := by
    rw [distOneSq, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => by rw [← hrow i]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hpos : 0 < ∑ j, v j ^ 2 := by
    have : v ⬝ᵥ v = ∑ j, v j ^ 2 := by simp only [dotProduct, sq]
    rw [← this]
    exact lt_of_le_of_ne (by rw [this]; exact Finset.sum_nonneg fun j _ => sq_nonneg _)
      (Ne.symm hvv)
  have hsum : ∑ i, (-2 * v i) ^ 2 = 4 * ∑ j, v j ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  nlinarith [distOneSq_nonneg A]

/-- The contraction `(A + μ) (1 + μA)⁻¹` of `O(n)` onto `1`: orthogonal when `1 + μA` is
invertible, `A` at `μ = 0` and `1` at `μ = 1`. -/
theorem mul_inv_mem_orthogonalGroup {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ) {μ : ℝ} (hB : IsUnit (1 + μ • A).det) :
    (A + μ • 1) * (1 + μ • A)⁻¹ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [mem_orthogonalGroup_iff'] at hA ⊢
  have hBt : IsUnit (1 + μ • A)ᵀ.det := by rwa [det_transpose]
  have key : (A + μ • 1)ᵀ * (A + μ • 1) = (1 + μ • A)ᵀ * (1 + μ • A) := by
    simp only [transpose_add, transpose_smul, transpose_one, add_mul, mul_add, smul_mul_assoc,
      mul_smul_comm, Matrix.one_mul, Matrix.mul_one, smul_smul, smul_add, hA]
    abel
  calc ((A + μ • 1) * (1 + μ • A)⁻¹)ᵀ * ((A + μ • 1) * (1 + μ • A)⁻¹)
      = (1 + μ • A)⁻¹ᵀ * ((A + μ • 1)ᵀ * (A + μ • 1)) * (1 + μ • A)⁻¹ := by
        rw [transpose_mul]; simp only [Matrix.mul_assoc]
    _ = (1 + μ • A)ᵀ⁻¹ * ((1 + μ • A)ᵀ * (1 + μ • A)) * (1 + μ • A)⁻¹ := by
        rw [key, transpose_nonsing_inv]
    _ = 1 := by
        rw [← Matrix.mul_assoc, nonsing_inv_mul _ hBt, Matrix.one_mul, mul_nonsing_inv _ hB]

theorem det_mul_inv_eq {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ) {μ : ℝ} (hB : IsUnit (1 + μ • A).det) :
    ((A + μ • 1) * (1 + μ • A)⁻¹).det = A.det := by
  rw [mem_orthogonalGroup_iff] at hA
  have h : A + μ • 1 = A * (1 + μ • A)ᵀ := by
    rw [transpose_add, transpose_one, transpose_smul, Matrix.mul_add, Matrix.mul_one,
      Matrix.mul_smul, hA]
  rw [h, det_mul, det_mul, det_transpose, det_nonsing_inv, mul_assoc,
    Ring.mul_inverse_cancel _ hB, mul_one]

/-- The weight `β(A) = clamp(3 - 4‖A - 1‖²) ∈ [0, 1]`, `1` on `‖A - 1‖² ≤ 1/2`. -/
def contractionWeight (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (Set.projIcc (0 : ℝ) 1 zero_le_one (3 - 4 * distOneSq A) : ℝ)

theorem isUnit_det_contraction (A : Matrix.orthogonalGroup (Fin n) ℝ) (s : I) :
    IsUnit (1 + ((s : ℝ) * contractionWeight (A : Matrix (Fin n) (Fin n) ℝ)) •
      (A : Matrix (Fin n) (Fin n) ℝ)).det := by
  obtain ⟨hβ0, hβ1⟩ := (Set.projIcc (0 : ℝ) 1 zero_le_one
    (3 - 4 * distOneSq (A : Matrix (Fin n) (Fin n) ℝ))).2
  refine isUnit_det_one_add_smul ((mem_orthogonalGroup_iff' _ _).1 A.2)
    (mul_nonneg s.2.1 hβ0) (mul_le_one₀ s.2.2 hβ0 hβ1) fun h => ?_
  have hβ' : contractionWeight (A : Matrix (Fin n) (Fin n) ℝ) = 1 := by
    apply le_antisymm hβ1
    calc (1 : ℝ) = s * contractionWeight _ := h.symm
      _ ≤ 1 * contractionWeight _ := mul_le_mul_of_nonneg_right s.2.2 hβ0
      _ = _ := one_mul _
  have := (Set.projIcc_eq_right zero_lt_one).1 (Subtype.ext hβ')
  linarith

/-- The contraction `c(A, s) = (A + μ)(1 + μA)⁻¹`, `μ = s · β(A)`, of `O(n)` onto `1`. -/
def orthogonalContraction (n : ℕ) :
    C(Matrix.orthogonalGroup (Fin n) ℝ × I, Matrix.orthogonalGroup (Fin n) ℝ) where
  toFun p := ⟨((p.1 : Matrix (Fin n) (Fin n) ℝ) +
      ((p.2 : ℝ) * contractionWeight (p.1 : Matrix (Fin n) (Fin n) ℝ)) • 1) *
      (1 + ((p.2 : ℝ) * contractionWeight (p.1 : Matrix (Fin n) (Fin n) ℝ)) •
        (p.1 : Matrix (Fin n) (Fin n) ℝ))⁻¹,
    mul_inv_mem_orthogonalGroup p.1.2 (isUnit_det_contraction p.1 p.2)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun p => ?_) _
    have hw : Continuous fun p : Matrix.orthogonalGroup (Fin n) ℝ × I =>
        (p.2 : ℝ) * contractionWeight (p.1 : Matrix (Fin n) (Fin n) ℝ) :=
      (continuous_subtype_val.comp continuous_snd).mul (continuous_subtype_val.comp
        (continuous_projIcc.comp (continuous_const.sub (continuous_const.mul
          (continuous_distOneSq.comp (continuous_subtype_val.comp continuous_fst))))))
    have hB : Continuous fun p : Matrix.orthogonalGroup (Fin n) ℝ × I =>
        1 + ((p.2 : ℝ) * contractionWeight (p.1 : Matrix (Fin n) (Fin n) ℝ)) •
          (p.1 : Matrix (Fin n) (Fin n) ℝ) :=
      continuous_const.add (hw.smul (continuous_subtype_val.comp continuous_fst))
    refine ((continuous_subtype_val.comp continuous_fst).add (hw.smul continuous_const)
      ).continuousAt.mul ((continuousAt_matrix_inv _ ?_).comp hB.continuousAt)
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (isUnit_det_contraction p.1 p.2).ne_zero

theorem orthogonalContraction_zero (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    orthogonalContraction n (A, 0) = A := by
  apply Subtype.ext
  show ((A : Matrix (Fin n) (Fin n) ℝ) + (((0 : I) : ℝ) * _) • 1) *
    (1 + (((0 : I) : ℝ) * _) • (A : Matrix (Fin n) (Fin n) ℝ))⁻¹ = A
  rw [Set.Icc.coe_zero, zero_mul, zero_smul, zero_smul, add_zero, add_zero, inv_one,
    Matrix.mul_one]

theorem orthogonalContraction_one_left (s : I) :
    orthogonalContraction n (1, s) = 1 := by
  apply Subtype.ext
  have hB := isUnit_det_contraction (1 : Matrix.orthogonalGroup (Fin n) ℝ) s
  show ((1 : Matrix (Fin n) (Fin n) ℝ) + _ • 1) * (1 + _ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ = 1
  exact mul_nonsing_inv _ hB

theorem orthogonalContraction_one_right (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (hA : distOneSq (A : Matrix (Fin n) (Fin n) ℝ) ≤ 1 / 2) :
    orthogonalContraction n (A, 1) = 1 := by
  have hβ : contractionWeight (A : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    congrArg Subtype.val ((Set.projIcc_eq_right zero_lt_one).2 (by linarith))
  have hB := isUnit_det_contraction A 1
  apply Subtype.ext
  show ((A : Matrix (Fin n) (Fin n) ℝ) + (((1 : I) : ℝ) * _) • 1) *
    (1 + (((1 : I) : ℝ) * _) • (A : Matrix (Fin n) (Fin n) ℝ))⁻¹ = 1
  rw [hβ, Set.Icc.coe_one, mul_one, one_smul] at hB ⊢
  rw [one_smul, add_comm (A : Matrix (Fin n) (Fin n) ℝ) 1]
  exact mul_nonsing_inv _ hB

/-- Test for the field `isWellPointed`: `O(n)` is nondegenerately based at `1`.
Catalogue: ht-def-string-bordism. -/
theorem isWellPointed_one_orthogonalGroup (n : ℕ) :
    IsWellPointed (1 : Matrix.orthogonalGroup (Fin n) ℝ) :=
  isWellPointed_of_contraction (X := Matrix.orthogonalGroup (Fin n) ℝ) (x₀ := 1)
    ⟨fun A => distOneSq (A : Matrix (Fin n) (Fin n) ℝ),
      continuous_distOneSq.comp continuous_subtype_val⟩
    (fun _ => distOneSq_nonneg _) distOneSq_one
    (fun _ h => Subtype.ext (eq_one_of_distOneSq_eq_zero h)) (orthogonalContraction n)
    orthogonalContraction_zero orthogonalContraction_one_left orthogonalContraction_one_right

/-- The contraction of `O(n)` restricted to `SO(n)` (it preserves the determinant). -/
def soContraction (n : ℕ) : C(specialOrthogonal n × I, specialOrthogonal n) where
  toFun p := ⟨orthogonalContraction n ((p.1 : Matrix.orthogonalGroup (Fin n) ℝ), p.2),
    (det_mul_inv_eq (p.1 : Matrix.orthogonalGroup (Fin n) ℝ).2
      (isUnit_det_contraction _ _)).trans p.1.2⟩
  continuous_toFun := ((orthogonalContraction n).continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk _

/-- Test for the field `isWellPointed`: `SO(n)` is nondegenerately based at `1`.
Catalogue: ht-def-string-bordism. -/
theorem isWellPointed_one_specialOrthogonal (n : ℕ) :
    IsWellPointed (1 : specialOrthogonal n) :=
  isWellPointed_of_contraction (X := specialOrthogonal n) (x₀ := 1)
    ⟨fun A : specialOrthogonal n => distOneSq ((A : Matrix.orthogonalGroup (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ), continuous_distOneSq.comp
        (continuous_subtype_val.comp continuous_subtype_val)⟩
    (fun _ => distOneSq_nonneg _) distOneSq_one
    (fun _ h => Subtype.ext (Subtype.ext (eq_one_of_distOneSq_eq_zero h))) (soContraction n)
    (fun _ => Subtype.ext (orthogonalContraction_zero _))
    (fun s => Subtype.ext (orthogonalContraction_one_left s))
    (fun _ hA => Subtype.ext (orthogonalContraction_one_right _ hA))

/-- The oriented model `SO(n) ↪ O(n)` of `O(n)⟨1⟩`: `SO(n)` is path-connected and the inclusion
is bijective on `πⱼ`, `j ≥ 1`; `BSO(n) → BO(n)` is the `1`-connected cover. -/
def soModel (n : ℕ) : OrthogonalCoverModel n 1 where
  carrier := specialOrthogonal n
  isWellPointed := isWellPointed_one_specialOrthogonal n
  toHom := (specialOrthogonal n).subtype
  continuous_toHom := continuous_subtype_val
  connected j hj δ := by
    obtain rfl : j = 0 := by omega
    let x₀ : Fin 0 → unitInterval := fun i => i.elim0
    let p := (joined_one (δ.1 x₀)).somePath
    exact ⟨{ toFun := fun q => p q.1
             continuous_toFun := p.continuous.comp continuous_fst
             map_zero_left := fun x => by
               simp only [Path.source]; exact congrArg δ.1 (Subsingleton.elim _ _)
             map_one_left := fun x => p.target
             prop' := fun _ _ ⟨i, _⟩ => i.elim0 }⟩
  surj j hj γ := by
    let x₀ : Fin j → unitInterval := fun _ => 0
    have hx₀ : x₀ ∈ Cube.boundary (Fin j) := ⟨⟨0, hj⟩, Or.inl rfl⟩
    have hdet := det_eq_one_of_preconnected γ.1 x₀ (by rw [γ.2 x₀ hx₀]; exact det_one)
    refine ⟨⟨⟨fun x => ⟨γ.1 x, hdet x⟩, γ.1.continuous.subtype_mk _⟩,
      fun y hy => Subtype.ext (γ.2 y hy)⟩, ?_⟩
    exact .refl _
  inj j hj δ δ' h := by
    obtain ⟨H⟩ := h
    let x₀ : Fin j → unitInterval := fun _ => 0
    have hx₀ : x₀ ∈ Cube.boundary (Fin j) := ⟨⟨0, hj⟩, Or.inl rfl⟩
    have hdet := det_eq_one_of_preconnected H.toContinuousMap (0, x₀) (by
      rw [ContinuousMap.HomotopyWith.coe_toContinuousMap, H.apply_zero]
      change (((δ.1 x₀ : specialOrthogonal n) : Matrix.orthogonalGroup (Fin n) ℝ) :
        Matrix (Fin n) (Fin n) ℝ).det = 1
      rw [δ.2 x₀ hx₀]; exact det_one)
    exact ⟨{ toFun := fun q => ⟨H q, hdet q⟩
             continuous_toFun := H.continuous.subtype_mk _
             map_zero_left := fun x => Subtype.ext (H.apply_zero x)
             map_one_left := fun x => Subtype.ext (H.apply_one x)
             prop' := fun t x hx => Subtype.ext (H.prop' t x hx) }⟩

/-- `diag(A, 1)`, indexed by `Fin (n + 1) = Fin n ⊕ Fin 1`. -/
def blockOne (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 1)

theorem blockOne_one : blockOne (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  simp only [blockOne, fromBlocks_one, reindex_apply, submatrix_one_equiv]

theorem blockOne_mul (A B : Matrix (Fin n) (Fin n) ℝ) :
    blockOne (A * B) = blockOne A * blockOne B := by
  simp only [blockOne, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply, Matrix.mul_zero,
      add_zero, Matrix.mul_one, Matrix.zero_mul, mul_one, zero_add]

theorem blockOne_transpose (A : Matrix (Fin n) (Fin n) ℝ) : (blockOne A)ᵀ = blockOne Aᵀ := by
  simp only [blockOne, reindex_apply, transpose_submatrix, fromBlocks_transpose, transpose_zero,
      transpose_one]

theorem det_blockOne (A : Matrix (Fin n) (Fin n) ℝ) : (blockOne A).det = A.det := by
  simp only [blockOne, reindex_apply, det_submatrix_equiv_self, det_fromBlocks_one₂₂,
      Matrix.mul_zero, sub_zero]

theorem blockOne_mulVec_append (A : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (b : Fin 1 → ℝ) :
    blockOne A *ᵥ Fin.append a b = Fin.append (A *ᵥ a) b := by
  have h : (Fin.append a b ∘ ⇑(finSumFinEquiv.symm.symm : Fin n ⊕ Fin 1 ≃ Fin (n + 1))) =
      Sum.elim a b := by
    funext x; cases x <;> simp only [Equiv.symm_symm, Function.comp_apply,
        finSumFinEquiv_apply_left, Fin.append_left, Sum.elim_inl, finSumFinEquiv_apply_right,
        Fin.append_right, Sum.elim_inr]
  funext i
  rw [blockOne, reindex_apply, submatrix_mulVec_equiv, h, fromBlocks_mulVec]
  induction i using Fin.addCases with
  | left i => simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, one_mulVec,
      zero_add, Function.comp_apply, finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl,
      Fin.append_left]
  | right i => simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, one_mulVec,
      zero_add, Function.comp_apply, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr,
      Fin.append_right]

/-- The stabilisation `SO(n) → SO(n + 1)`, `A ↦ diag(A, 1)`. -/
def soStab (n : ℕ) : specialOrthogonal n →* specialOrthogonal (n + 1) where
  toFun A := ⟨⟨blockOne ((A : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ), by
      rw [mem_orthogonalGroup_iff', blockOne_transpose, ← blockOne_mul,
        (mem_orthogonalGroup_iff' _ _).1 (A : Matrix.orthogonalGroup (Fin n) ℝ).2, blockOne_one]⟩,
    (det_blockOne _).trans A.2⟩
  map_one' := Subtype.ext (Subtype.ext blockOne_one)
  map_mul' A B := Subtype.ext (Subtype.ext (blockOne_mul _ _))

theorem continuous_soStab (n : ℕ) : Continuous (soStab n) :=
  (((((continuous_subtype_val.comp continuous_subtype_val).matrix_fromBlocks continuous_const
    continuous_const continuous_const).matrix_reindex finSumFinEquiv finSumFinEquiv)).subtype_mk
      _).subtype_mk _

theorem soStab_smash (n : ℕ) (g : (soModel n).carrier) (x : sphere n) (t : sphere 1) :
    sphereSmash n 1 (g • x, t) = soStab n g • sphereSmash n 1 (x, t) := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe a => induction t using OnePoint.rec with
    | infty => rfl
    | coe b =>
      change ((Fin.append (_ *ᵥ a) b : Fin (n + 1) → ℝ) : sphere (n + 1)) =
        ((blockOne _ *ᵥ Fin.append a b : Fin (n + 1) → ℝ) : sphere (n + 1))
      rw [blockOne_mulVec_append]
      rfl

/-- `B(∗, stab, ∧) : B(∗, SO(n), Sⁿ) × S¹ → B(∗, SO(n+1), Sⁿ⁺¹)`. -/
def soBarSmash (n : ℕ) :
    C(SimplicialObject.geometricRealization.obj
        (MulAction.barSimplicial (soModel n).carrier (sphere n)) × sphere 1,
      SimplicialObject.geometricRealization.obj
        (MulAction.barSimplicial (soModel (n + 1)).carrier (sphere (n + 1)))) :=
  MulAction.barRealizationProd (soStab n) (sphereSmash n 1) (soStab_smash n) (continuous_soStab n)

/-- `B(∗, stab, ∧)` carries the section at `∞` into the section at `∞`. -/
theorem soBarSmash_mem_section (n : ℕ) (y) (hy : y ∈ Set.range
    (SimplicialObject.geometricRealization.map (MulAction.barSimplicialMap
      (MonoidHom.id (soModel n).carrier) continuous_id (.const PUnit.{1} (∞ : sphere n))
        fun _ _ => rfl))) (t : sphere 1) :
    soBarSmash n (y, t) ∈ Set.range
      (SimplicialObject.geometricRealization.map (MulAction.barSimplicialMap
        (MonoidHom.id (soModel (n + 1)).carrier) continuous_id
          (.const PUnit.{1} (∞ : sphere (n + 1))) fun _ _ => rfl)) := by
  obtain ⟨z, rfl⟩ := hy
  obtain ⟨k, p, rfl⟩ := SimplicialObject.exists_coend_ι _ z
  refine ⟨SimplicialObject.geometricRealization.map (MulAction.barSimplicialMap (soStab n)
    (continuous_soStab n) (ContinuousMap.id PUnit.{1}) fun _ _ => rfl)
      (coend.ι ((SimplexCategory.realizationBifunctor (𝟭 SimplexCategory)).obj
        (MulAction.barSimplicial (soModel n).carrier PUnit.{1})) k p), ?_⟩
  rw [SimplicialObject.geometricRealization_map_coend_ι, soBarSmash]
  erw [MulAction.barRealizationProd_coend_ι, SimplicialObject.geometricRealization_map_coend_ι,
    SimplicialObject.geometricRealization_map_coend_ι]
  rfl

/-- Oriented bordism `MSO = MO⟨2⟩`: levels the Thom spaces of `SO(n) ↪ O(n)`, stabilisations
`A ↦ diag(A, 1)`, structure maps `([e], t) ↦ [B(∗, stab, ∧)(e, t)]` descended to the collapses. -/
def orientedBordism : ConnectedCoverThomSpectrum 1 where
  model := soModel
  stab := soStab
  continuous_stab := continuous_soStab
  stab_smash := soStab_smash
  σ n := TopCat.collapseProdMap (soBarSmash n) (soBarSmash_mem_section n)
  σ_toThomSpace _ _ _ := rfl

/-- Catalogue: ht-def-string-bordism. -/
theorem nonempty_connectedCoverThomSpectrum_one : Nonempty (ConnectedCoverThomSpectrum 1) :=
  ⟨orientedBordism⟩

/-- Inhabitant: the level groups of `MSO` are nondegenerately based at `1`.
Catalogue: ht-def-string-bordism. -/
theorem orientedBordism_model_isWellPointed (n : ℕ) :
    IsWellPointed (1 : (orientedBordism.model n).carrier) :=
  (orientedBordism.model n).isWellPointed

/-- Inhabitant: the level-`2` structure map of `MSO` sends `([e], t)` to `[B(∗, stab, ∧)(e, t)]`.
Catalogue: ht-def-string-bordism. -/
theorem orientedBordism_σ_two (e) (t : sphere 1) :
    orientedBordism.σ 2 ((soModel 2).toThomSpace e, t) =
      (soModel 3).toThomSpace (soBarSmash 2 (e, t)) :=
  rfl

end Inhabitant

/-- Characterisation: `expOf L` is Mathlib's `exp` composed with `L`, `(exp A).subst L`, for `L`
with zero constant term; so the elliptic characteristic series are `exp` of their logarithms.
Catalogue: ht-con-ochanine-genus. -/
theorem expOf_eq_subst_exp {A : Type*} [CommRing A] [Algebra ℚ A] (L : A⟦X⟧)
    (hL : constantCoeff L = 0) : Bordism.expOf L = (exp A).subst L := by
  ext d
  obtain ⟨L', rfl⟩ := X_dvd_iff.2 hL
  have hz : ∀ m, d < m → coeff d ((X * L') ^ m) = 0 := fun m hm => by
    rw [mul_pow, coeff_X_pow_mul', if_neg (not_le.2 hm)]
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hL), Bordism.expOf, coeff_mk,
    finsum_eq_sum_of_support_subset (s := Finset.range (d + 1))]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [coeff_exp, smul_eq_mul, Algebra.smul_def, one_div]
  · intro m hm
    rw [Finset.coe_range, Set.mem_Iio, Nat.lt_succ_iff]
    by_contra h
    exact hm (by simp only [hz m (not_le.1 h), smul_zero])

/-- Test (normalisation): the Ochanine characteristic series has constant term `1`.
Catalogue: ht-con-ochanine-genus. -/
theorem constantCoeff_ochanineCharacteristicSeries :
    constantCoeff Bordism.ochanineCharacteristicSeries = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  exact coeff_zero_expOf _

/-- Interpolation with `Â`: the `q⁰` term of the Ochanine genus of K3 is `Â(K3) = 2`.
Catalogue: ht-con-ochanine-genus. -/
theorem ochanineGenus_K3_coeff_zero :
    coeff 0 (Bordism.ochanineGenus fun _ : Nat.Partition 1 => -48) = 2 := by
  rw [Bordism.ochanineGenus, Bordism.ochanineCharacteristicSeries, coeff_genus_dim_four]
  norm_num

/-- The `q¹` term of the Ochanine genus of K3 is `+48` (the factor `Λ_{-q}T` at `n = 1`).
Catalogue: ht-con-ochanine-genus. -/
theorem ochanineGenus_K3_coeff_one :
    coeff 1 (Bordism.ochanineGenus fun _ : Nat.Partition 1 => -48) = 48 := by
  rw [Bordism.ochanineGenus, Bordism.ochanineCharacteristicSeries, coeff_genus_dim_four]
  norm_num

/-- `w(pt) = 1`, the constant term of the characteristic series with no classes present.
Catalogue: ht-def-witten-genus. -/
theorem wittenGenus_point : Bordism.wittenGenus (fun _ : Nat.Partition 0 => 1) = 1 ∧
    constantCoeff Bordism.wittenCharacteristicSeries = 1 := by
  refine ⟨by simp only [Bordism.wittenGenus, Bordism.genusOfSNumbers, Finset.univ_unique,
      Nat.Partition.partition_zero_parts, Multiset.map_zero, Multiset.prod_zero, Int.cast_one,
      mul_one, Finset.sum_const, Finset.card_singleton, one_smul], ?_⟩
  rw [← coeff_zero_eq_constantCoeff_apply]
  exact coeff_zero_expOf _

/-- The `q⁰` term of the Witten genus of K3 is `Â(K3) = 2`.
Catalogue: ht-def-witten-genus. -/
theorem wittenGenus_K3_coeff_zero :
    coeff 0 (Bordism.wittenGenus fun _ : Nat.Partition 1 => -48) = 2 := by
  rw [Bordism.wittenGenus, Bordism.wittenCharacteristicSeries, coeff_genus_dim_four]
  norm_num

/-- The `q¹` term of the Witten genus of K3 is `-48` (the factor `Sym_q T` at `n = 1`).
Catalogue: ht-def-witten-genus. -/
theorem wittenGenus_K3_coeff_one :
    coeff 1 (Bordism.wittenGenus fun _ : Nat.Partition 1 => -48) = -48 := by
  rw [Bordism.wittenGenus, Bordism.wittenCharacteristicSeries, coeff_genus_dim_four]
  norm_num

end BordismGenusSanity

end
end
