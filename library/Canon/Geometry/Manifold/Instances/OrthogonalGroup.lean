import Canon.Topology.Instances.ProjectiveSpace
import Canon.Topology.CWComplex.Classical.Relative
import Canon.Geometry.Manifold.Instances.Stiefel
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Data.List.Sort

open Matrix WithLp Module EuclideanSpace

local notation "𝔼" n:max => EuclideanSpace ℝ (Fin n)

noncomputable section

/-- The *reflection* `r(v) ∈ O(n)` across the hyperplane `v^⊥` of vectors orthogonal to a nonzero
`v ∈ ℝⁿ`: the matrix, in the standard basis, of Mathlib's `Submodule.reflection (ℝ ∙ v)ᗮ`, i.e.
`x ↦ x - 2 (⟪v, x⟫ / |v|²) v`. It is defined for `v ≠ 0` only, as is usual (it has
determinant `-1` and depends only on the line `ℝv`).
Original citation: Hatcher, Algebraic Topology, §3.D.
See more: Ernst, Cell Complexes for Arrangements with Group Actions, arXiv:0905.4434.
Catalogue: ht-def-reflection-linear-algebra. -/
def Matrix.orthogonalGroup.reflection {n : ℕ} (v : {v : 𝔼 n // v ≠ 0}) :
    orthogonalGroup (Fin n) ℝ :=
  ⟨_, (ℝ ∙ (v : 𝔼 n))ᗮ.reflection.toMatrix_mem_unitaryGroup (EuclideanSpace.basisFun (Fin n) ℝ)
    (EuclideanSpace.basisFun (Fin n) ℝ)⟩

/-- A finite sequence `I = (i₁, …, i_m)` is *admissible* for `SO(n)` if `I` is the one-term
sequence `(0)`, or `m ≥ 1` and `n > i₁ > ⋯ > i_m > 0`. The empty sequence is not admissible (the
`0`-cell is indexed by `(0)`); for `n ≤ 1` only `(0)` is admissible.
Original citation: Hatcher, Algebraic Topology, §3.D.
See more: Kronholm, On the equivariant cohomology of rotation groups and Stiefel manifolds,
arXiv:1107.5865, §2, before and in Proposition 2.1.
Catalogue: ht-def-admissible-sequence. -/
def Matrix.specialOrthogonalGroup.IsAdmissible (n : ℕ) (I : List ℕ) : Prop :=
  I = [0] ∨ (I ≠ [] ∧ I.SortedGT ∧ ∀ i ∈ I, 0 < i ∧ i < n)

namespace FinRealProjectiveSpace

open Matrix.orthogonalGroup

/-- The map `ρ : Pⁿ → SO(n + 1)`, `ρ[v] = r(v) r(e₁)` with `e₁` the first standard basis vector: a
product of two reflections, so of determinant `1`, and depending only on the line `ℝv`. This is
Hatcher's `ρ : Pⁿ⁻¹ → SO(n)` with `n` shifted by one; it is injective, an embedding.
Original citation: Hatcher, Algebraic Topology, §3.D.
See more: Ernst, Cell Complexes for Arrangements with Group Actions, arXiv:0905.4434.
Catalogue: ht-con-embedding-p-n-1-so-n. -/
def toSpecialOrthogonalGroup (n : ℕ) :
    C(FinRealProjectiveSpace n, specialOrthogonalGroup (Fin (n + 1)) ℝ) :=
  have hdet : ∀ w w' : {w : 𝔼 (n + 1) // w ≠ 0},
      ((reflection w : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) * reflection w').det = 1 := by
    intro w w'
    have hf : ∀ K : Submodule ℝ (𝔼 (n + 1)), finrank ℝ K + finrank ℝ Kᗮ = n + 1 := fun K => by
      rw [K.finrank_add_finrank_orthogonal, finrank_euclideanSpace_fin]
    have := hf (ℝ ∙ (w : 𝔼 (n + 1))); have := hf (ℝ ∙ (w : 𝔼 (n + 1)))ᗮ
    have := hf (ℝ ∙ (w' : 𝔼 (n + 1))); have := hf (ℝ ∙ (w' : 𝔼 (n + 1)))ᗮ
    have := finrank_span_singleton (K := ℝ) w.2; have := finrank_span_singleton (K := ℝ) w'.2
    simp only [reflection, det_mul, LinearMap.det_toMatrix, Submodule.det_reflection, ← pow_add]
    exact Even.neg_one_pow (by rw [even_iff_two_dvd]; omega)
  { toFun := Projectivization.lift
      (fun v => ⟨(reflection v * reflection ⟨single 0 1, by
            simp only [ne_eq, PiLp.single_eq_zero_iff, one_ne_zero, not_false_eq_true]⟩ :
          orthogonalGroup (Fin (n + 1)) ℝ),
        mem_specialOrthogonalGroup_iff.2
          ⟨SetLike.coe_mem _, by rw [Submonoid.coe_mul]; exact hdet _ _⟩⟩)
      (by
        rintro ⟨a, ha⟩ ⟨b, hb⟩ t (hab : a = t • b)
        have ht : t ≠ 0 := by rintro rfl; exact ha (by rw [hab, zero_smul])
        have hs : ℝ ∙ a = ℝ ∙ b := by rw [hab, Submodule.span_singleton_smul_eq (IsUnit.mk0 t ht)]
        simp only [reflection, hs])
    continuous_toFun := by
      have hc : Continuous fun v : {v : 𝔼 (n + 1) // v ≠ 0} =>
          (reflection v : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
        refine continuous_matrix fun i j => ?_
        simp only [ne_eq, reflection, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
          basisFun_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
          Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
          inner_single_right, conj_trivial, one_mul, RCLike.ofReal_real_eq_id, id_eq, neg_sub,
          map_sub, map_nsmul, map_smul, Finsupp.coe_sub, Finsupp.coe_smul, nsmul_eq_mul,
          Nat.cast_ofNat, Algebra.mul_smul_comm, Pi.sub_apply,
          OrthonormalBasis.coe_toBasis_repr_apply, basisFun_repr, PiLp.single_apply,
          Pi.smul_apply, Pi.mul_apply, Pi.ofNat_apply, smul_eq_mul]
        fun_prop (disch := exact fun v => pow_ne_zero _ (norm_ne_zero_iff.2 v.2))
      refine Continuous.quotient_lift (Continuous.subtype_mk ?_ _) _
      simp only [Submonoid.coe_mul]
      exact hc.matrix_mul continuous_const }

/-- The inclusion `Pⁱ ⊆ Pⁿ` (`i ≤ n`): a line of `ℝⁱ⁺¹` is sent to the same line in `ℝⁿ⁺¹`, where
`ℝⁱ⁺¹ ⊆ ℝⁿ⁺¹` is the span of the first `i + 1` standard basis vectors (`v ↦ (v, 0, …, 0)`).
Original citation: Hatcher, Algebraic Topology, §3.D.
See more: Kronholm, On the equivariant cohomology of rotation groups and Stiefel manifolds,
arXiv:1107.5865, §2.
Catalogue: ht-con-map-p-i-so-n-and-characteristic-maps-i. -/
def inclusion {i n : ℕ} (h : i ≤ n) : C(FinRealProjectiveSpace i, FinRealProjectiveSpace n) :=
  let ι : 𝔼 (i + 1) → 𝔼 (n + 1) := fun v =>
    toLp 2 fun k => if hk : (k : ℕ) < i + 1 then v ⟨k, hk⟩ else 0
  have hι : ∀ v, v ≠ 0 → ι v ≠ 0 := fun v hv h0 => hv <| by
    ext ⟨k, hk⟩
    simpa only [PiLp.zero_apply, hk, ↓reduceDIte, ι] using
      congrArg (fun w : 𝔼 (n + 1) => w ⟨k, by omega⟩) h0
  { toFun := Projectivization.lift (fun v => Projectivization.mk ℝ (ι v.1) (hι v.1 v.2)) (by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ t (hab : a = t • b)
      subst hab
      refine (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨t, ?_⟩
      ext k
      simp only [ι, PiLp.smul_apply, smul_eq_mul]
      split_ifs <;> simp only [mul_zero])
    continuous_toFun := by
      have hc : Continuous ι := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => by
        by_cases hk : (k : ℕ) < i + 1 <;> simp only [hk, ↓reduceDIte] <;> fun_prop)
      exact (continuous_quotient_mk'.comp
        ((hc.comp continuous_subtype_val).subtype_mk _)).quotient_lift _ }

/-- The characteristic map `φᵢ : Dⁱ → Pⁱ` of the top cell of `Pⁱ`, `x ↦ [x, √(1 - |x|²)]`: the
disk is the upper hemisphere of `Sⁱ` (last coordinate `≥ 0`), projected to `Pⁱ`; on `∂Dⁱ` it is the
two-sheeted covering `∂Dⁱ = Sⁱ⁻¹ → Pⁱ⁻¹ ⊆ Pⁱ`, `x ↦ [x, 0]`.
Original citation: Hatcher, Algebraic Topology, §3.D.
See more: Kronholm, On the equivariant cohomology of rotation groups and Stiefel manifolds,
arXiv:1107.5865, §2.
Catalogue: ht-con-map-p-i-so-n-and-characteristic-maps-i. -/
def topCellMap (i : ℕ) : C(closedUnitDisk i, FinRealProjectiveSpace i) :=
  let c : 𝔼 i → 𝔼 (i + 1) := fun x =>
    toLp 2 fun k => if hk : (k : ℕ) < i then x ⟨k, hk⟩ else Real.sqrt (1 - ‖x‖ ^ 2)
  have hc : ∀ x, c x ≠ 0 := fun x h0 => by
    have hx : x = 0 := by
      ext ⟨k, hk⟩
      simpa only [PiLp.zero_apply, hk, ↓reduceDIte, c] using
        congrArg (fun w : 𝔼 (i + 1) => w ⟨k, by omega⟩) h0
    simpa only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, hx, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, Real.sqrt_one, PiLp.zero_apply,
      one_ne_zero, c] using congrArg (fun w : 𝔼 (i + 1) => w (Fin.last i)) h0
  { toFun := fun x => Projectivization.mk ℝ (c x) (hc x)
    continuous_toFun := by
      have hcc : Continuous c := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => by
        by_cases hk : (k : ℕ) < i <;> simp only [hk, ↓reduceDIte] <;> fun_prop)
      exact continuous_quotient_mk'.comp ((hcc.comp continuous_subtype_val).subtype_mk _) }

/-- The characteristic map `φ_I : D^I → P^I` of the top cell of `P^I = P^{i₁} × ⋯ × P^{i_m}`, where
`D^I = D^{i₁} × ⋯ × D^{i_m}`: the product of the maps `φ_{i_j}` (`topCellMap`).
Original citation: Hatcher, Algebraic Topology, §3.D.
See more: Kronholm, On the equivariant cohomology of rotation groups and Stiefel manifolds,
arXiv:1107.5865, §2, before and in Proposition 2.1.
Catalogue: ht-con-map-p-i-so-n-and-characteristic-maps-i. -/
def prodTopCellMap (I : List ℕ) :
    C((j : Fin I.length) → closedUnitDisk I[j],
      (j : Fin I.length) → FinRealProjectiveSpace I[j]) where
  toFun x j := topCellMap I[j] (x j)
  continuous_toFun := continuous_pi fun j => (topCellMap I[j]).continuous.comp (continuous_apply j)

/-- The map `ρ : P^I → SO(n + 1)` for a sequence `I = (i₁, …, i_m)` with every `i_j ≤ n`, i.e.
`i_j < n + 1` (Hatcher's `i_j < n` for `SO(n)`, shifted by one): `ρ(v₁, …, v_m) = ρ(v₁) ⋯ ρ(v_m)`,
the product in this order of the values of `toSpecialOrthogonalGroup n` on `v_j ∈ P^{i_j} ⊆ Pⁿ`.
Original citation: Hatcher, Algebraic Topology, §3.D.
See more: Kronholm, On the equivariant cohomology of rotation groups and Stiefel manifolds,
arXiv:1107.5865, §2.
Catalogue: ht-con-map-p-i-so-n-and-characteristic-maps-i. -/
def prodToSpecialOrthogonalGroup (n : ℕ) (I : List ℕ) (hI : ∀ i ∈ I, i ≤ n) :
    C((j : Fin I.length) → FinRealProjectiveSpace I[j],
      specialOrthogonalGroup (Fin (n + 1)) ℝ) where
  toFun p := (List.ofFn fun j =>
    toSpecialOrthogonalGroup n (inclusion (hI _ (List.getElem_mem _)) (p j))).prod
  continuous_toFun := by
    simp only [List.ofFn_eq_map]
    exact continuous_list_prod _ fun j _ =>
      (toSpecialOrthogonalGroup n).continuous.comp
        ((inclusion _).continuous.comp (continuous_apply j))

end FinRealProjectiveSpace

end
