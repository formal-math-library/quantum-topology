import Canon.AlgebraicTopology.Spectrum.Orthogonal.SemifreeSmash

open CategoryTheory MonoidalCategory Topology
open scoped OnePoint Matrix

noncomputable section

local notation "O(" n ")" => Matrix.orthogonalGroup (Fin n) ℝ

namespace CoordinateFreeOrthogonalSpectrum

/-- `ℝⁿ = EuclideanSpace ℝ (Fin n)` as an object of the category `I` of inner product spaces.
See more: Schwede, Global homotopy theory, Remark 3.1.6 (pdf p. 248).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
abbrev euclid (n : ℕ) : LinearIsometryEquivCat.{0} := ⟨EuclideanSpace ℝ (Fin n)⟩

/-- An orthogonal `n × n` matrix as a linear isometry of `ℝⁿ`, `A ↦ (x ↦ A x)`: the group
isomorphism `O(n) ≃* O(ℝⁿ)` by which a coordinatized representation `ρ : G →* O(n)` is the
representation `V = (ℝⁿ, ρ)`.
See more: Schwede, Global homotopy theory, Remark 3.1.6 (pdf p. 248).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
def orthogonalIsometry (n : ℕ) :
    O(n) ≃* (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :=
  (Unitary.mapEquiv { (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).toRingEquiv.toMulEquiv with
      map_star' := map_star (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) }).toMulEquiv.trans
    Unitary.linearIsometryEquiv

/-- `orthogonalIsometry n A` is `x ↦ A x`.
See more: Schwede, Global homotopy theory, Remark 3.1.6 (pdf p. 248).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem orthogonalIsometry_apply {n : ℕ} (A : O(n)) (x : EuclideanSpace ℝ (Fin n)) :
    orthogonalIsometry n A x = WithLp.toLp 2 ((A : Matrix (Fin n) (Fin n) ℝ) *ᵥ WithLp.ofLp x) :=
  rfl

/-- The isometry form of a coordinatized representation `ρ : G →* O(n)`: `V = (ℝⁿ, ρ)` with `g`
acting by the isometry `x ↦ ρ(g) x`, the form `G →* (V ≃ₗᵢ V)` of the coordinate-free semifree
spectra. `G` is any group and `ρ` need not be continuous (the print: `G` compact Lie).
See more: Schwede, Global homotopy theory, Construction 4.1.23 (pdf p. 378).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
def isometryForm {G : Type} [Group G] {n : ℕ} (ρ : G →* O(n)) :
    G →* (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :=
  (orthogonalIsometry n).toMonoidHom.comp ρ

/-- The point `(A, 0)` of `O(ℝⁿ, ℝⁿ)` of an orthogonal matrix `A` (through `I → O`).
See more: Schwede, Global homotopy theory, Remark 3.1.6 (pdf p. 248).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
abbrev matrixPt {n : ℕ} (A : O(n)) :
    OrthogonalEmbeddingSpace (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
  OrthogonalEmbeddingSpace.rhoPt (V := euclid n) (orthogonalIsometry n).toMonoidHom A

/-- `A ↦ (A, 0)`, `O(n) → O(ℝⁿ, ℝⁿ)`, is continuous.
See more: Schwede, Global homotopy theory, Remark 3.1.6 (pdf p. 248).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem continuous_matrixPt (n : ℕ) : Continuous (matrixPt (n := n)) := by
  refine OnePoint.continuous_coe.comp (Continuous.subtype_mk (Continuous.prodMk ?_
    continuous_const) _)
  refine continuous_clm_apply.2 fun y => ?_
  exact (PiLp.continuous_toLp 2 _).comp (continuous_subtype_val.matrix_mulVec continuous_const)

/-- The vector `(x, y) ∈ ℝᵏ` of `x ∈ ℝⁿ`, `y ∈ ℝᵐ`, `n + m = k`: `x` in the first `n` coordinates.
See more: Schwede, Global homotopy theory, Remark 3.1.6 (pdf p. 248).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
def blockVec {n m k : ℕ} (h : n + m = k) (x : Fin n → ℝ) (y : Fin m → ℝ) : Fin k → ℝ :=
  Fin.append x y ∘ Fin.cast h.symm

/-- The coordinates of `(x, y)`.
See more: Schwede, Global homotopy theory, Remark 3.1.6 (pdf p. 248).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem blockVec_apply {n m k : ℕ} (h : n + m = k) (x : Fin n → ℝ) (y : Fin m → ℝ) (j : Fin k) :
    blockVec h x y j = if hj : (j : ℕ) < n then x ⟨j, hj⟩ else y ⟨j - n, by omega⟩ := by
  subst h
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp [blockVec, Fin.append_left, i.2]
  · simp [blockVec, Fin.append_right]

/-- Sums over the coordinates of `(x, y)` and `(x', y')` split into the two blocks.
See more: Schwede, Global homotopy theory, Remark 3.1.6 (pdf p. 248).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem sum_blockVec {n m k : ℕ} (h : n + m = k) (F : ℝ → ℝ → ℝ) (x x' : Fin n → ℝ)
    (y y' : Fin m → ℝ) :
    ∑ j, F (blockVec h x y j) (blockVec h x' y' j) =
      ∑ i, F (x i) (x' i) + ∑ i, F (y i) (y' i) := by
  subst h
  simp [blockVec, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- A block-diagonal matrix `C = A ⊕ B` acts on `(x, y)` blockwise.
See more: Schwede, Global homotopy theory, Remark 3.1.6 (pdf p. 248).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem mulVec_blockVec {n m k : ℕ} (h : n + m = k) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin k) (Fin k) ℝ)
    (hC : C = Matrix.reindex (finSumFinEquiv.trans (finCongr h))
      (finSumFinEquiv.trans (finCongr h)) (Matrix.fromBlocks A 0 0 B))
    (x : Fin n → ℝ) (y : Fin m → ℝ) :
    C *ᵥ blockVec h x y = blockVec h (A *ᵥ x) (B *ᵥ y) := by
  subst hC h
  have e : ∀ (a : Fin n → ℝ) (b : Fin m → ℝ), blockVec rfl a b =
      Sum.elim a b ∘ (finSumFinEquiv.trans (finCongr rfl)).symm := fun a b => by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp [blockVec, Fin.append_left]
    · simp [blockVec, Fin.append_right]
  rw [e, e, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv, Equiv.symm_symm,
    Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id, Matrix.fromBlocks_mulVec]
  simp

/-- The inclusion `ι : ℝⁿ → ℝᵏ`, `x ↦ (x, 0)`, `n + m = k`.
See more: Schwede, Global homotopy theory, Remark 3.1.6 (pdf p. 248).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
def inclCLM {n m k : ℕ} (h : n + m = k) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (blockVec h (WithLp.ofLp x) 0)
      map_add' := fun x y => PiLp.ext fun j => by
        simp only [blockVec_apply, PiLp.add_apply, WithLp.ofLp_add,
          Pi.add_apply, Pi.zero_apply]
        split_ifs <;> simp
      map_smul' := fun c x => PiLp.ext fun j => by
        simp only [blockVec_apply, PiLp.smul_apply, WithLp.ofLp_smul,
          Pi.smul_apply, Pi.zero_apply, RingHom.id_apply]
        split_ifs <;> simp }

/-- `ι x = (x, 0)`.
See more: Schwede, Global homotopy theory, Remark 3.1.6 (pdf p. 248).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem inclCLM_apply {n m k : ℕ} (h : n + m = k) (x : EuclideanSpace ℝ (Fin n)) :
    inclCLM h x = WithLp.toLp 2 (blockVec h (WithLp.ofLp x) 0) :=
  rfl

/-- `ι` is isometric.
See more: Schwede, Global homotopy theory, Remark 3.1.6 (pdf p. 248).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem norm_inclCLM {n m k : ℕ} (h : n + m = k) (x : EuclideanSpace ℝ (Fin n)) :
    ‖inclCLM h x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, inclCLM_apply]
  congr 1
  have e := sum_blockVec h (fun a _ => ‖a‖ ^ 2) (WithLp.ofLp x) (WithLp.ofLp x) 0 0
  rw [e]
  simp

/-- `(0, v) ⊥ ι(ℝⁿ)`.
See more: Schwede, Global homotopy theory, Remark 3.1.6 (pdf p. 248).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem inner_inclCLM {n m k : ℕ} (h : n + m = k) (x : EuclideanSpace ℝ (Fin n))
    (v : Fin m → ℝ) : inner ℝ (inclCLM h x) (WithLp.toLp 2 (blockVec h 0 v)) = 0 := by
  rw [PiLp.inner_apply, inclCLM_apply]
  simpa using sum_blockVec h (fun a b => inner ℝ a b) (WithLp.ofLp x) 0 0 v

/-- The point `(ι, (0, v))` of the complement bundle `ξ(ℝⁿ, ℝᵏ)`, `n + m = k`, `v ∈ ℝᵐ`.
See more: Schwede, Global homotopy theory, Remark 3.1.6 (pdf p. 248).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
def structureBundlePt {n m k : ℕ} (h : n + m = k) (v : Fin m → ℝ) :
    OrthogonalComplementBundle (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin k)) :=
  ⟨(inclCLM h, WithLp.toLp 2 (blockVec h 0 v)), norm_inclCLM h, fun x => inner_inclCLM h x v⟩

/-- The point `(ι, (0, v))` of `O(ℝⁿ, ℝᵏ)` for `v ∈ Sᵐ = (ℝᵐ)⁺`, `∞ ↦ ∞`: the map
`Sᵐ → O(ℝⁿ, ℝᵏ)` through which the coordinatized structure map `X n ∧ Sᵐ → X k` is the action.
See more: Schwede, Global homotopy theory, Remark 3.1.6 (pdf p. 248).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
def structurePt {n m k : ℕ} (h : n + m = k) :
    OnePoint (Fin m → ℝ) →
      OrthogonalEmbeddingSpace (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin k)) :=
  OnePoint.map (structureBundlePt h)

/-- `v ↦ (ι, (0, v))` is continuous on `Sᵐ` (it is a closed embedding of `ℝᵐ`: the last `m`
coordinates of the vector recover `v`).
See more: Schwede, Global homotopy theory, Remark 3.1.6 (pdf p. 248).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem continuous_structurePt {n m k : ℕ} (h : n + m = k) : Continuous (structurePt h) := by
  have hf : Continuous (structureBundlePt (n := n) h) := by
    refine Continuous.subtype_mk (continuous_const.prodMk ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun j => ?_))) _
    simp only [blockVec_apply]
    split_ifs
    exacts [continuous_const, continuous_apply _]
  let r : OrthogonalComplementBundle (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin k)) →
      Fin m → ℝ := fun p i => p.1.2 (Fin.cast h (Fin.natAdd n i))
  have hr : Continuous r := continuous_pi fun i =>
    (continuous_apply _).comp ((PiLp.continuous_ofLp 2 _).comp
      (continuous_snd.comp continuous_subtype_val))
  have hrf : r ∘ structureBundlePt h = id := by
    funext v i
    simp [r, structureBundlePt, blockVec_apply]
  refine OnePoint.continuous_map hf ?_
  rw [Filter.coclosedCompact_eq_cocompact, Filter.coclosedCompact_eq_cocompact]
  refine Filter.tendsto_iff_comap.2 ?_
  calc Filter.cocompact (Fin m → ℝ)
      = Filter.comap (r ∘ structureBundlePt h) (Filter.cocompact (Fin m → ℝ)) := by
        rw [hrf, Filter.comap_id]
    _ = Filter.comap (structureBundlePt h) (Filter.comap r (Filter.cocompact (Fin m → ℝ))) :=
        Filter.comap_comap.symm
    _ ≤ Filter.comap (structureBundlePt h) (Filter.cocompact _) :=
        Filter.comap_mono (Filter.comap_cocompact_le hr)

/-- `(ι, (0, 0)) ∈ O(ℝⁿ, ℝⁿ)` for `m = 0` is the identity.
See more: Schwede, Global homotopy theory, Remark 3.1.6 (pdf p. 248).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem structurePt_zero (n : ℕ) :
    structurePt (n := n) (m := 0) rfl ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)) =
      OrthogonalEmbeddingSpace.id _ := by
  refine congrArg OnePoint.some (Subtype.ext (Prod.ext (ContinuousLinearMap.ext fun x => ?_) ?_))
  · refine PiLp.ext fun j => ?_
    simp [structureBundlePt, inclCLM_apply, blockVec_apply]
  · refine PiLp.ext fun j => ?_
    simp [structureBundlePt, blockVec_apply]

/-- Composing `(ι, (0, a)) ∈ O(ℝⁿ, ℝᵏ)` and `(ι, (0, b)) ∈ O(ℝᵏ, ℝˡ)` gives
`(ι, (0, a, b)) ∈ O(ℝⁿ, ℝˡ)`: the associativity of the structure maps.
See more: Schwede, Global homotopy theory, Remark 3.1.6 (pdf p. 248).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem structurePt_comp {n m p k l : ℕ} (h₁ : n + m = k) (h₂ : k + p = l) (h₃ : n + (m + p) = l)
    (a : Fin m → ℝ) (b : Fin p → ℝ) :
    (structurePt h₁ (a : OnePoint (Fin m → ℝ))).comp (structurePt h₂ (b : OnePoint (Fin p → ℝ))) =
      structurePt h₃ ((Fin.append a b : Fin (m + p) → ℝ) : OnePoint (Fin (m + p) → ℝ)) := by
  refine congrArg OnePoint.some (Subtype.ext (Prod.ext (ContinuousLinearMap.ext fun x => ?_) ?_))
  · refine PiLp.ext fun j => ?_
    simp only [structureBundlePt, ContinuousLinearMap.comp_apply, inclCLM_apply, PiLp.toLp_apply,
      blockVec_apply]
    split_ifs <;> first | rfl | (exfalso; omega)
  · refine PiLp.ext fun j => ?_
    simp only [structureBundlePt, inclCLM_apply, PiLp.add_apply, PiLp.toLp_apply,
      blockVec_apply]
    subst h₁ h₂
    split_ifs with h1 h2 h3 <;> simp [Fin.append, Fin.addCases, Fin.castLT, Fin.subNat] <;>
      first | omega | (split_ifs <;> first | (exfalso; omega) | congr 1; ext; simp; omega)

/-- `(ι, (0, Bv)) ∘ (A, 0) = (A ⊕ B, 0) ∘ (ι, (0, v))` (code: diagrammatic `comp`)
in `O(ℝⁿ, ℝᵏ)`: the equivariance of the structure maps.
See more: Schwede, Global homotopy theory, Remark 3.1.6 (pdf p. 248).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem matrixPt_comp_structurePt {n m k : ℕ} (h : n + m = k) (A : O(n)) (B : O(m)) (C : O(k))
    (hC : (C : Matrix (Fin k) (Fin k) ℝ) = Matrix.reindex (finSumFinEquiv.trans (finCongr h))
      (finSumFinEquiv.trans (finCongr h)) (Matrix.fromBlocks A.1 0 0 B.1))
    (v : OnePoint (Fin m → ℝ)) :
    (matrixPt A).comp (structurePt h (OnePoint.map (B : Matrix (Fin m) (Fin m) ℝ).mulVec v)) =
      (structurePt h v).comp (matrixPt C) := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe v =>
    refine congrArg OnePoint.some (Subtype.ext (Prod.ext
      (ContinuousLinearMap.ext fun x => ?_) ?_))
    · change inclCLM h (orthogonalIsometry n A x) = orthogonalIsometry k C (inclCLM h x)
      rw [orthogonalIsometry_apply, orthogonalIsometry_apply, inclCLM_apply, inclCLM_apply,
        WithLp.ofLp_toLp, WithLp.ofLp_toLp, mulVec_blockVec h _ _ _ hC, Matrix.mulVec_zero]
    · change inclCLM h 0 + WithLp.toLp 2 (blockVec h 0 ((B : Matrix (Fin m) (Fin m) ℝ) *ᵥ v)) =
        orthogonalIsometry k C (WithLp.toLp 2 (blockVec h 0 v)) + 0
      rw [map_zero, zero_add, add_zero, orthogonalIsometry_apply, WithLp.ofLp_toLp,
        mulVec_blockVec h _ _ _ hC, Matrix.mulVec_zero]

/-- The coordinatized orthogonal spectrum of a coordinate-free one: `X n = X(ℝⁿ)`, based at the
base point of `X(ℝⁿ)`, `A ∈ O(n)` acting by `(A, 0) ∈ O(ℝⁿ, ℝⁿ)`, and the structure map
`σ(x, v) = act(x, (ι, (0, v)))` through `ι : ℝⁿ → ℝᵏ`, `v ∈ ℝᵐ` in the last `m` coordinates.
See more: Schwede, Global homotopy theory, Definition 3.1.3 (pdf p. 247).
See more: Schwede, Global homotopy theory, Remark 3.1.6 (pdf p. 248).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
def toOrthogonalSpectrumObj (X : CoordinateFreeOrthogonalSpectrum.{0}) :
    OrthogonalSpectrum.{0} where
  X n := X.X (euclid n)
  base n := X.base (euclid n)
  act n A x := X.act (euclid n) (euclid n) x (matrixPt A)
  σ n m k h x v := X.act (euclid n) (euclid k) x (structurePt h v)
  act_one n x := by
    change X.act _ _ x (OrthogonalEmbeddingSpace.rhoPt (V := euclid n)
      (orthogonalIsometry n).toMonoidHom 1) = x
    rw [OrthogonalEmbeddingSpace.rhoPt_one (V := euclid n) (orthogonalIsometry n).toMonoidHom]
    exact X.act_id _ x
  act_mul n A B x :=
    (congrArg (fun z => X.act (euclid n) (euclid n) x z)
      (OrthogonalEmbeddingSpace.rhoPt_mul (V := euclid n) (orthogonalIsometry n).toMonoidHom
        A B)).trans
      (X.act_comp (euclid n) (euclid n) (euclid n) x (matrixPt B)
        (matrixPt A)).symm
  act_base n A := X.act_base _ _ _
  continuous_act n := (X.continuous_act _ _).comp
    (continuous_snd.prodMk ((continuous_matrixPt n).comp continuous_fst))
  continuous_σ n m k h := (X.continuous_act _ _).comp
    (continuous_fst.prodMk ((continuous_structurePt h).comp continuous_snd))
  σ_base n m k h v := X.act_base _ _ _
  σ_infty n m k h x := X.act_infty _ _ x
  σ_zero n x := by
    change X.act _ _ x (structurePt rfl ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))) = x
    rw [structurePt_zero n]
    exact X.act_id _ x
  σ_assoc n m p k l h₁ h₂ x a b := by
    rw [X.act_comp _ _ _ x _ _]
    exact congrArg (fun z => X.act (euclid n) (euclid l) x z)
      (structurePt_comp h₁ h₂ _ a b)
  σ_equivariant n m k h A B C hC x v :=
    (X.act_comp (euclid n) (euclid n) (euclid k) x (matrixPt A)
      (structurePt h (OnePoint.map (B : Matrix (Fin m) (Fin m) ℝ).mulVec v))).trans
      ((congrArg (fun z => X.act (euclid n) (euclid k) x z)
        (matrixPt_comp_structurePt h A B C hC v)).trans
      (X.act_comp (euclid n) (euclid k) (euclid k) x (structurePt h v)
        (matrixPt C)).symm)

/-- The functor from coordinate-free to coordinatized orthogonal spectra: evaluation at the
spaces `ℝⁿ`, with `O(n)` acting through `O(n) ≃ O(ℝⁿ)` and the structure maps from
`(ι, (0, v)) ∈ O(ℝⁿ, ℝⁿ⁺ᵐ)`; a morphism goes to its values at the `ℝⁿ`.
See more: Schwede, Global homotopy theory, Definition 3.1.3 (pdf p. 247).
See more: Schwede, Global homotopy theory, Remark 3.1.6 (pdf p. 248).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
def toOrthogonalSpectrum : CoordinateFreeOrthogonalSpectrum.{0} ⥤ OrthogonalSpectrum.{0} where
  obj X := toOrthogonalSpectrumObj X
  map φ := ⟨fun n => φ.f (euclid n), fun n => φ.continuous_f _, fun n => φ.f_base _,
    fun n A x => φ.f_act _ _ x _, fun n m k h x v => φ.f_act _ _ x _⟩

/-- `ev_{G,V}` of the coordinatized spectrum is `ev_{G,V}` of the coordinate-free one, for
`V = (ℝⁿ, ρ)`: the based `G`-spaces `X(ℝⁿ)` agree, `g` acting by `ρ(g)` through `O(n)` on one side
and through the isometry form on the other; the components are identities.
See more: Schwede, Global homotopy theory, Construction 4.1.23, (4.1.24) (pdf p. 378).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
def levelGSpaceIso {G : Type} [Group G] {n : ℕ} (ρ : G →* O(n)) :
    toOrthogonalSpectrum ⋙ OrthogonalSpectrum.levelGSpace ρ ≅
      OrthogonalEmbeddingSpace.coordinateFreeLevelGSpace (V := euclid n) (isometryForm ρ) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl

/-- The freeness of `F_{G,V}A` read through the bridge: for `V = (ℝⁿ, ρ)` morphisms
`F_{G,V}A → X` of coordinate-free orthogonal spectra are the morphisms
`A → ev_{G,V}(X)` of based `G`-spaces of the coordinatized spectrum `X n = X(ℝⁿ)`.
See more: Schwede, Global homotopy theory, Construction 4.1.23, (4.1.24) (pdf p. 378).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
def semifreeSmashHomEquivCoordinatized {G : Type} [Group G] {n : ℕ} (ρ : G →* O(n))
    (A : Under (𝟙_ (Action TopCat.{0} G))) (X : CoordinateFreeOrthogonalSpectrum.{0}) :
    (OrthogonalEmbeddingSpace.semifreeSmashSpectrum (V := euclid n) (isometryForm ρ) A ⟶ X) ≃
      (A ⟶ (OrthogonalSpectrum.levelGSpace ρ).obj (toOrthogonalSpectrum.obj X)) :=
  ((OrthogonalEmbeddingSpace.semifreeSmashAdjunction (V := euclid n) (isometryForm ρ)).homEquiv
    A X).trans (Iso.homCongr (Iso.refl A) ((levelGSpaceIso ρ).app X).symm)

end CoordinateFreeOrthogonalSpectrum

namespace Grassmannian

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The map `x ↦ ∑ᵢⱼ (Γ⁻¹)ᵢⱼ ⟪vⱼ, x⟫ vᵢ` of an `m`-frame `v` in `W`, `Γ = gram v` its Gram matrix:
for a linearly independent frame, the orthogonal projection onto `span v`
(`starProjection_span_eq`). For a dependent frame `Γ⁻¹` is Mathlib's junk inverse `0` and the map
is `0`; only independent frames are used.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
def frameProj {m : ℕ} (v : Fin m → W) : W →L[ℝ] W :=
  ∑ i, ∑ j, ((Matrix.gram ℝ v)⁻¹ i j) • (innerSL ℝ (v j)).smulRight (v i)

/-- `frameProj v x = ∑ᵢⱼ (Γ⁻¹)ᵢⱼ ⟪vⱼ, x⟫ vᵢ`.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem frameProj_apply {m : ℕ} (v : Fin m → W) (x : W) :
    frameProj v x = ∑ i, ∑ j, ((Matrix.gram ℝ v)⁻¹ i j * inner ℝ (v j) x) • v i := by
  simp [frameProj, mul_smul]

variable [FiniteDimensional ℝ W]

/-- For a linearly independent frame `v` the orthogonal projection onto `span v` is `frameProj v`.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem starProjection_span_eq {m : ℕ} (v : Fin m → W) (hv : LinearIndependent ℝ v) (x : W) :
    (Submodule.span ℝ (Set.range v)).starProjection x = frameProj v x := by
  have hdet : IsUnit (Matrix.gram ℝ v).det :=
    (Matrix.posDef_gram_of_linearIndependent hv).det_pos.ne'.isUnit
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw => ?_
  · rw [frameProj_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · refine Submodule.span_induction (p := fun w _ => inner ℝ (x - frameProj v x) w = 0)
      ?_ (by simp) (fun a b _ _ ha hb => by rw [inner_add_right, ha, hb, add_zero])
      (fun c a _ ha => by rw [inner_smul_right, ha, mul_zero]) hw
    rintro _ ⟨k, rfl⟩
    rw [inner_sub_left, sub_eq_zero, frameProj_apply, sum_inner]
    have hG : Matrix.gram ℝ v * (Matrix.gram ℝ v)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
    have e : ∀ i, inner ℝ (∑ j, ((Matrix.gram ℝ v)⁻¹ i j * inner ℝ (v j) x) • v i) (v k) =
        ∑ j, Matrix.gram ℝ v k i * (Matrix.gram ℝ v)⁻¹ i j * inner ℝ (v j) x := fun i => by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_smul_left, Matrix.gram_apply, real_inner_comm (v k) (v i)]
      ring
    simp_rw [e]
    rw [Finset.sum_comm]
    have e2 : ∀ j, ∑ i, Matrix.gram ℝ v k i * (Matrix.gram ℝ v)⁻¹ i j * inner ℝ (v j) x =
        (if k = j then 1 else 0) * inner ℝ (v j) x := fun j => by
      rw [← Finset.sum_mul, ← Matrix.mul_apply, hG, Matrix.one_apply]
    simp_rw [e2]
    simp [real_inner_comm]

/-- `v ↦ frameProj v` is continuous on the Stiefel manifold of linearly independent `m`-frames
(the Gram matrix is invertible there, and `Γ⁻¹ = det(Γ)⁻¹ adj(Γ)`).
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem continuous_frameProj (m : ℕ) :
    Continuous fun v : StiefelManifold ℝ W m => frameProj v.1 := by
  have hg : Continuous fun v : StiefelManifold ℝ W m => Matrix.gram ℝ v.1 :=
    continuous_pi fun i => continuous_pi fun j =>
      ((continuous_apply i).comp continuous_subtype_val).inner
        ((continuous_apply j).comp continuous_subtype_val)
  have hinv : Continuous fun v : StiefelManifold ℝ W m => (Matrix.gram ℝ v.1)⁻¹ := by
    simp_rw [Matrix.inv_def]
    refine Continuous.smul (f := fun v : StiefelManifold ℝ W m =>
      Ring.inverse (Matrix.gram ℝ v.1).det) ?_ hg.matrix_adjugate
    simp_rw [Ring.inverse_eq_inv']
    exact hg.matrix_det.inv₀ fun v =>
      (Matrix.posDef_gram_of_linearIndependent v.2).det_pos.ne'
  refine continuous_clm_apply.2 fun x => ?_
  simp_rw [frameProj_apply]
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact (((continuous_apply j).comp ((continuous_apply i).comp hinv)).mul
    (((continuous_apply j).comp continuous_subtype_val).inner continuous_const)).smul
    ((continuous_apply i).comp continuous_subtype_val)

/-- `P ↦` the orthogonal projection onto `P` is continuous on `G_m(W)` (on frames it is
`frameProj`).
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem continuous_starProjection (m : ℕ) :
    Continuous fun P : Grassmannian ℝ W m => P.1.starProjection := by
  refine continuous_coinduced_dom.2 ?_
  have e : ((fun P : Grassmannian ℝ W m => P.1.starProjection) ∘ StiefelManifold.span) =
      fun v => frameProj v.1 := by
    funext v
    exact ContinuousLinearMap.ext fun x => starProjection_span_eq v.1 v.2 x
  rw [e]
  exact continuous_frameProj m

/-- Every `m`-plane of `W` is spanned by an orthonormal `m`-frame.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem span_orthonormal_surjective (m : ℕ) (P : Grassmannian ℝ W m) :
    ∃ v : StiefelManifold ℝ W m, Orthonormal ℝ v.1 ∧ StiefelManifold.span v = P := by
  have hP : Module.finrank ℝ P.1 = m := Module.finrank_eq_of_rank_eq P.2
  let b := (stdOrthonormalBasis ℝ P.1).reindex (finCongr hP)
  have hb : Orthonormal ℝ (fun i => (b i : W)) :=
    b.orthonormal.comp_linearIsometry P.1.subtypeₗᵢ
  refine ⟨⟨fun i => (b i : W), hb.linearIndependent⟩, hb, Subtype.ext ?_⟩
  change Submodule.span ℝ (Set.range fun i => (b i : W)) = P.1
  rw [show (Set.range fun i => (b i : W)) = P.1.subtype '' Set.range b from
      (Set.range_comp _ _), Submodule.span_image, ← b.coe_toBasis, b.toBasis.span_eq,
    Submodule.map_subtype_top]

/-- The Grassmannian `G_m(W)` of a finite-dimensional inner product space, with the library's
quotient topology of the Stiefel manifold of all `m`-frames, is compact: the compact set of
orthonormal frames maps onto it.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem compactSpace_of_finiteDimensional (m : ℕ) : CompactSpace (Grassmannian ℝ W m) := by
  let K : Set (Fin m → W) := {v | Orthonormal ℝ v}
  have hK : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have e : K = ⋂ i, ⋂ j, {v : Fin m → W | inner ℝ (v i) (v j) =
          if i = j then (1 : ℝ) else 0} := by
        ext v
        simp [K, orthonormal_iff_ite]
      rw [e]
      exact isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_eq (by fun_prop) continuous_const
    · refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨1, fun v hv => ?_⟩
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      exact fun i => (hv.1 i).le
  let K' : Set (StiefelManifold ℝ W m) := Subtype.val ⁻¹' K
  have hK' : IsCompact K' := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, Set.image_preimage_eq_inter_range]
    convert hK using 1
    ext v
    exact ⟨fun h => h.1, fun h => ⟨h, ⟨⟨v, h.linearIndependent⟩, rfl⟩⟩⟩
  have himg : StiefelManifold.span '' K' = Set.univ := by
    refine Set.eq_univ_of_forall fun P => ?_
    obtain ⟨v, hv, rfl⟩ := span_orthonormal_surjective m P
    exact ⟨v, hv, rfl⟩
  refine ⟨?_⟩
  rw [← himg]
  exact hK'.image continuous_coinduced_rng

/-- The Grassmannian `G_m(W)` of a finite-dimensional inner product space, with the library's
quotient topology, is Hausdorff: `P ↦` the orthogonal projection onto `P` is continuous (through
`frameProj` on frames) and injective (its range is `P`).
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem t2Space_of_finiteDimensional (m : ℕ) : T2Space (Grassmannian ℝ W m) := by
  refine T2Space.of_injective_continuous (f := fun P : Grassmannian ℝ W m => P.1.starProjection)
    (fun P Q h => Subtype.ext ?_) (continuous_starProjection m)
  rw [← Submodule.range_starProjection P.1, ← Submodule.range_starProjection Q.1]
  exact congrArg (fun g : W →L[ℝ] W => g.range) h

end Grassmannian

namespace OrthogonalEmbeddingSpace

variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

omit [FiniteDimensional ℝ V] in
/-- The total space `{(P, w) | w ⊥ P}` of `γ_m(W)^⊥` is closed in `G_m(W) × W`: it is where the
orthogonal projection onto `P` vanishes on `w`.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem isClosed_grassmannComplement (m : ℕ) :
    IsClosed {q : Grassmannian ℝ W m × W | q.2 ∈ (q.1.1)ᗮ} := by
  have e : {q : Grassmannian ℝ W m × W | q.2 ∈ (q.1.1)ᗮ} =
      {q | q.1.1.starProjection q.2 = 0} := by
    ext q
    exact (Submodule.starProjection_apply_eq_zero_iff q.1.1).symm
  rw [e]
  exact isClosed_eq (((Grassmannian.continuous_starProjection m).comp continuous_fst).clm_apply
    continuous_snd) continuous_const

omit [FiniteDimensional ℝ V] in
/-- The total space of `γ_m(W)^⊥` is Hausdorff.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem t2Space_grassmannComplement (m : ℕ) : T2Space (GrassmannComplement W m) := by
  have := Grassmannian.t2Space_of_finiteDimensional (W := W) m
  infer_instance

omit [FiniteDimensional ℝ V] in
/-- The total space of `γ_m(W)^⊥` is locally compact (closed in `G_m(W) × W`, `G_m(W)` compact).
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem locallyCompactSpace_grassmannComplement (m : ℕ) :
    LocallyCompactSpace (GrassmannComplement W m) := by
  have := Grassmannian.t2Space_of_finiteDimensional (W := W) m
  have := Grassmannian.compactSpace_of_finiteDimensional (W := W) m
  exact (isClosed_grassmannComplement m).locallyCompactSpace

omit [FiniteDimensional ℝ W] in
/-- `(φ, w) ↦ (φ(V), w)`, `ξ(V, W) → γ_{dim V}(W)^⊥`, is continuous: `φ(V)` is the span of the
frame `φ(bᵢ)` of a basis `b` of `V`.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem continuous_imagePoint : Continuous (imagePoint (V := V) (W := W)) := by
  let b := Module.finBasis ℝ V
  let fr : OrthogonalComplementBundle V W → StiefelManifold ℝ W (Module.finrank ℝ V) :=
    fun p => ⟨fun i => p.1.1 (b i), b.linearIndependent.map' (p.1.1 : V →ₗ[ℝ] W)
      (LinearMap.ker_eq_bot.2 (injective_of_mem p))⟩
  have hfr : Continuous fr := Continuous.subtype_mk (continuous_pi fun i =>
    (continuous_fst.comp continuous_subtype_val).clm_apply continuous_const) _
  have hplane : (fun p : OrthogonalComplementBundle V W => (imagePoint p).1.1) =
      StiefelManifold.span ∘ fr := by
    funext p
    refine Subtype.ext ?_
    change LinearMap.range (p.1.1 : V →ₗ[ℝ] W) =
      Submodule.span ℝ (Set.range fun i => p.1.1 (b i))
    rw [LinearMap.range_eq_map, ← b.span_eq, Submodule.map_span, ← Set.range_comp]
    rfl
  have h1 : Continuous fun p : OrthogonalComplementBundle V W => (imagePoint p).1.1 := by
    rw [hplane]
    exact continuous_coinduced_rng.comp hfr
  have h2 : Continuous fun p : OrthogonalComplementBundle V W => p.1.2 :=
    continuous_snd.comp continuous_subtype_val
  exact continuous_induced_rng.2 (h1.prodMk h2)

/-- `imagePoint` is proper: the preimage of a compact set lies in a part `‖w‖ ≤ C` of `ξ(V, W)`.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem tendsto_imagePoint :
    Filter.Tendsto (imagePoint (V := V) (W := W)) (Filter.coclosedCompact _)
      (Filter.coclosedCompact _) := by
  have := t2Space_grassmannComplement (W := W) (Module.finrank ℝ V)
  rw [Filter.coclosedCompact_eq_cocompact, Filter.coclosedCompact_eq_cocompact]
  refine (Filter.hasBasis_cocompact.tendsto_iff Filter.hasBasis_cocompact).2 fun K hK => ?_
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (f := fun q : GrassmannComplement W (Module.finrank ℝ V) => q.1.2)
    (continuous_snd.comp continuous_subtype_val).continuousOn
  refine ⟨{p : OrthogonalComplementBundle V W | ‖p.1.2‖ ≤ C},
    (isClosed_isCompact_bundle V W C).2, fun p hp hpK => hp ?_⟩
  exact hC _ hpK

/-- The level map `O(V, W)/O(V) → Th(γ_{dim V}(W)^⊥)`, `[φ, w] ↦ (φ(V), w)`, is continuous.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
theorem continuous_toGrassmannComplement :
    Continuous (toGrassmannComplement (V := V) (W := W)) :=
  continuous_quot_lift _ (OnePoint.continuous_map continuous_imagePoint tendsto_imagePoint)

/-- The homeomorphism `O(V, W)/O(V) ≅ Th(γ_m(W)^⊥)`, `m = dim V`, `[φ, w] ↦ (φ(V), w)`. This
identifies the level `F_{O(m),ν_m}(ℝ^{m+n})` with the Thom space of the orthogonal complement,
over `Gr_m(ℝ^{m+n})`, of the tautological `m`-plane bundle. It is built from a continuous bijection
from a compact space to a Hausdorff one, for any finite-dimensional `V`, `W` in universe 0.
See more: Schwede, Global homotopy theory, Remark 4.1.25 (pdf p. 379).

Catalogue: ht-con-semifree-spectrum-f-g-v-as-the-global-thom-spectrum-of-the-n. -/
def toGrassmannComplementHomeomorph :
    SemifreeLevel W (MonoidHom.id (V ≃ₗᵢ[ℝ] V)) ≃ₜ
      GrassmannComplementThom W (Module.finrank ℝ V) :=
  letI := t2Space_grassmannComplement (W := W) (Module.finrank ℝ V)
  letI := locallyCompactSpace_grassmannComplement (W := W) (Module.finrank ℝ V)
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ toGrassmannComplement_bijective)
    continuous_toGrassmannComplement

end OrthogonalEmbeddingSpace
