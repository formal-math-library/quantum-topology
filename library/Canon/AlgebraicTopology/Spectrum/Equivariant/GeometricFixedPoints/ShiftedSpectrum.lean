import Canon.AlgebraicTopology.Spectrum.Equivariant.GeometricFixedPoints.SpaceAt
import Canon.Analysis.InnerProductSpace.EuclideanSpaceCat

/-!
# The shift of an orthogonal spectrum by an inner product space

For an orthogonal spectrum `X` and a finite-dimensional inner product space `V`, the spaces
`X(ℝⁿ ⊕ V)` form an orthogonal spectrum, on whose `n`-th space `O(n)` acts through `ℝⁿ`. It is a
functor of `X` and of `V` along isometric embeddings.

## Main definitions

* `ComplementaryLemmas.shiftedSpectrum`: the spectrum `n ↦ X(ℝⁿ ⊕ V)`.
* `ComplementaryLemmas.shiftedMap`, `ComplementaryLemmas.shiftedHom`: its maps.
* `ComplementaryLemmas.spectrumShift`: the shift as a functor of `V` and `X`.
-/

namespace ComplementaryLemmas

universe u

open CategoryTheory OnePoint Module OrthogonalSpectrum OrthogonalSpectrum.ShiftBuild
open scoped RealInnerProductSpace Matrix

noncomputable section

section Isometries

variable {V V' V'' W W' W'' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
  [NormedAddCommGroup V''] [InnerProductSpace ℝ V'']
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
  [NormedAddCommGroup W''] [InnerProductSpace ℝ W'']

/-- The orthogonal sum `α ⊕ β : V ⊕ W → V' ⊕ W'` of two isometric embeddings. -/
def isometrySum (α : V →ₗᵢ[ℝ] V') (β : W →ₗᵢ[ℝ] W') :
    WithLp 2 (V × W) →ₗᵢ[ℝ] WithLp 2 (V' × W') where
  toFun x := WithLp.toLp 2 (α x.fst, β x.snd)
  map_add' x y := by simp [← WithLp.toLp_add]
  map_smul' r x := by simp [← WithLp.toLp_smul]
  norm_map' x := by
    change ‖WithLp.toLp 2 (α x.fst, β x.snd)‖ = ‖x‖
    simp [WithLp.prod_norm_eq_of_L2]

theorem isometrySum_id : isometrySum (.id : V →ₗᵢ[ℝ] V) (.id : W →ₗᵢ[ℝ] W) = .id := rfl

theorem isometrySum_comp (α : V →ₗᵢ[ℝ] V') (α' : V' →ₗᵢ[ℝ] V'') (β : W →ₗᵢ[ℝ] W')
    (β' : W' →ₗᵢ[ℝ] W'') :
    (isometrySum α' β').comp (isometrySum α β) = isometrySum (α'.comp α) (β'.comp β) := rfl

end Isometries

/-- An orthogonal matrix as an isometry of `ℝⁿ`. -/
def rotation {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun v := WithLp.toLp 2 (A.1 *ᵥ v.ofLp)
  map_add' v w := by simp [Matrix.mulVec_add]
  map_smul' r v := by simp [Matrix.mulVec_smul]
  norm_map' v := by
    have e : (A.1 *ᵥ v.ofLp) ⬝ᵥ (A.1 *ᵥ v.ofLp) = v.ofLp ⬝ᵥ v.ofLp := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        (Matrix.mem_orthogonalGroup_iff' _ _).1 A.2, Matrix.one_mulVec]
    change ‖WithLp.toLp 2 (A.1 *ᵥ v.ofLp)‖ = ‖v‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    simp only [pow_two]
    exact congrArg Real.sqrt e

theorem rotation_one (n : ℕ) : rotation (1 : Matrix.orthogonalGroup (Fin n) ℝ) = .id :=
  LinearIsometry.ext fun v => congrArg (WithLp.toLp 2) (Matrix.one_mulVec v.ofLp)

theorem rotation_mul {n : ℕ} (A B : Matrix.orthogonalGroup (Fin n) ℝ) :
    rotation (A * B) = (rotation A).comp (rotation B) :=
  LinearIsometry.ext fun v =>
    congrArg (WithLp.toLp 2) (Matrix.mulVec_mulVec v.ofLp A.1 B.1).symm

/-- The vector `(a, b)` of `ℝᵏ = ℝⁿ ⊕ ℝᵐ`. -/
def pair {n m k : ℕ} (h : n + m = k) (a : Fin n → ℝ) (b : Fin m → ℝ) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (Fin.append a b ∘ Fin.cast h.symm)

theorem rotation_pair {n m k : ℕ} (h : n + m = k) (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (B : Matrix.orthogonalGroup (Fin m) ℝ) (C : Matrix.orthogonalGroup (Fin k) ℝ)
    (hC : (C : Matrix (Fin k) (Fin k) ℝ) = Matrix.reindex (finSumFinEquiv.trans (finCongr h))
      (finSumFinEquiv.trans (finCongr h)) (Matrix.fromBlocks A.1 0 0 B.1)) (a : Fin n → ℝ)
    (b : Fin m → ℝ) : rotation C (pair h a b) = pair h (A.1 *ᵥ a) (B.1 *ᵥ b) := by
  have hs : ∀ (x : Fin n → ℝ) (y : Fin m → ℝ),
      Sum.elim x y ∘ finSumFinEquiv.symm = Fin.append x y := fun x y => by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  subst h
  refine congrArg (WithLp.toLp 2) ?_
  change C.1 *ᵥ Fin.append a b = Fin.append (A.1 *ᵥ a) (B.1 *ᵥ b)
  rw [hC, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv, Equiv.symm_symm, ← hs, ← hs]
  funext i
  simp [Matrix.fromBlocks_mulVec, Function.comp_def]

theorem inner_pair {n m k : ℕ} (h : n + m = k) (a a' : Fin n → ℝ) (b b' : Fin m → ℝ) :
    ⟪pair h a b, pair h a' b'⟫ = a ⬝ᵥ a' + b ⬝ᵥ b' := by
  subst h
  rw [PiLp.inner_apply, Fin.sum_univ_add]
  simp [pair, dotProduct, mul_comm]

theorem pair_add {n m k : ℕ} (h : n + m = k) (a a' : Fin n → ℝ) (b b' : Fin m → ℝ) :
    pair h a b + pair h a' b' = pair h (a + a') (b + b') := by
  subst h
  refine WithLp.ofLp_injective 2 (funext fun i => ?_)
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [pair]

theorem smul_pair {n m k : ℕ} (h : n + m = k) (r : ℝ) (a : Fin n → ℝ) (b : Fin m → ℝ) :
    r • pair h a b = pair h (r • a) (r • b) := by
  subst h
  refine WithLp.ofLp_injective 2 (funext fun i => ?_)
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [pair]

theorem pair_pair {n m p k l : ℕ} (h₁ : n + m = k) (h₂ : k + p = l) (h : n + (m + p) = l)
    (x : Fin n → ℝ) (a : Fin m → ℝ) (b : Fin p → ℝ) :
    pair h₂ (pair h₁ x a).ofLp b = pair h x (Fin.append a b) := by
  subst h₁ h₂
  refine congrArg (WithLp.toLp 2) ?_
  change Fin.append (Fin.append x a) b = Fin.append x (Fin.append a b) ∘ Fin.cast _
  rw [Fin.append_assoc]

theorem append_zero_zero (m p : ℕ) : Fin.append (0 : Fin m → ℝ) (0 : Fin p → ℝ) = 0 := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

/-- The inclusion of `ℝⁿ` in `ℝᵏ = ℝⁿ ⊕ ℝᵐ`. -/
def coordinateInclusion {n m k : ℕ} (h : n + m = k) :
    EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k) where
  toFun v := pair h v.ofLp 0
  map_add' v w := by rw [pair_add, add_zero, WithLp.ofLp_add]
  map_smul' r v := by rw [RingHom.id_apply, smul_pair, smul_zero, WithLp.ofLp_smul]
  norm_map' v := by
    subst h
    change ‖pair rfl v.ofLp 0‖ = ‖v‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_add]
    simp [pair]

variable {V W Z : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

omit [FiniteDimensional ℝ V] in
theorem inner_coordinateInclusion {n m k : ℕ} (h : n + m = k)
    (v : WithLp 2 (EuclideanSpace ℝ (Fin n) × V)) (w : Fin m → ℝ) :
    ⟪isometrySum (coordinateInclusion h) .id v, WithLp.toLp 2 (pair h 0 w, (0 : V))⟫ = 0 := by
  change ⟪WithLp.toLp 2 (pair h v.fst.ofLp 0, v.snd), _⟫ = 0
  rw [WithLp.prod_inner_apply, inner_pair, inner_zero_right, add_zero, dotProduct_zero, zero_add,
    zero_dotProduct]

variable (V) in
/-- The standard basis of `ℝᵐ` as a frame of the complement of `ℝⁿ ⊕ V` in `ℝᵏ ⊕ V`. -/
def coordinateFrame {n m k : ℕ} (h : n + m = k) :
    ComplementFrame (isometrySum (coordinateInclusion h) (.id : V →ₗᵢ[ℝ] V)) m where
  b i := WithLp.toLp 2 (pair h 0 (Pi.single i 1), 0)
  orthonormal := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [WithLp.prod_inner_apply, inner_pair, inner_zero_right, add_zero, zero_dotProduct, zero_add,
      single_dotProduct, one_mul, Pi.single_apply]
  inner_eq_zero v i := inner_coordinateInclusion h v _
  finrank_add := by
    rw [(WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n) × V)).finrank_eq,
      (WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin k) × V)).finrank_eq, finrank_prod,
      finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, ← h, add_right_comm]

theorem coordinateFrame_vec {n m k : ℕ} (h : n + m = k) (w : Fin m → ℝ) :
    (coordinateFrame V h).vec w = WithLp.toLp 2 (pair h 0 w, 0) := by
  let L : (Fin m → ℝ) →ₗ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin k) × V) :=
    { toFun w := WithLp.toLp 2 (pair h 0 w, 0)
      map_add' w w' := by rw [← WithLp.toLp_add, Prod.mk_add_mk, pair_add, add_zero, add_zero]
      map_smul' r w := by
        rw [RingHom.id_apply, ← WithLp.toLp_smul, Prod.smul_mk, smul_pair, smul_zero, smul_zero] }
  change ∑ i, w i • L (Pi.single i 1) = L w
  simp only [← map_smul, ← map_sum]
  congr 1
  exact (pi_eq_sum_univ' w).symm

omit [FiniteDimensional ℝ V] in
theorem coordinateInclusion_zero (n : ℕ) :
    isometrySum (coordinateInclusion (n := n) (m := 0) rfl) (.id : V →ₗᵢ[ℝ] V) = .id := by
  refine LinearIsometry.ext fun v => ?_
  change WithLp.toLp 2 (pair (n := n) (m := 0) rfl v.fst.ofLp 0, v.snd) = v
  refine WithLp.ofLp_injective 2 (Prod.ext (WithLp.ofLp_injective 2 (funext fun i => ?_)) rfl)
  exact Fin.append_left v.fst.ofLp (0 : Fin 0 → ℝ) i

omit [FiniteDimensional ℝ V] in
theorem coordinateInclusion_comp {n m p k l : ℕ} (h₁ : n + m = k) (h₂ : k + p = l)
    (h : n + (m + p) = l) :
    (isometrySum (coordinateInclusion h₂) (.id : V →ₗᵢ[ℝ] V)).comp
      (isometrySum (coordinateInclusion h₁) .id) = isometrySum (coordinateInclusion h) .id := by
  refine LinearIsometry.ext fun v => ?_
  change WithLp.toLp 2 (pair h₂ (pair h₁ v.fst.ofLp 0).ofLp 0, v.snd) =
    WithLp.toLp 2 (pair h v.fst.ofLp 0, v.snd)
  rw [pair_pair h₁ h₂ h, append_zero_zero]

variable (X : OrthogonalSpectrum.{u})

variable (V) in
/-- The structure map `X(ℝⁿ ⊕ V) ∧ Sᵐ → X(ℝᵏ ⊕ V)`, `n + m = k`, which adds the new coordinates to
`ℝⁿ`. -/
def shiftedσ {n m k : ℕ} (h : n + m = k) (q : X.spaceAt (WithLp 2 (EuclideanSpace ℝ (Fin n) × V)))
    (w : OnePoint (Fin m → ℝ)) : X.spaceAt (WithLp 2 (EuclideanSpace ℝ (Fin k) × V)) :=
  spaceAtExtend X (coordinateFrame V h) w q

theorem shiftedσ_coe {n m k : ℕ} (h : n + m = k)
    (q : X.spaceAt (WithLp 2 (EuclideanSpace ℝ (Fin n) × V))) (w : Fin m → ℝ) :
    shiftedσ V X h q w = spaceAtMap X (isometrySum (coordinateInclusion h) .id)
      (WithLp.toLp 2 (pair h 0 w, 0)) q := by
  rw [shiftedσ, spaceAtExtend_eq_map, coordinateFrame_vec]

theorem shiftedσ_assoc {n m p k l : ℕ} (h₁ : n + m = k) (h₂ : k + p = l) (h : n + (m + p) = l)
    (q : X.spaceAt (WithLp 2 (EuclideanSpace ℝ (Fin n) × V))) (a : Fin m → ℝ) (b : Fin p → ℝ) :
    shiftedσ V X h₂ (shiftedσ V X h₁ q a) b = shiftedσ V X h q (Fin.append a b : Fin _ → ℝ) := by
  rw [shiftedσ_coe, shiftedσ_coe, shiftedσ_coe, spaceAtMap_comp X _ _
    (fun v => inner_coordinateInclusion h₁ v a) (fun v => inner_coordinateInclusion h₂ v b),
    coordinateInclusion_comp h₁ h₂ h]
  congr 1
  change WithLp.toLp 2 (pair h₂ (pair h₁ 0 a).ofLp 0, (0 : V)) + WithLp.toLp 2 (pair h₂ 0 b, 0) =
    WithLp.toLp 2 (pair h 0 (Fin.append a b), 0)
  rw [← WithLp.toLp_add, Prod.mk_add_mk, pair_add, add_zero, add_zero, zero_add,
    pair_pair h₁ h₂ h]

theorem shiftedσ_equivariant {n m k : ℕ} (h : n + m = k) (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (B : Matrix.orthogonalGroup (Fin m) ℝ) (C : Matrix.orthogonalGroup (Fin k) ℝ)
    (hC : (C : Matrix (Fin k) (Fin k) ℝ) = Matrix.reindex (finSumFinEquiv.trans (finCongr h))
      (finSumFinEquiv.trans (finCongr h)) (Matrix.fromBlocks A.1 0 0 B.1))
    (q : X.spaceAt (WithLp 2 (EuclideanSpace ℝ (Fin n) × V))) (w : OnePoint (Fin m → ℝ)) :
    shiftedσ V X h (spaceAtMap X (isometrySum (rotation A) .id) 0 q) (OnePoint.map B.1.mulVec w) =
      spaceAtMap X (isometrySum (rotation C) .id) 0 (shiftedσ V X h q w) := by
  induction w using OnePoint.rec with
  | infty =>
    exact (spaceAtExtend_infty X _ _).trans (((congrArg _ (spaceAtExtend_infty X _ q)).trans
      (spaceAtMap_base X _ _)).symm)
  | coe w =>
    change shiftedσ V X h _ (B.1 *ᵥ w : Fin m → ℝ) = _
    rw [shiftedσ_coe, shiftedσ_coe, spaceAtMap_comp X _ _ (fun _ => inner_zero_right _)
      (fun v => inner_coordinateInclusion h v _), spaceAtMap_comp X _ _
      (fun v => inner_coordinateInclusion h v w) (fun _ => inner_zero_right _), map_zero, zero_add,
      add_zero]
    congr 1
    · refine LinearIsometry.ext fun v => ?_
      change WithLp.toLp 2 (pair h (A.1 *ᵥ v.fst.ofLp) 0, v.snd) =
        WithLp.toLp 2 (rotation C (pair h v.fst.ofLp 0), v.snd)
      rw [rotation_pair h A B C hC, Matrix.mulVec_zero]
    · change _ = WithLp.toLp 2 (rotation C (pair h 0 w), (0 : V))
      rw [rotation_pair h A B C hC, Matrix.mulVec_zero]

variable (V) in
/-- The action of `A ∈ O(n)` on `X(ℝⁿ ⊕ V)` through `ℝⁿ`. -/
def shiftedAct {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    X.spaceAt (WithLp 2 (EuclideanSpace ℝ (Fin n) × V)) →
      X.spaceAt (WithLp 2 (EuclideanSpace ℝ (Fin n) × V)) :=
  spaceAtMap X (isometrySum (rotation A) .id) 0

theorem shiftedAct_one {n : ℕ} (q : X.spaceAt (WithLp 2 (EuclideanSpace ℝ (Fin n) × V))) :
    shiftedAct V X 1 q = q := by
  rw [shiftedAct, rotation_one, isometrySum_id, spaceAtMap_id]

theorem shiftedAct_mul {n : ℕ} (A B : Matrix.orthogonalGroup (Fin n) ℝ)
    (q : X.spaceAt (WithLp 2 (EuclideanSpace ℝ (Fin n) × V))) :
    shiftedAct V X (A * B) q = shiftedAct V X A (shiftedAct V X B q) := by
  rw [shiftedAct, shiftedAct, shiftedAct, spaceAtMap_comp X _ _ (fun _ => inner_zero_right _)
    (fun _ => inner_zero_right _), map_zero, zero_add, isometrySum_comp, ← rotation_mul]
  rfl

omit [FiniteDimensional ℝ V] in
theorem continuous_rotation (n : ℕ) : Continuous fun p : Matrix.orthogonalGroup (Fin n) ℝ ×
    WithLp 2 (EuclideanSpace ℝ (Fin n) × V) =>
      isometrySum (rotation p.1) (.id : V →ₗᵢ[ℝ] V) p.2 := by
  refine (WithLp.prod_continuous_toLp 2 _ _).comp (Continuous.prodMk ?_ ?_)
  · refine (PiLp.continuous_toLp 2 _).comp ?_
    exact (continuous_subtype_val.comp continuous_fst).matrix_mulVec
      ((PiLp.continuous_ofLp 2 _).comp (continuous_fst.comp
        ((WithLp.prod_continuous_ofLp 2 _ _).comp continuous_snd)))
  · exact continuous_snd.comp ((WithLp.prod_continuous_ofLp 2 _ _).comp continuous_snd)

theorem continuous_shiftedAct (n : ℕ) : Continuous fun p : Matrix.orthogonalGroup (Fin n) ℝ ×
    X.spaceAt (WithLp 2 (EuclideanSpace ℝ (Fin n) × V)) => shiftedAct V X p.1 p.2 := by
  have := locallyCompactSpace_orthogonalGroup n
  unfold shiftedAct
  exact continuous_spaceAtMap_zero X (φ := fun A : Matrix.orthogonalGroup (Fin n) ℝ =>
    isometrySum (rotation A) (.id : V →ₗᵢ[ℝ] V)) (continuous_rotation n) rfl

theorem pair_zero_zero {n m k : ℕ} (h : n + m = k) : pair h 0 0 = 0 := by
  have := smul_pair h 0 0 0
  rwa [zero_smul, smul_zero, smul_zero, eq_comm] at this

theorem shiftedσ_zero {n : ℕ} (q : X.spaceAt (WithLp 2 (EuclideanSpace ℝ (Fin n) × V))) :
    shiftedσ V X (m := 0) (k := n) rfl q ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)) = q := by
  rw [shiftedσ_coe, coordinateInclusion_zero, pair_zero_zero]
  exact spaceAtMap_id X q

theorem continuous_shiftedσ {n m k : ℕ} (h : n + m = k) :
    Continuous fun p : X.spaceAt (WithLp 2 (EuclideanSpace ℝ (Fin n) × V)) × OnePoint (Fin m → ℝ) =>
      shiftedσ V X h p.1 p.2 := by
  have := locallyCompactSpace_sphere m
  unfold shiftedσ
  exact (continuous_spaceAtExtend X ((LinearIsometry.continuous _).comp continuous_snd)
    (fun _ => coordinateFrame V h) (fun _ => continuous_const) continuous_id).comp continuous_swap

variable (V) in
/-- The **shift** of an orthogonal spectrum `X` by a finite-dimensional inner product space `V`: the
orthogonal spectrum with `n`-th space `X(ℝⁿ ⊕ V)`, on which `A ∈ O(n)` acts by `X(A ⊕ 1)`; the
structure maps add the new coordinates to `ℝⁿ`.

See more: schwede-global-homotopy-theory p.255 -/
def shiftedSpectrum : OrthogonalSpectrum.{u} where
  X n := X.spaceAt (WithLp 2 (EuclideanSpace ℝ (Fin n) × V))
  base n := X.spaceAtBase (WithLp 2 (EuclideanSpace ℝ (Fin n) × V))
  act _ A := shiftedAct V X A
  σ _ _ _ h := shiftedσ V X h
  act_one _ q := shiftedAct_one X q
  act_mul _ A B q := shiftedAct_mul X A B q
  act_base _ _ := spaceAtMap_base X _ _
  continuous_act n := continuous_shiftedAct X n
  continuous_σ _ _ _ h := continuous_shiftedσ X h
  σ_base _ _ _ _ _ := spaceAtExtend_base X _ _
  σ_infty _ _ _ _ q := spaceAtExtend_infty X _ q
  σ_zero _ q := shiftedσ_zero X q
  σ_assoc _ _ _ _ _ h₁ h₂ q a b := shiftedσ_assoc X h₁ h₂ _ q a b
  σ_equivariant _ _ _ h A B C hC q v := shiftedσ_equivariant X h A B C hC q v

theorem spaceAtMap_shiftedAct (φ : V →ₗᵢ[ℝ] W) {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (q : X.spaceAt (WithLp 2 (EuclideanSpace ℝ (Fin n) × V))) :
    spaceAtMap X (isometrySum .id φ) 0 (shiftedAct V X A q) =
      shiftedAct W X A (spaceAtMap X (isometrySum .id φ) 0 q) := by
  rw [shiftedAct, shiftedAct, spaceAtMap_zero_comp, spaceAtMap_zero_comp]
  rfl

theorem spaceAtMap_shiftedσ (φ : V →ₗᵢ[ℝ] W) {n m k : ℕ} (h : n + m = k)
    (q : X.spaceAt (WithLp 2 (EuclideanSpace ℝ (Fin n) × V))) (w : OnePoint (Fin m → ℝ)) :
    spaceAtMap X (isometrySum .id φ) 0 (shiftedσ V X h q w) =
      shiftedσ W X h (spaceAtMap X (isometrySum .id φ) 0 q) w := by
  induction w using OnePoint.rec with
  | infty =>
    exact ((congrArg _ (spaceAtExtend_infty X _ q)).trans (spaceAtMap_base X _ _)).trans
      (spaceAtExtend_infty X _ _).symm
  | coe w =>
    rw [shiftedσ_coe, shiftedσ_coe, spaceAtMap_comp X _ _ (fun v => inner_coordinateInclusion h v w)
      (fun _ => inner_zero_right _), spaceAtMap_comp X _ _ (fun _ => inner_zero_right _)
      (fun v => inner_coordinateInclusion h v w), map_zero, zero_add, add_zero]
    congr 1
    change WithLp.toLp 2 (pair h 0 w, φ 0) = _
    rw [map_zero]

/-- The map of shifts `X(ℝⁿ ⊕ V) → X(ℝⁿ ⊕ W)` of an isometric embedding `V → W`. -/
def shiftedMap (φ : V →ₗᵢ[ℝ] W) : shiftedSpectrum V X ⟶ shiftedSpectrum W X where
  f n := spaceAtMap X (isometrySum (.id : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] _) φ) 0
  continuous_f _ := continuous_spaceAtMap X _ _
  f_base _ := spaceAtMap_base X _ _
  f_act _ A q := spaceAtMap_shiftedAct X φ A q
  f_σ _ _ _ h q w := spaceAtMap_shiftedσ X φ h q w

/-- Two maps of orthogonal spectra that agree on all levels are equal. -/
theorem spectrumHom_ext {X Y : OrthogonalSpectrum.{u}} {f g : X ⟶ Y}
    (h : ∀ n x, f.f n x = g.f n x) : f = g := by
  obtain ⟨f, _⟩ := f
  obtain ⟨g, _⟩ := g
  obtain rfl : f = g := funext fun n => funext fun x => h n x
  rfl

theorem spaceAtMap_isometrySum_id {n : ℕ}
    (q : X.spaceAt (WithLp 2 (EuclideanSpace ℝ (Fin n) × V))) :
    spaceAtMap X (isometrySum .id .id) 0 q = q := by
  rw [isometrySum_id, spaceAtMap_id]

theorem shiftedMap_id : shiftedMap X (.id : V →ₗᵢ[ℝ] V) = 𝟙 _ :=
  spectrumHom_ext fun n q => spaceAtMap_isometrySum_id (n := n) X q

theorem shiftedMap_comp (φ : V →ₗᵢ[ℝ] W) (ψ : W →ₗᵢ[ℝ] Z) :
    shiftedMap X (ψ.comp φ) = shiftedMap X φ ≫ shiftedMap X ψ :=
  spectrumHom_ext fun n q => (spaceAtMap_zero_comp X
    (isometrySum (.id : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] _) φ) (isometrySum .id ψ) q).symm

/-- The map of shifts `X(ℝⁿ ⊕ V) → Y(ℝⁿ ⊕ V)` of a map of spectra `X → Y`. -/
def shiftedHom (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {X Y : OrthogonalSpectrum.{u}} (f : X ⟶ Y) : shiftedSpectrum V X ⟶ shiftedSpectrum V Y where
  f _ := spaceAtHom f
  continuous_f _ := continuous_spaceAtHom f
  f_base _ := spaceAtHom_base f
  f_act _ _ q := spaceAtHom_map f _ _ q
  f_σ _ _ _ _ q w := spaceAtHom_extend f _ w q

theorem shiftedHom_id : shiftedHom V (𝟙 X) = 𝟙 _ :=
  spectrumHom_ext fun n q => spaceAtHom_id (V := WithLp 2 (EuclideanSpace ℝ (Fin n) × V)) X q

theorem shiftedHom_comp {X Y Z : OrthogonalSpectrum.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    shiftedHom V (f ≫ g) = shiftedHom V f ≫ shiftedHom V g :=
  spectrumHom_ext fun n q => spaceAtHom_comp (V := WithLp 2 (EuclideanSpace ℝ (Fin n) × V)) f g q

theorem shiftedHom_shiftedMap {X Y : OrthogonalSpectrum.{u}} (f : X ⟶ Y) (φ : V →ₗᵢ[ℝ] W) :
    shiftedMap X φ ≫ shiftedHom W f = shiftedHom V f ≫ shiftedMap Y φ :=
  spectrumHom_ext fun n q =>
    spaceAtHom_map f (isometrySum (.id : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] _) φ) 0 q

/-- The shift `(V, X) ↦ (n ↦ X(ℝⁿ ⊕ V))`, a functor of the inner product space `V`, along isometric
embeddings, and of the orthogonal spectrum `X`.

See more: schwede-global-homotopy-theory p.255 -/
def spectrumShift : EuclideanSpaceCat.{u} ⥤ OrthogonalSpectrum.{u} ⥤ OrthogonalSpectrum.{u} where
  obj V :=
    { obj X := shiftedSpectrum V X
      map f := shiftedHom V f
      map_id X := shiftedHom_id X
      map_comp f g := shiftedHom_comp f g }
  map φ :=
    { app X := shiftedMap X φ
      naturality _ _ f := (shiftedHom_shiftedMap f φ).symm }
  map_id V := by
    ext X
    exact shiftedMap_id X
  map_comp φ ψ := by
    ext X
    exact shiftedMap_comp X φ ψ

omit [FiniteDimensional ℝ V] in
theorem continuous_isometrySum_id {T : Type*} [TopologicalSpace T] {φ : T → V →ₗᵢ[ℝ] V}
    (hφ : Continuous fun p : T × V => φ p.1 p.2) (n : ℕ) :
    Continuous fun p : T × WithLp 2 (EuclideanSpace ℝ (Fin n) × V) =>
      isometrySum (.id : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] _) (φ p.1) p.2 := by
  refine (WithLp.prod_continuous_toLp 2 _ _).comp (Continuous.prodMk ?_ (hφ.comp
    (continuous_fst.prodMk ?_)))
  · exact continuous_fst.comp ((WithLp.prod_continuous_ofLp 2 _ _).comp continuous_snd)
  · exact continuous_snd.comp ((WithLp.prod_continuous_ofLp 2 _ _).comp continuous_snd)

theorem continuous_spaceAtMap_isometrySum {T : Type*} [TopologicalSpace T] [LocallyCompactSpace T]
    {φ : T → V →ₗᵢ[ℝ] V} (hφ : Continuous fun p : T × V => φ p.1 p.2) (n : ℕ) :
    Continuous fun p : T × X.spaceAt (WithLp 2 (EuclideanSpace ℝ (Fin n) × V)) =>
      spaceAtMap X (isometrySum .id (φ p.1)) 0 p.2 :=
  continuous_spaceAtMap_zero X
    (φ := fun t => isometrySum (.id : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] _) (φ t))
    (continuous_isometrySum_id hφ n) rfl

/-- Isometries of `V` that depend continuously on a parameter `t` in a locally compact space act
continuously on each level of the shift. -/
theorem continuous_shiftedMap {T : Type*} [TopologicalSpace T] [LocallyCompactSpace T]
    {φ : T → V →ₗᵢ[ℝ] V} (hφ : Continuous fun p : T × V => φ p.1 p.2) (n : ℕ) :
    Continuous fun p : T × (shiftedSpectrum V X).X n => (shiftedMap X (φ p.1)).f n p.2 :=
  continuous_spaceAtMap_isometrySum X hφ n

end

end ComplementaryLemmas
