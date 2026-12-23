import Canon.AlgebraicTopology.Spectrum.Equivariant.Diagram.Basic

/-!
# The underlying prespectrum of an orthogonal spectrum

The forgetful functor from orthogonal `G`-spectra to `G`-prespectra on a universe exists: on the
indexing spaces it is written in orthonormal bases.

## Main definitions

* `ComplementaryLemmas.underlyingPrespectrum`: the forgetful functor.
-/

open CategoryTheory OnePoint Topology
open scoped Matrix

noncomputable section

namespace ComplementaryLemmas

open CoordinateFree

namespace UnderlyingPrespectrum

/-- The block sum `A ⊕ B` acts on `Fin.append a b` coordinatewise. -/
theorem blockSum_mulVec {𝕜 : Type*} [CommRing 𝕜] {n m k : ℕ} (h : n + m = k)
    (A : Matrix (Fin n) (Fin n) 𝕜) (B : Matrix (Fin m) (Fin m) 𝕜) (a : Fin n → 𝕜)
    (b : Fin m → 𝕜) :
    Matrix.reindex (finSumFinEquiv.trans (finCongr h)) (finSumFinEquiv.trans (finCongr h))
      (Matrix.fromBlocks A 0 0 B) *ᵥ (Fin.append a b ∘ Fin.cast h.symm) =
      Fin.append (A *ᵥ a) (B *ᵥ b) ∘ Fin.cast h.symm := by
  have hs : ∀ {p q : ℕ} (x : Fin p → 𝕜) (y : Fin q → 𝕜),
      Sum.elim x y ∘ finSumFinEquiv.symm = Fin.append x y := fun x y => by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      simp only [Function.comp_apply, finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_symm_apply_natAdd, Sum.elim_inl, Sum.elim_inr, Fin.append_left,
        Fin.append_right]
  subst h
  rw [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv, Equiv.symm_symm, ← hs, ← hs]
  funext i
  simp only [Matrix.fromBlocks_mulVec, Function.comp_def, Equiv.trans_apply,
    Equiv.symm_trans_apply, finCongr_symm, finCongr_apply, Fin.cast_eq_self,
    Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec, add_zero, zero_add]

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- `v = Σ ⟪fᵢ, v⟫ fᵢ`: `v` is expanded by the family `f`. -/
def IsExpansion {n : ℕ} (f : Fin n → U) (v : U) : Prop := v = ∑ i, inner ℝ (f i) v • f i

theorem inner_eq_sum_of_expansion {n : ℕ} {f : Fin n → U} {w : U} (hw : IsExpansion f w)
    (u : U) : inner ℝ u w = ∑ i, inner ℝ (f i) u * inner ℝ (f i) w := by
  conv_lhs => rw [hw]
  rw [inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_right, real_inner_comm u (f i), mul_comm]

theorem expansion_of_onb {S : Submodule ℝ U} {n : ℕ}
    (c : OrthonormalBasis (Fin n) ℝ S) {v : U} (hv : v ∈ S) :
    IsExpansion (fun i => (c i : U)) v := by
  have h := congrArg (fun w : S => (w : U)) (c.sum_repr' ⟨v, hv⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_inner] at h
  exact h.symm

theorem orthonormal_onb {S : Submodule ℝ U} {n : ℕ} (c : OrthonormalBasis (Fin n) ℝ S) :
    Orthonormal ℝ fun i => (c i : U) :=
  c.orthonormal.comp_linearIsometry S.subtypeₗᵢ

theorem coords_unique {n : ℕ} {f : Fin n → U} (hf : Orthonormal ℝ f) {y y' : Fin n → ℝ}
    (h : ∑ i, y i • f i = ∑ i, y' i • f i) : y = y' :=
  funext fun i => by rw [← hf.inner_right_fintype y i, h, hf.inner_right_fintype]

theorem matrix_unique {n k : ℕ} {f : Fin n → U} (hf : Orthonormal ℝ f)
    {M M' : Matrix (Fin n) (Fin k) ℝ} (h : ∀ u, ∑ i, (M *ᵥ u) i • f i = ∑ i, (M' *ᵥ u) i • f i) :
    M = M' :=
  Matrix.ext_iff_mulVec.2 fun u => coords_unique hf (h u)

/-- The matrix `(⟪fᵢ, eⱼ⟫)ᵢⱼ`. -/
def gram {n k : ℕ} (f : Fin n → U) (e : Fin k → U) : Matrix (Fin n) (Fin k) ℝ :=
  Matrix.of fun i j => inner ℝ (f i) (e j)

theorem gram_mulVec {n k : ℕ} (f : Fin n → U) (e : Fin k → U) (z : Fin k → ℝ) (i : Fin n) :
    (gram f e *ᵥ z) i = inner ℝ (f i) (∑ j, z j • e j) := by
  simp only [Matrix.mulVec, dotProduct, gram, Matrix.of_apply, inner_sum, real_inner_smul_right,
    mul_comm]

theorem gram_spec {n k : ℕ} {f : Fin n → U} {e : Fin k → U} (hexp : ∀ j, IsExpansion f (e j))
    (u : Fin k → ℝ) : ∑ i, (gram f e *ᵥ u) i • f i = ∑ j, u j • e j := by
  simp only [Matrix.mulVec, dotProduct, gram, Matrix.of_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [hexp j, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, mul_comm]

theorem gram_mem {k : ℕ} {f e : Fin k → U} (he : Orthonormal ℝ e)
    (hexp : ∀ j, IsExpansion f (e j)) : gram f e ∈ Matrix.orthogonalGroup (Fin k) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  ext j l
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply, gram, Matrix.of_apply]
  rw [← inner_eq_sum_of_expansion (hexp l), orthonormal_iff_ite.1 he]

theorem sum_append_cast {n m k : ℕ} (h : n + m = k) (y : Fin n → ℝ) (z : Fin m → ℝ)
    (p : Fin n → U) (q : Fin m → U) :
    ∑ i : Fin k, (Fin.append y z ∘ Fin.cast h.symm) i • (Fin.append p q ∘ Fin.cast h.symm) i =
      ∑ i, y i • p i + ∑ j, z j • q j := by
  subst h
  simp only [Function.comp_apply, Fin.cast_eq_self, Fin.sum_univ_add, Fin.append_left,
    Fin.append_right]

theorem orthonormal_append {n m : ℕ} {p : Fin n → U} {q : Fin m → U} (hp : Orthonormal ℝ p)
    (hq : Orthonormal ℝ q) (hpq : ∀ i j, inner ℝ (p i) (q j) = 0) :
    Orthonormal ℝ (Fin.append p q) := by
  have hne : ∀ (i : Fin n) (j : Fin m), Fin.castAdd m i ≠ Fin.natAdd n j := fun i j h => by
    have := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  rw [orthonormal_iff_ite]
  intro i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    simp only [Fin.append_left, Fin.append_right]
  · rw [orthonormal_iff_ite.1 hp]
    simp only [(Fin.castAdd_injective n m).eq_iff]
  · rw [hpq, if_neg (hne i j)]
  · rw [real_inner_comm, hpq, if_neg (hne j i).symm]
  · rw [orthonormal_iff_ite.1 hq]
    simp only [(Fin.natAdd_injective m n).eq_iff]

theorem append_split {n m k : ℕ} (h : n + m = k) (u : Fin k → ℝ) :
    ∃ y z, u = Fin.append y z ∘ Fin.cast h.symm := by
  subst h
  exact ⟨_, _, funext fun i => by
    rw [Function.comp_apply, Fin.cast_eq_self, Fin.append_castAdd_natAdd]⟩

/-- The block sum `A ⊕ B` of orthogonal matrices is orthogonal. -/
theorem blockSum_mem {n m k : ℕ} (h : n + m = k) {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin m) (Fin m) ℝ} (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hB : B ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    Matrix.reindex (finSumFinEquiv.trans (finCongr h)) (finSumFinEquiv.trans (finCongr h))
      (Matrix.fromBlocks A 0 0 B) ∈ Matrix.orthogonalGroup (Fin k) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff'] at hA hB ⊢
  rw [Matrix.transpose_reindex, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  simp only [Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, hA, hB,
    Matrix.fromBlocks_one]
  exact Matrix.submatrix_one_equiv _

variable {G : Type} [Group G] [TopologicalSpace G] {𝒰 : GUniverse G U}

instance (V : 𝒰.indexingSet) : FiniteDimensional ℝ V.1 := V.2.1

/-- The dimension of an indexing space. -/
abbrev nn (V : 𝒰.indexingSet) : ℕ := Module.finrank ℝ V.1

/-- The chosen frame `b_V` of an indexing space. -/
def bs (V : 𝒰.indexingSet) : OrthonormalBasis (Fin (nn V)) ℝ V.1 := stdOrthonormalBasis ℝ V.1

/-- `b_V` as vectors of `U`. -/
abbrev fr (V : 𝒰.indexingSet) : Fin (nn V) → U := fun i => (bs V i : U)

theorem orthonormal_fr (V : 𝒰.indexingSet) : Orthonormal ℝ (fr V) := orthonormal_onb _

theorem fr_mem (V : 𝒰.indexingSet) (i : Fin (nn V)) : fr V i ∈ V.1 := (bs V i).2

/-- The dimension of `W - V`. -/
abbrev cm (V W : 𝒰.indexingSet) : ℕ := Module.finrank ℝ ↥(W.1 ⊓ V.1ᗮ)

/-- The chosen frame `c₀` of `W - V`. -/
def cb (V W : 𝒰.indexingSet) : OrthonormalBasis (Fin (cm V W)) ℝ ↥(W.1 ⊓ V.1ᗮ) :=
  stdOrthonormalBasis ℝ _

/-- `c₀` as vectors of `U`. -/
abbrev cf (V W : 𝒰.indexingSet) : Fin (cm V W) → U := fun j => (cb V W j : U)

theorem cm_spec {V W : 𝒰.indexingSet} (h : V.1 ≤ W.1) : nn V + cm V W = nn W := by
  have := Submodule.finrank_add_inf_finrank_orthogonal h
  rwa [inf_comm] at this

/-- The action of `g` on `V` in the frame `b_V`, `ρ_V(g) = (⟪b_i, g b_j⟫)`. -/
def rhoMat (V : 𝒰.indexingSet) (g : G) : Matrix.orthogonalGroup (Fin (nn V)) ℝ :=
  ⟨gram (fr V) fun j => 𝒰.act g (fr V j), gram_mem ((orthonormal_fr V).comp_linearIsometryEquiv
    (𝒰.act g)) fun j => expansion_of_onb (bs V) (V.2.2 g _ (fr_mem V j))⟩

theorem rhoMat_spec (V : 𝒰.indexingSet) (g : G) (y : Fin (nn V) → ℝ) :
    ∑ i, ((rhoMat V g : Matrix (Fin _) (Fin _) ℝ) *ᵥ y) i • fr V i =
      𝒰.act g (∑ i, y i • fr V i) := by
  rw [rhoMat, gram_spec (fun j => expansion_of_onb (bs V) (V.2.2 g _ (fr_mem V j))), map_sum]
  simp only [map_smul]

theorem rhoMat_one (V : 𝒰.indexingSet) : rhoMat V 1 = 1 :=
  Subtype.ext <| matrix_unique (orthonormal_fr V) fun u => by
    rw [rhoMat_spec, map_one, OneMemClass.coe_one, Matrix.one_mulVec]
    simp only [LinearIsometryEquiv.coe_one, id_eq]

theorem rhoMat_mul (V : 𝒰.indexingSet) (g h : G) : rhoMat V (g * h) = rhoMat V g * rhoMat V h :=
  Subtype.ext <| matrix_unique (orthonormal_fr V) fun u => by
    rw [rhoMat_spec, map_mul, MulMemClass.coe_mul, ← Matrix.mulVec_mulVec, rhoMat_spec,
      rhoMat_spec, LinearIsometryEquiv.coe_mul, Function.comp_apply]

/-- The representation of `G` on `V` in the frame `b_V`. -/
def rho (V : 𝒰.indexingSet) : G →* Matrix.orthogonalGroup (Fin (nn V)) ℝ where
  toFun := rhoMat V
  map_one' := rhoMat_one V
  map_mul' := rhoMat_mul V

theorem continuous_rho (V : 𝒰.indexingSet) : Continuous (rho V) := by
  refine continuous_induced_rng.2 ?_
  change Continuous fun g => (Matrix.of fun i j => inner ℝ (fr V i) (𝒰.act g (fr V j)) :
    Matrix (Fin (nn V)) (Fin (nn V)) ℝ)
  exact continuous_pi fun i => continuous_pi fun j => continuous_const.inner (𝒰.continuous_act _)

/-- The frame `b_V ++ c₀` of `W`. -/
def ef {V W : 𝒰.indexingSet} (h : V.1 ≤ W.1) : Fin (nn W) → U :=
  Fin.append (fr V) (cf V W) ∘ Fin.cast (cm_spec h).symm

theorem ef_mem {V W : 𝒰.indexingSet} (h : V.1 ≤ W.1) (k : Fin (nn W)) : ef h k ∈ W.1 := by
  unfold ef
  rw [Function.comp_apply]
  refine Fin.addCases (fun i => ?_) (fun j => ?_) (Fin.cast (cm_spec h).symm k)
  · rw [Fin.append_left]; exact h (fr_mem V i)
  · rw [Fin.append_right]; exact (cb V W j).2.1

theorem orthonormal_ef {V W : 𝒰.indexingSet} (h : V.1 ≤ W.1) : Orthonormal ℝ (ef h) :=
  (orthonormal_append (orthonormal_fr V) (orthonormal_onb (cb V W)) fun i j =>
    Submodule.inner_right_of_mem_orthogonal (fr_mem V i) (cb V W j).2.2).comp _
      (Fin.cast_injective _)

/-- The orthogonal matrix that carries the frame `b_V ++ c₀` of `W` to the frame `b_W`. -/
def C0 {V W : 𝒰.indexingSet} (h : V.1 ≤ W.1) : Matrix.orthogonalGroup (Fin (nn W)) ℝ :=
  ⟨gram (fr W) (ef h), gram_mem (orthonormal_ef h) fun k => expansion_of_onb (bs W) (ef_mem h k)⟩

/-- The frame condition of `OrthogonalGSpectrum.PrespectrumForget.level_structureMap`. -/
def FrameCond (V W : 𝒰.indexingSet) (m : ℕ) (hm : nn V + m = nn W) (c : Fin m → U)
    (C : Matrix.orthogonalGroup (Fin (nn W)) ℝ) : Prop :=
  ∀ y z, ∑ i, ((C : Matrix (Fin _) (Fin _) ℝ) *ᵥ (Fin.append y z ∘ Fin.cast hm.symm)) i • fr W i =
    ∑ i, y i • fr V i + ∑ j, z j • c j

theorem C0_spec {V W : 𝒰.indexingSet} (h : V.1 ≤ W.1) :
    FrameCond V W (cm V W) (cm_spec h) (cf V W) (C0 h) := fun y z => by
  rw [C0, gram_spec fun k => expansion_of_onb (bs W) (ef_mem h k)]
  exact sum_append_cast (cm_spec h) y z (fr V) (cf V W)

/-- Coordinates in `c₀`, `W - V ≅ ℝ^m`. -/
def coordsHomeo (V W : 𝒰.indexingSet) : ↥(W.1 ⊓ V.1ᗮ) ≃ₜ (Fin (cm V W) → ℝ) :=
  (cb V W).toBasis.equivFun.toContinuousLinearEquiv.toHomeomorph

theorem coordsHomeo_apply (V W : 𝒰.indexingSet) (a : ↥(W.1 ⊓ V.1ᗮ)) :
    coordsHomeo V W a = fun j => inner ℝ (cf V W j) (a : U) := by
  funext j
  simp only [coordsHomeo, OrthonormalBasis.coe_toBasis_repr, ContinuousLinearEquiv.coe_toHomeomorph,
    LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.trans_apply,
    LinearIsometryEquiv.coe_toLinearEquiv, WithLp.linearEquiv_apply, AddEquiv.toEquiv_eq_coe,
    Equiv.toFun_as_coe, EquivLike.coe_coe, WithLp.addEquiv_apply, OrthonormalBasis.repr_apply_apply,
    Submodule.coe_inner]

variable (X : OrthogonalGSpectrum.{0} G)

/-- The structure map of `U X`, `(x, a) ↦ X(C₀)(σ(x, a))`, `a` in the coordinates `c₀`. -/
def sm (V W : 𝒰.indexingSet) (h : V.1 ≤ W.1) :
    C(X.obj.V.X (nn V) × OnePoint ↥(W.1 ⊓ V.1ᗮ), X.obj.V.X (nn W)) :=
  ⟨fun p => X.obj.V.act _ (C0 h) (X.obj.V.σ _ _ _ (cm_spec h) p.1
      (OnePoint.map (coordsHomeo V W) p.2)),
    (X.obj.V.continuous_act _).comp (continuous_const.prodMk ((X.obj.V.continuous_σ _ _ _ _).comp
      (continuous_fst.prodMk ((coordsHomeo V W).onePointCongr.continuous.comp continuous_snd))))⟩

theorem sm_some (V W : 𝒰.indexingSet) (h : V.1 ≤ W.1) (x : X.obj.V.X (nn V))
    (a : ↥(W.1 ⊓ V.1ᗮ)) : sm X V W h (x, OnePoint.some a) = X.obj.V.act _ (C0 h)
      (X.obj.V.σ _ _ _ (cm_spec h) x (OnePoint.some fun j => inner ℝ (cf V W j) (a : U))) := by
  change X.obj.V.act _ (C0 h) (X.obj.V.σ _ _ _ (cm_spec h) x
    (OnePoint.some (coordsHomeo V W a))) = _
  rw [coordsHomeo_apply]

/-- Independence of frames: `X(C)(σ(x, a))` with `a` in the coordinates of any frame `c` of
`W - V` and `C` satisfying the frame condition is the structure map `sm`. -/
theorem sm_indep {V W : 𝒰.indexingSet} (h : V.1 ≤ W.1) {m : ℕ} (hm : nn V + m = nn W)
    {c : Fin m → U} (hc : Orthonormal ℝ c) (hcm : ∀ j, c j ∈ W.1 ⊓ V.1ᗮ)
    {C : Matrix.orthogonalGroup (Fin (nn W)) ℝ}
    (hC : FrameCond V W m hm c C) (x : X.obj.V.X (nn V)) (a : ↥(W.1 ⊓ V.1ᗮ))
    (ha : IsExpansion c a) :
    X.obj.V.act _ C (X.obj.V.σ _ m _ hm x (OnePoint.some fun j => inner ℝ (c j) (a : U))) =
      sm X V W h (x, OnePoint.some a) := by
  have hmm : m = cm V W := by have := cm_spec h; omega
  subst hmm
  have hexp : ∀ j, IsExpansion (cf V W) (c j) := fun j => expansion_of_onb (cb V W) (hcm j)
  let D : Matrix.orthogonalGroup (Fin (cm V W)) ℝ := ⟨gram (cf V W) c, gram_mem hc hexp⟩
  let E : Matrix.orthogonalGroup (Fin (nn W)) ℝ := ⟨Matrix.reindex
    (finSumFinEquiv.trans (finCongr hm))
    (finSumFinEquiv.trans (finCongr hm)) (Matrix.fromBlocks 1 0 0 (gram (cf V W) c)),
    blockSum_mem hm (one_mem _) D.2⟩
  have hCE : C = C0 h * E := Subtype.ext <| matrix_unique (orthonormal_fr W) fun u => by
    obtain ⟨y, z, rfl⟩ := append_split hm u
    rw [hC, MulMemClass.coe_mul, ← Matrix.mulVec_mulVec]
    change _ = ∑ i, ((C0 h : Matrix (Fin _) (Fin _) ℝ) *ᵥ (Matrix.reindex
      (finSumFinEquiv.trans (finCongr hm)) (finSumFinEquiv.trans (finCongr hm))
        (Matrix.fromBlocks 1 0 0 (gram (cf V W) c)) *ᵥ (Fin.append y z ∘ Fin.cast hm.symm))) i •
          fr W i
    rw [blockSum_mulVec, Matrix.one_mulVec, C0_spec h, gram_spec hexp]
  rw [hCE, X.obj.V.act_mul, ← X.obj.V.σ_equivariant _ _ _ hm 1 D E rfl, X.obj.V.act_one,
    OnePoint.map_some, sm_some]
  congr 3
  funext k
  change (gram (cf V W) c *ᵥ fun j => inner ℝ (c j) (a : U)) k = _
  rw [gram_mulVec, ← ha]

theorem sm_self (V : 𝒰.indexingSet) (x : X.obj.V.X (nn V)) :
    sm X V V le_rfl (x, OnePoint.some 0) = x := by
  have hFC : FrameCond V V 0 rfl Fin.elim0 1 := fun y z => by
    rw [OneMemClass.coe_one, Matrix.one_mulVec, Fin.sum_univ_zero]
    exact (Finset.sum_congr rfl fun i _ => congrArg (· • fr V i) (Fin.append_left y z i)).trans
      (add_zero _).symm
  rw [← sm_indep X le_rfl rfl ⟨fun i => i.elim0, fun i => i.elim0⟩ (fun j => j.elim0) hFC x 0
    (by simp only [IsExpansion, ZeroMemClass.coe_zero, Finset.univ_eq_empty, inner_zero_right,
      zero_smul, Finset.sum_const_zero]), X.obj.V.act_one]
  convert X.obj.V.σ_zero _ x using 3

theorem append_assoc_cast {n m p k l : ℕ} (h₁ : n + m = k) (h₂ : k + p = l)
    (h : n + (m + p) = l) (y : Fin n → ℝ) (z : Fin m → ℝ) (w : Fin p → ℝ) :
    Fin.append y (Fin.append z w) ∘ Fin.cast h.symm =
      Fin.append (Fin.append y z ∘ Fin.cast h₁.symm) w ∘ Fin.cast h₂.symm := by
  subst h₁ h₂
  have e : Fin.append y z ∘ Fin.cast (rfl : n + m = n + m).symm = Fin.append y z :=
    funext fun j => by simp only [Fin.cast_refl, Function.comp_apply, id_eq]
  funext i
  rw [e, Fin.append_assoc]
  rfl

theorem sm_trans (V₁ V₂ V₃ : 𝒰.indexingSet) (h₁₂ : V₁.1 ≤ V₂.1) (h₂₃ : V₂.1 ≤ V₃.1)
    (x : X.obj.V.X (nn V₁)) (a : ↥(V₂.1 ⊓ V₁.1ᗮ)) (b : ↥(V₃.1 ⊓ V₂.1ᗮ)) :
    sm X V₂ V₃ h₂₃ (sm X V₁ V₂ h₁₂ (x, OnePoint.some a), OnePoint.some b) =
      sm X V₁ V₃ (h₁₂.trans h₂₃) (x, OnePoint.some ⟨a + b, add_mem (h₂₃ a.2.1) b.2.1,
        add_mem a.2.2 (Submodule.orthogonal_le h₁₂ b.2.2)⟩) := by
  have h₁ := cm_spec h₁₂
  have h₂ := cm_spec h₂₃
  have hm : nn V₁ + (cm V₁ V₂ + cm V₂ V₃) = nn V₃ := by omega
  let E : Matrix.orthogonalGroup (Fin (nn V₃)) ℝ := ⟨Matrix.reindex
    (finSumFinEquiv.trans (finCongr h₂))
    (finSumFinEquiv.trans (finCongr h₂)) (Matrix.fromBlocks (C0 h₁₂ : Matrix (Fin _) (Fin _) ℝ)
      0 0 1), blockSum_mem h₂ (C0 h₁₂).2 (one_mem _)⟩
  have z1 : ∀ i, inner ℝ (cf V₁ V₂ i) (b : U) = 0 := fun i =>
    Submodule.inner_right_of_mem_orthogonal (cb V₁ V₂ i).2.1 b.2.2
  have z2 : ∀ i, inner ℝ (cf V₂ V₃ i) (a : U) = 0 := fun i =>
    Submodule.inner_left_of_mem_orthogonal a.2.1 (cb V₂ V₃ i).2.2
  have hc : Orthonormal ℝ (Fin.append (cf V₁ V₂) (cf V₂ V₃)) :=
    orthonormal_append (orthonormal_onb _) (orthonormal_onb _) fun i j =>
      Submodule.inner_right_of_mem_orthogonal (cb V₁ V₂ i).2.1 (cb V₂ V₃ j).2.2
  have hcm : ∀ j, Fin.append (cf V₁ V₂) (cf V₂ V₃) j ∈ V₃.1 ⊓ V₁.1ᗮ := fun j => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left]; exact ⟨h₂₃ (cb V₁ V₂ i).2.1, (cb V₁ V₂ i).2.2⟩
    · rw [Fin.append_right]
      exact ⟨(cb V₂ V₃ i).2.1, Submodule.orthogonal_le h₁₂ (cb V₂ V₃ i).2.2⟩
  have hFC : FrameCond V₁ V₃ _ hm (Fin.append (cf V₁ V₂) (cf V₂ V₃)) (C0 h₂₃ * E) := by
    intro y z'
    obtain ⟨z, w, rfl⟩ : ∃ z w, z' = Fin.append z w := ⟨_, _, Fin.append_castAdd_natAdd.symm⟩
    rw [append_assoc_cast h₁ h₂ hm, MulMemClass.coe_mul, ← Matrix.mulVec_mulVec]
    change ∑ i, ((C0 h₂₃ : Matrix (Fin _) (Fin _) ℝ) *ᵥ (Matrix.reindex
      (finSumFinEquiv.trans (finCongr h₂)) (finSumFinEquiv.trans (finCongr h₂))
        (Matrix.fromBlocks (C0 h₁₂ : Matrix (Fin _) (Fin _) ℝ) 0 0 1) *ᵥ
          (Fin.append (Fin.append y z ∘ Fin.cast h₁.symm) w ∘ Fin.cast h₂.symm))) i • fr V₃ i = _
    rw [blockSum_mulVec, Matrix.one_mulVec, C0_spec h₂₃, C0_spec h₁₂, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, add_assoc]
  have ha : IsExpansion (Fin.append (cf V₁ V₂) (cf V₂ V₃)) ((a : U) + b) := by
    have ea := expansion_of_onb (cb V₁ V₂) a.2
    have eb := expansion_of_onb (cb V₂ V₃) b.2
    unfold IsExpansion
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, inner_add_right, z1, z2, add_zero, zero_add]
    rw [← ea, ← eb]
  rw [← sm_indep X (h₁₂.trans h₂₃) hm hc hcm hFC x _ ha, sm_some, sm_some]
  have hq : X.obj.V.σ _ _ _ h₂ (X.obj.V.act _ (C0 h₁₂) (X.obj.V.σ _ _ _ h₁ x
      (OnePoint.some fun j => inner ℝ (cf V₁ V₂ j) (a : U))))
        (OnePoint.some fun j => inner ℝ (cf V₂ V₃ j) (b : U)) =
      X.obj.V.act _ E (X.obj.V.σ _ _ _ h₂ (X.obj.V.σ _ _ _ h₁ x
        (OnePoint.some fun j => inner ℝ (cf V₁ V₂ j) (a : U)))
          (OnePoint.some fun j => inner ℝ (cf V₂ V₃ j) (b : U))) := by
    rw [← X.obj.V.σ_equivariant _ _ _ h₂ (C0 h₁₂) 1 E rfl, OnePoint.map_some, OneMemClass.coe_one,
      Matrix.one_mulVec]
  rw [hq, ← X.obj.V.act_mul]
  erw [X.obj.V.σ_assoc]
  congr 3
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
    simp only [Fin.append_left, Fin.append_right, inner_add_right, z1, z2, add_zero, zero_add]

theorem act_mem_compl {V W : 𝒰.indexingSet} (g : G) {v : U} (hv : v ∈ W.1 ⊓ V.1ᗮ) :
    𝒰.act g v ∈ W.1 ⊓ V.1ᗮ :=
  ⟨W.2.2 g v hv.1, (Submodule.mem_orthogonal V.1 _).2 fun u hu => by
    have e : u = 𝒰.act g (𝒰.act g⁻¹ u) := by
      simp only [map_inv, LinearIsometryEquiv.coe_inv, LinearIsometryEquiv.apply_symm_apply]
    rw [e, LinearIsometryEquiv.inner_map_map]
    exact Submodule.inner_right_of_mem_orthogonal (V.2.2 g⁻¹ u hu) hv.2⟩

theorem sm_act (V W : 𝒰.indexingSet) (h : V.1 ≤ W.1) (g : G) (x : X.obj.V.X (nn V))
    (a b : ↥(W.1 ⊓ V.1ᗮ)) (hb : (b : U) = 𝒰.act g a) :
    sm X V W h (X.diagonalAct (rho V) g x, OnePoint.some b) =
      X.diagonalAct (rho W) g (sm X V W h (x, OnePoint.some a)) := by
  have hexp : ∀ j, IsExpansion (cf V W) (𝒰.act g (cf V W j)) := fun j =>
    expansion_of_onb (cb V W) (act_mem_compl g (cb V W j).2)
  let D : Matrix.orthogonalGroup (Fin (cm V W)) ℝ := ⟨gram (cf V W) fun j => 𝒰.act g (cf V W j),
    gram_mem ((orthonormal_onb (cb V W)).comp_linearIsometryEquiv (𝒰.act g)) hexp⟩
  let E : Matrix.orthogonalGroup (Fin (nn W)) ℝ := ⟨Matrix.reindex
    (finSumFinEquiv.trans (finCongr (cm_spec h)))
    (finSumFinEquiv.trans (finCongr (cm_spec h))) (Matrix.fromBlocks
      (rho V g : Matrix (Fin _) (Fin _) ℝ) 0 0 (D : Matrix (Fin _) (Fin _) ℝ)),
    blockSum_mem (cm_spec h) (rho V g).2 D.2⟩
  have hCE : C0 h * E = rho W g * C0 h :=
    Subtype.ext <| matrix_unique (orthonormal_fr W) fun u => by
      obtain ⟨y, z, rfl⟩ := append_split (cm_spec h) u
      rw [MulMemClass.coe_mul, MulMemClass.coe_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      change ∑ i, ((C0 h : Matrix (Fin _) (Fin _) ℝ) *ᵥ (Matrix.reindex
        (finSumFinEquiv.trans (finCongr (cm_spec h))) (finSumFinEquiv.trans (finCongr (cm_spec h)))
          (Matrix.fromBlocks (rho V g : Matrix (Fin _) (Fin _) ℝ) 0 0
            (gram (cf V W) fun j => 𝒰.act g (cf V W j))) *ᵥ
              (Fin.append y z ∘ Fin.cast (cm_spec h).symm))) i • fr W i =
        ∑ i, ((rhoMat W g : Matrix (Fin (nn W)) (Fin (nn W)) ℝ) *ᵥ
          ((C0 h : Matrix (Fin (nn W)) (Fin (nn W)) ℝ) *ᵥ
            (Fin.append y z ∘ Fin.cast (cm_spec h).symm))) i • fr W i
      rw [blockSum_mulVec, C0_spec h, rhoMat_spec, C0_spec h, gram_spec hexp, map_add]
      congr 1
      · exact rhoMat_spec V g y
      · rw [map_sum]
        simp only [map_smul]
  have hz : (fun j => inner ℝ (cf V W j) (b : U)) =
      (D : Matrix (Fin _) (Fin _) ℝ) *ᵥ fun j => inner ℝ (cf V W j) (a : U) := by
    funext k
    change _ = (gram (cf V W) (fun j => 𝒰.act g (cf V W j)) *ᵥ _) k
    rw [gram_mulVec, hb]
    congr 1
    conv_lhs => rw [expansion_of_onb (cb V W) a.2]
    simp only [map_sum, map_smul]
  rw [sm_some, sm_some, hz]
  unfold OrthogonalGSpectrum.diagonalAct
  rw [← OnePoint.map_some, X.obj.V.σ_equivariant _ _ _ (cm_spec h) (rho V g) D E rfl,
    ← X.obj.V.act_mul, hCE, X.obj.V.act_mul, (X.obj.ρ g).f_act, (X.obj.ρ g).f_σ]

variable (𝒰) in
/-- `U X`: levels `(U X)_V = X(n_V)`, the diagonal action through `ρ_V`, structure maps `sm`. -/
def forgetObj : GPrespectrum.{0, 0, 0} 𝒰 where
  space V := X.obj.V.X (nn V)
  base V := X.obj.V.base (nn V)
  structureMap V W h := sm X V W h
  structureMap_base V W h a := by
    change X.obj.V.act _ _ (X.obj.V.σ _ _ _ _ _ _) = _
    rw [X.obj.V.σ_base, X.obj.V.act_base]
  structureMap_infty V W h x := by
    change X.obj.V.act _ _ (X.obj.V.σ _ _ _ _ x (OnePoint.map _ ∞)) = _
    rw [OnePoint.map_infty, X.obj.V.σ_infty, X.obj.V.act_base]
  structureMap_self V x := sm_self X V x
  structureMap_trans := sm_trans X
  act V := X.diagonalAct (rho V)
  continuous_act V := (X.obj.V.continuous_act _).comp
    (((continuous_rho V).comp continuous_fst).prodMk (X.property _))
  act_one V x := by simp only [OrthogonalGSpectrum.diagonalAct, map_one]; exact X.obj.V.act_one _ x
  act_mul V g h x := by
    simp only [OrthogonalGSpectrum.diagonalAct, map_mul, X.obj.V.act_mul]
    rw [(X.obj.ρ g).f_act]; rfl
  act_base V g := by
    simp only [OrthogonalGSpectrum.diagonalAct, (X.obj.ρ g).f_base, X.obj.V.act_base]
  structureMap_act := sm_act X

variable (𝒰) in
/-- `U φ`: levelwise `φ(n_V)`. -/
def forgetMap {X Y : OrthogonalGSpectrum.{0} G} (φ : X ⟶ Y) : forgetObj 𝒰 X ⟶ forgetObj 𝒰 Y where
  toHom :=
    { map V := ⟨φ.hom.hom.f (nn V), φ.hom.hom.continuous_f _⟩
      map_base V := φ.hom.hom.f_base _
      map_structureMap V W h p :=
        (φ.hom.hom.f_act _ _ _).trans (congrArg _ (φ.hom.hom.f_σ _ _ _ _ _ _)) }
  map_act V g x := by
    change φ.hom.hom.f _ (X.diagonalAct (rho V) g x) = Y.diagonalAct (rho V) g (φ.hom.hom.f _ x)
    simp only [OrthogonalGSpectrum.diagonalAct, φ.hom.hom.f_act]
    exact congrArg _ (congrArg (fun ψ : X.obj.V ⟶ Y.obj.V => ψ.f _ x) (φ.hom.comm g))

variable (𝒰) in
/-- The forgetful functor `U : GI S → GP`. -/
def forgetFunctor : OrthogonalGSpectrum.{0} G ⥤ GPrespectrum.{0, 0, 0} 𝒰 where
  obj X := forgetObj 𝒰 X
  map φ := forgetMap 𝒰 φ
  map_id _ := rfl
  map_comp _ _ := rfl

end UnderlyingPrespectrum

open UnderlyingPrespectrum

variable {G : Type} [Group G] [TopologicalSpace G] {U : Type} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] (𝒰 : GUniverse G U)

/-- The forgetful functor from orthogonal `G`-spectra to `G`-prespectra on a universe `𝒰`: the space
of an indexing space `V` of dimension `n` is the level `n`, in Mathlib's orthonormal basis of
`V`. -/
def underlyingPrespectrum : OrthogonalGSpectrum.PrespectrumForget 𝒰 where
  functor := forgetFunctor 𝒰
  b := bs
  ρ := rho
  ρ_spec V g y := rhoMat_spec V g y
  level _ _ := Homeomorph.refl _
  level_base _ _ := rfl
  level_act _ _ _ _ := rfl
  level_map _ _ _ := rfl
  level_structureMap X _ _ h _ hm c _ hC x a :=
    (sm_indep X h hm (orthonormal_onb c) (fun j => (c j).2) hC x a (expansion_of_onb c a.2)).symm

end ComplementaryLemmas
