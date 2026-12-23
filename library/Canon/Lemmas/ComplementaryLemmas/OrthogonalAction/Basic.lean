import Canon.AlgebraicTopology.Spectrum.Equivariant.Shift.Basic
import Canon.AlgebraicTopology.Spectrum.Orthogonal.SemifreeBridge
import Canon.Lemmas.ComplementaryLemmas.BoxProduct.Embedding

/-!
# The action of the isometric embeddings on an orthogonal spectrum

An orthogonal spectrum `X` is given by its spaces `X n`, the actions of the orthogonal groups and
the structure maps. Every point of the Thom space `O(ℝⁿ, ℝᵏ)`, that is, an isometric embedding with
a vector orthogonal to its image, acts as a map `X n → X k`: it is the composite of an orthogonal
matrix and the standard embedding with a vector, and these act by the orthogonal group and the
structure map.
-/

open CategoryTheory CoordinateFreeOrthogonalSpectrum Topology
open scoped OnePoint Matrix

universe u

noncomputable section

namespace ComplementaryLemmas.OrthogonalAction

/-- A vector of `ℝᵏ` is `(x, y)` for vectors `x` of `ℝⁿ` and `y` of `ℝᵐ`. -/
theorem exists_blockVec {n m k : ℕ} (h : n + m = k) (u : Fin k → ℝ) :
    ∃ x y, u = blockVec h x y := by
  subst h
  exact ⟨fun i => u (Fin.castAdd m i), fun i => u (Fin.natAdd n i), Fin.append_castAdd_natAdd.symm⟩

/-- A vector of `ℝᵏ` orthogonal to `ℝⁿ` is `(0, v)`. -/
theorem exists_eq_blockVec_zero {n m k : ℕ} (h : n + m = k) (u : EuclideanSpace ℝ (Fin k))
    (hu : ∀ x, inner ℝ (inclCLM h x) u = 0) : ∃ v, u = WithLp.toLp 2 (blockVec h 0 v) := by
  obtain ⟨x, y, hxy⟩ := exists_blockVec h (WithLp.ofLp u)
  obtain rfl : u = WithLp.toLp 2 (blockVec h x y) := congrArg (WithLp.toLp 2) hxy
  refine ⟨y, ?_⟩
  have := hu (WithLp.toLp 2 x)
  rw [PiLp.inner_apply, inclCLM_apply] at this
  have h' := (sum_blockVec h (fun a b => inner ℝ a b) x x 0 y).symm.trans this
  have hx : (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)) = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℝ), PiLp.inner_apply]
    simpa using h'
  rw [show x = 0 from congrArg WithLp.ofLp hx]

/-- An orthogonal matrix that fixes the vectors of `ℝⁿ` is `1 ⊕ B` for an orthogonal matrix `B`. -/
theorem exists_fromBlocks_one {n m k : ℕ} (h : n + m = k) (D : Matrix.orthogonalGroup (Fin k) ℝ)
    (hD : ∀ x, (D : Matrix (Fin k) (Fin k) ℝ) *ᵥ blockVec h x 0 = blockVec h x 0) :
    ∃ B : Matrix.orthogonalGroup (Fin m) ℝ, (D : Matrix (Fin k) (Fin k) ℝ) =
      Matrix.reindex (finSumFinEquiv.trans (finCongr h)) (finSumFinEquiv.trans (finCongr h))
        (Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 0 B.1) := by
  let e := finSumFinEquiv.trans (finCongr h)
  have hDM : (D : Matrix (Fin k) (Fin k) ℝ) = Matrix.reindex e e (D.1.submatrix e e) := by
    simp
  have hM : (D.1.submatrix e e)ᵀ * D.1.submatrix e e = 1 := by
    rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
      (Matrix.mem_orthogonalGroup_iff' _ _).1 D.2, Matrix.submatrix_one_equiv]
  have hx (x : Fin n → ℝ) : D.1.submatrix e e *ᵥ Sum.elim x 0 = Sum.elim x 0 := by
    have hb : Sum.elim x 0 ∘ e.symm = blockVec h x (0 : Fin m → ℝ) := by
      subst h
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [e, blockVec]
    rw [Matrix.submatrix_mulVec_equiv, hb, hD, ← hb]
    funext i
    simp
  rw [← Matrix.fromBlocks_toBlocks (D.1.submatrix e e)] at hDM hM hx
  set A := (D.1.submatrix e e).toBlocks₁₁
  set B := (D.1.submatrix e e).toBlocks₁₂
  set C := (D.1.submatrix e e).toBlocks₂₁
  set E := (D.1.submatrix e e).toBlocks₂₂
  have hA : A = 1 := Matrix.ext_iff_mulVec.2 fun x => by
    have := congrArg (fun u => u ∘ Sum.inl) (hx x)
    simpa [Matrix.fromBlocks_mulVec] using this
  have hC : C = 0 := Matrix.ext_iff_mulVec.2 fun x => by
    have := congrArg (fun u => u ∘ Sum.inr) (hx x)
    simpa [Matrix.fromBlocks_mulVec] using this
  rw [hA, hC, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one,
    Matrix.fromBlocks_inj] at hM
  have hB : B = 0 := by simpa using hM.2.1
  rw [hA, hB, hC] at hDM
  exact ⟨⟨E, (Matrix.mem_orthogonalGroup_iff' _ _).2 (by simpa [hB] using hM.2.2.2)⟩, hDM⟩


/-- The matrix `C` after the standard embedding with the vector `v` is the point `p` if and only if
it is so on both blocks. -/
theorem comp_eq_coe_iff {n m k : ℕ} (h : n + m = k) (C : Matrix.orthogonalGroup (Fin k) ℝ)
    (v : Fin m → ℝ)
    (p : OrthogonalComplementBundle (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin k))) :
    (structurePt h v).comp (matrixPt C) = (p : OrthogonalEmbeddingSpace _ _) ↔
      (∀ x, orthogonalIsometry k C (inclCLM h x) = p.1.1 x) ∧
        orthogonalIsometry k C (WithLp.toLp 2 (blockVec h 0 v)) = p.1.2 := by
  refine ⟨fun e => ?_, fun e => congrArg OnePoint.some (Subtype.ext (Prod.ext
    (ContinuousLinearMap.ext e.1) ((add_zero _).trans e.2)))⟩
  have e' := congrArg Subtype.val (OnePoint.coe_injective e)
  exact ⟨fun x => congrArg (fun q => q.1 x) e', (add_zero _).symm.trans (congrArg Prod.snd e')⟩

/-- Every point of `O(ℝⁿ, ℝᵏ)` other than `∞` is an orthogonal matrix after the standard embedding
with a vector. -/
theorem exists_comp_eq {n k : ℕ}
    (p : OrthogonalComplementBundle (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin k))) :
    ∃ (m : ℕ) (h : n + m = k) (C : Matrix.orthogonalGroup (Fin k) ℝ) (v : Fin m → ℝ),
      (structurePt h v).comp (matrixPt C) = (p : OrthogonalEmbeddingSpace _ _) := by
  let L : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k) := ⟨p.1.1.toLinearMap, p.2.1⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ k by
    simpa using LinearMap.finrank_le_finrank_of_injective L.injective)
  let ι : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + m)) :=
    ⟨(inclCLM rfl).toLinearMap, norm_inclCLM rfl⟩
  let T := ((L.comp ι.equivRange.symm.toLinearIsometry).extend).toLinearIsometryEquiv rfl
  have hT (x) : T (ι x) = L x :=
    ((L.comp ι.equivRange.symm.toLinearIsometry).extend_apply (ι.equivRange x)).trans
      (congrArg L (ι.equivRange.symm_apply_apply x))
  obtain ⟨v, hv⟩ := exists_eq_blockVec_zero rfl (T.symm p.1.2) fun x => by
    rw [← T.inner_map_map, T.apply_symm_apply]
    exact (congrArg (fun y => inner ℝ y p.1.2) (hT x)).trans (p.2.2 x)
  refine ⟨m, rfl, (orthogonalIsometry _).symm T, v, (comp_eq_coe_iff _ _ _ _).2 ?_⟩
  rw [MulEquiv.apply_symm_apply, ← hv, T.apply_symm_apply]
  exact ⟨hT, rfl⟩

variable (X : OrthogonalSpectrum.{u})

/-- If two matrices after the standard embedding with two vectors agree, then they act alike. -/
theorem act_σ_congr {n m k : ℕ} (h : n + m = k) (x : X.X n)
    {C C' : Matrix.orthogonalGroup (Fin k) ℝ} {v v' : Fin m → ℝ}
    {p : OrthogonalComplementBundle (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin k))}
    (e : (structurePt h v).comp (matrixPt C) = (p : OrthogonalEmbeddingSpace _ _))
    (e' : (structurePt h v').comp (matrixPt C') = (p : OrthogonalEmbeddingSpace _ _)) :
    X.act k C (X.σ n m k h x v) = X.act k C' (X.σ n m k h x v') := by
  rw [comp_eq_coe_iff] at e e'
  have hD {u u' : Fin k → ℝ} (hu : orthogonalIsometry k C (WithLp.toLp 2 u) =
      orthogonalIsometry k C' (WithLp.toLp 2 u')) :
      ((C'⁻¹ * C : Matrix.orthogonalGroup (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ) *ᵥ u = u' := by
    have : orthogonalIsometry k (C'⁻¹ * C) (WithLp.toLp 2 u) = WithLp.toLp 2 u' := by
      rw [map_mul, map_inv, LinearIsometryEquiv.coe_mul, Function.comp_apply, hu]
      exact LinearIsometryEquiv.symm_apply_apply _ _
    exact congrArg WithLp.ofLp this
  obtain ⟨B, hB⟩ := exists_fromBlocks_one h (C'⁻¹ * C) fun x =>
    hD ((e.1 (WithLp.toLp 2 x)).trans (e'.1 _).symm)
  have hv : (B : Matrix (Fin m) (Fin m) ℝ) *ᵥ v = v' := by
    have := (mulVec_blockVec h 1 B.1 _ hB 0 v).symm.trans (hD (e.2.trans e'.2.symm))
    exact funext fun i => by simpa [blockVec] using congrFun this (Fin.cast h (Fin.natAdd n i))
  have := X.σ_equivariant n m k h 1 B _ hB x v
  rw [X.act_one, OnePoint.map_some, hv] at this
  rw [this, ← X.act_mul, mul_inv_cancel_left]

/-- The map `X n → X k` of a point of `O(ℝⁿ, ℝᵏ)`. -/
def embeddingAct {n k : ℕ} (x : X.X n)
    (p : OrthogonalEmbeddingSpace (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin k))) : X.X k :=
  p.elim (X.base k) fun p =>
    have h := exists_comp_eq p
    X.act k h.choose_spec.choose_spec.choose
      (X.σ n h.choose k h.choose_spec.choose x h.choose_spec.choose_spec.choose_spec.choose)

/-- A matrix after the standard embedding with a vector acts by the orthogonal group and the
structure map. -/
theorem embeddingAct_comp {n m k : ℕ} (h : n + m = k) (C : Matrix.orthogonalGroup (Fin k) ℝ)
    (x : X.X n) (v : OnePoint (Fin m → ℝ)) :
    embeddingAct X x ((structurePt h v).comp (matrixPt C)) = X.act k C (X.σ n m k h x v) := by
  induction v using OnePoint.rec with
  | infty => exact ((congrArg _ (X.σ_infty n m k h x)).trans (X.act_base k C)).symm
  | coe v =>
    obtain ⟨p, hp⟩ : ∃ p, (structurePt h v).comp (matrixPt C) = OnePoint.some p := ⟨_, rfl⟩
    have hc := (exists_comp_eq p).choose_spec.choose_spec.choose_spec.choose_spec
    obtain rfl : m = (exists_comp_eq p).choose := by
      have := (exists_comp_eq p).choose_spec.choose
      omega
    rw [hp]
    exact act_σ_congr X h x hc hp

theorem embeddingAct_base {n k : ℕ}
    (p : OrthogonalEmbeddingSpace (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin k))) :
    embeddingAct X (X.base n) p = X.base k := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe p =>
    obtain ⟨m, h, C, v, hp⟩ := exists_comp_eq p
    rw [← hp, embeddingAct_comp, X.σ_base, X.act_base]

/-- An orthogonal matrix acts by the orthogonal group. -/
theorem embeddingAct_matrixPt {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ) (x : X.X n) :
    embeddingAct X x (matrixPt A) = X.act n A x := by
  have := embeddingAct_comp X (m := 0) (k := n) rfl A x ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))
  rw [structurePt_zero, X.σ_zero] at this
  rw [← this]
  exact congrArg _ (Category.id_comp (obj := OrthogonalEmbeddingCat.{0}) (X := ⟨euclid n⟩)
    (Y := ⟨euclid n⟩) (matrixPt A)).symm

/-- Composition of the points of the Thom spaces `O(ℝⁿ, ℝᵏ)` is associative. -/
theorem comp_assoc {n k l r : ℕ}
    (f : OrthogonalEmbeddingSpace (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin k)))
    (g : OrthogonalEmbeddingSpace (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin l)))
    (h : OrthogonalEmbeddingSpace (EuclideanSpace ℝ (Fin l)) (EuclideanSpace ℝ (Fin r))) :
    (f.comp g).comp h = f.comp (g.comp h) :=
  Category.assoc (obj := OrthogonalEmbeddingCat.{0}) (W := ⟨euclid n⟩) (X := ⟨euclid k⟩)
    (Y := ⟨euclid l⟩) (Z := ⟨euclid r⟩) f g h

/-- The action is associative. -/
theorem embeddingAct_embeddingAct {n k l : ℕ} (x : X.X n)
    (p : OrthogonalEmbeddingSpace (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin k)))
    (q : OrthogonalEmbeddingSpace (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin l))) :
    embeddingAct X (embeddingAct X x p) q = embeddingAct X x (p.comp q) := by
  induction p using OnePoint.rec with
  | infty => exact embeddingAct_base X q
  | coe p =>
  induction q using OnePoint.rec with
  | infty => rfl
  | coe q =>
    obtain ⟨m, h, C, v, hp⟩ := exists_comp_eq p
    obtain ⟨m', h', D, w, hq⟩ := exists_comp_eq q
    let E := OrthogonalSpectrum.ShiftBuild.blockOrth h' C (1 : Matrix.orthogonalGroup (Fin m') ℝ)
    have hw : OnePoint.map ((1 : Matrix.orthogonalGroup (Fin m') ℝ) :
        Matrix (Fin m') (Fin m') ℝ).mulVec (w : OnePoint (Fin m' → ℝ)) = w := by
      rw [OnePoint.map_some, OneMemClass.coe_one, Matrix.one_mulVec]
    have h₁ := matrixPt_comp_structurePt h' C 1 E rfl w
    have h₂ := X.σ_equivariant k m' l h' C 1 E rfl (X.σ n m k h x v) w
    rw [hw] at h₁ h₂
    have h₀ : n + (m + m') = l := by omega
    have h₃ : ((structurePt h v).comp (matrixPt C)).comp
        ((structurePt h' w).comp (matrixPt D)) =
          (structurePt h₀ ((Fin.append v w : Fin (m + m') → ℝ) : OnePoint (Fin (m + m') → ℝ))).comp
            (matrixPt (D * E)) := by
      rw [comp_assoc, ← comp_assoc (matrixPt C), h₁, comp_assoc, ← comp_assoc,
        structurePt_comp h h' h₀]
      exact congrArg _ (OrthogonalEmbeddingSpace.rhoPt_mul (V := euclid l)
        (orthogonalIsometry l).toMonoidHom D E).symm
    rw [← hp, ← hq, embeddingAct_comp, embeddingAct_comp, h₃, embeddingAct_comp, h₂, ← X.σ_assoc,
      X.act_mul]

/-- A map of orthogonal spectra commutes with the action. -/
theorem map_embeddingAct {X Y : OrthogonalSpectrum.{u}} (φ : X ⟶ Y) {n k : ℕ} (x : X.X n)
    (p : OrthogonalEmbeddingSpace (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin k))) :
    φ.f k (embeddingAct X x p) = embeddingAct Y (φ.f n x) p := by
  induction p using OnePoint.rec with
  | infty => exact φ.f_base k
  | coe p =>
    obtain ⟨m, h, C, v, hp⟩ := exists_comp_eq p
    rw [← hp, embeddingAct_comp, embeddingAct_comp, φ.f_act, φ.f_σ]

/-- The action is continuous: the orthogonal matrices and the vectors form a compact space that maps
onto the Thom space. -/
theorem continuous_embeddingAct (n k : ℕ) : Continuous fun q : X.X n × OrthogonalEmbeddingSpace
    (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin k)) => embeddingAct X q.1 q.2 := by
  by_cases hnk : n ≤ k
  · obtain ⟨m, h⟩ := Nat.exists_eq_add_of_le hnk
    let Q (q : Matrix.orthogonalGroup (Fin k) ℝ × OnePoint (Fin m → ℝ)) :
        OrthogonalEmbeddingSpace (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin k)) :=
      (structurePt h.symm q.2).comp (matrixPt q.1)
    have hQ : Continuous Q :=
      (BoxProduct.continuous_orthogonalEmbeddingSpace_comp _ _ _).comp
        (((continuous_structurePt h.symm).comp continuous_snd).prodMk
          ((continuous_matrixPt k).comp continuous_fst))
    have hs : Function.Surjective Q := fun p => by
      induction p using OnePoint.rec with
      | infty => exact ⟨(1, ∞), rfl⟩
      | coe p =>
        obtain ⟨m', h', C, v, hp⟩ := exists_comp_eq p
        obtain rfl : m' = m := by omega
        exact ⟨(C, v), hp⟩
    have := BoxProduct.t2Space_orthogonalEmbeddingSpace (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin k))
    have hq : IsQuotientMap (Prod.map id Q : X.X n × _ → X.X n × _) :=
      (isProperMap_id.prodMap hQ.isProperMap).isClosedMap.isQuotientMap
        (continuous_id.prodMap hQ) (Function.surjective_id.prodMap hs)
    rw [hq.continuous_iff]
    refine ((X.continuous_act k).comp ((continuous_fst.comp continuous_snd).prodMk
      ((X.continuous_σ n m k h.symm).comp (continuous_fst.prodMk
        (continuous_snd.comp continuous_snd))))).congr fun q => ?_
    exact (embeddingAct_comp X h.symm q.2.1 q.1 q.2.2).symm
  · refine (continuous_const (y := X.base k)).congr fun q => ?_
    obtain ⟨x, p⟩ := q
    induction p using OnePoint.rec with
    | infty => rfl
    | coe p =>
      obtain ⟨m, h, -⟩ := exists_comp_eq p
      omega

end ComplementaryLemmas.OrthogonalAction
