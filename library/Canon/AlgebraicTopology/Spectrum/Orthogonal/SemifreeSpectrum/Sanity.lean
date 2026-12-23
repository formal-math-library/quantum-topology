import Canon.AlgebraicTopology.Spectrum.Orthogonal.SemifreeSpectrum
import Canon.AlgebraicTopology.Spectrum.Orthogonal.SemifreeThom
import Canon.AlgebraicTopology.Spectrum.Orthogonal.Semifree
import Canon.AlgebraicTopology.OrthogonalSpace.GlobalFamily
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Tests for `OrthogonalSpectrum.semifreeSpectrum`

The levels are the Thom spaces of the complement bundles over `L(ℝⁿ, ℝᵏ)/G`, a single point for
`k < n`; for `G = O(n)` they are the Thom spaces over the Grassmannians, and for `G = SO(n)`
those over the oriented Grassmannians.  Every point of level
`n + m` is `C · σ([Id], v)`, and morphisms into an orthogonal spectrum `E` correspond to the
fixed points of `G` in `E(ℝⁿ)`: the spectrum corepresents `E ↦ E(V)^G`.  It is
`OrthogonalSpectrum.semifree` applied to `S⁰`, read at the spaces `ℝᵏ`.
-/

noncomputable section

namespace OrthogonalSpectrum.SemifreeSpectrumSanity

open CategoryTheory CoordinateFreeOrthogonalSpectrum OrthogonalEmbeddingSpace Topology
open scoped OnePoint Matrix

/-- The orthogonal group of `ℝⁿ` as a group of matrices. -/
abbrev O (n : ℕ) := Matrix.orthogonalGroup (Fin n) ℝ

/-- `O(k)` is compact: it is closed and its entries are bounded by `1`. -/
theorem compactSpace_orthogonalGroup (k : ℕ) : CompactSpace (O k) := by
  refine isCompact_iff_compactSpace.1 (IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℝ) 1) ?_
    fun U hU => ?_)
  · have : (Matrix.orthogonalGroup (Fin k) ℝ : Set (Matrix (Fin k) (Fin k) ℝ)) =
        (fun U => star U * U) ⁻¹' {1} := Set.ext fun U => Matrix.mem_unitaryGroup_iff'
    rw [this]
    exact isClosed_singleton.preimage (by fun_prop)
  · exact fun i _ j _ => mem_closedBall_zero_iff.2 (entry_norm_bound_of_unitary hU i j)

variable {n m k : ℕ}

/-- The point `(C ι, C (0, v))` of `O(ℝⁿ, ℝᵏ)`. -/
def frame (h : n + m = k) (p : (O k) × OnePoint (Fin m → ℝ)) :
    OrthogonalEmbeddingSpace (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin k)) :=
  (structurePt h p.2).comp (matrixPt p.1)

theorem continuous_frame (h : n + m = k) : Continuous (frame (n := n) h) :=
  (continuous_comp' _ _ _).comp (((continuous_structurePt h).comp continuous_snd).prodMk
    ((continuous_matrixPt k).comp continuous_fst))

theorem blockVec_inl (h : n + m = k) (x : Fin n → ℝ) (y : Fin m → ℝ) (i : Fin n) :
    blockVec h x y (finSumFinEquiv.trans (finCongr h) (Sum.inl i)) = x i := by
  subst h
  simp [blockVec]

theorem blockVec_inr (h : n + m = k) (x : Fin n → ℝ) (y : Fin m → ℝ) (i : Fin m) :
    blockVec h x y (finSumFinEquiv.trans (finCongr h) (Sum.inr i)) = y i := by
  subst h
  simp [blockVec]

theorem inclCLM_single (h : n + m = k) (i : Fin n) :
    inclCLM h (EuclideanSpace.single i 1) =
      EuclideanSpace.single (finSumFinEquiv.trans (finCongr h) (Sum.inl i)) 1 := by
  refine PiLp.ext fun j => ?_
  obtain ⟨j, rfl⟩ := (finSumFinEquiv.trans (finCongr h)).surjective j
  rw [inclCLM_apply, PiLp.toLp_apply]
  rcases j with j | j
  · rw [blockVec_inl]
    simp
  · rw [blockVec_inr]
    simp [Fin.ext_iff]
    omega

/-- Every isometric embedding extends to an orthogonal matrix, so every point of `O(ℝⁿ, ℝⁿ⁺ᵐ)`
is `C (ι, (0, v))`. -/
theorem surjective_frame (h : n + m = k) : Function.Surjective (frame (n := n) h) := by
  intro z
  induction z using OnePoint.rec with
  | infty => exact ⟨(1, ∞), rfl⟩
  | coe p =>
    set e := finSumFinEquiv.trans (finCongr h) with he
    let φ : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k) :=
      ⟨p.1.1.toLinearMap, p.2.1⟩
    let x : Fin k → EuclideanSpace ℝ (Fin k) := fun j =>
      Sum.elim (fun i => φ (EuclideanSpace.single i 1)) (fun _ => 0) (e.symm j)
    have hx : Orthonormal ℝ ((Set.range (e ∘ Sum.inl)).domRestrict x) := by
      have ho := ((EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.comp_linearIsometry φ).comp
        (fun j : Set.range (e ∘ Sum.inl) => Classical.choose j.2) fun a b hab => by
          refine Subtype.ext ?_
          rw [← Classical.choose_spec a.2, ← Classical.choose_spec b.2]
          exact congrArg (e ∘ Sum.inl) hab
      convert ho using 1
      funext j
      have hj := Classical.choose_spec j.2
      change x j = φ (EuclideanSpace.basisFun (Fin n) ℝ (Classical.choose j.2))
      rw [EuclideanSpace.basisFun_apply]
      have : e.symm (j : Fin k) = Sum.inl (Classical.choose j.2) := by
        rw [Equiv.symm_apply_eq]
        exact hj.symm
      simp [x, this]
    obtain ⟨b, hb⟩ := hx.exists_orthonormalBasis_extension_of_card_eq (by simp)
    let C : O k := (orthogonalIsometry k).symm b.repr.symm
    have hC : orthogonalIsometry k C = b.repr.symm := MulEquiv.apply_symm_apply _ _
    have hι : ∀ a, orthogonalIsometry k C (inclCLM h a) = φ a := by
      have : (orthogonalIsometry k C).toLinearEquiv.toLinearMap ∘ₗ (inclCLM h).toLinearMap =
          φ.toLinearMap := by
        refine (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext fun i => ?_
        rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, LinearMap.comp_apply]
        change orthogonalIsometry k C (inclCLM h (EuclideanSpace.single i 1)) = φ _
        rw [inclCLM_single, ← he, hC, b.repr_symm_single, hb (e (Sum.inl i)) ⟨i, rfl⟩]
        simp [x]
      exact fun a => LinearMap.congr_fun this a
    let w : EuclideanSpace ℝ (Fin k) := (orthogonalIsometry k C).symm p.1.2
    let v : Fin m → ℝ := fun i => WithLp.ofLp w (e (Sum.inr i))
    have hw : w = WithLp.toLp 2 (blockVec h 0 v) := by
      refine PiLp.ext fun j => ?_
      obtain ⟨j, rfl⟩ := e.surjective j
      rcases j with j | j
      · simp only [he, blockVec_inl]
        have h0 : inner ℝ (inclCLM h (EuclideanSpace.single j 1)) w = 0 := by
          rw [← (orthogonalIsometry k C).inner_map_map]
          simp only [w, LinearIsometryEquiv.apply_symm_apply, hι]
          exact p.2.2 _
        rw [inclCLM_single, EuclideanSpace.inner_single_left] at h0
        simpa using h0
      · simp only [he, blockVec_inr, v]
    refine ⟨(C, (v : OnePoint (Fin m → ℝ))), congrArg OnePoint.some (Subtype.ext (Prod.ext
      (ContinuousLinearMap.ext hι) ?_))⟩
    change orthogonalIsometry k C (WithLp.toLp 2 (blockVec h 0 v)) + 0 = p.1.2
    rw [add_zero, ← hw, LinearIsometryEquiv.apply_symm_apply]

/-- `frame` is a quotient map: its source is compact and its target is Hausdorff. -/
theorem isQuotientMap_frame (h : n + m = k) : IsQuotientMap (frame (n := n) h) := by
  have := compactSpace_orthogonalGroup k
  have : LocallyCompactSpace (OrthogonalComplementBundle (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin k))) := (isClosed_bundle _ _).locallyCompactSpace
  exact (continuous_frame h).isClosedMap.isQuotientMap (continuous_frame h) (surjective_frame h)

theorem exists_block (h : n + m = k) (D : O k)
    (hD : ∀ x, orthogonalIsometry k D (inclCLM h x) = inclCLM (n := n) h x) :
    ∃ B : (O m), (D : Matrix (Fin k) (Fin k) ℝ) = Matrix.reindex (finSumFinEquiv.trans (finCongr h))
      (finSumFinEquiv.trans (finCongr h)) (Matrix.fromBlocks (1 : (O n)).1 0 0 B.1) := by
  let e := finSumFinEquiv.trans (finCongr h)
  have hcol : ∀ a i, D.1 a (e (Sum.inl i)) = if a = e (Sum.inl i) then 1 else 0 := fun a i => by
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin k) => WithLp.ofLp z a) (hD (EuclideanSpace.single i 1))
    simpa [inclCLM_single, orthogonalIsometry_apply, e, Pi.single_apply] using h1
  let M := D.1.submatrix e e
  have hM : Mᵀ * M = 1 := by
    simp only [M, Matrix.transpose_submatrix]
    rw [Matrix.submatrix_mul_equiv, (Matrix.mem_orthogonalGroup_iff' _ _).1 D.2,
      Matrix.submatrix_one_equiv]
  have h11 : M.toBlocks₁₁ = 1 := by
    ext a i
    simp [M, Matrix.toBlocks₁₁, hcol, Matrix.one_apply]
  have h21 : M.toBlocks₂₁ = 0 := by
    ext a i
    simp [M, Matrix.toBlocks₂₁, hcol]
  rw [← Matrix.fromBlocks_toBlocks M, h11, h21, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_inj] at hM
  obtain ⟨-, h12, -, h22⟩ := hM
  simp only [Matrix.transpose_one, Matrix.transpose_zero, Matrix.one_mul, Matrix.zero_mul,
    add_zero] at h12 h22
  rw [h12, Matrix.transpose_zero, Matrix.zero_mul, zero_add] at h22
  refine ⟨⟨M.toBlocks₂₂, (Matrix.mem_orthogonalGroup_iff' _ _).2 h22⟩, ?_⟩
  have hb := Matrix.fromBlocks_toBlocks M
  rw [h11, h12, h21] at hb
  simp only [OneMemClass.coe_one]
  rw [hb]
  change _ = (D.1.submatrix e e).submatrix e.symm e.symm
  rw [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id]

theorem frame_fibre (h : n + m = k) (p q : (O k) × OnePoint (Fin m → ℝ))
    (hpq : frame (n := n) h p = frame h q) :
    (p.2 = ∞ ∧ q.2 = ∞) ∨ ∃ (D : O k) (B : (O m)),
      p.1 = q.1 * D ∧ q.2 = OnePoint.map (B : Matrix (Fin m) (Fin m) ℝ).mulVec p.2 ∧
      (D : Matrix (Fin k) (Fin k) ℝ) = Matrix.reindex (finSumFinEquiv.trans (finCongr h))
        (finSumFinEquiv.trans (finCongr h)) (Matrix.fromBlocks (1 : (O n)).1 0 0 B.1) := by
  obtain ⟨C, v⟩ := p
  obtain ⟨C', v'⟩ := q
  induction v using OnePoint.rec with
  | infty =>
    induction v' using OnePoint.rec with
    | infty => exact Or.inl ⟨rfl, rfl⟩
    | coe b => exact absurd hpq.symm (OnePoint.coe_ne_infty _)
  | coe a =>
    induction v' using OnePoint.rec with
    | infty => exact absurd hpq (OnePoint.coe_ne_infty _)
    | coe b =>
      right
      have hp := congrArg Subtype.val (OnePoint.coe_injective hpq)
      have hl : ∀ x, orthogonalIsometry k C (inclCLM h x) =
          orthogonalIsometry k C' (inclCLM (n := n) h x) :=
        fun x => congrArg (fun z => z.1 x) hp
      have hv : orthogonalIsometry k C (WithLp.toLp 2 (blockVec (n := n) h 0 a)) + 0 =
          orthogonalIsometry k C' (WithLp.toLp 2 (blockVec (n := n) h 0 b)) + 0 :=
        congrArg Prod.snd hp
      let D : O k := C'⁻¹ * C
      have hD : ∀ z, orthogonalIsometry k D z =
          (orthogonalIsometry k C').symm (orthogonalIsometry k C z) := fun z => by
        simp only [D, map_mul, map_inv]
        rfl
      obtain ⟨B, hB⟩ := exists_block (n := n) h D fun x => by
        rw [hD, hl, LinearIsometryEquiv.symm_apply_apply]
      refine ⟨D, B, (mul_inv_cancel_left C' C).symm, congrArg OnePoint.some ?_, hB⟩
      have h2 := hD (WithLp.toLp 2 (blockVec (n := n) h 0 a))
      simp only [add_zero] at hv
      rw [hv, LinearIsometryEquiv.symm_apply_apply, orthogonalIsometry_apply, WithLp.ofLp_toLp,
        mulVec_blockVec h _ _ _ hB] at h2
      funext i
      have h3 := congrArg (fun z : EuclideanSpace ℝ (Fin k) =>
        WithLp.ofLp z (finSumFinEquiv.trans (finCongr h) (Sum.inr i))) h2
      simp only [blockVec_inr] at h3
      exact h3.symm

/-- The generator `[Id] ∈ F_{G,V}(ℝⁿ)`. -/
def generator {G : Type} [Group G] [TopologicalSpace G] (ρ : G →ₜ* (O n)) :
    (semifreeSpectrum ρ).X n :=
  Quot.mk _ (OrthogonalEmbeddingSpace.id _)

theorem blockDiag_mem (h : n + m = k) (A : (O n)) (B : (O m)) :
    Matrix.reindex (finSumFinEquiv.trans (finCongr h)) (finSumFinEquiv.trans (finCongr h))
      (Matrix.fromBlocks A.1 0 0 B.1) ∈ Matrix.orthogonalGroup (Fin k) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff', Matrix.reindex_apply, Matrix.transpose_submatrix,
    Matrix.submatrix_mul_equiv, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  simp only [(Matrix.mem_orthogonalGroup_iff' _ _).1 A.2,
    (Matrix.mem_orthogonalGroup_iff' _ _).1 B.2, Matrix.transpose_zero, Matrix.zero_mul,
    Matrix.mul_zero, add_zero, zero_add]
  rw [Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]

variable {G : Type} [Group G] [TopologicalSpace G] (ρ : G →ₜ* (O n))

/-- Every point of level `n + m` is `C · σ([Id], v)`. -/
theorem exists_act_σ_generator (h : n + m = k) (x : (semifreeSpectrum ρ).X k) :
    ∃ (C : (O k)) (v : OnePoint (Fin m → ℝ)),
      (semifreeSpectrum ρ).act k C ((semifreeSpectrum ρ).σ n m k h (generator ρ) v) = x := by
  obtain ⟨y⟩ := x
  obtain ⟨⟨C, v⟩, hy⟩ := surjective_frame h y
  refine ⟨C, v, congrArg (Quot.mk _) ?_⟩
  rw [← hy]
  exact congrArg (fun z => OrthogonalEmbeddingSpace.comp z (matrixPt C)) (id_comp' _)

/-- Below the dimension of the representation every level is the base point. -/
theorem level_eq_base (hk : k < n) (x : (semifreeSpectrum ρ).X k) :
    x = (semifreeSpectrum ρ).base k := by
  obtain ⟨y⟩ := x
  induction y using OnePoint.rec with
  | infty => rfl
  | coe p =>
    have := LinearMap.finrank_le_finrank_of_injective (injective_of_mem p)
    simp at this
    omega

/-- `G` fixes the generator. -/
theorem act_generator (g : G) :
    (semifreeSpectrum ρ).act n (ρ g) (generator ρ) = generator ρ := by
  refine (Quot.sound ⟨g, ?_⟩).symm
  change (OrthogonalEmbeddingSpace.id _).comp (matrixPt (ρ g)) = _
  rw [id_comp']
  refine congrArg OnePoint.some (Subtype.ext (Prod.ext (ContinuousLinearMap.ext fun _ => ?_) ?_))
  · rfl
  · rfl

/-- A morphism out of `F_{G,V}` is determined by the image of the generator. -/
theorem hom_ext {E : OrthogonalSpectrum.{0}} (f f' : semifreeSpectrum ρ ⟶ E)
    (hf : f.f n (generator ρ) = f'.f n (generator ρ)) : f = f' := by
  obtain ⟨f, _, _, _, _⟩ := f
  obtain ⟨f', _, _, _, _⟩ := f'
  congr 1
  funext k x
  rcases Nat.lt_or_ge k n with hk | hk
  · simp_all [level_eq_base ρ hk x]
  · obtain ⟨C, v, rfl⟩ := exists_act_σ_generator ρ (Nat.add_sub_cancel' hk) x
    simp_all

/-- `F_{G,V}` corepresents the fixed points of evaluation at `V`: every point of `E(ℝⁿ)` that
`G` fixes is the image of the generator under exactly one morphism to `E`. -/
theorem existsUnique_hom (E : OrthogonalSpectrum.{0}) (a : E.X n)
    (ha : ∀ g, E.act n (ρ g) a = a) :
    ∃! f : semifreeSpectrum ρ ⟶ E, f.f n (generator ρ) = a := by
  classical
  have hex : ∀ (m k : ℕ) (h : n + m = k), ∃ F : C((semifreeSpectrum ρ).X k, E.X k),
      ∀ C v, F (Quot.mk _ (frame h (C, v))) = E.act k C (E.σ n m k h a v) := by
    intro m k h
    let F₀ : C((O k) × OnePoint (Fin m → ℝ), E.X k) :=
      ⟨fun p => E.act k p.1 (E.σ n m k h a p.2), (E.continuous_act k).comp
        (continuous_fst.prodMk ((E.continuous_σ n m k h).comp
          (continuous_const.prodMk continuous_snd)))⟩
    have hF₀ : Function.FactorsThrough F₀ (⟨frame h, continuous_frame h⟩ :
        C(_, OrthogonalEmbeddingSpace (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin k)))) := by
      rintro ⟨C, v⟩ ⟨C', v'⟩ hp
      change E.act k C (E.σ n m k h a v) = E.act k C' (E.σ n m k h a v')
      rcases frame_fibre h _ _ hp with ⟨h1, h2⟩ | ⟨D, B, h1, h2, h3⟩
      · simp only at h1 h2
        rw [h1, h2, E.σ_infty, E.act_base, E.act_base]
      · simp only at h1 h2
        rw [h1, h2, E.act_mul, ← E.σ_equivariant n m k h 1 B D h3, E.act_one]
    let F₁ := IsQuotientMap.lift (f := ⟨frame h, continuous_frame h⟩) (isQuotientMap_frame h) F₀ hF₀
    have hF₁ : ∀ C v, F₁ (frame h (C, v)) = E.act k C (E.σ n m k h a v) := fun C v =>
      ContinuousMap.congr_fun (IsQuotientMap.lift_comp (f := ⟨frame h, continuous_frame h⟩)
        (isQuotientMap_frame h) F₀ hF₀) (C, v)
    have hinv : ∀ x y, orbitRel (EuclideanSpace ℝ (Fin k)) (isometryForm ρ.toMonoidHom) x y →
        F₁ x = F₁ y := by
      rintro x _ ⟨g, rfl⟩
      obtain ⟨⟨C, v⟩, rfl⟩ := surjective_frame h x
      let D : O k := ⟨_, blockDiag_mem h (ρ g) 1⟩
      have h1 := matrixPt_comp_structurePt h (ρ g) 1 D rfl v
      have h2 := E.σ_equivariant n m k h (ρ g) 1 D rfl a v
      have hv : OnePoint.map ((1 : (O m)) : Matrix (Fin m) (Fin m) ℝ).mulVec v = v := by
        induction v using OnePoint.rec <;> simp
      rw [hv] at h1 h2
      rw [ha] at h2
      have h3 : precomp (isometryForm ρ.toMonoidHom g) (frame h (C, v)) =
          frame h (C * D, v) := by
        rw [frame, frame, ← precomp_comp]
        have h4 : precomp (isometryForm ρ.toMonoidHom g) (structurePt h v) =
            (matrixPt (ρ g)).comp (structurePt h v) :=
          (isometry_comp (V := euclid n) (W := euclid k) (isometryForm ρ.toMonoidHom g) _).symm
        have h5 : matrixPt (C * D) = (matrixPt D).comp (matrixPt C) :=
          rhoPt_mul (V := euclid k) (orthogonalIsometry k).toMonoidHom C D
        rw [h4, h1, h5, comp_assoc']
      rw [h3, hF₁, hF₁, E.act_mul, ← h2]
    exact ⟨⟨Quot.lift F₁ hinv, continuous_quot_lift _ F₁.continuous⟩, hF₁⟩
  choose F hF using hex
  let f : ∀ k, (semifreeSpectrum ρ).X k → E.X k := fun k =>
    if hk : n ≤ k then F (k - n) k (Nat.add_sub_cancel' hk) else fun _ => E.base k
  have hf : ∀ k m (h : n + m = k) (C : (O k)) v,
      f k ((semifreeSpectrum ρ).act k C ((semifreeSpectrum ρ).σ n m k h (generator ρ) v)) =
        E.act k C (E.σ n m k h a v) := by
    intro k m h C v
    obtain rfl : m = k - n := by omega
    simp only [f, dif_pos (show n ≤ k by omega)]
    refine Eq.trans (congrArg _ (congrArg (Quot.mk _) ?_)) (hF (k - n) k _ C v)
    exact congrArg (fun z => OrthogonalEmbeddingSpace.comp z (matrixPt C)) (id_comp' _)
  have hbase : ∀ k, f k ((semifreeSpectrum ρ).base k) = E.base k := by
    intro k
    rcases Nat.lt_or_ge k n with hk | hk
    · simp [f, Nat.not_le.2 hk]
    · have h := hf k (k - n) (by omega) 1 ∞
      rwa [(semifreeSpectrum ρ).σ_infty, (semifreeSpectrum ρ).act_base, E.σ_infty,
        E.act_base] at h
  refine ⟨⟨f, ?_, hbase, ?_, ?_⟩, ?_, fun f' hf' => hom_ext ρ _ _ ?_⟩
  · intro k
    by_cases hk : n ≤ k
    · simp only [f, dif_pos hk]
      exact (F _ _ _).continuous
    · simp only [f, dif_neg hk]
      exact continuous_const
  · intro k A x
    rcases Nat.lt_or_ge k n with hk | hk
    · rw [level_eq_base ρ hk x, (semifreeSpectrum ρ).act_base, hbase, E.act_base]
    · obtain ⟨C, v, rfl⟩ := exists_act_σ_generator ρ (Nat.add_sub_cancel' hk) x
      rw [← (semifreeSpectrum ρ).act_mul, hf, hf, E.act_mul]
  · intro k p l hl x b
    induction b using OnePoint.rec with
    | infty => rw [(semifreeSpectrum ρ).σ_infty, E.σ_infty, hbase]
    | coe b =>
    rcases Nat.lt_or_ge k n with hk | hk
    · rw [level_eq_base ρ hk x, (semifreeSpectrum ρ).σ_base, hbase, hbase, E.σ_base]
    · obtain ⟨C, v, rfl⟩ := exists_act_σ_generator ρ (Nat.add_sub_cancel' hk) x
      induction v using OnePoint.rec with
      | infty =>
        rw [(semifreeSpectrum ρ).σ_infty, (semifreeSpectrum ρ).act_base,
          (semifreeSpectrum ρ).σ_base, hbase, hbase, E.σ_base]
      | coe v =>
        let D : (O l) := ⟨_, blockDiag_mem hl C 1⟩
        have hb : OnePoint.map ((1 : (O p)) : Matrix (Fin p) (Fin p) ℝ).mulVec
            (b : OnePoint (Fin p → ℝ)) = b := by simp
        have h1 := (semifreeSpectrum ρ).σ_equivariant k p l hl C 1 D rfl
          ((semifreeSpectrum ρ).σ n (k - n) k (Nat.add_sub_cancel' hk) (generator ρ) v) b
        have h2 := E.σ_equivariant k p l hl C 1 D rfl
          (E.σ n (k - n) k (Nat.add_sub_cancel' hk) a v) b
        rw [hb] at h1 h2
        rw [hf, h1, h2, (semifreeSpectrum ρ).σ_assoc, hf, E.σ_assoc]
  · change f n (generator ρ) = a
    have h := hf n 0 rfl 1 ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))
    rwa [(semifreeSpectrum ρ).σ_zero, (semifreeSpectrum ρ).act_one, E.σ_zero, E.act_one] at h
  · rw [hf']
    change a = f n (generator ρ)
    have h := hf n 0 rfl 1 ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))
    rw [(semifreeSpectrum ρ).σ_zero, (semifreeSpectrum ρ).act_one, E.σ_zero, E.act_one] at h
    exact h.symm

omit [TopologicalSpace G] in
theorem eq_precomp_of_mk_eq {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (σ' : G →* (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)))
    {x y : OrthogonalEmbeddingSpace (EuclideanSpace ℝ (Fin n)) W}
    (h : Quot.mk (orbitRel W σ') x = Quot.mk (orbitRel W σ') y) :
    ∃ g, y = precomp (σ' g) x := by
  have hone : ∀ z, precomp (σ' 1) z = (z : OrthogonalEmbeddingSpace _ W) := fun z => by
    induction z using OnePoint.rec with
    | infty => rfl
    | coe p =>
      rw [map_one]
      exact congrArg OnePoint.some (Subtype.ext (Prod.ext (ContinuousLinearMap.ext fun _ => rfl) rfl))
  have hmul : ∀ g g' z, precomp (σ' g') (precomp (σ' g) z) =
      (precomp (σ' (g * g')) z : OrthogonalEmbeddingSpace _ W) := fun g g' z => by
    induction z using OnePoint.rec with
    | infty => rfl
    | coe p =>
      rw [map_mul]
      exact congrArg OnePoint.some (Subtype.ext (Prod.ext (ContinuousLinearMap.ext fun _ => rfl) rfl))
  have heq : Equivalence (orbitRel W σ') := by
    refine ⟨fun z => ⟨1, (hone z).symm⟩, ?_, ?_⟩
    · rintro a _ ⟨g, rfl⟩
      exact ⟨g⁻¹, by rw [hmul, mul_inv_cancel, hone]⟩
    · rintro a _ _ ⟨g, rfl⟩ ⟨g', rfl⟩
      exact ⟨g * g', hmul g g' a⟩
  exact heq.eqvGen_iff.1 (Quot.eqvGen_exact h)

/-- Exactly the image of `G` fixes the generator: for the trivial group the level `n` carries
`O(n)` freely on it, for `G = (O n)` trivially. -/
theorem act_generator_eq_iff (A : (O n)) :
    (semifreeSpectrum ρ).act n A (generator ρ) = generator ρ ↔ ∃ g, ρ g = A := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := eq_precomp_of_mk_eq (isometryForm ρ.toMonoidHom) h.symm
    replace hg : matrixPt A = precomp (isometryForm ρ.toMonoidHom g)
        (OrthogonalEmbeddingSpace.id (EuclideanSpace ℝ (Fin n))) := (id_comp' _).symm.trans hg
    refine ⟨g, (orthogonalIsometry n).injective (LinearIsometryEquiv.ext fun x => ?_)⟩
    exact (congrArg (fun z => z x) (congrArg Prod.fst
      (congrArg Subtype.val (OnePoint.coe_injective hg)))).symm
  · rintro ⟨g, rfl⟩
    exact act_generator ρ g

/-- Some point of level `n`, not the base point, has exactly the image of `G` as its stabiliser:
`F_{G,V}(V)` contains the orbit space `O(V)/G`. -/
theorem exists_stabilizer_eq_range :
    ∃ x : (semifreeSpectrum ρ).X n, x ≠ (semifreeSpectrum ρ).base n ∧
      ∀ A, (semifreeSpectrum ρ).act n A x = x ↔ ∃ g, ρ g = A := by
  refine ⟨generator ρ, fun h => ?_, act_generator_eq_iff ρ⟩
  obtain ⟨g, hg⟩ := eq_precomp_of_mk_eq (isometryForm ρ.toMonoidHom) h
  exact OnePoint.infty_ne_coe _ hg

/-- `v ↦ σ([Id], v)` is injective: the sphere `Sᵐ` embeds into level `n + m`. -/
theorem injective_σ_generator (h : n + m = k) :
    Function.Injective ((semifreeSpectrum ρ).σ n m k h (generator ρ)) := by
  intro v v' hv
  obtain ⟨g, hg⟩ := eq_precomp_of_mk_eq (isometryForm ρ.toMonoidHom) hv
  replace hg : structurePt (n := n) h v' = precomp (isometryForm ρ.toMonoidHom g)
      (structurePt h v) :=
    (id_comp' _).symm.trans (hg.trans (congrArg _ (id_comp' _)))
  induction v using OnePoint.rec with
  | infty =>
    induction v' using OnePoint.rec with
    | infty => rfl
    | coe b => exact absurd hg (OnePoint.coe_ne_infty _)
  | coe a =>
    induction v' using OnePoint.rec with
    | infty => exact absurd hg.symm (OnePoint.coe_ne_infty _)
    | coe b =>
      refine congrArg OnePoint.some (funext fun i => ?_)
      have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin k) =>
        WithLp.ofLp z (finSumFinEquiv.trans (finCongr h) (Sum.inr i)))
          (congrArg Prod.snd (congrArg Subtype.val (OnePoint.coe_injective hg)))
      change blockVec h 0 b _ = blockVec h 0 a _ at h2
      simp only [blockVec_inr] at h2
      exact h2.symm

/-- The level `k` is the Thom space of the complement bundle over `L(ℝⁿ, ℝᵏ)/G`. -/
theorem nonempty_homeomorph_thom (k : ℕ) :
    Nonempty ((semifreeSpectrum ρ).X k ≃ₜ
      ComplementOrbitThom (EuclideanSpace ℝ (Fin k)) (isometryForm ρ.toMonoidHom)) :=
  ⟨semifreeLevelThomHomeomorph _ _⟩

/-- `F_{(O m),ν_m}(ℝ^{m+n})` is the Thom space over the Grassmannian `Gr_m(ℝ^{m+n})` of the
complement of the tautological bundle. -/
theorem nonempty_homeomorph_grassmann (m n : ℕ) :
    Nonempty ((semifreeSpectrum (ContinuousMonoidHom.id (O m))).X (m + n) ≃ₜ
      GrassmannComplementThom (EuclideanSpace ℝ (Fin (m + n))) m) := by
  have hrel : orbitRel (EuclideanSpace ℝ (Fin (m + n)))
      (isometryForm (ContinuousMonoidHom.id (O m)).toMonoidHom) =
        orbitRel (EuclideanSpace ℝ (Fin (m + n)))
          (MonoidHom.id (EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))) := by
    funext x y
    exact propext ((orthogonalIsometry m).surjective.exists
      (p := fun g => y = precomp g x)).symm
  have h : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m := finrank_euclideanSpace_fin
  have e := toGrassmannComplementHomeomorph (V := EuclideanSpace ℝ (Fin m))
    (W := EuclideanSpace ℝ (Fin (m + n)))
  rw [h] at e
  refine ⟨Homeomorph.trans ?_ e⟩
  exact
    { toFun := Quot.map id fun _ _ hxy => hrel ▸ hxy
      invFun := Quot.map id fun _ _ hxy => hrel.symm ▸ hxy
      left_inv := fun x => by obtain ⟨x⟩ := x; rfl
      right_inv := fun x => by obtain ⟨x⟩ := x; rfl
      continuous_toFun := continuous_quot_lift _ continuous_quot_mk
      continuous_invFun := continuous_quot_lift _ continuous_quot_mk }

/-- `SO(m)`, the orthogonal matrices of positive determinant. -/
def SO (m : ℕ) : Subgroup (O m) :=
  (specialOrthogonal (EuclideanSpace ℝ (Fin m))).comap (orthogonalIsometry m).toMonoidHom

/-- The tautological representation of `SO(m)` on `ℝᵐ`. -/
def tautologicalSO (m : ℕ) : SO m →ₜ* O m :=
  { (SO m).subtype with continuous_toFun := continuous_subtype_val }

/-- `F_{SO(m),ν_m}(ℝ^{m+n})` has the points of the Thom space over the oriented Grassmannian of
`m`-planes in `ℝ^{m+n}` of the complement of the tautological bundle. -/
theorem nonempty_equiv_orientedGrassmann (m n : ℕ) :
    Nonempty ((semifreeSpectrum (tautologicalSO m)).X (m + n) ≃
      OnePoint (OrientedGrassmannComplement (EuclideanSpace ℝ (Fin (m + n))) m)) := by
  have hrel : orbitRel (EuclideanSpace ℝ (Fin (m + n)))
      (isometryForm (tautologicalSO m).toMonoidHom) =
        orbitRel (EuclideanSpace ℝ (Fin (m + n)))
          (specialOrthogonal (EuclideanSpace ℝ (Fin m))).subtype := by
    funext x y
    refine propext ⟨fun ⟨g, hg⟩ => ⟨⟨orthogonalIsometry m g.1, g.2⟩, hg⟩, fun ⟨g, hg⟩ => ?_⟩
    obtain ⟨A, hA⟩ := (orthogonalIsometry m).surjective g.1
    exact ⟨⟨A, show orthogonalIsometry m A ∈ specialOrthogonal _ from hA ▸ g.2⟩,
      hg.trans (congrArg (fun e => precomp e x) hA.symm)⟩
  exact ⟨(Quot.congrRight fun x y => by rw [hrel]).trans
    (Equiv.ofBijective _ (toOrientedGrassmannComplement_bijective
      (EuclideanSpace.basisFun (Fin m) ℝ)))⟩

/-- The representation `(ℝⁿ, ρ)` as an inner product space with an action of `G`. -/
def coordRep : GInnerProductSpace.{0, 0} G where
  carrier := EuclideanSpace ℝ (Fin n)
  act := isometryForm ρ.toMonoidHom
  continuous_act x :=
    (PiLp.continuous_toLp 2 _).comp ((continuous_subtype_val.comp ρ.continuous).matrix_mulVec
      continuous_const)

/-- The based space `S⁰` with the trivial action. -/
def zeroSphere (G : Type) [Group G] [TopologicalSpace G] : ContAction.Based G :=
  ContAction.addBasepoint.obj (ContAction.trivial G (TopCat.of PUnit))

/-- The two models `(ℝ⁰)⁺` and `{0, *}` of `S⁰` agree. -/
theorem nonempty_iso_zeroSphere :
    Nonempty ((basedAction G).obj (zeroSphere G) ≅
      OrthogonalSpectrum.repSphere.{0} (1 : G →* Matrix.orthogonalGroup (Fin 0) ℝ)) := by
  let A := ((basedAction G).obj (zeroSphere G)).right
  let B := (OrthogonalSpectrum.repSphere.{0} (1 : G →* Matrix.orthogonalGroup (Fin 0) ℝ)).right
  have hA : DiscreteTopology A.V := inferInstanceAs (DiscreteTopology (PUnit ⊕ PUnit))
  have hB : DiscreteTopology B.V := inferInstanceAs (DiscreteTopology (ULift (OnePoint (Fin 0 → ℝ))))
  let f : A.V ≅ B.V := TopCat.isoOfHomeo
    { toFun := fun a => Sum.elim (fun _ => ULift.up ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ)))
          (fun _ => ULift.up ∞) a
      invFun := fun b => Option.elim b.down (Sum.inr PUnit.unit) fun _ => Sum.inl PUnit.unit
      left_inv := fun a => by rcases a with _ | _ <;> rfl
      right_inv := fun b => by
        obtain ⟨b⟩ := b
        induction b using OnePoint.rec with
        | infty => rfl
        | coe v => exact congrArg (fun w => ULift.up (OnePoint.some w)) (Subsingleton.elim _ v)
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  exact ⟨Under.isoMk (Action.mkIso f fun g => TopCat.ext fun a => by
    change f.hom _ = (B.ρ g).hom (f.hom a)
    rw [repSphere_zero_act]
    rcases a with _ | _ <;> rfl) (Action.Hom.ext (TopCat.ext fun _ => rfl))⟩

/-- `F_{G,V}` is the semifree spectrum of the based space `S⁰`, read at the spaces `ℝᵏ`. -/
theorem nonempty_iso_semifree :
    Nonempty (toOrthogonalSpectrum.obj ((semifree (coordRep ρ)).obj (zeroSphere G)) ≅
      semifreeSpectrum ρ) :=
  ⟨toOrthogonalSpectrum.mapIso
    ((semifreeSmashFunctor (V := euclid n) (isometryForm ρ.toMonoidHom)).mapIso
        nonempty_iso_zeroSphere.some ≪≫
      semifreeSmashSphereZeroIso (V := euclid n) (isometryForm ρ.toMonoidHom))⟩

end OrthogonalSpectrum.SemifreeSpectrumSanity

end
