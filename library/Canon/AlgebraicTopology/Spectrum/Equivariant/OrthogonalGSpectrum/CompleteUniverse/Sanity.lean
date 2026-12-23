import Canon.AlgebraicTopology.Spectrum.Equivariant.OrthogonalGSpectrum.CompleteUniverse
import Mathlib.Analysis.InnerProductSpace.l2Space

universe u

namespace OrthogonalGSpectrum.CompleteUniverseSanity

open scoped Matrix

/-- `O(n)` acting on `EuclideanSpace ℝ (Fin n)` by linear isometries, `A ↦ (x ↦ A x)`. -/
noncomputable def matrixIsometry (n : ℕ) :
    Matrix.orthogonalGroup (Fin n) ℝ →*
      (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :=
  { toFun := fun A => Unitary.linearIsometryEquiv
      ⟨Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A, Unitary.map_mem _ A.2⟩
    map_one' := by
      rw [show (⟨Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)
          ((1 : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ),
          Unitary.map_mem _ (1 : Matrix.orthogonalGroup (Fin n) ℝ).2⟩ :
          unitary (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) = 1 from
        Subtype.ext (map_one _)]
      exact map_one _
    map_mul' := fun A B => by
      rw [← map_mul]
      congr 1
      exact Subtype.ext (map_mul _ _ _) }

theorem matrixIsometry_apply (n : ℕ) (A : Matrix.orthogonalGroup (Fin n) ℝ) (y : Fin n → ℝ) :
    matrixIsometry n A (WithLp.toLp 2 y) =
      WithLp.toLp 2 ((A : Matrix (Fin n) (Fin n) ℝ) *ᵥ y) :=
  rfl

/-- `ℝ^∞ ⊂ ℓ²(ℕ)`, the span of the standard basis vectors. -/
noncomputable abbrev realInfty : Submodule ℝ (lp (fun _ : ℕ => ℝ) 2) :=
  Submodule.span ℝ (Set.range fun n : ℕ => lp.single 2 n (1 : ℝ))

/-- The standard basis vectors `eₙ` of `ℓ²(ℕ)` are orthonormal. -/
theorem orthonormal_single : Orthonormal ℝ fun n : ℕ => lp.single 2 n (1 : ℝ) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [lp.inner_single_left, lp.single_apply]
  by_cases h : i = j
  · subst h
    simp only [Pi.single_eq_same, inner_self_eq_norm_sq_to_K, norm_one, RCLike.ofReal_real_eq_id,
      id_eq, one_pow, ↓reduceIte]
  · simp only [ne_eq, h, not_false_eq_true, Pi.single_eq_of_ne, RCLike.inner_apply, conj_trivial,
      mul_one, ↓reduceIte]

/-- `ℝ^∞` has countably infinite dimension. -/
theorem isUniverse_realInfty : CoordinateFree.IsUniverse realInfty :=
  ⟨(rank_span orthonormal_single.linearIndependent).trans
    ((Cardinal.mk_range_eq _ orthonormal_single.linearIndependent.injective).trans
      Cardinal.mk_nat)⟩

/-- In a universe, every finite-dimensional inner-product space embeds isometrically
orthogonally to any finite-dimensional subspace. -/
theorem exists_isometry_orthogonal {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [CoordinateFree.IsUniverse U] (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (W : Submodule ℝ U) [FiniteDimensional ℝ W] :
    ∃ f : V →ₗᵢ[ℝ] U, ∀ v, f v ∈ Wᗮ := by
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  have hc : IsCompl W Wᗮ := Submodule.isCompl_orthogonal W
  have hr := Submodule.rank_sup_add_rank_inf_eq W Wᗮ
  rw [hc.sup_eq_top, hc.inf_eq_bot, rank_top, rank_bot, add_zero,
    CoordinateFree.IsUniverse.rank_eq_aleph0 (U := U)] at hr
  have hperp : (Module.finrank ℝ V : Cardinal) ≤ Module.rank ℝ Wᗮ := by
    by_contra h
    exact (Cardinal.add_lt_aleph0 (Module.rank_lt_aleph0 ℝ W)
      ((not_le.1 h).trans Cardinal.natCast_lt_aleph0)).ne hr.symm
  obtain ⟨s, hs, hli⟩ := le_rank_iff_exists_linearIndependent_finset.1 hperp
  have hS : Module.finrank ℝ (Submodule.span ℝ (s : Set Wᗮ)) = Module.finrank ℝ V := by
    rw [finrank_span_finset_eq_card hli, hs]
  let e : V ≃ₗᵢ[ℝ] Submodule.span ℝ (s : Set Wᗮ) := (stdOrthonormalBasis ℝ V).repr.trans
    ((stdOrthonormalBasis ℝ (Submodule.span ℝ (s : Set Wᗮ))).reindex (finCongr hS)).repr.symm
  exact ⟨Wᗮ.subtypeₗᵢ.comp ((Submodule.span ℝ (s : Set Wᗮ)).subtypeₗᵢ.comp e.toLinearIsometry),
    fun v => ((e v : Submodule.span ℝ (s : Set Wᗮ)) : Wᗮ).2⟩

/-- `ℝ^∞` with the trivial action of `G`, a `G`-universe. -/
noncomputable def trivialUniverse (G : Type) [Group G] [TopologicalSpace G] :
    CoordinateFree.GUniverse G realInfty :=
  { act := 1
    continuous_act := fun _ => continuous_const
    isUniverse := isUniverse_realInfty
    exists_invariant_le := fun W hW => ⟨W, hW, fun _ _ hv => hv, le_rfl⟩
    exists_fixed := ⟨⟨lp.single 2 0 1, Submodule.subset_span (Set.mem_range_self 0)⟩,
      fun h => orthonormal_single.ne_zero 0 (congrArg Subtype.val h), fun _ => rfl⟩
    exists_copy := fun V W hV hW _ =>
      let ⟨f, hf⟩ := @exists_isometry_orthogonal _ _ _ isUniverse_realInfty V _ _ hV W hW
      ⟨f, fun _ v v' h => show f v' = f v from congrArg f (Subtype.ext h), hf⟩ }

/-- The sign representation `ℤˣ →* O(1)`, `±1 ↦ (±1)`. -/
noncomputable def signMatrix : ℤˣ →* Matrix.orthogonalGroup (Fin 1) ℝ :=
  { toFun := fun g => if g = 1 then 1 else -1
    map_one' := if_pos rfl
    map_mul' := fun a b => by
      rcases Int.units_eq_one_or a with rfl | rfl <;>
        rcases Int.units_eq_one_or b with rfl | rfl <;>
        simp only [mul_one, one_mul, neg_mul_neg, if_true,
          show ((-1 : ℤˣ) = 1) ↔ False from by decide, if_false] }

/-- `π₀^G` at a complete universe, characterisation: every finite-dimensional continuous
orthogonal representation `ρ` of `G` is a framed subrepresentation of `U_G`, so every based
`G`-map `S^ρ → X(ρ)` has a class in `π₀^G(X)`. For an arbitrary universe this fails: the sign
representation of `C₂` has no frame in `ℝ` with the trivial action. -/
theorem exists_frame_of_isComplete :
    ∀ {G : Type} [Group G] [TopologicalSpace G] {U : Type} [NormedAddCommGroup U]
      [InnerProductSpace ℝ U] (𝒰 : CoordinateFree.GUniverse G U) (h𝒰 : 𝒰.IsComplete) {n : ℕ}
      (ρ : G →* Matrix.orthogonalGroup (Fin n) ℝ),
      (∀ y : Fin n → ℝ, Continuous fun g => (ρ g : Matrix (Fin n) (Fin n) ℝ) *ᵥ y) →
      ∃ (v : Fin n → U) (hv : Orthonormal ℝ v) (hρ : ∀ g (y : Fin n → ℝ),
        ∑ i, ((ρ g : Matrix (Fin n) (Fin n) ℝ) *ᵥ y) i • v i = 𝒰.act g (∑ i, y i • v i)),
        ∀ (X : OrthogonalGSpectrum.{u} G) (f : OrthogonalGSpectrum.GMap X ρ),
          ∃ x : OrthogonalGSpectrum.stableHomotopyGroupZeroComplete 𝒰 h𝒰 X,
            x = Quot.mk _ ⟨⟨n, v, hv, ρ, hρ⟩, f⟩ := by
  intro G _ _ U _ _ 𝒰 h𝒰 n ρ hρc
  obtain ⟨e, he⟩ := h𝒰 (EuclideanSpace ℝ (Fin n)) ((matrixIsometry n).comp ρ) fun y => by
    have : Continuous fun g => WithLp.toLp 2 ((ρ g : Matrix (Fin n) (Fin n) ℝ) *ᵥ y.ofLp) :=
      (PiLp.continuous_toLp 2 _).comp (hρc y.ofLp)
    simpa only [← matrixIsometry_apply, WithLp.toLp_ofLp, MonoidHom.comp_apply] using this
  have hy : ∀ y : Fin n → ℝ,
      WithLp.toLp 2 y = ∑ i, y i • EuclideanSpace.single (𝕜 := ℝ) i 1 := by
    intro y
    ext j
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
  have hsum : ∀ y : Fin n → ℝ, ∑ i, y i • e (EuclideanSpace.single i 1) = e (WithLp.toLp 2 y) := by
    intro y
    rw [hy y, map_sum]
    simp only [LinearIsometry.map_smul]
  refine ⟨fun i => e (EuclideanSpace.single i 1), ?_, fun g y => ?_, fun X f => ⟨_, rfl⟩⟩
  · have h := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.comp_linearIsometry e
    convert h using 1
    funext i
    simp only [Function.comp_apply, EuclideanSpace.basisFun_apply]
  · rw [hsum, hsum, ← matrixIsometry_apply, ← he]
    rfl

/-- Near miss (uncounted): `ℝ^∞` with the trivial action of `C₂ = ℤˣ` (discrete) has every axiom
of a `G`-universe but is not complete: the sign representation does not embed. -/
theorem not_isComplete_trivialUniverse :
    ¬ @CoordinateFree.GUniverse.IsComplete ℤˣ _ ⊥ _ _ _ (@trivialUniverse ℤˣ _ ⊥) := by
  let _ : TopologicalSpace ℤˣ := ⊥
  have : DiscreteTopology ℤˣ := ⟨rfl⟩
  intro h
  obtain ⟨e, he⟩ := h (EuclideanSpace ℝ (Fin 1)) ((matrixIsometry 1).comp signMatrix)
    fun _ => continuous_of_discreteTopology
  have hs : ((signMatrix (-1) : Matrix.orthogonalGroup (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ) =
      -1 := by
    change ((if (-1 : ℤˣ) = 1 then 1 else -1 : Matrix.orthogonalGroup (Fin 1) ℝ) :
      Matrix (Fin 1) (Fin 1) ℝ) = -1
    rw [if_neg (by decide)]
    rfl
  have h1 := he (-1) (WithLp.toLp 2 1)
  rw [MonoidHom.comp_apply, matrixIsometry_apply, hs, Matrix.neg_mulVec, Matrix.one_mulVec,
    WithLp.toLp_neg, LinearIsometry.map_neg] at h1
  change -e (WithLp.toLp 2 1) = e (WithLp.toLp 2 1) at h1
  have h0 : e (WithLp.toLp 2 1) = 0 := by
    have h2 : (2 : ℝ) • e (WithLp.toLp 2 1) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← h1]
      exact neg_add_cancel _
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  have hn := e.norm_map (WithLp.toLp 2 1)
  rw [h0, norm_zero, EuclideanSpace.norm_eq] at hn
  simp only [Pi.one_apply, norm_one, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_one, Real.sqrt_one] at hn
  exact zero_ne_one hn

end OrthogonalGSpectrum.CompleteUniverseSanity
