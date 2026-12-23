import Canon.AlgebraicTopology.Spectrum.Equivariant.Diagram.Basic
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Module.Span
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Topology.Instances.Shrink

universe u

open CategoryTheory OnePoint Topology CoordinateFree

open scoped Matrix

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Spectrum.Equivariant.Diagram.Basic

section Sign

/-- `ℝ^∞`: the span of the standard basis vectors `eₙ` of `ℓ²(ℕ)`. -/
abbrev realInfty : Submodule ℝ (lp (fun _ : ℕ => ℝ) 2) :=
  Submodule.span ℝ (Set.range fun n : ℕ => lp.single 2 n (1 : ℝ))

theorem orthonormal_single : Orthonormal ℝ fun n : ℕ => lp.single 2 n (1 : ℝ) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [lp.inner_single_left, lp.single_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

theorem isUniverse_realInfty : IsUniverse realInfty :=
  ⟨(rank_span orthonormal_single.linearIndependent).trans
    ((Cardinal.mk_range_eq _ orthonormal_single.linearIndependent.injective).trans
      Cardinal.mk_nat)⟩

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- In a universe, every finite-dimensional inner-product space embeds isometrically orthogonally
to any finite-dimensional subspace. -/
theorem exists_isometry_orthogonal [IsUniverse U] (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (W : Submodule ℝ U) [FiniteDimensional ℝ W] :
    ∃ f : V →ₗᵢ[ℝ] U, ∀ v, f v ∈ Wᗮ := by
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  have hc : IsCompl W Wᗮ := Submodule.isCompl_orthogonal W
  have hr := Submodule.rank_sup_add_rank_inf_eq W Wᗮ
  rw [hc.sup_eq_top, hc.inf_eq_bot, rank_top, rank_bot, add_zero,
    IsUniverse.rank_eq_aleph0 (U := U)] at hr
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

variable {P : Type u} [NormedAddCommGroup P] [InnerProductSpace ℝ P]

omit [NormedAddCommGroup P] [InnerProductSpace ℝ P] in
/-- Points of `P ⊕ P` agree when their coordinates do. -/
theorem dbl_ext {x y : WithLp 2 (P × P)} (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y :=
  (WithLp.ext_iff 2).2 (Prod.ext h₁ h₂)

/-- `σ(x, y) = (x, -y)` on `P ⊕ P`. -/
def flipSnd : WithLp 2 (P × P) ≃ₗᵢ[ℝ] WithLp 2 (P × P) where
  toFun x := WithLp.toLp 2 (x.fst, -x.snd)
  invFun x := WithLp.toLp 2 (x.fst, -x.snd)
  map_add' x y := dbl_ext rfl (neg_add _ _)
  map_smul' c x := dbl_ext rfl (smul_neg c _).symm
  left_inv x := dbl_ext rfl (neg_neg _)
  right_inv x := dbl_ext rfl (neg_neg _)
  norm_map' x := by simp [WithLp.prod_norm_eq_of_L2]

/-- The action of `ℤˣ` on `P ⊕ P`: trivial on the first summand, by sign on the second. -/
def signAct : ℤˣ →* (WithLp 2 (P × P) ≃ₗᵢ[ℝ] WithLp 2 (P × P)) where
  toFun g := if (g : ℤ) = 1 then 1 else flipSnd
  map_one' := if_pos rfl
  map_mul' a b := by
    rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
      refine LinearIsometryEquiv.ext fun x => dbl_ext ?_ ?_ <;>
      simp [LinearIsometryEquiv.coe_mul, flipSnd]

theorem signAct_fst (g : ℤˣ) (x : WithLp 2 (P × P)) : (signAct g x).fst = x.fst := by
  rcases Int.units_eq_one_or g with rfl | rfl <;> simp [signAct, flipSnd]

theorem signAct_snd (g : ℤˣ) (x : WithLp 2 (P × P)) :
    (signAct g x).snd = ((g : ℤ) : ℝ) • x.snd := by
  rcases Int.units_eq_one_or g with rfl | rfl <;> simp [signAct, flipSnd]

/-- A finite-dimensional subspace lies in a finite-dimensional invariant one, for a finite
group: the sum of its translates. -/
theorem exists_invariant_le_of_finite {G : Type*} [Group G] [Finite G] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ρ : G →* (E ≃ₗᵢ[ℝ] E))
    (W : Submodule ℝ E) (hW : FiniteDimensional ℝ W) : ∃ V : Submodule ℝ E,
      FiniteDimensional ℝ V ∧ (∀ g, ∀ v ∈ V, ρ g v ∈ V) ∧ W ≤ V := by
  refine ⟨⨆ g, W.map (ρ g).toLinearEquiv.toLinearMap, inferInstance, fun g v hv => ?_,
    fun w hw => Submodule.mem_iSup_of_mem 1 ⟨w, hw, by simp⟩⟩
  refine Submodule.iSup_induction _ (motive := fun v => ρ g v ∈ _) hv ?_ ?_ ?_
  · rintro h _ ⟨w, hw, rfl⟩
    exact Submodule.mem_iSup_of_mem (g * h) ⟨w, hw, by simp [LinearIsometryEquiv.coe_mul]⟩
  · simp
  · intro x y hx hy
    simpa using add_mem hx hy

theorem isUniverse_dbl [IsUniverse P] : IsUniverse (WithLp 2 (P × P)) :=
  ⟨by rw [(WithLp.linearEquiv 2 ℝ (P × P)).rank_eq, rank_prod', IsUniverse.rank_eq_aleph0,
    Cardinal.aleph0_add_aleph0]⟩

variable [IsUniverse P]

/-- The `ℤˣ`-universe `P ⊕ P^σ` on a universe `P` with a nonzero vector `e`: `ℤˣ` acts
trivially on the first summand and by sign on the second. -/
def signUniverse (e : P) (he : e ≠ 0) : GUniverse ℤˣ (WithLp 2 (P × P)) where
  act := signAct
  continuous_act _ := continuous_of_discreteTopology
  isUniverse := isUniverse_dbl
  exists_invariant_le W hW := exists_invariant_le_of_finite signAct W hW
  exists_fixed := ⟨WithLp.toLp 2 (e, 0), fun h => he (congrArg WithLp.fst h),
    fun g => dbl_ext (signAct_fst g _) (by rw [signAct_snd]; simp)⟩
  exists_copy V W hV hW _ := by
    let V₁ := V.map (WithLp.fstₗ 2 ℝ P P)
    let V₂ := V.map (WithLp.sndₗ 2 ℝ P P)
    let W₁ := W.map (WithLp.fstₗ 2 ℝ P P)
    let W₂ := W.map (WithLp.sndₗ 2 ℝ P P)
    obtain ⟨f₁, hf₁⟩ := exists_isometry_orthogonal V₁ W₁
    obtain ⟨f₂, hf₂⟩ := exists_isometry_orthogonal V₂ W₂
    let g₁ : V →ₗ[ℝ] V₁ := (WithLp.fstₗ 2 ℝ P P).restrict fun x hx => Submodule.mem_map_of_mem hx
    let g₂ : V →ₗ[ℝ] V₂ := (WithLp.sndₗ 2 ℝ P P).restrict fun x hx => Submodule.mem_map_of_mem hx
    let F : V →ₗ[ℝ] WithLp 2 (P × P) := (WithLp.linearEquiv 2 ℝ (P × P)).symm.toLinearMap ∘ₗ
      (f₁.toLinearMap ∘ₗ g₁).prod (f₂.toLinearMap ∘ₗ g₂)
    have hF₁ : ∀ v, (F v).fst = f₁ (g₁ v) := fun _ => rfl
    have hF₂ : ∀ v, (F v).snd = f₂ (g₂ v) := fun _ => rfl
    refine ⟨⟨F, fun v => ?_⟩, fun g v v' hv => dbl_ext ?_ ?_, fun v => ?_⟩
    · change ‖F v‖ = ‖(v : WithLp 2 (P × P))‖
      rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2, hF₁, hF₂,
        f₁.norm_map, f₂.norm_map]
      rfl
    · change (F v').fst = (signAct g (F v)).fst
      rw [signAct_fst, hF₁, hF₁]
      congr 1
      have h := congrArg WithLp.fst hv
      rw [signAct_fst] at h
      exact Subtype.ext h
    · change (F v').snd = (signAct g (F v)).snd
      rw [signAct_snd, hF₂, hF₂, ← map_smul]
      congr 1
      have h := congrArg WithLp.snd hv
      rw [signAct_snd] at h
      exact Subtype.ext h
    · rw [Submodule.mem_orthogonal]
      intro w hw
      change inner ℝ w (F v) = 0
      rw [WithLp.prod_inner_apply]
      change inner ℝ w.fst (F v).fst + inner ℝ w.snd (F v).snd = 0
      have h₁ : inner ℝ w.fst (f₁ (g₁ v)) = 0 :=
        Submodule.inner_right_of_mem_orthogonal (Submodule.mem_map_of_mem hw) (hf₁ _)
      have h₂ : inner ℝ w.snd (f₂ (g₂ v)) = 0 :=
        Submodule.inner_right_of_mem_orthogonal (Submodule.mem_map_of_mem hw) (hf₂ _)
      rw [hF₁, hF₂, h₁, h₂, add_zero]

/-- The first standard basis vector of `ℝ^∞`. -/
def basisZero : ↥realInfty := ⟨lp.single 2 0 1, Submodule.subset_span (Set.mem_range_self 0)⟩

theorem basisZero_ne_zero : basisZero ≠ 0 :=
  fun h => orthonormal_single.ne_zero 0 (congrArg Subtype.val h)

/-- The `ℤˣ`-universe `ℝ^∞ ⊕ (ℝ^∞)^σ`: countably many copies of the trivial and of the sign
representation, `-1` acting by `(x, y) ↦ (x, -y)`. -/
def signRealUniverse : GUniverse ℤˣ (WithLp 2 (↥realInfty × ↥realInfty)) :=
  haveI := isUniverse_realInfty
  signUniverse basisZero basisZero_ne_zero

/-- The sign unit vector `(0, e₀)`. -/
def signVec : WithLp 2 (↥realInfty × ↥realInfty) := WithLp.toLp 2 (0, basisZero)

theorem signVec_act (g : ℤˣ) : signRealUniverse.act g signVec = ((g : ℤ) : ℝ) • signVec :=
  dbl_ext (by change (signAct g signVec).fst = _; rw [signAct_fst]; simp [signVec])
    (by change (signAct g signVec).snd = _; rw [signAct_snd]; rfl)

/-- The sign line `σ = ℝ (0, e₀)` as an indexing space of `ℝ^∞ ⊕ (ℝ^∞)^σ`. -/
def signLine : signRealUniverse.indexingSet :=
  ⟨ℝ ∙ signVec, inferInstance, fun g v hv => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
    rw [map_smul, signVec_act, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩

end Sign

/-- The sign line `σ = ℝ (0, e₀) ⊂ ℝ^∞ ⊕ (ℝ^∞)^σ`, an object of `K_{C₂}`: the indexing
`C₂`-space on which the generator acts by `-1`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 4.10. -/
def signLineObj : GSphereIndexCat signRealUniverse := ⟨signLine⟩

/-- The generator `-1` acts by `-1` on the sign line: the object is not a trivial
representation. -/
theorem signLineObj_act (v : WithLp 2 (↥realInfty × ↥realInfty)) (hv : v ∈ signLineObj.obj.1) :
    signRealUniverse.act (-1) v = -v := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
  rw [map_smul, signVec_act]
  simp

/-- The sign representation `C₂ = ℤˣ →* O(1)`, `g ↦ (g)`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §4. -/
def signHom : ℤˣ →* Matrix.orthogonalGroup (Fin 1) ℝ where
  toFun g := ⟨Matrix.diagonal fun _ => ((g : ℤ) : ℝ), by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    rcases Int.units_eq_one_or g with rfl | rfl <;> simp⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by
    change Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
    rw [Matrix.diagonal_mul_diagonal]; simp)

/-- The sign representation of `C₂ = ℤˣ` on `ℝ`, an object of `I_{C₂}` in coordinates.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §4. -/
def signRep : OrthogonalGSpectrum.OrthRep ℤˣ 1 := ⟨signHom, continuous_of_discreteTopology⟩

/-- The sign representation is not trivial. -/
theorem signRep_ne_one : signRep.ρ (-1) ≠ 1 := by
  intro h
  have := congrArg
    (fun A : Matrix.orthogonalGroup (Fin 1) ℝ => (A : Matrix (Fin 1) (Fin 1) ℝ) 0 0) h
  simp [signRep, signHom] at this
  norm_num at this

section SphereSpectrum

open Filter

/-- A map `P × X⁺ → Z⁺`, `∞` on `P × {∞}`, is continuous if it is continuous on `P × X` and
proper in `X` locally uniformly in `P`. -/
theorem continuous_elim_infty {P X Z : Type*} [TopologicalSpace P] [TopologicalSpace X]
    [TopologicalSpace Z] [T2Space X] (g : P → X → OnePoint Z)
    (hg : Continuous fun q : P × X => g q.1 q.2)
    (hp : ∀ p₀ (t : Set Z), IsClosed t → IsCompact t → ∃ U ∈ 𝓝 p₀, ∃ L : Set X, IsCompact L ∧
      ∀ p ∈ U, ∀ x, g p x ∈ ((↑) '' t : Set (OnePoint Z)) → x ∈ L) :
    Continuous fun q : P × OnePoint X => q.2.elim ∞ (g q.1) := by
  refine continuous_iff_continuousAt.2 fun ⟨p₀, x₀⟩ => ?_
  induction x₀ using OnePoint.rec with
  | infty =>
    refine (hasBasis_nhds_infty.tendsto_right_iff).2 fun t ⟨htc, htk⟩ => ?_
    obtain ⟨U, hU, L, hL, hUL⟩ := hp p₀ t htc htk
    have hN : ((↑) '' Lᶜ ∪ {∞} : Set (OnePoint X)) ∈ 𝓝 ∞ :=
      hasBasis_nhds_infty.mem_of_mem ⟨hL.isClosed, hL⟩
    filter_upwards [prod_mem_nhds hU hN] with ⟨p, x⟩ ⟨hp', hx⟩
    induction x using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe x =>
      rw [← compl_image_coe]
      intro hxt
      obtain ⟨y, hy, hyx⟩ := hx.resolve_right (by simp)
      rw [coe_injective hyx] at hy
      exact hy (hUL p hp' x hxt)
  | coe x₀ =>
    have he : IsOpenEmbedding (Prod.map id (↑) : P × X → P × OnePoint X) :=
      IsOpenEmbedding.id.prodMap isOpenEmbedding_coe
    exact (he.continuousAt_iff (x := (p₀, x₀))).1 hg.continuousAt

/-- `‖a‖ ≤ n ‖A a‖` for `A ∈ O(n)`. -/
theorem norm_le_of_orthogonal {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ Matrix.orthogonalGroup (Fin n) ℝ) (a : Fin n → ℝ) :
    ‖a‖ ≤ n * ‖A *ᵥ a‖ := by
  have h1 : Aᵀ * A = 1 := by
    have := (Matrix.mem_unitaryGroup_iff').1 hA
    simpa [Matrix.star_eq_conjTranspose] using this
  have ha : a = Aᵀ *ᵥ (A *ᵥ a) := by rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  have hi : a i = ∑ j, Aᵀ i j * (A *ᵥ a) j := congrFun ha i
  rw [hi]
  calc ‖∑ j, Aᵀ i j * (A *ᵥ a) j‖ ≤ ∑ j, ‖Aᵀ i j * (A *ᵥ a) j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin n, ‖A *ᵥ a‖ := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]
        have := entry_norm_bound_of_unitary hA j i
        exact (mul_le_of_le_one_left (norm_nonneg _) this).trans (norm_le_pi_norm _ j)
    _ = n * ‖A *ᵥ a‖ := by simp

/-- Concatenation `Sⁿ × Sᵐ → Sᵏ`, `∞` if either argument is `∞`. -/
noncomputable def sphereσ (n m k : ℕ) (h : n + m = k) (x : OnePoint (Fin n → ℝ))
    (v : OnePoint (Fin m → ℝ)) : OnePoint (Fin k → ℝ) :=
  v.elim ∞ fun b => x.elim ∞ fun a => ((Fin.append a b ∘ Fin.cast h.symm : Fin k → ℝ) : _)

/-- Both halves of a concatenation are no longer than it. -/
theorem norm_append_le {n m k : ℕ} (h : n + m = k) (a : Fin n → ℝ) (b : Fin m → ℝ) :
    ‖a‖ ≤ ‖(Fin.append a b ∘ Fin.cast h.symm : Fin k → ℝ)‖ ∧
      ‖b‖ ≤ ‖(Fin.append a b ∘ Fin.cast h.symm : Fin k → ℝ)‖ := by
  subst h
  constructor <;> refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  · simpa using norm_le_pi_norm (Fin.append a b) (Fin.castAdd m i)
  · simpa using norm_le_pi_norm (Fin.append a b) (Fin.natAdd n i)

/-- Compact sets of `ℝᵏ` are bounded. -/
theorem exists_ball_of_compact {k : ℕ} {t : Set (Fin k → ℝ)} (ht : IsCompact t) :
    ∃ r, ∀ w ∈ t, ‖w‖ ≤ r := by
  obtain ⟨r, hr⟩ := ht.isBounded.subset_closedBall 0
  exact ⟨r, fun w hw => by simpa using hr hw⟩

/-- Concatenation `Sⁿ × Sᵐ → Sᵏ` is continuous. -/
theorem continuous_sphereσ (n m k : ℕ) (h : n + m = k) :
    Continuous fun p : OnePoint (Fin n → ℝ) × OnePoint (Fin m → ℝ) => sphereσ n m k h p.1 p.2 := by
  have hcat : Continuous fun q : (Fin m → ℝ) × (Fin n → ℝ) =>
      (Fin.append q.2 q.1 ∘ Fin.cast h.symm : Fin k → ℝ) := by
    subst h
    refine continuous_pi fun i => ?_
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Function.comp_apply, Fin.cast_eq_self, Fin.append_left]; fun_prop
    · simp only [Function.comp_apply, Fin.cast_eq_self, Fin.append_right]; fun_prop
  have hin : Continuous fun q : (Fin m → ℝ) × OnePoint (Fin n → ℝ) =>
      q.2.elim ∞ fun a =>
        ((Fin.append a q.1 ∘ Fin.cast h.symm : Fin k → ℝ) : OnePoint (Fin k → ℝ)) := by
    refine continuous_elim_infty (fun b a => ((Fin.append a b ∘ Fin.cast h.symm : Fin k → ℝ) :
      OnePoint (Fin k → ℝ))) (continuous_coe.comp hcat) fun b₀ t _ ht => ?_
    obtain ⟨r, hr⟩ := exists_ball_of_compact ht
    refine ⟨_, univ_mem, Metric.closedBall 0 r, isCompact_closedBall _ _, fun b _ a hat => ?_⟩
    obtain ⟨w, hw, hwe⟩ := hat
    rw [coe_injective.eq_iff] at hwe
    simpa [hwe] using (norm_append_le h a b).1.trans (hr _ (hwe ▸ hw))
  refine (continuous_elim_infty (fun (x : OnePoint (Fin n → ℝ)) (b : Fin m → ℝ) => x.elim ∞ fun a =>
    ((Fin.append a b ∘ Fin.cast h.symm : Fin k → ℝ) : OnePoint (Fin k → ℝ)))
    (hin.comp continuous_swap) fun x₀ t _ ht => ?_)
  obtain ⟨r, hr⟩ := exists_ball_of_compact ht
  refine ⟨_, univ_mem, Metric.closedBall 0 r, isCompact_closedBall _ _, fun x _ b hbt => ?_⟩
  induction x using OnePoint.rec with
  | infty => simp at hbt
  | coe a =>
    obtain ⟨w, hw, hwe⟩ := hbt
    rw [elim_some, coe_injective.eq_iff] at hwe
    simpa [hwe] using (norm_append_le h a b).2.trans (hr _ (hwe ▸ hw))

/-- The block sum `A ⊕ B` acts on `Fin.append a b` coordinatewise. -/
theorem blockSum_mulVec {𝕜 : Type} [CommRing 𝕜] {n m k : ℕ} (h : n + m = k)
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

/-- Test (ht-def-orthogonal-spectrum): the sphere spectrum `Sₙ = (ℝⁿ)⁺`, `O(n)` acting by
matrices, structure maps concatenation, is an orthogonal spectrum. -/
def sphereSpectrum : OrthogonalSpectrum.{0} where
  X n := OnePoint (Fin n → ℝ)
  base _ := ∞
  act n A := OnePoint.map (A : Matrix (Fin n) (Fin n) ℝ).mulVec
  σ := sphereσ
  act_one n x := by induction x using OnePoint.rec <;> simp
  act_mul n A B x := by induction x using OnePoint.rec <;> simp [Matrix.mulVec_mulVec]
  act_base _ _ := rfl
  continuous_act n := by
    have : (fun p : Matrix.orthogonalGroup (Fin n) ℝ × OnePoint (Fin n → ℝ) =>
        OnePoint.map (p.1 : Matrix (Fin n) (Fin n) ℝ).mulVec p.2) =
        fun p => p.2.elim ∞ fun a => (((p.1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ a : Fin n → ℝ) :
          OnePoint (Fin n → ℝ)) := by
      funext ⟨A, x⟩; induction x using OnePoint.rec <;> rfl
    rw [this]
    refine continuous_elim_infty (fun (A : Matrix.orthogonalGroup (Fin n) ℝ) (a : Fin n → ℝ) =>
      (((A : Matrix (Fin n) (Fin n) ℝ) *ᵥ a : Fin n → ℝ) : OnePoint (Fin n → ℝ)))
      (continuous_coe.comp ((continuous_subtype_val.comp continuous_fst).matrix_mulVec
        continuous_snd)) fun A₀ t _ ht => ?_
    obtain ⟨r, hr⟩ := exists_ball_of_compact ht
    refine ⟨_, univ_mem, Metric.closedBall 0 (n * r), isCompact_closedBall _ _,
      fun A _ a hat => ?_⟩
    obtain ⟨w, hw, hwe⟩ := hat
    rw [coe_injective.eq_iff] at hwe
    have := norm_le_of_orthogonal A.2 a
    simp only [Metric.mem_closedBall, dist_zero_right]
    exact this.trans (mul_le_mul_of_nonneg_left (hwe ▸ hr _ hw) (by positivity))
  continuous_σ n m k h := continuous_sphereσ n m k h
  σ_base n m k h v := by induction v using OnePoint.rec <;> rfl
  σ_infty _ _ _ _ _ := rfl
  σ_zero n x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe a =>
      simp only [sphereσ, elim_some]
      congr 1
      rw [Fin.append_right_nil _ _ rfl]
      rfl
  σ_assoc n m p k l h₁ h₂ x a b := by
    subst h₁ h₂
    induction x using OnePoint.rec with
    | infty => rfl
    | coe c =>
      simp only [sphereσ, elim_some]
      congr 1
      show Fin.append (Fin.append c a) b ∘ Fin.cast _ = _
      rw [Fin.append_assoc, Function.comp_assoc]
      rfl
  σ_equivariant n m k h A B C hC x v := by
    induction v using OnePoint.rec with
    | infty => rfl
    | coe b =>
      induction x using OnePoint.rec with
      | infty => rfl
      | coe a =>
        simp only [sphereσ, map_some, elim_some]
        rw [hC, blockSum_mulVec]

end SphereSpectrum

section TensorCotensor

open ContAction ContAction.Based OrthogonalGSpectrum

local notation "O(" n ")" => Matrix.orthogonalGroup (Fin n) ℝ

theorem spectrumHom_ext {X Y : OrthogonalSpectrum.{0}} {φ ψ : X ⟶ Y} (h : φ.f = ψ.f) : φ = ψ := by
  cases φ; cases ψ; cases h; rfl

variable {G : Type} [Group G] [TopologicalSpace G]

theorem rho_one_apply (X : OrthogonalGSpectrum.{0} G) (n : ℕ) (x : X.obj.V.X n) :
    (X.obj.ρ 1).f n x = x := by
  rw [map_one]; rfl

theorem rho_mul_apply (X : OrthogonalGSpectrum.{0} G) (g h : G) (n : ℕ) (x : X.obj.V.X n) :
    (X.obj.ρ (g * h)).f n x = (X.obj.ρ g).f n ((X.obj.ρ h).f n x) := by
  rw [map_mul]; rfl

theorem bact_pt (K : Based G) (g : G) : act K g (pt K) = pt K :=
  (ConcreteCategory.congr_hom (K.hom.hom.comm g) PUnit.unit).symm

theorem bact_one (K : Based G) (a : K.right.obj.V) : act K 1 a = a := by
  simp [act, Action.ρ_one]

theorem bact_mul (K : Based G) (g h : G) (a : K.right.obj.V) :
    act K (g * h) a = act K g (act K h a) := by
  simp [act, map_mul, End.mul_def]

/-- `f ∧ k : X ∧ Y → X' ∧ Y'` for based maps `f`, `k`. -/
def smashMap {X Y X' Y' : Type*} {x₀ : X} {y₀ : Y} {x₀' : X'} {y₀' : Y'} (f : X → X')
    (k : Y → Y') (hf : f x₀ = x₀') (hk : k y₀ = y₀') :
    SmashProduct x₀ y₀ → SmashProduct x₀' y₀' :=
  Quot.map (Prod.map f k) fun p q ⟨hp, hq⟩ =>
    ⟨by rcases hp with h | h <;> simp [h, hf, hk], by rcases hq with h | h <;> simp [h, hf, hk]⟩

theorem continuous_smashMap {X Y X' Y' : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace X'] [TopologicalSpace Y'] {x₀ : X} {y₀ : Y} {x₀' : X'} {y₀' : Y'}
    {f : X → X'} {k : Y → Y'} (hf : f x₀ = x₀') (hk : k y₀ = y₀') (hfc : Continuous f)
    (hkc : Continuous k) : Continuous (smashMap f k hf hk) :=
  continuous_quot_lift _ (continuous_quot_mk.comp (hfc.prodMap hkc))

theorem smash_mk_left {X Y : Type*} (x₀ : X) (y₀ : Y) (y : Y) :
    SmashProduct.mk x₀ y₀ x₀ y = SmashProduct.base x₀ y₀ :=
  Quot.sound ⟨Or.inl rfl, Or.inl rfl⟩

theorem smash_mk_right {X Y : Type*} (x₀ : X) (y₀ : Y) (x : X) :
    SmashProduct.mk x₀ y₀ x y₀ = SmashProduct.base x₀ y₀ :=
  Quot.sound ⟨Or.inr rfl, Or.inl rfl⟩

variable (X : OrthogonalGSpectrum.{0} G) (K : Based G)

/-- The tensor `X ∧ K` levelwise: `(X ∧ K)(n) = X n ∧ K`, `O(n)` acting on `X n`, `σ` on `X n`. -/
def tensorSpectrum : OrthogonalSpectrum.{0} where
  X n := SmashProduct (X.obj.V.base n) (pt K)
  base n := SmashProduct.base _ _
  act n B := smashMap (X.obj.V.act n B) id (X.obj.V.act_base n B) rfl
  σ n m k h z v := smashMap (fun x => X.obj.V.σ n m k h x v) id (X.obj.V.σ_base n m k h v) rfl z
  act_one n z := by
    rcases z with ⟨x, a⟩
    exact congrArg (fun y => SmashProduct.mk _ (pt K) y a) (X.obj.V.act_one n x)
  act_mul n B C z := by
    rcases z with ⟨x, a⟩
    exact congrArg (fun y => SmashProduct.mk _ (pt K) y a) (X.obj.V.act_mul n B C x)
  act_base n B := congrArg (fun y => SmashProduct.mk _ (pt K) y (pt K)) (X.obj.V.act_base n B)
  continuous_act n := by
    refine isQuotientMap_quot_mk.continuous_lift_prod_right ?_
    exact continuous_quot_mk.comp (((X.obj.V.continuous_act n).comp (continuous_fst.prodMk
      (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd))
  continuous_σ n m k h := by
    refine isQuotientMap_quot_mk.continuous_lift_prod_left ?_
    exact continuous_quot_mk.comp (((X.obj.V.continuous_σ n m k h).comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
        (continuous_snd.comp continuous_fst))
  σ_base n m k h v :=
    congrArg (fun y => SmashProduct.mk _ (pt K) y (pt K)) (X.obj.V.σ_base n m k h v)
  σ_infty n m k h z := by
    rcases z with ⟨x, a⟩
    exact (congrArg (fun y => SmashProduct.mk _ (pt K) y a) (X.obj.V.σ_infty n m k h x)).trans
      (smash_mk_left _ _ a)
  σ_zero n z := by
    rcases z with ⟨x, a⟩
    exact congrArg (fun y => SmashProduct.mk _ (pt K) y a) (X.obj.V.σ_zero n x)
  σ_assoc n m p k l h₁ h₂ z a b := by
    rcases z with ⟨x, c⟩
    exact congrArg (fun y => SmashProduct.mk _ (pt K) y c) (X.obj.V.σ_assoc n m p k l h₁ h₂ x a b)
  σ_equivariant n m k h A B C hC z v := by
    rcases z with ⟨x, a⟩
    exact congrArg (fun y => SmashProduct.mk _ (pt K) y a)
      (X.obj.V.σ_equivariant n m k h A B C hC x v)

/-- `g ∧ g : X ∧ K → X ∧ K`, the diagonal action, a map of orthogonal spectra. -/
def tensorRho (g : G) : MatrixGroupSpectrum.Hom (tensorSpectrum X K) (tensorSpectrum X K) where
  f n := smashMap ((X.obj.ρ g).f n) (act K g) ((X.obj.ρ g).f_base n) (bact_pt K g)
  continuous_f n := continuous_smashMap _ _ ((X.obj.ρ g).continuous_f n) (act K g).continuous
  f_base n := by
    change SmashProduct.mk _ (pt K) _ _ = SmashProduct.mk _ (pt K) _ _
    rw [(X.obj.ρ g).f_base, bact_pt]
  f_act n B z := by
    rcases z with ⟨x, a⟩
    exact congrArg (fun y => SmashProduct.mk _ (pt K) y (act K g a)) ((X.obj.ρ g).f_act n B x)
  f_σ n m k h z v := by
    rcases z with ⟨x, a⟩
    exact congrArg (fun y => SmashProduct.mk _ (pt K) y (act K g a)) ((X.obj.ρ g).f_σ n m k h x v)

variable [DiscreteTopology G]

/-- The tensor `X ∧ K` of an orthogonal `G`-spectrum with a based `G`-space, `G` acting
diagonally.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §4, unnumbered, prose. -/
def tensorObj : OrthogonalGSpectrum.{0} G :=
  ⟨{ V := tensorSpectrum X K
     ρ := { toFun g := tensorRho X K g
            map_one' := spectrumHom_ext (funext fun n => funext fun z => by
              rcases z with ⟨x, a⟩
              change SmashProduct.mk _ (pt K) _ _ = SmashProduct.mk _ (pt K) _ _
              rw [rho_one_apply, bact_one])
            map_mul' g h := spectrumHom_ext (funext fun n => funext fun z => by
              rcases z with ⟨x, a⟩
              change SmashProduct.mk _ (pt K) _ _ = SmashProduct.mk _ (pt K) _ _
              rw [rho_mul_apply, bact_mul]) } },
    fun n => continuous_prod_of_discrete_left.2 fun g => (tensorRho X K g).continuous_f n⟩

/-- The tensor `X ∧ K` with its levelwise identifications `(X ∧ K)(n) = X n ∧ K` (identities). -/
def tensor : OrthogonalGSpectrum.Tensor X K where
  obj := tensorObj X K
  e _ := Homeomorph.refl _
  e_base _ := rfl
  e_act _ _ _ _ := rfl
  e_ext _ _ _ _ := rfl
  e_σ _ _ _ _ _ _ _ := rfl

variable {X K}

/-- `X(B) : X n → X n` as a continuous map. -/
def actCM (n : ℕ) (B : O(n)) : C(X.obj.V.X n, X.obj.V.X n) :=
  ⟨X.obj.V.act n B, (X.obj.V.continuous_act n).comp (continuous_const.prodMk continuous_id)⟩

/-- `σ(-, v) : X n → X k` as a continuous map. -/
def σCM (n m k : ℕ) (h : n + m = k) (v : OnePoint (Fin m → ℝ)) : C(X.obj.V.X n, X.obj.V.X k) :=
  ⟨fun x => X.obj.V.σ n m k h x v,
    (X.obj.V.continuous_σ n m k h).comp (continuous_id.prodMk continuous_const)⟩

variable (X K) [LocallyCompactSpace K.right.obj.V]

/-- The cotensor `F(K, X)` levelwise: `F(K, X)(n)` the based maps `K → X n`, compact-open. -/
def cotensorSpectrum : OrthogonalSpectrum.{0} where
  X n := {f : C(K.right.obj.V, X.obj.V.X n) // f (pt K) = X.obj.V.base n}
  base n := ⟨ContinuousMap.const _ (X.obj.V.base n), rfl⟩
  act n B f := ⟨(actCM n B).comp f.1, by
    change X.obj.V.act n B (f.1 (pt K)) = _; rw [f.2, X.obj.V.act_base]⟩
  σ n m k h f v := ⟨(σCM n m k h v).comp f.1, by
    change X.obj.V.σ n m k h (f.1 (pt K)) v = _; rw [f.2, X.obj.V.σ_base]⟩
  act_one n f := Subtype.ext (ContinuousMap.ext fun a => X.obj.V.act_one n _)
  act_mul n B C f := Subtype.ext (ContinuousMap.ext fun a => X.obj.V.act_mul n B C _)
  act_base n B := Subtype.ext (ContinuousMap.ext fun a => X.obj.V.act_base n B)
  continuous_act n := by
    refine Continuous.subtype_mk ?_ _
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact (X.obj.V.continuous_act n).comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_eval.comp
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
        continuous_snd)))
  continuous_σ n m k h := by
    refine Continuous.subtype_mk ?_ _
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact (X.obj.V.continuous_σ n m k h).comp ((continuous_eval.comp
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
        continuous_snd)).prodMk (continuous_snd.comp continuous_fst))
  σ_base n m k h v := Subtype.ext (ContinuousMap.ext fun a => X.obj.V.σ_base n m k h v)
  σ_infty n m k h f := Subtype.ext (ContinuousMap.ext fun a => X.obj.V.σ_infty n m k h _)
  σ_zero n f := Subtype.ext (ContinuousMap.ext fun a => X.obj.V.σ_zero n _)
  σ_assoc n m p k l h₁ h₂ f a b :=
    Subtype.ext (ContinuousMap.ext fun c => X.obj.V.σ_assoc n m p k l h₁ h₂ _ a b)
  σ_equivariant n m k h A B C hC f v :=
    Subtype.ext (ContinuousMap.ext fun a => X.obj.V.σ_equivariant n m k h A B C hC _ v)

/-- `g · f = g ∘ f ∘ g⁻¹` on `F(K, X)`, a map of orthogonal spectra. -/
def cotensorRho (g : G) :
    MatrixGroupSpectrum.Hom (cotensorSpectrum X K) (cotensorSpectrum X K) where
  f n y := ⟨⟨fun a => (X.obj.ρ g).f n (y.1 (act K g⁻¹ a)), ((X.obj.ρ g).continuous_f n).comp
      (y.1.continuous.comp (act K g⁻¹).continuous)⟩, by
    change (X.obj.ρ g).f n (y.1 (act K g⁻¹ (pt K))) = _
    rw [bact_pt, y.2, (X.obj.ρ g).f_base]⟩
  continuous_f n := by
    refine Continuous.subtype_mk ?_ _
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact ((X.obj.ρ g).continuous_f n).comp (continuous_eval.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        ((act K g⁻¹).continuous.comp continuous_snd)))
  f_base n := Subtype.ext (ContinuousMap.ext fun a => (X.obj.ρ g).f_base n)
  f_act n B y := Subtype.ext (ContinuousMap.ext fun a => (X.obj.ρ g).f_act n B _)
  f_σ n m k h y v := Subtype.ext (ContinuousMap.ext fun a => (X.obj.ρ g).f_σ n m k h _ v)

/-- The cotensor `F(K, X)` of a based `G`-space with an orthogonal `G`-spectrum, `G` acting by
conjugation.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, §4, unnumbered, prose. -/
def cotensorObj : OrthogonalGSpectrum.{0} G :=
  ⟨{ V := cotensorSpectrum X K
     ρ := { toFun g := cotensorRho X K g
            map_one' := spectrumHom_ext (funext fun n => funext fun y =>
              Subtype.ext (ContinuousMap.ext fun a => by
                change (X.obj.ρ 1).f n (y.1 (act K 1⁻¹ a)) = y.1 a
                rw [inv_one, bact_one, rho_one_apply]))
            map_mul' g h := spectrumHom_ext (funext fun n => funext fun y =>
              Subtype.ext (ContinuousMap.ext fun a => by
                change (X.obj.ρ (g * h)).f n (y.1 (act K (g * h)⁻¹ a)) =
                  (X.obj.ρ g).f n ((X.obj.ρ h).f n (y.1 (act K h⁻¹ (act K g⁻¹ a))))
                rw [mul_inv_rev, bact_mul, rho_mul_apply])) } },
    fun n => continuous_prod_of_discrete_left.2 fun g => (cotensorRho X K g).continuous_f n⟩

/-- The cotensor `F(K, X)` with its levelwise identifications `F(K, X)(n) = F(K, X n)`. -/
def cotensor : OrthogonalGSpectrum.Cotensor K X where
  obj := cotensorObj X K
  e _ := Homeomorph.refl _
  e_base _ := rfl
  e_act _ _ _ _ := rfl
  e_ext _ _ _ _ := rfl
  e_σ _ _ _ _ _ _ _ := rfl

end TensorCotensor

section SphereFSP

open Filter ContAction ContAction.Based GInnerProductSpace

/-- A map `V⁺ × W⁺ → Z⁺` extending `φ : V × W → Z` by `∞` is continuous when `φ` is and
`‖a‖, ‖b‖ ≤ ‖φ a b‖`. -/
theorem continuous_onePoint_pair {V W Z : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]
    [NormedAddCommGroup Z] [ProperSpace V] [ProperSpace W] (φ : V → W → Z)
    (hφ : Continuous fun p : W × V => φ p.2 p.1) (hl : ∀ a b, ‖a‖ ≤ ‖φ a b‖)
    (hr : ∀ a b, ‖b‖ ≤ ‖φ a b‖) :
    Continuous fun p : OnePoint V × OnePoint W =>
      p.2.elim ∞ fun b => p.1.elim ∞ fun a => ((φ a b : Z) : OnePoint Z) := by
  have hin : Continuous fun q : W × OnePoint V =>
      q.2.elim ∞ fun a => ((φ a q.1 : Z) : OnePoint Z) := by
    refine continuous_elim_infty (fun b a => ((φ a b : Z) : OnePoint Z))
      (continuous_coe.comp hφ) fun b₀ t _ ht => ?_
    obtain ⟨r, hr'⟩ := ht.isBounded.subset_closedBall 0
    refine ⟨_, univ_mem, Metric.closedBall 0 r, isCompact_closedBall _ _, fun b _ a hat => ?_⟩
    obtain ⟨w, hw, hwe⟩ := hat
    rw [coe_injective.eq_iff] at hwe
    have h := hr' (hwe ▸ hw)
    simp only [Metric.mem_closedBall, dist_zero_right] at h ⊢
    exact (hl a b).trans h
  refine continuous_elim_infty (fun (x : OnePoint V) (b : W) => x.elim ∞ fun a =>
    ((φ a b : Z) : OnePoint Z)) (hin.comp continuous_swap) fun x₀ t _ ht => ?_
  obtain ⟨r, hr'⟩ := ht.isBounded.subset_closedBall 0
  refine ⟨_, univ_mem, Metric.closedBall 0 r, isCompact_closedBall _ _, fun x _ b hbt => ?_⟩
  induction x using OnePoint.rec with
  | infty => simp at hbt
  | coe a =>
    obtain ⟨w, hw, hwe⟩ := hbt
    rw [elim_some, coe_injective.eq_iff] at hwe
    have h := hr' (hwe ▸ hw)
    simp only [Metric.mem_closedBall, dist_zero_right] at h ⊢
    exact (hr a b).trans h

variable {G : Type} [Group G] [TopologicalSpace G] {U : Type} [NormedAddCommGroup U]
  [InnerProductSpace ℝ U] {𝒰 : GUniverse G U} (𝒲 : 𝒰.CofinalSubcollection.{0, 0, 0})

theorem norm_inl_add_inr_sq (V W : GIsoCat 𝒲.carrier) (a : V.obj) (b : W.obj) :
    ‖𝒲.inl V W a + 𝒲.inr V W b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [norm_add_sq_real, (𝒲.chosenSum V W).isOrthSum.inner_eq_zero a b, mul_zero, add_zero,
    LinearIsometry.norm_map, LinearIsometry.norm_map]

/-- `S^V ∧ S^W → S^{V ⊕ W}`, `a ∧ b ↦ i a + j b`, `∞` on the wedge. -/
def sphereMul (V W : GIsoCat 𝒲.carrier) (x : OnePoint V.obj) (y : OnePoint W.obj) :
    OnePoint (𝒲.sum V W).obj :=
  y.elim ∞ fun b => x.elim ∞ fun a =>
    ((𝒲.inl V W a + 𝒲.inr V W b : (𝒲.sum V W).obj) : OnePoint (𝒲.sum V W).obj)

theorem continuous_sphereMul (V W : GIsoCat 𝒲.carrier) :
    Continuous fun p : OnePoint V.obj × OnePoint W.obj => sphereMul 𝒲 V W p.1 p.2 :=
  continuous_onePoint_pair (fun a b => 𝒲.inl V W a + 𝒲.inr V W b)
    (((𝒲.inl V W).continuous.comp continuous_snd).add ((𝒲.inr V W).continuous.comp continuous_fst))
    (fun a b => by
      have h := norm_inl_add_inr_sq 𝒲 V W a b
      nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg (𝒲.inl V W a + 𝒲.inr V W b)])
    (fun a b => by
      have h := norm_inl_add_inr_sq 𝒲 V W a b
      nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg (𝒲.inl V W a + 𝒲.inr V W b)])

variable {𝒲}

theorem tensorEquiv_inl_add_inr {A A' B B' : GIsoCat 𝒲.carrier} (f : A.obj ≃ₗᵢ[ℝ] A'.obj)
    (g : B.obj ≃ₗᵢ[ℝ] B'.obj) (a : A.obj) (b : B.obj) :
    GIsoCat.tensorEquiv f g (𝒲.inl A B a + 𝒲.inr A B b) =
      𝒲.inl A' B' (f a) + 𝒲.inr A' B' (g b) := by
  simp [GIsoCat.tensorEquiv]

theorem rightUnitorEquiv_inl (A : GIsoCat 𝒲.carrier) (a : A.obj) :
    GIsoCat.rightUnitorEquiv A (𝒲.inl A 𝒲.zero a + 𝒲.inr A 𝒲.zero 0) = a := by
  simp [GIsoCat.rightUnitorEquiv]

theorem assocEquiv_inl_add_inr (A B C : GIsoCat 𝒲.carrier) (a : A.obj) (b : B.obj) (c : C.obj) :
    GIsoCat.assocEquiv A B C (𝒲.inl (𝒲.sum A B) C (𝒲.inl A B a + 𝒲.inr A B b) +
      𝒲.inr (𝒲.sum A B) C c) = 𝒲.inl A (𝒲.sum B C) a +
        𝒲.inr A (𝒲.sum B C) (𝒲.inl B C b + 𝒲.inr B C c) := by
  simp [GIsoCat.assocEquiv, map_add, add_assoc]

theorem braidingEquiv_inl_add_inr (A B : GIsoCat 𝒲.carrier) (a : A.obj) (b : B.obj) :
    GIsoCat.braidingEquiv A B (𝒲.inl A B a + 𝒲.inr A B b) = 𝒲.inl B A b + 𝒲.inr B A a := by
  simp [GIsoCat.braidingEquiv, add_comm]

variable (𝒲)

/-- The identity natural `G`-map `S_G → S_G`, the unit of the sphere FSP. -/
def sphereUnit :
    NaturalGMap (GIsoCat.sphereFunctor 𝒲.carrier) (GIsoCat.sphereFunctor 𝒲.carrier) where
  app V := 𝟙 _
  naturality _ _ _ := by rw [Category.id_comp, Category.comp_id]
  smul_app V g := Arrows.hom_ext fun x => by
    change act _ g (act _ g⁻¹ x) = x
    rw [← bact_mul, mul_inv_cancel, bact_one]

/-- The sphere FSP `S_G`: `V ↦ S^V`, unit the identity, product `S^V ∧ S^W → S^{V ⊕ W}`.
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.8 (the
canonical example, `S_G`). -/
def sphereFSP : IGSpace.FSP 𝒲 where
  toIGSpace := GIsoCat.sphereFunctor 𝒲.carrier
  unit := sphereUnit 𝒲
  mul := sphereMul 𝒲
  continuous_mul V W := continuous_sphereMul 𝒲 V W
  mul_pt_left V W y := by induction y using OnePoint.rec <;> rfl
  mul_pt_right V W x := rfl
  mul_act V W g x y := by
    induction y using OnePoint.rec with
    | infty => rfl
    | coe b =>
      induction x using OnePoint.rec with
      | infty => rfl
      | coe a =>
        change OnePoint.some (𝒲.inl V W (V.obj.act g a) + 𝒲.inr V W (W.obj.act g b)) =
          OnePoint.some ((𝒲.sum V W).obj.act g (𝒲.inl V W a + 𝒲.inr V W b))
        rw [map_add, (𝒲.chosenSum V W).inl_isEquivariant, (𝒲.chosenSum V W).inr_isEquivariant]
  mul_natural {V V' W W'} f f' x y := by
    induction y using OnePoint.rec with
    | infty => induction x using OnePoint.rec <;> rfl
    | coe b =>
      induction x using OnePoint.rec with
      | infty => rfl
      | coe a =>
        exact congrArg OnePoint.some (tensorEquiv_inl_add_inr (A := V) (A' := V') (B := W)
          (B' := W') f f' a b).symm
  unit_mul V W a b := rfl
  mul_unit_zero V x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe a => exact congrArg OnePoint.some (rightUnitorEquiv_inl V a)
  mul_assoc V W Z x y z := by
    induction z using OnePoint.rec with
    | infty => rfl
    | coe c =>
      induction y using OnePoint.rec with
      | infty => rfl
      | coe b =>
        induction x using OnePoint.rec with
        | infty => rfl
        | coe a => exact congrArg OnePoint.some (assocEquiv_inl_add_inr V W Z a b c)
  unit_central V W a x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe b => exact congrArg OnePoint.some (braidingEquiv_inl_add_inr W V b a)

end SphereFSP

section External

open ContAction ContAction.Based GInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] {𝒱 : Set (GInnerProductSpace.{0, 0} G)}

/-- The hom-spaces `I_G(V, W)` are locally compact: a closed subspace of `V →L[ℝ] W`. -/
instance locallyCompactSpace_hom (V W : GIsoCat 𝒱) : LocallyCompactSpace (V ⟶ W) := by
  by_cases h : Nonempty (V ⟶ W)
  · obtain ⟨e₀⟩ := h
    let ι : (V ⟶ W) → (V.obj →L[ℝ] W.obj) := fun f =>
      (show V.obj ≃ₗᵢ[ℝ] W.obj from f).toLinearIsometry.toContinuousLinearMap
    have hrange : Set.range ι = ⋂ x : V.obj, {L : V.obj →L[ℝ] W.obj | ‖L x‖ = ‖x‖} := by
      ext L
      simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨f, rfl⟩ x
        exact (show V.obj ≃ₗᵢ[ℝ] W.obj from f).norm_map x
      · intro hL
        have hinj : Function.Injective (L : V.obj →ₗ[ℝ] W.obj) := fun x y hxy => by
          have h1 := hL (x - y)
          rw [map_sub] at h1
          have h2 : L x = L y := hxy
          rw [h2, sub_self, norm_zero] at h1
          exact sub_eq_zero.1 (norm_eq_zero.1 h1.symm)
        have hsurj : Function.Surjective (L : V.obj →ₗ[ℝ] W.obj) :=
          (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
            (show V.obj ≃ₗᵢ[ℝ] W.obj from e₀).toLinearEquiv.finrank_eq).1 hinj
        exact ⟨LinearIsometryEquiv.ofSurjective ⟨(L : V.obj →ₗ[ℝ] W.obj), hL⟩ hsurj,
          ContinuousLinearMap.ext fun _ => rfl⟩
    have hcl : Topology.IsClosedEmbedding ι :=
      ⟨⟨⟨rfl⟩, fun f g hfg => LinearIsometryEquiv.ext fun x => DFunLike.congr_fun hfg x⟩, by
        rw [hrange]
        exact isClosed_iInter fun x => isClosed_eq
          (continuous_norm.comp (ContinuousLinearMap.apply ℝ W.obj x).continuous)
          continuous_const⟩
    exact hcl.locallyCompactSpace
  · have : IsEmpty (V ⟶ W) := not_nonempty_iff.1 h
    infer_instance

instance locallyCompactSpace_sphere (V : GIsoCat 𝒱) :
    LocallyCompactSpace ((GIsoCat.sphereFunctor 𝒱).obj V).obj.right.obj.V :=
  inferInstanceAs (LocallyCompactSpace (OnePoint V.obj))

variable [DiscreteTopology G]

/-- `A ∧ B` as a `G`-space, diagonal action. -/
abbrev smashAction (A B : Based G) : ContAction TopCat.{0} G :=
  ⟨{ V := TopCat.of (SmashProduct (pt A) (pt B))
     ρ := { toFun g := TopCat.ofHom ⟨smashMap (act A g) (act B g) (bact_pt A g) (bact_pt B g),
              continuous_smashMap (bact_pt A g) (bact_pt B g) (act A g).continuous
                (act B g).continuous⟩
            map_one' := TopCat.ext fun z => by
              rcases z with ⟨x, y⟩
              change SmashProduct.mk _ _ (act A 1 x) (act B 1 y) = SmashProduct.mk _ _ x y
              rw [bact_one, bact_one]
            map_mul' g h := TopCat.ext fun z => by
              rcases z with ⟨x, y⟩
              change SmashProduct.mk _ _ (act A (g * h) x) (act B (g * h) y) =
                SmashProduct.mk _ _ (act A g (act A h x)) (act B g (act B h y))
              rw [bact_mul, bact_mul] } },
    ⟨continuous_prod_of_discrete_left.2 fun g => continuous_smashMap (bact_pt A g) (bact_pt B g)
      (act A g).continuous (act B g).continuous⟩⟩

/-- `A ∧ B` as a based `G`-space, based at the class of the wedge. -/
abbrev smashBased (A B : Based G) : Based G :=
  Under.mk (ObjectProperty.homMk
    ⟨TopCat.ofHom (ContinuousMap.const _ (SmashProduct.base (pt A) (pt B))), fun g => by
      ext u
      change SmashProduct.mk _ _ (pt A) (pt B) =
        SmashProduct.mk _ _ (act A g (pt A)) (act B g (pt B))
      rw [bact_pt, bact_pt]⟩ : point G ⟶ smashAction A B)

variable (𝒱) in
/-- `S □ S : (V, W) ↦ S^V ∧ S^W`, `(f, f') ↦ S^f ∧ S^f'`, a continuous `G`-functor. -/
def sphereSmashBi : IGBiSpace G 𝒱 where
  obj P := ⟨smashBased ((GIsoCat.sphereFunctor 𝒱).obj P.1).obj
    ((GIsoCat.sphereFunctor 𝒱).obj P.2).obj⟩
  map {P Q} f := ⟨⟨smashMap ((GIsoCat.sphereFunctor 𝒱).map f.1).1
      ((GIsoCat.sphereFunctor 𝒱).map f.2).1 ((GIsoCat.sphereFunctor 𝒱).map f.1).2
      ((GIsoCat.sphereFunctor 𝒱).map f.2).2,
    continuous_smashMap _ _ ((GIsoCat.sphereFunctor 𝒱).map f.1).1.continuous
      ((GIsoCat.sphereFunctor 𝒱).map f.2).1.continuous⟩, rfl⟩
  map_id P := Arrows.hom_ext fun z => by
    rcases z with ⟨x, y⟩
    change SmashProduct.mk _ _ (((GIsoCat.sphereFunctor 𝒱).map (𝟙 P.1)).1 x)
      (((GIsoCat.sphereFunctor 𝒱).map (𝟙 P.2)).1 y) = SmashProduct.mk _ _ x y
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    rfl
  map_comp {P Q R} f h := Arrows.hom_ext fun z => by
    rcases z with ⟨x, y⟩
    change SmashProduct.mk _ _ (((GIsoCat.sphereFunctor 𝒱).map (f.1 ≫ h.1)).1 x)
      (((GIsoCat.sphereFunctor 𝒱).map (f.2 ≫ h.2)).1 y) = SmashProduct.mk _ _
        (((GIsoCat.sphereFunctor 𝒱).map h.1).1 (((GIsoCat.sphereFunctor 𝒱).map f.1).1 x))
        (((GIsoCat.sphereFunctor 𝒱).map h.2).1 (((GIsoCat.sphereFunctor 𝒱).map f.2).1 y))
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    rfl
  continuous_map P Q := by
    have : LocallyCompactSpace (P ⟶ Q) :=
      inferInstanceAs (LocallyCompactSpace ((P.1 ⟶ Q.1) × (P.2 ⟶ Q.2)))
    have hev : ∀ (V V' : GIsoCat 𝒱), Continuous fun q : (V ⟶ V') × OnePoint V.obj =>
        ((GIsoCat.sphereFunctor 𝒱).map q.1).1 q.2 := fun V V' =>
      continuous_eval.comp ((continuous_subtype_val.comp
        (((GIsoCat.sphereFunctor 𝒱).continuous_map V V').comp continuous_fst)).prodMk
          continuous_snd)
    refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
    refine isQuotientMap_quot_mk.continuous_lift_prod_right ?_
    exact continuous_quot_mk.comp
      (((hev P.1 Q.1).comp ((continuous_fst.comp continuous_fst).prodMk
        (continuous_fst.comp continuous_snd))).prodMk
      ((hev P.2 Q.2).comp ((continuous_snd.comp continuous_fst).prodMk
        (continuous_snd.comp continuous_snd))))
  map_smul {P Q} g f := Arrows.hom_ext fun z => by
    rcases z with ⟨x, y⟩
    change SmashProduct.mk _ _ (((GIsoCat.sphereFunctor 𝒱).map (g • f.1)).1 x)
      (((GIsoCat.sphereFunctor 𝒱).map (g • f.2)).1 y) = SmashProduct.mk _ _
        ((g • (GIsoCat.sphereFunctor 𝒱).map f.1).1 x) ((g • (GIsoCat.sphereFunctor 𝒱).map f.2).1 y)
    rw [(GIsoCat.sphereFunctor 𝒱).map_smul, (GIsoCat.sphereFunctor 𝒱).map_smul]

variable (𝒱) in
/-- The external smash product `S □ S` of the sphere `I_G`-space with itself:
`(S □ S)(V, W) = S^V ∧ S^W` (identifications the identities).
See more: Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.4. -/
def sphereExternalSmash :
    IGSpace.ExternalSmash (GIsoCat.sphereFunctor 𝒱) (GIsoCat.sphereFunctor 𝒱) where
  toBiSpace := sphereSmashBi 𝒱
  e _ _ := Homeomorph.refl _
  e_pt _ _ := rfl
  e_act _ _ _ _ _ := rfl
  e_map _ _ _ _ := rfl

end External

section ExternalFunction

open ContAction ContAction.Based GInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G] {𝒱 : Set (GInnerProductSpace.{0, 0} G)}

/-- The conjugation action fixes identities of `I_G`. -/
theorem giso_smul_id (g : G) (V : GIsoCat 𝒱) : g • 𝟙 V = 𝟙 V :=
  LinearIsometryEquiv.ext fun x => show (V.obj.act g * V.obj.act g⁻¹) x = x by
    rw [← map_mul, mul_inv_cancel, map_one]; rfl

/-- `g F(f)(x) = F(g f)(g x)` for a continuous `G`-functor `F` into `T_G`. -/
theorem act_map_eq {C : Type*} [Category C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
    [∀ X Y : C, MulAction G (X ⟶ Y)] (F : ContinuousGFunctor G C (Arrows G)) {X X' : C}
    (f : X ⟶ X') (g : G) (x : (F.obj X).obj.right.obj.V) :
    act (F.obj X').obj g ((F.map f).1 x) = (F.map (g • f)).1 (act (F.obj X).obj g x) := by
  rw [F.map_smul]
  change _ = act (F.obj X').obj g ((F.map f).1 (act (F.obj X).obj g⁻¹ (act (F.obj X).obj g x)))
  rw [← bact_mul, inv_mul_cancel, bact_one]

/-- Conjugation `h ↦ g h g⁻¹` is continuous on `T_G(A, B)`. -/
theorem continuous_arrows_smul (X X' : Arrows G) (g : G) : Continuous fun h : X ⟶ X' => g • h :=
  Continuous.subtype_mk ((ContinuousMap.continuous_postcomp _).comp
    ((ContinuousMap.continuous_precomp _).comp continuous_subtype_val)) _

/-- Postcomposition `h ↦ h ≫ k` is continuous on `T_G(A, B)`. -/
theorem continuous_arrows_postcomp {X X' X'' : Arrows G} (k : X' ⟶ X'') :
    Continuous fun h : X ⟶ X' => h ≫ k :=
  Continuous.subtype_mk ((ContinuousMap.continuous_postcomp k.1).comp continuous_subtype_val) _

/-- Over `V(U)`, `I_GT(Y, Z⟨V⟩)` is small: a transformation is determined by its components at the
indexing spaces `S ⊂ U`, every member of `V(U)` being isometric to one. -/
theorem small_natTrans {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (𝒰 : GUniverse G U) (Y : IGSpace G (𝒰.reps : Set (GInnerProductSpace.{0, 0} G)))
    (Z : IGBiSpace G (𝒰.reps : Set (GInnerProductSpace.{0, 0} G)))
    (V : GIsoCat (𝒰.reps : Set (GInnerProductSpace.{0, 0} G))) :
    Small.{0} (Y.toFunctor ⟶ Z.slice V) := by
  let ι : 𝒰.indexingSet.carrier → GIsoCat (𝒰.reps : Set (GInnerProductSpace.{0, 0} G)) := fun S =>
    ⟨𝒰.subRep S.1 S.2, S.1, S.2, LinearIsometryEquiv.refl ℝ _, fun _ _ => rfl⟩
  refine small_of_injective (f := fun α : Y.toFunctor ⟶ Z.slice V => fun S => α.app (ι S)) ?_
  intro α β h
  refine NatTrans.ext (funext fun W => ?_)
  obtain ⟨S, hS, e, -⟩ := W.mem
  let e' : W.obj ≃ₗᵢ[ℝ] (𝒰.subRep S hS) := e
  let i : W ≅ ι ⟨S, hS⟩ :=
    { hom := e', inv := e'.symm, hom_inv_id := e'.self_trans_symm
      inv_hom_id := e'.symm_trans_self }
  have key : ∀ γ : Y.toFunctor ⟶ Z.slice V,
      γ.app W = Y.map i.hom ≫ γ.app (ι ⟨S, hS⟩) ≫ (Z.slice V).map i.inv := fun γ => by
    rw [γ.naturality_assoc, ← Functor.map_comp, i.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.comp_id]
  rw [key α, key β]
  exact congrArg (fun φ => Y.map i.hom ≫ φ ≫ (Z.slice V).map i.inv) (congrFun h ⟨S, hS⟩)

/-- `(f, z) ↦ (S^f ∧ 1)(z)` is continuous on `I_G(V, V') × (S^V ∧ S^W)`. -/
theorem continuous_sphereSmashBi_left [DiscreteTopology G] (V V' W : GIsoCat 𝒱) :
    Continuous fun p : (V ⟶ V') × ((sphereSmashBi 𝒱).obj (V, W)).obj.right.obj.V =>
      ((sphereSmashBi 𝒱).map (X := (V, W)) (Y := (V', W)) (p.1, 𝟙 W)).1 p.2 := by
  have hev : Continuous fun q : (V ⟶ V') × OnePoint V.obj =>
      ((GIsoCat.sphereFunctor 𝒱).map q.1).1 q.2 :=
    continuous_eval.comp ((continuous_subtype_val.comp
      (((GIsoCat.sphereFunctor 𝒱).continuous_map V V').comp continuous_fst)).prodMk
        continuous_snd)
  refine isQuotientMap_quot_mk.continuous_lift_prod_right ?_
  exact continuous_quot_mk.comp ((hev.comp (continuous_fst.prodMk
    (continuous_fst.comp continuous_snd))).prodMk
      (((GIsoCat.sphereFunctor 𝒱).map (𝟙 W)).1.continuous.comp
        (continuous_snd.comp continuous_snd)))

variable (Y : IGSpace G 𝒱) (Z : IGBiSpace G 𝒱)

/-- `Z(f, 1) : Z⟨V⟩ → Z⟨V'⟩`. -/
def sliceMap {V V' : GIsoCat 𝒱} (f : V ⟶ V') : Z.slice V ⟶ Z.slice V' where
  app W := Z.map (X := (V, W)) (Y := (V', W)) (f, 𝟙 W)
  naturality W W' f' := by
    change Z.map (X := (V, W)) (Y := (V, W')) (𝟙 V, f') ≫ Z.map (X := (V, W')) (Y := (V', W'))
      (f, 𝟙 W') = Z.map (X := (V, W)) (Y := (V', W)) (f, 𝟙 W) ≫
        Z.map (X := (V', W)) (Y := (V', W')) (𝟙 V', f')
    rw [← Z.map_comp, ← Z.map_comp]
    congr 1

/-- The componentwise conjugate `g α` of `α : Y → Z⟨V⟩`. -/
def natSmul (V : GIsoCat 𝒱) (g : G) (α : Y.toFunctor ⟶ Z.slice V) :
    Y.toFunctor ⟶ Z.slice V where
  app W := g • α.app W
  naturality W W' f := Arrows.hom_ext fun y => by
    have hα := congrArg (fun φ => Arrows.Hom.toContinuousMap φ (act (Y.obj W).obj g⁻¹ y))
      (α.naturality (g⁻¹ • f))
    have h4 : g • ((𝟙 V, g⁻¹ • f) : (V ⟶ V) × (W ⟶ W')) = (𝟙 V, f) :=
      Prod.ext (show g • 𝟙 V = 𝟙 V from giso_smul_id g V)
        (show g • g⁻¹ • f = f from smul_inv_smul g f)
    change act (Z.obj (V, W')).obj g ((α.app W').1 (act (Y.obj W').obj g⁻¹ ((Y.map f).1 y))) =
      (Z.map (X := (V, W)) (Y := (V, W')) (𝟙 V, f)).1
        (act (Z.obj (V, W)).obj g ((α.app W).1 (act (Y.obj W).obj g⁻¹ y)))
    change (α.app W').1 ((Y.map (g⁻¹ • f)).1 _) =
      (Z.map (X := (V, W)) (Y := (V, W')) (𝟙 V, g⁻¹ • f)).1 ((α.app W).1 _) at hα
    rw [act_map_eq Y f g⁻¹ y, hα, act_map_eq Z (X := (V, W)) (X' := (V, W')) (𝟙 V, g⁻¹ • f) g]
    exact congrArg (fun q => (Z.map (X := (V, W)) (Y := (V, W')) q).1 _) h4

/-- The transformation constant at the basepoints. -/
def natPt (V : GIsoCat 𝒱) : Y.toFunctor ⟶ Z.slice V where
  app W := ⟨ContinuousMap.const _ (pt (Z.obj (V, W)).obj), rfl⟩
  naturality W W' f := Arrows.hom_ext fun _ =>
    (Z.map (X := (V, W)) (Y := (V, W')) (𝟙 V, f)).2.symm

theorem natSmul_one (V : GIsoCat 𝒱) (α : Y.toFunctor ⟶ Z.slice V) : natSmul Y Z V 1 α = α :=
  NatTrans.ext (funext fun W => one_smul G (α.app W))

theorem natSmul_mul (V : GIsoCat 𝒱) (g h : G) (α : Y.toFunctor ⟶ Z.slice V) :
    natSmul Y Z V (g * h) α = natSmul Y Z V g (natSmul Y Z V h α) :=
  NatTrans.ext (funext fun W => mul_smul g h (α.app W))

theorem natSmul_pt (V : GIsoCat 𝒱) (g : G) : natSmul Y Z V g (natPt Y Z V) = natPt Y Z V :=
  NatTrans.ext (funext fun _ => Arrows.hom_ext fun _ => bact_pt _ g)

theorem continuous_natSmul (V : GIsoCat 𝒱) (g : G) : Continuous (natSmul Y Z V g) :=
  continuous_induced_rng.2 (continuous_pi fun W => (continuous_arrows_smul _ _ g).comp
    ((continuous_apply W).comp continuous_induced_dom))

/-- `α ↦ Z(f, 1) ∘ α`. -/
def natPost {V V' : GIsoCat 𝒱} (f : V ⟶ V') (α : Y.toFunctor ⟶ Z.slice V) :
    Y.toFunctor ⟶ Z.slice V' :=
  α ≫ sliceMap Z f

theorem natPost_pt {V V' : GIsoCat 𝒱} (f : V ⟶ V') : natPost Y Z f (natPt Y Z V) = natPt Y Z V' :=
  NatTrans.ext (funext fun W => Arrows.hom_ext fun _ => (Z.map (X := (V, W)) (Y := (V', W))
    (f, 𝟙 W)).2)

theorem natPost_id (V : GIsoCat 𝒱) (α : Y.toFunctor ⟶ Z.slice V) : natPost Y Z (𝟙 V) α = α :=
  NatTrans.ext (funext fun W => by
    change α.app W ≫ Z.map (𝟙 (V, W)) = α.app W
    erw [CategoryTheory.Functor.map_id]
    exact Category.comp_id _)

theorem natPost_comp {V V' V'' : GIsoCat 𝒱} (f : V ⟶ V') (f' : V' ⟶ V'')
    (α : Y.toFunctor ⟶ Z.slice V) : natPost Y Z (f ≫ f') α = natPost Y Z f' (natPost Y Z f α) :=
  NatTrans.ext (funext fun W => by
    change α.app W ≫ Z.map (X := (V, W)) (Y := (V'', W)) (f ≫ f', 𝟙 W) =
      (α.app W ≫ Z.map (X := (V, W)) (Y := (V', W)) (f, 𝟙 W)) ≫
        Z.map (X := (V', W)) (Y := (V'', W)) (f', 𝟙 W)
    rw [Category.assoc, ← Z.map_comp]
    congr 2)

theorem natPost_smul {V V' : GIsoCat 𝒱} (f : V ⟶ V') (g : G) (α : Y.toFunctor ⟶ Z.slice V) :
    natPost Y Z (g • f) α = natSmul Y Z V' g (natPost Y Z f (natSmul Y Z V g⁻¹ α)) :=
  NatTrans.ext (funext fun W => Arrows.hom_ext fun y => by
    have h4 : g • ((f, 𝟙 W) : (V ⟶ V') × (W ⟶ W)) = (g • f, 𝟙 W) :=
      Prod.ext rfl (show g • 𝟙 W = 𝟙 W from giso_smul_id g W)
    change (Z.map (X := (V, W)) (Y := (V', W)) (g • f, 𝟙 W)).1 ((α.app W).1 y) =
      act (Z.obj (V', W)).obj g ((Z.map (X := (V, W)) (Y := (V', W)) (f, 𝟙 W)).1
        (act (Z.obj (V, W)).obj g⁻¹ ((α.app W).1 (act (Y.obj W).obj g⁻¹⁻¹
          (act (Y.obj W).obj g⁻¹ y)))))
    rw [← bact_mul, inv_inv, mul_inv_cancel, bact_one,
      act_map_eq Z (X := (V, W)) (X' := (V', W)) (f, 𝟙 W) g, ← bact_mul, mul_inv_cancel,
      bact_one]
    exact congrArg (fun q => (Z.map (X := (V, W)) (Y := (V', W)) q).1 _) h4.symm)

variable [∀ W, LocallyCompactSpace (Y.obj W).obj.right.obj.V]

theorem continuous_natPost (hZ : ∀ V V' W, Continuous fun p : (V ⟶ V') ×
      (Z.obj (V, W)).obj.right.obj.V => (Z.map (X := (V, W)) (Y := (V', W)) (p.1, 𝟙 W)).1 p.2)
    (V V' : GIsoCat 𝒱) :
    Continuous fun p : (V ⟶ V') × (Y.toFunctor ⟶ Z.slice V) => natPost Y Z p.1 p.2 := by
  refine continuous_induced_rng.2 (continuous_pi fun W => ?_)
  refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
  have hα : Continuous fun q : ((V ⟶ V') × (Y.toFunctor ⟶ Z.slice V)) ×
      (Y.obj W).obj.right.obj.V => (q.1.2.app W).1 q.2 :=
    continuous_eval.comp ((continuous_subtype_val.comp ((continuous_apply W).comp
      (continuous_induced_dom.comp (continuous_snd.comp continuous_fst)))).prodMk continuous_snd)
  exact (hZ V V' W).comp ((continuous_fst.comp continuous_fst).prodMk hα)

variable [∀ V, Small.{0} (Y.toFunctor ⟶ Z.slice V)]

variable (hZ : ∀ V V' W, Continuous fun p : (V ⟶ V') × (Z.obj (V, W)).obj.right.obj.V =>
  (Z.map (X := (V, W)) (Y := (V', W)) (p.1, 𝟙 W)).1 p.2)

/-- `F̄(Y, Z)(f) : α ↦ Z(f, 1) ∘ α`. -/
def extFunMap {V V' : GIsoCat 𝒱} (f : V ⟶ V') :
    C(Shrink.{0} (Y.toFunctor ⟶ Z.slice V), Shrink.{0} (Y.toFunctor ⟶ Z.slice V')) :=
  ⟨fun s => equivShrink _ (natPost Y Z f ((equivShrink _).symm s)),
    (Shrink.homeomorph _).continuous.comp ((continuous_natPost Y Z hZ V V').comp
      (continuous_const.prodMk (Shrink.homeomorph _).symm.continuous))⟩

theorem extFunMap_pt {V V' : GIsoCat 𝒱} (f : V ⟶ V') :
    extFunMap Y Z hZ f (equivShrink _ (natPt Y Z V)) = equivShrink _ (natPt Y Z V') := by
  change equivShrink _ (natPost Y Z f ((equivShrink _).symm (equivShrink _ (natPt Y Z V)))) = _
  rw [Equiv.symm_apply_apply, natPost_pt]

theorem extFunMap_id (V : GIsoCat 𝒱) (s : Shrink.{0} (Y.toFunctor ⟶ Z.slice V)) :
    extFunMap Y Z hZ (𝟙 V) s = s := by
  change equivShrink _ (natPost Y Z (𝟙 V) ((equivShrink _).symm s)) = s
  rw [natPost_id, Equiv.apply_symm_apply]

theorem extFunMap_comp {V V' V'' : GIsoCat 𝒱} (f : V ⟶ V') (f' : V' ⟶ V'')
    (s : Shrink.{0} (Y.toFunctor ⟶ Z.slice V)) :
    extFunMap Y Z hZ (f ≫ f') s = extFunMap Y Z hZ f' (extFunMap Y Z hZ f s) := by
  change equivShrink _ (natPost Y Z (f ≫ f') ((equivShrink _).symm s)) =
    equivShrink _ (natPost Y Z f' ((equivShrink _).symm
      (equivShrink _ (natPost Y Z f ((equivShrink _).symm s)))))
  rw [Equiv.symm_apply_apply, natPost_comp]

theorem continuous_extFunMap (V V' : GIsoCat 𝒱) :
    Continuous fun f : V ⟶ V' => extFunMap Y Z hZ f :=
  ContinuousMap.continuous_of_continuous_uncurry _
    ((Shrink.homeomorph _).continuous.comp ((continuous_natPost Y Z hZ V V').comp
      (continuous_fst.prodMk ((Shrink.homeomorph _).symm.continuous.comp continuous_snd))))

variable [DiscreteTopology G]

/-- `F̄(Y, Z)(V) = I_GT(Y, Z⟨V⟩)` (a copy in `Type`), based at the constant transformation,
`G` acting by componentwise conjugation. -/
def extFunBased (V : GIsoCat 𝒱) : Based G :=
  ofAct (Shrink.{0} (Y.toFunctor ⟶ Z.slice V)) (equivShrink _ (natPt Y Z V))
    (fun g s => equivShrink _ (natSmul Y Z V g ((equivShrink _).symm s)))
    (continuous_prod_of_discrete_left.2 fun g => (Shrink.homeomorph _).continuous.comp
      ((continuous_natSmul Y Z V g).comp (Shrink.homeomorph _).symm.continuous))
    (fun s => by simp only [natSmul_one, Equiv.apply_symm_apply])
    (fun g h s => by simp only [Equiv.symm_apply_apply, natSmul_mul])
    (fun g => by simp only [Equiv.symm_apply_apply, natSmul_pt])

/-- The `I_G`-space `F̄(Y, Z) : V ↦ I_GT(Y, Z⟨V⟩)`, `f ↦ Z(f, 1) ∘ −`. -/
def extFunIG : IGSpace G 𝒱 where
  obj V := ⟨extFunBased Y Z V⟩
  map {V V'} f := ⟨extFunMap Y Z hZ f, extFunMap_pt Y Z hZ f⟩
  map_id V := Arrows.hom_ext fun s => extFunMap_id Y Z hZ V s
  map_comp f f' := Arrows.hom_ext fun s => extFunMap_comp Y Z hZ f f' s
  continuous_map V V' := (continuous_extFunMap Y Z hZ V V').subtype_mk _
  map_smul {V V'} g f := Arrows.hom_ext fun s => by
    change equivShrink _ (natPost Y Z (g • f) ((equivShrink _).symm s)) =
      equivShrink _ (natSmul Y Z V' g ((equivShrink _).symm (equivShrink _ (natPost Y Z f
        ((equivShrink _).symm (equivShrink _ (natSmul Y Z V g⁻¹ ((equivShrink _).symm s))))))))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, natPost_smul]

/-- The external function `I_G`-space `F̄(Y, Z)`, `V ↦ I_GT(Y, Z⟨V⟩)`, for `G` discrete, `Y`
locally compact and `Z(f, 1)` jointly continuous in `f`. -/
def extFunctionObj : IGSpace.ExternalFunction Y Z where
  toIGSpace := extFunIG Y Z hZ
  e V := (Shrink.homeomorph _).symm
  e_pt V W := by
    change (((equivShrink _).symm (equivShrink _ (natPt Y Z V))).app W).1 = _
    rw [Equiv.symm_apply_apply]
    rfl
  e_act V g x W := by
    change ((equivShrink _).symm (equivShrink _ (natSmul Y Z V g ((equivShrink _).symm x)))).app W
      = _
    rw [Equiv.symm_apply_apply]
    rfl
  e_map {V V'} f x W := by
    change ((equivShrink _).symm (equivShrink _ (natPost Y Z f ((equivShrink _).symm x)))).app W
      = _
    rw [Equiv.symm_apply_apply]
    rfl

end ExternalFunction

section Forget

local notation "O(" n ")" => Matrix.orthogonalGroup (Fin n) ℝ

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
    (hexp : ∀ j, IsExpansion f (e j)) : gram f e ∈ O(k) := by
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

/-- The block sum `A ⊕ B ∈ O(k)`. -/
theorem blockSum_mem {n m k : ℕ} (h : n + m = k) {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin m) (Fin m) ℝ} (hA : A ∈ O(n)) (hB : B ∈ O(m)) :
    Matrix.reindex (finSumFinEquiv.trans (finCongr h)) (finSumFinEquiv.trans (finCongr h))
      (Matrix.fromBlocks A 0 0 B) ∈ O(k) := by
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
def rhoMat (V : 𝒰.indexingSet) (g : G) : O(nn V) :=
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

/-- `ρ_V : G →* O(n)`. -/
def rho (V : 𝒰.indexingSet) : G →* O(nn V) where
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

/-- `C₀ ∈ O(n_W)`, carrying `ℝ^{n_V} ⊕ ℝ^m` to `W` by the frames `b_V ++ c₀` and `b_W`. -/
def C0 {V W : 𝒰.indexingSet} (h : V.1 ≤ W.1) : O(nn W) :=
  ⟨gram (fr W) (ef h), gram_mem (orthonormal_ef h) fun k => expansion_of_onb (bs W) (ef_mem h k)⟩

/-- The frame condition of `PrespectrumForget.level_structureMap`. -/
def FrameCond (V W : 𝒰.indexingSet) (m : ℕ) (hm : nn V + m = nn W) (c : Fin m → U)
    (C : O(nn W)) : Prop :=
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
  simp [coordsHomeo, OrthonormalBasis.repr_apply_apply, Submodule.coe_inner]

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
    {c : Fin m → U} (hc : Orthonormal ℝ c) (hcm : ∀ j, c j ∈ W.1 ⊓ V.1ᗮ) {C : O(nn W)}
    (hC : FrameCond V W m hm c C) (x : X.obj.V.X (nn V)) (a : ↥(W.1 ⊓ V.1ᗮ))
    (ha : IsExpansion c a) :
    X.obj.V.act _ C (X.obj.V.σ _ m _ hm x (OnePoint.some fun j => inner ℝ (c j) (a : U))) =
      sm X V W h (x, OnePoint.some a) := by
  have hmm : m = cm V W := by have := cm_spec h; omega
  subst hmm
  have hexp : ∀ j, IsExpansion (cf V W) (c j) := fun j => expansion_of_onb (cb V W) (hcm j)
  let D : O(cm V W) := ⟨gram (cf V W) c, gram_mem hc hexp⟩
  let E : O(nn W) := ⟨Matrix.reindex (finSumFinEquiv.trans (finCongr hm))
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
    (by simp [IsExpansion]), X.obj.V.act_one]
  convert X.obj.V.σ_zero _ x using 3

theorem append_assoc_cast {n m p k l : ℕ} (h₁ : n + m = k) (h₂ : k + p = l)
    (h : n + (m + p) = l) (y : Fin n → ℝ) (z : Fin m → ℝ) (w : Fin p → ℝ) :
    Fin.append y (Fin.append z w) ∘ Fin.cast h.symm =
      Fin.append (Fin.append y z ∘ Fin.cast h₁.symm) w ∘ Fin.cast h₂.symm := by
  subst h₁ h₂
  have e : Fin.append y z ∘ Fin.cast (rfl : n + m = n + m).symm = Fin.append y z :=
    funext fun j => by simp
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
  let E : O(nn V₃) := ⟨Matrix.reindex (finSumFinEquiv.trans (finCongr h₂))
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
    simp [Fin.append_left, Fin.append_right, inner_add_right, z1, z2]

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
  let D : O(cm V W) := ⟨gram (cf V W) fun j => 𝒰.act g (cf V W j),
    gram_mem ((orthonormal_onb (cb V W)).comp_linearIsometryEquiv (𝒰.act g)) hexp⟩
  let E : O(nn W) := ⟨Matrix.reindex (finSumFinEquiv.trans (finCongr (cm_spec h)))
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

variable (𝒰) in
/-- The forgetful functor `U` on orthogonal `G`-spectra, packaged as an
`OrthogonalGSpectrum.PrespectrumForget` over the universe `𝒰`, in the frames
`b_V = stdOrthonormalBasis`. -/
def prespectrumForget : OrthogonalGSpectrum.PrespectrumForget 𝒰 where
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

end Forget

section Models

open ContAction ContAction.Based OrthogonalGSpectrum

/-- The sphere spectrum with the trivial `C₂`-action, an orthogonal `C₂`-spectrum. -/
def sphereGSpectrum : OrthogonalGSpectrum.{0} ℤˣ :=
  ⟨Action.trivial ℤˣ sphereSpectrum, fun n => continuous_prod_of_discrete_left.2 fun g =>
    ((Action.trivial ℤˣ sphereSpectrum).ρ g).continuous_f n⟩

/-- The sign line `σ` as a `C₂`-inner product space. -/
def signRepSpace : GInnerProductSpace.{0, 0} ℤˣ := signRealUniverse.subRep signLine.1 signLine.2

/-- The sign representation sphere `S^σ = σ ∪ {∞}`, a based `C₂`-space. -/
def signSphereSpace : Based ℤˣ := signRepSpace.sphere

instance : LocallyCompactSpace signSphereSpace.right.obj.V :=
  inferInstanceAs (LocallyCompactSpace (OnePoint signRepSpace))

/-- The tensor `S ∧ S^σ` of the sphere `C₂`-spectrum with the sign representation sphere:
levels `Sⁿ ∧ S^σ`, `C₂` acting on the `S^σ` factor.
Standard model for ht-def-tensor-and-cotensor-of-orthogonal-g-spectra-over-based-g-spa
(Mandell–May, Equivariant orthogonal spectra and S-modules, §4; Schwede, Global homotopy
theory, 3.1.19). -/
def sphereTensorSignSphere : OrthogonalGSpectrum.Tensor sphereGSpectrum signSphereSpace :=
  tensor sphereGSpectrum signSphereSpace

/-- The cotensor `F(S^σ, S)`: levels the based maps `S^σ → Sⁿ`, `C₂` acting by conjugation.
Standard model for ht-def-tensor-and-cotensor-of-orthogonal-g-spectra-over-based-g-spa
(Mandell–May, Equivariant orthogonal spectra and S-modules, §4; Schwede, Global homotopy
theory, 3.1.19). -/
def signSphereCotensorSphere : OrthogonalGSpectrum.Cotensor signSphereSpace sphereGSpectrum :=
  cotensor sphereGSpectrum signSphereSpace

/-- `V(U)` for `U = ℝ^∞ ⊕ (ℝ^∞)^σ`, as a cofinal subcollection of itself. -/
abbrev signReps : signRealUniverse.CofinalSubcollection.{0, 0, 0} := signRealUniverse.repsCofinal

/-- The sphere `C₂`-FSP `S_G : V ↦ S^V` on `V(ℝ^∞ ⊕ (ℝ^∞)^σ)`: unit the identity, product
`S^V ∧ S^W → S^{V ⊕ W}`, `a ∧ b ↦ i a + j b`.
Standard model for ht-def-functor-with-smash-product-fsp (Mandell–May, Equivariant orthogonal
spectra and S-modules, Definition 2.8). -/
def signSphereFSP : IGSpace.FSP signReps := sphereFSP signReps

/-- The unit `η : S_G → S_G` of the sphere `C₂`-FSP on `V(ℝ^∞ ⊕ (ℝ^∞)^σ)`, as a map of FSPs:
`η_V = id : S^V → S^V`, so `η ∘ η = η` and `η_{V ⊕ W} ∘ µ = µ ∘ (η_V ∧ η_W)`; the unique map of
FSPs out of the unit FSP `S_G`.
Standard model for ht-def-functor-with-smash-product-fsp (Mandell–May, Equivariant orthogonal
spectra and S-modules, Definition 2.8: the unit map of an FSP). -/
def signSphereFSPUnitHom : IGSpace.FSP.Hom signSphereFSP signSphereFSP where
  hom := 𝟙 signSphereFSP.toIGSpace
  unit_comp V := Category.comp_id (signSphereFSP.unit.app V)
  map_mul _ _ _ _ := rfl

/-- The external smash product `S □ S` of the sphere `C₂`-space `S_G : V ↦ S^V` on
`V(ℝ^∞ ⊕ (ℝ^∞)^σ)` with itself: `(S □ S)(V, W) = S^V ∧ S^W`, diagonal action.
Standard model for ht-def-external-smash-product-and-external-function-i-g-space
(Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.4). -/
def signSphereExternalSmash :
    IGSpace.ExternalSmash (GIsoCat.sphereFunctor signReps.carrier)
      (GIsoCat.sphereFunctor signReps.carrier) :=
  sphereExternalSmash signReps.carrier

instance (V : GIsoCat signReps.carrier) :
    Small.{0} ((GIsoCat.sphereFunctor signReps.carrier).toFunctor ⟶
      (sphereSmashBi signReps.carrier).slice V) :=
  small_natTrans signRealUniverse _ _ V

/-- The external function `C₂`-space `F̄(S, S □ S)` for the sphere `C₂`-space `S_G : V ↦ S^V` on
`V(ℝ^∞ ⊕ (ℝ^∞)^σ)`: `F̄(S, S □ S)(V) = I_GT(S, S^V ∧ S^−)`, `G` acting by conjugation, `f`
by postcomposition with `S^f ∧ 1`.
Standard model for ht-def-external-smash-product-and-external-function-i-g-space
(Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.4). -/
def signSphereExternalFunction :
    IGSpace.ExternalFunction (GIsoCat.sphereFunctor signReps.carrier)
      (sphereSmashBi signReps.carrier) :=
  extFunctionObj _ _ continuous_sphereSmashBi_left

/-- The forgetful functor `U` from orthogonal `C₂`-spectra to `C₂`-prespectra on the complete
universe `ℝ^∞ ⊕ (ℝ^∞)^σ`: `(U X)_V = X(dim V)` with the diagonal action through the matrices of
`C₂` on `V` in the standard frames, `σ_{V,W}(x, a) = X(C₀)(σ(x, a))`.
Standard model for ht-def-forgetful-functor-from-orthogonal-g-spectra-to-g-prespectra
(Mandell–May, Equivariant orthogonal spectra and S-modules, Definition 2.7). -/
def signPrespectrumForget : OrthogonalGSpectrum.PrespectrumForget signRealUniverse :=
  prespectrumForget signRealUniverse

end Models

end HT.Witnesses.AlgebraicTopology.Spectrum.Equivariant.Diagram.Basic
