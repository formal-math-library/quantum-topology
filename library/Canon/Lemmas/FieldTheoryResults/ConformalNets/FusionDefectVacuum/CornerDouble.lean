/-
Doubles passing along a resolution and an expectation.
-/
import Canon.Lemmas.ConformalNet.Dual.FoldedDefectVacuum
import Canon.Lemmas.FieldTheoryResults.ConformalNets.InterchangeResolution
import Canon.Lemmas.VonNeumann.ConjugateBimodule.Standard
import Canon.Lemmas.VonNeumann.StandardForm.Existence

/-!
# Doubles pass along a resolution and an expectation

Let `ρ` represent an algebra `P` on `K`, let a family of intertwiners resolve `K` into the space
of `P`, and let a spatial expectation carry the commutant of the image of `P` onto a subalgebra
`N`. Put the two spaces side by side. The commutant of `P` on the sum has the two corners `N` and
`P'` with expectations onto them, so for a vector separating it both standard forms sit inside its
standard space, compatibly with the conjugations. The resolution carries the first into copies of
the second, and an extension of the actions of an interval to its double is carried back.

## Main results

* `VonNeumannAlgebra.map_right_of_expectation`: an expectation carries conjugations into
  conjugations.
* `FieldTheoryResults.ConformalNets.exists_resolution_standard`: the resolution of the standard spaces.
* `FieldTheoryResults.ConformalNets.extendsToDouble_of_expectation`: the double passes to `N`.
-/

open Filter Topology VonNeumannAlgebra TomitaTakesaki
open scoped InnerProductSpace ENNReal

noncomputable section

namespace VonNeumannAlgebra

variable {H K Z : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]

omit [CompleteSpace K] [CompleteSpace Z] in
/-- An isometry and an injection of indices embed the square-summable families. -/
theorem exists_embedding_families {α β : Type} {g : α → β} (hg : Function.Injective g)
    (i : K →ₗᵢ[ℂ] Z) :
    ∃ e : lp (fun _ : α => K) 2 →ₗᵢ[ℂ] lp (fun _ : β => Z) 2,
      (∀ u a, e u (g a) = i (u a)) ∧ (∀ u b, b ∉ Set.range g → e u b = 0) ∧
        ∀ u w, ⟪e u, w⟫_ℂ = ∑' a, ⟪i (u a), w (g a)⟫_ℂ := by
  let E : lp (fun _ : α => K) 2 → β → Z := fun u => Function.extend g (fun a => i (u a)) 0
  have hE : ∀ u a, E u (g a) = i (u a) := fun u a => hg.extend_apply _ _ a
  have hE0 : ∀ u b, b ∉ Set.range g → E u b = 0 := fun u b hb =>
    Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hb ⟨a, ha⟩
  have hsum : ∀ u, HasSum (fun b => ‖E u b‖ ^ 2) (‖u‖ ^ 2) := fun u => by
    refine (hg.hasSum_iff fun b hb => ?_).1 ?_
    · rw [hE0 u b hb, norm_zero, zero_pow two_ne_zero]
    · simp only [Function.comp_def, hE, i.norm_map]
      simpa using lp.hasSum_norm (by norm_num) u
  have hmem : ∀ u, Memℓp (E u) 2 := fun u => memℓp_gen <| by simpa using (hsum u).summable
  let e₀ : lp (fun _ : α => K) 2 →ₗ[ℂ] lp (fun _ : β => Z) 2 :=
    { toFun := fun u => ⟨E u, hmem u⟩
      map_add' := fun u v => lp.ext (funext fun b => by
        show E (u + v) b = E u b + E v b
        by_cases hb : b ∈ Set.range g
        · obtain ⟨a, rfl⟩ := hb
          rw [hE, hE, hE, lp.coeFn_add, Pi.add_apply, map_add]
        · rw [hE0 _ b hb, hE0 _ b hb, hE0 _ b hb, add_zero])
      map_smul' := fun c u => lp.ext (funext fun b => by
        show E (c • u) b = c • E u b
        by_cases hb : b ∈ Set.range g
        · obtain ⟨a, rfl⟩ := hb
          rw [hE, hE, lp.coeFn_smul, Pi.smul_apply, map_smul]
        · rw [hE0 _ b hb, hE0 _ b hb, smul_zero]) }
  refine ⟨⟨e₀, fun u => ?_⟩, hE, hE0, fun u w => ?_⟩
  · have h1 : HasSum (fun b => ‖e₀ u b‖ ^ 2) (‖e₀ u‖ ^ 2) := by
      simpa using lp.hasSum_norm (by norm_num) (e₀ u)
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (h1.unique (hsum u))
  · rw [lp.inner_eq_tsum]
    refine ((hg.tsum_eq fun b hb => ?_).symm).trans (tsum_congr fun a => ?_)
    · by_contra hb'
      refine hb ?_
      show ⟪E u b, w b⟫_ℂ = 0
      rw [hE0 u b hb', inner_zero_left]
    · show ⟪E u (g a), w (g a)⟫_ℂ = _
      rw [hE]

/-- A family separating an algebra gives a standard form inside the square-summable families,
with the family as a cyclic separating vector of the cone. -/
theorem exists_standardForm_orbit (M : VonNeumannAlgebra Z) {γ : Type}
    (ζ : lp (fun _ : γ => Z) 2) (hsep : ∀ x ∈ M, (∀ c, x (ζ c) = 0) → x = 0) :
    ∃ (S : StandardForm M) (v : S.space →ₗᵢ[ℂ] lp (fun _ : γ => Z) 2) (Ω : S.space),
      Ω ∈ S.cone ∧ IsCyclicSeparating S.algebra Ω ∧
      (∀ (x : M.toStarSubalgebra) (c : γ), v (S.rep x Ω) c = (x : Z →L[ℂ] Z) (ζ c)) ∧
      ∀ (x : M.toStarSubalgebra) (u : S.space) (c : γ),
        v (S.rep x u) c = (x : Z →L[ℂ] Z) (v u c) := by
  let g : M.toStarSubalgebra →⋆ₐ[ℂ] (lp (fun _ : γ => Z) 2 →L[ℂ] lp (fun _ : γ => Z) 2) :=
    (Bicommutant.ampStarAlgHom γ).comp M.toStarSubalgebra.subtype
  have hg : IsNormalMap fun x => g x := isNormalMap_ampCLM M γ
  let L : M.toStarSubalgebra →ₗ[ℂ] lp (fun _ : γ => Z) 2 :=
    (ContinuousLinearMap.apply ℂ _ ζ).toLinearMap.comp g.toAlgHom.toLinearMap
  let O := (LinearMap.range L).topologicalClosure
  have : CompleteSpace O := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hinv : ∀ x, ∀ u ∈ O, g x u ∈ O := fun x =>
    Submodule.topologicalClosure_minimal (t := O.comap (g x).toLinearMap) _
      (by
        rintro _ ⟨y, rfl⟩
        refine Submodule.le_topologicalClosure _ ⟨x * y, ?_⟩
        show g (x * y) ζ = g x (g y ζ)
        rw [map_mul]
        rfl)
      ((Submodule.isClosed_topologicalClosure _).preimage (g x).continuous)
  obtain ⟨π, hπ, hπW⟩ := exists_rep_of_isometry (S := (M : Set (Z →L[ℂ] Z)))
    (fun x hx => subset_generated _ hx) g hg O.subtypeₗᵢ fun s hs =>
      ⟨⟨s, hs⟩, rfl, fun u => ⟨⟨⟨_, hinv _ _ u.2⟩, rfl⟩, ⟨⟨_, hinv _ _ u.2⟩, rfl⟩⟩⟩
  let Ω : O := ⟨ζ, Submodule.le_topologicalClosure _ ⟨1, by
    show g 1 ζ = ζ
    rw [map_one]
    rfl⟩⟩
  have hval : ∀ (x : M.toStarSubalgebra) (u : O) (c : γ),
      ((π x u : O) : lp (fun _ : γ => Z) 2) c =
        (x : Z →L[ℂ] Z) ((u : lp (fun _ : γ => Z) 2) c) :=
    fun x u c => congrArg (fun w : lp (fun _ : γ => Z) 2 => w c) (hπW x u)
  have hzero : ∀ x : M.toStarSubalgebra, π x Ω = 0 → x = 0 := fun x hx => by
    refine Subtype.ext (hsep x x.2 fun c => ?_)
    have h := hval x Ω c
    rw [hx] at h
    exact h.symm
  have hinj : Function.Injective π := (injective_iff_map_eq_zero π).2 fun x hx => hzero x <| by
    rw [hx, zero_apply]
  have hd : Dense ((fun x : O →L[ℂ] O => x Ω) '' (IsNormalMap.range π hπ : Set (O →L[ℂ] O))) := by
    refine Subtype.dense_iff.2 fun u hu => ?_
    have hu' : u ∈ closure (LinearMap.range L : Set (lp (fun _ : γ => Z) 2)) := hu
    refine closure_mono ?_ hu'
    rintro _ ⟨x, rfl⟩
    exact ⟨π x Ω, ⟨π x, ⟨x, rfl⟩, rfl⟩, hπW x Ω⟩
  have hsep' : ∀ y ∈ IsNormalMap.range π hπ, y Ω = 0 → y = 0 := fun y hy h0 => by
    obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 hy
    rw [hzero x h0, map_zero]
  have hΩ := IsCyclicSeparating.of_separating hd hsep'
  let S : StandardForm M := hΩ.standardForm.pullback (IsNormalMap.toRange π hπ)
    ⟨fun x y h => hinj (congrArg Subtype.val h), IsNormalMap.toRange_surjective π hπ⟩
  exact ⟨S, O.subtypeₗᵢ, Ω, hΩ.self_mem_naturalCone,
    IsCyclicSeparating.of_separating
      (hd.mono (by
        rintro _ ⟨y, hy, rfl⟩
        obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 hy
        exact ⟨S.rep x, S.rep_mem_algebra x, rfl⟩))
      (fun y hy h0 => by
        obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 hy
        exact hsep' _ (IsNormalMap.mem_range.2 ⟨x, rfl⟩) h0),
    fun x c => hval x Ω c, hval⟩

/-- **An expectation carries conjugations into conjugations.** If an isometry of standard spaces
carries the orbit of one cyclic separating vector of the cone into that of another along `ι`, and
its adjoint carries the second orbit back along `E`, both compatibly with adjoints, then it
intertwines the conjugations and the right actions. -/
theorem map_right_of_expectation {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}
    (S₁ : StandardForm N) (S : StandardForm M) {Ω₁ : S₁.space} {Ω : S.space}
    (hc₁ : Ω₁ ∈ S₁.cone) (hΩ₁ : IsCyclicSeparating S₁.algebra Ω₁)
    (hc : Ω ∈ S.cone) (hΩ : IsCyclicSeparating S.algebra Ω) (v : S₁.space →ₗᵢ[ℂ] S.space)
    (ι : N.toStarSubalgebra → M.toStarSubalgebra) (hι : ∀ n, ι (star n) = star (ι n))
    (hv : ∀ n u, v (S₁.rep n u) = S.rep (ι n) (v u))
    (hvΩ : ∀ n, v (S₁.rep n Ω₁) = S.rep (ι n) Ω)
    (E : M.toStarSubalgebra → N.toStarSubalgebra)
    (hE : ∀ m, IsSelfAdjoint m → IsSelfAdjoint (E m))
    (hinner : ∀ n m, ⟪v (S₁.rep n Ω₁), S.rep m Ω⟫_ℂ = ⟪S₁.rep n Ω₁, S₁.rep (E m) Ω₁⟫_ℂ) :
    (∀ u, v (S₁.J u) = S.J (v u)) ∧
      ∀ n u, v ((S₁.right n).unop u) = (S.right (ι n)).unop (v u) := by
  have hsa : ∀ {G L : Type} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
      [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L] {Q : VonNeumannAlgebra G}
      (π : Q.toStarSubalgebra →⋆ₐ[ℂ] (L →L[ℂ] L)) (q : Q.toStarSubalgebra),
      IsSelfAdjoint q → IsSelfAdjoint (π q) := fun π q hq => by
    rw [isSelfAdjoint_iff, ← map_star, hq.star_eq]
  have hadj : ∀ m, v.toContinuousLinearMap.adjoint (S.rep m Ω) = S₁.rep (E m) Ω₁ := fun m => by
    refine ext_inner_left ℂ fun u => ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    refine congrFun (Continuous.ext_on hΩ₁.dense
      (v.toContinuousLinearMap.continuous.inner continuous_const)
      (continuous_id.inner continuous_const) ?_) u
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨n, rfl⟩ := IsNormalMap.mem_range.1 ha
    exact hinner n m
  have hJ : ∀ u, v (S₁.J u) = S.J (v u) := fun u => by
    rw [S₁.J_eq_modular hc₁ hΩ₁, S.J_eq_modular hc hΩ]
    refine IsCyclicSeparating.map_J hΩ₁ hΩ (v := v.toContinuousLinearMap) (fun a ha has => ?_)
      (fun b hb hbs => ?_) u
    · obtain ⟨n, rfl⟩ := IsNormalMap.mem_range.1 ha
      have hn : IsSelfAdjoint n := S₁.rep_injective (by rw [map_star]; exact has)
      show v (S₁.rep n Ω₁) ∈ hΩ.subspace.carrier
      rw [hvΩ]
      refine hΩ.apply_mem_subspace (S.rep_mem_algebra _) (hsa S.rep _ ?_)
      rw [isSelfAdjoint_iff, ← hι, hn.star_eq]
    · obtain ⟨m, rfl⟩ := IsNormalMap.mem_range.1 hb
      have hm : IsSelfAdjoint m := S.rep_injective (by rw [map_star]; exact hbs)
      rw [hadj]
      exact hΩ₁.apply_mem_subspace (S₁.rep_mem_algebra _) (hsa S₁.rep _ (hE m hm))
  refine ⟨hJ, fun n u => ?_⟩
  rw [S₁.right_apply, S.right_apply, hJ, hv, hJ, hι]

/-- A separable space has a square-summable family with dense span, indeed with dense range up to
scalars: operators agreeing on it agree. -/
theorem exists_separating_family (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [TopologicalSpace.SeparableSpace K] :
    ∃ ξ : lp (fun _ : ℕ => K) 2, ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      (a b : K →L[ℂ] F), (∀ n, a (ξ n) = b (ξ n)) → a = b := by
  let e : ℕ → K := TopologicalSpace.denseSeq K
  let c : ℕ → ℝ := fun n => (1 / 2) ^ n / (1 + ‖e n‖)
  have hc : ∀ n, 0 < c n := fun n => by positivity
  have hle : ∀ n, ‖(c n : ℂ) • e n‖ ≤ (1 / 2) ^ n := fun n => by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hc n), div_mul_eq_mul_div]
    exact div_le_of_le_mul₀ (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (e n)]) (by positivity))
  refine ⟨⟨fun n => (c n : ℂ) • e n, memℓp_gen ?_⟩, fun {F} _ _ a b h => ?_⟩
  · refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) summable_geometric_two
    rw [show ((2 : ℝ≥0∞)).toReal = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hle n) 2).trans
      (pow_le_of_le_one (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) two_ne_zero)
  · refine ContinuousLinearMap.coeFn_injective (Continuous.ext_on
      (TopologicalSpace.denseRange_denseSeq K) a.continuous b.continuous ?_)
    rintro _ ⟨n, rfl⟩
    have h' : a ((c n : ℂ) • e n) = b ((c n : ℂ) • e n) := h n
    rw [map_smul, map_smul] at h'
    exact smul_right_injective F (Complex.ofReal_ne_zero.2 (hc n).ne') h'

omit [CompleteSpace H] [CompleteSpace Z] in
/-- An isometry whose values on a dense set lie in the range of another factors through it. -/
theorem exists_isometry_factor (v : K →ₗᵢ[ℂ] Z) (w : H →ₗᵢ[ℂ] Z) {Ω : H} {S : Set (H →L[ℂ] H)}
    (hd : Dense ((fun x : H →L[ℂ] H => x Ω) '' S)) (h : ∀ a ∈ S, ∃ u, v u = w (a Ω)) :
    ∃ f : H →ₗᵢ[ℂ] K, ∀ x, v (f x) = w x := by
  have hmem : ∀ x, w x ∈ LinearMap.range v.toLinearMap := fun x =>
    hd.induction (by rintro _ ⟨a, ha, rfl⟩; exact h a ha)
      ((v.isometry.isClosedEmbedding.isClosed_range).preimage w.continuous) x
  choose f hf using hmem
  refine ⟨⟨⟨⟨f, fun x y => v.injective ?_⟩, fun c x => v.injective ?_⟩, fun x => ?_⟩, hf⟩
  · show v (f (x + y)) = v (f x + f y)
    rw [map_add]
    exact (hf _).trans ((map_add w x y).trans (congrArg₂ (· + ·) (hf x).symm (hf y).symm))
  · show v (f (c • x)) = v (c • f x)
    rw [map_smul]
    exact (hf _).trans ((map_smul w c x).trans (congrArg (c • ·) (hf x).symm))
  · show ‖f x‖ = ‖x‖
    exact (v.norm_map _).symm.trans ((congrArg norm (hf x)).trans (w.norm_map x))

omit [CompleteSpace Z] in
/-- Along amplifications, a family of operators with `∑ (t i)⋆ (t i) = q⋆ q` keeps that law. -/
theorem hasSum_norm_sq_amp {γ ι : Type} {t : ι → (Z →L[ℂ] Z)} {q : Z →L[ℂ] Z}
    (h : ∀ z, HasSum (fun i => ‖t i z‖ ^ 2) (‖q z‖ ^ 2)) (u : lp (fun _ : γ => Z) 2) :
    HasSum (fun i => ‖ampCLM (t i) u‖ ^ 2) (‖ampCLM q u‖ ^ 2) := by
  have hl : ∀ x : Z →L[ℂ] Z, HasSum (fun c => ‖x (u c)‖ ^ 2) (‖ampCLM x u‖ ^ 2) := fun x => by
    have h1 : HasSum (fun c => ‖ampCLM x u c‖ ^ 2) (‖ampCLM x u‖ ^ 2) := by
      simpa using lp.hasSum_norm (by norm_num) (ampCLM x u)
    exact h1
  let F : γ × ι → ℝ := fun p => ‖t p.2 (u p.1)‖ ^ 2
  have hF : Summable F := (summable_prod_of_nonneg fun p => sq_nonneg _).2
    ⟨fun c => (h (u c)).summable,
      (hl q).summable.congr fun c => (h (u c)).tsum_eq.symm⟩
  have h1 : (∑' p, F p) = ‖ampCLM q u‖ ^ 2 :=
    (hF.hasSum.prod_fiberwise fun c => h (u c)).unique (hl q)
  have h2 : HasSum (F ∘ Equiv.prodComm ι γ) (‖ampCLM q u‖ ^ 2) :=
    (Equiv.prodComm ι γ).hasSum_iff.2 (h1 ▸ hF.hasSum)
  exact h2.prod_fiberwise fun i => hl (t i)

/-- The standard form of a corner algebra sits inside the standard form of the whole one. -/
theorem exists_subStandardForm {M : VonNeumannAlgebra Z} (S : StandardForm M) {γ : Type}
    (vS : S.space →ₗᵢ[ℂ] lp (fun _ : γ => Z) 2) {Ω : S.space} (hc : Ω ∈ S.cone)
    (hΩ : IsCyclicSeparating S.algebra Ω)
    (hvS : ∀ (x : M.toStarSubalgebra) u c, vS (S.rep x u) c = (x : Z →L[ℂ] Z) (vS u c))
    (Q : VonNeumannAlgebra K) {α : Type} (ζ' : lp (fun _ : α => K) 2)
    (hsep : ∀ q ∈ Q, (∀ a, q (ζ' a) = 0) → q = 0) {g : α → γ} (hg : Function.Injective g)
    (i : K →ₗᵢ[ℂ] Z) (p : Z →L[ℂ] K) (hp : p = i.toContinuousLinearMap.adjoint)
    (hpi : ∀ v, p (i v) = v) (hζ : ∀ a, vS Ω (g a) = i (ζ' a))
    (hζ0 : ∀ b, b ∉ Set.range g → p (vS Ω b) = 0)
    (ι : Q.toStarSubalgebra → M.toStarSubalgebra)
    (hι : ∀ q : Q.toStarSubalgebra,
      (ι q : Z →L[ℂ] Z) = i.toContinuousLinearMap ∘L (q : K →L[ℂ] K) ∘L p)
    (E : M.toStarSubalgebra → Q.toStarSubalgebra)
    (hEs : ∀ m, IsSelfAdjoint m → IsSelfAdjoint (E m))
    (hE : ∀ (q : Q.toStarSubalgebra) (m : M.toStarSubalgebra),
      ∑' a, ⟪(q : K →L[ℂ] K) (ζ' a), p ((m : Z →L[ℂ] Z) (i (ζ' a)))⟫_ℂ =
        ∑' a, ⟪(q : K →L[ℂ] K) (ζ' a), (E m : K →L[ℂ] K) (ζ' a)⟫_ℂ) :
    ∃ (S' : StandardForm Q) (v : S'.space →ₗᵢ[ℂ] S.space) (Ω' : S'.space),
      Ω' ∈ S'.cone ∧ (∀ q, v (S'.rep q Ω') = S.rep (ι q) Ω) ∧
      (∀ u, v (S'.J u) = S.J (v u)) ∧ (∀ q u, v (S'.rep q u) = S.rep (ι q) (v u)) ∧
      ∀ q u, v ((S'.right q).unop u) = (S.right (ι q)).unop (v u) := by
  have hin : ∀ w z, ⟪i w, z⟫_ℂ = ⟪w, p z⟫_ℂ := fun w z => by
    rw [hp, ContinuousLinearMap.adjoint_inner_right]
    rfl
  obtain ⟨S', u', Ω', hc', hΩ', hu'Ω, hu'⟩ := exists_standardForm_orbit Q ζ' hsep
  obtain ⟨e, he, he0, hei⟩ := exists_embedding_families hg i
  have hιc : ∀ (q : Q.toStarSubalgebra) z, (ι q : Z →L[ℂ] Z) z = i ((q : K →L[ℂ] K) (p z)) :=
    fun q z => by rw [hι]; rfl
  have hblock : ∀ q, vS (S.rep (ι q) Ω) = e (u' (S'.rep q Ω')) := fun q =>
    lp.ext (funext fun b => by
      rw [hvS, hιc]
      by_cases hb : b ∈ Set.range g
      · obtain ⟨a, rfl⟩ := hb
        rw [hζ, hpi, he, hu'Ω]
      · rw [hζ0 b hb, map_zero, map_zero, he0 _ b hb])
  obtain ⟨v, hv⟩ := exists_isometry_factor vS (e.comp u') hΩ'.dense fun a ha => by
    obtain ⟨q, rfl⟩ := IsNormalMap.mem_range.1 ha
    exact ⟨_, hblock q⟩
  have hrep : ∀ q u, v (S'.rep q u) = S.rep (ι q) (v u) := fun q u =>
    vS.injective (lp.ext (funext fun b => by
      rw [hvS, hv, hv, hιc]
      show e (u' (S'.rep q u)) b = i ((q : K →L[ℂ] K) (p (e (u' u) b)))
      by_cases hb : b ∈ Set.range g
      · obtain ⟨a, rfl⟩ := hb
        rw [he, he, hpi, hu']
      · rw [he0 _ b hb, he0 _ b hb, map_zero, map_zero, map_zero]))
  have hvΩ : ∀ q, v (S'.rep q Ω') = S.rep (ι q) Ω := fun q =>
    vS.injective ((hv _).trans (hblock q).symm)
  have hιs : ∀ q, ι (star q) = star (ι q) := fun q => Subtype.ext <| by
    rw [StarMemClass.coe_star, hι, hι, StarMemClass.coe_star]
    simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp, hp,
      ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc]
  have hinner : ∀ q m, ⟪v (S'.rep q Ω'), S.rep m Ω⟫_ℂ =
      ⟪S'.rep q Ω', S'.rep (E m) Ω'⟫_ℂ := fun q m => by
    rw [← vS.inner_map_map, hv, ← u'.inner_map_map (S'.rep q Ω')]
    show ⟪e (u' (S'.rep q Ω')), vS (S.rep m Ω)⟫_ℂ = _
    rw [hei, lp.inner_eq_tsum]
    refine (tsum_congr fun a => ?_).trans ((hE q m).trans (tsum_congr fun a => ?_))
    · rw [hin, hu'Ω, hvS, hζ]
    · rw [hu'Ω, hu'Ω]
  obtain ⟨hJ, hr⟩ := map_right_of_expectation S' S hc' hΩ' hc hΩ v ι hιs hrep hvΩ E hEs hinner
  exact ⟨S', v, Ω', hc', hvΩ, hJ, hrep, hr⟩

/-- **Copies of one corner resolve another.** Two corners of a standard form are given, with their
standard forms inside it, and elements `t i` between them with `∑ (t i)⋆ t i` the first unit.
Then left and right multiplication by the `t i` resolve the standard space of the first corner
into that of the second, compatibly with the elements that the `t i` intertwine. -/
theorem exists_resolution_corner {M : VonNeumannAlgebra Z} (S : StandardForm M) {Ω : S.space}
    (hc : Ω ∈ S.cone) (hΩ : IsCyclicSeparating S.algebra Ω) {N : VonNeumannAlgebra K}
    {Q : VonNeumannAlgebra H} (S₁ : StandardForm N) (S₀ : StandardForm Q) {Ω₀ : S₀.space}
    (hc₀ : Ω₀ ∈ S₀.cone) (v₁ : S₁.space →ₗᵢ[ℂ] S.space) (v₀ : S₀.space →ₗᵢ[ℂ] S.space)
    (ι₁ : N.toStarSubalgebra → M.toStarSubalgebra) (ι₀ : Q.toStarSubalgebra → M.toStarSubalgebra)
    (hι₀ : star (ι₀ 1) = ι₀ 1)
    (hJ₁ : ∀ u, v₁ (S₁.J u) = S.J (v₁ u)) (hJ₀ : ∀ u, v₀ (S₀.J u) = S.J (v₀ u))
    (hv₀Ω : ∀ q, v₀ (S₀.rep q Ω₀) = S.rep (ι₀ q) Ω)
    (hrep₁ : ∀ n u, v₁ (S₁.rep n u) = S.rep (ι₁ n) (v₁ u))
    (hrep₀ : ∀ q u, v₀ (S₀.rep q u) = S.rep (ι₀ q) (v₀ u))
    (hright₁ : ∀ n u, v₁ ((S₁.right n).unop u) = (S.right (ι₁ n)).unop (v₁ u))
    (hright₀ : ∀ q u, v₀ ((S₀.right q).unop u) = (S.right (ι₀ q)).unop (v₀ u))
    (hcor : ∀ y, ∃ q, ι₀ q = ι₀ 1 * y * ι₀ 1) {ι : Type} (t : ι → M.toStarSubalgebra)
    (hts : ∀ i, ι₀ 1 * t i = t i)
    (ht : ∀ u, HasSum (fun i => ‖S.rep (t i) u‖ ^ 2) (‖S.rep (ι₁ 1) u‖ ^ 2)) :
    ∃ r : ι × ι → (S₁.space →L[ℂ] S₀.space), FieldTheoryResults.ConformalNets.IsResolution r ∧
      ∀ n q, (∀ i, t i * ι₁ n = ι₀ q * t i) → (∀ i, ι₁ n * star (t i) = star (t i) * ι₀ q) →
        ∀ j, r j ∘L S₁.rep n = S₀.rep q ∘L r j ∧
          r j ∘L (S₁.right n).unop = (S₀.right q).unop ∘L r j := by
  have hrr : ∀ a b u, (S.right a).unop (S.rep b u) = S.rep b ((S.right a).unop u) := fun a b u =>
    (DFunLike.congr_fun ((S.mem_commutant _).2 ⟨a, rfl⟩ _ ⟨b, rfl⟩) u).symm
  have hmulr : ∀ a b u, (S.right (a * b)).unop u = (S.right b).unop ((S.right a).unop u) :=
    fun a b u => by rw [map_mul, MulOpposite.unop_mul]; rfl
  have hmull : ∀ a b u, S.rep (a * b) u = S.rep a (S.rep b u) :=
    fun a b u => by rw [map_mul]; rfl
  have hfix : (S.right (ι₀ 1)).unop Ω = S.rep (ι₀ 1) Ω := by
    rw [S.right_apply, hι₀, S.J_of_mem_cone Ω hc, ← hv₀Ω, map_one, one_apply_eq_self, ← hJ₀,
      S₀.J_of_mem_cone Ω₀ hc₀]
  have hcorner : ∀ u, ∃ u', v₀ u' = S.rep (ι₀ 1) ((S.right (ι₀ 1)).unop u) := fun u => by
    refine hΩ.dense.induction ?_ (v₀.isometry.isClosedEmbedding.isClosed_range.preimage
      (S.rep (ι₀ 1) ∘L (S.right (ι₀ 1)).unop).continuous) u
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨y, rfl⟩ := IsNormalMap.mem_range.1 hy
    obtain ⟨q, hq⟩ := hcor y
    refine ⟨S₀.rep q Ω₀, ?_⟩
    show _ = S.rep (ι₀ 1) ((S.right (ι₀ 1)).unop (S.rep y Ω))
    rw [hv₀Ω, hrr, hfix, ← hmull, ← hmull, hq]
  let R : ι × ι → (S₁.space →L[ℂ] S.space) := fun j =>
    S.rep (t j.2) ∘L (S.right (star (t j.1))).unop ∘L v₁.toContinuousLinearMap
  have hR : ∀ j u, R j u = S.rep (t j.2) ((S.right (star (t j.1))).unop (v₁ u)) := fun _ _ => rfl
  have hts' : ∀ i, star (t i) * ι₀ 1 = star (t i) := fun i => by
    have h1 := congrArg star (hts i)
    rwa [star_mul, hι₀] at h1
  let r : ι × ι → (S₁.space →L[ℂ] S₀.space) := fun j => v₀.toContinuousLinearMap.adjoint ∘L R j
  have hr : ∀ j u, v₀ (r j u) = R j u := fun j u => by
    obtain ⟨u', hu'⟩ := hcorner (R j u)
    have e : v₀ u' = R j u := by
      rw [hu', hR, hrr, ← hmull, ← hmulr, hts, hts']
    show v₀ (v₀.toContinuousLinearMap.adjoint (R j u)) = R j u
    rw [← e]
    exact congrArg v₀ (DFunLike.congr_fun
      ((v₀.toContinuousLinearMap.norm_map_iff_adjoint_comp_self).1 v₀.norm_map) u')
  have hq₁ : ∀ u, S.rep (ι₁ 1) (v₁ u) = v₁ u := fun u => by
    rw [← hrep₁, map_one, one_apply_eq_self]
  refine ⟨r, FieldTheoryResults.ConformalNets.IsResolution.of_hasSum fun u => ?_,
    fun n q h h' j => ⟨?_, ?_⟩⟩
  · have hnorm : ∀ j, ‖r j u‖ = ‖R j u‖ := fun j => by rw [← hr, LinearIsometry.norm_map]
    simp only [hnorm]
    let w : ι → S.space := fun j => (S.right (star (t j))).unop (v₁ u)
    have hw : ∀ j, S.rep (ι₁ 1) (w j) = w j := fun j => by
      show S.rep (ι₁ 1) ((S.right (star (t j))).unop (v₁ u)) = _
      rw [← hrr, hq₁]
    have hfib : ∀ j, HasSum (fun i => ‖R (j, i) u‖ ^ 2) (‖w j‖ ^ 2) := fun j => by
      have h1 := ht (w j)
      rw [hw] at h1
      exact h1
    have hw2 : HasSum (fun j => ‖w j‖ ^ 2) (‖u‖ ^ 2) := by
      have h1 := ht (S.J (v₁ u))
      have e1 : ∀ j, ‖S.rep (t j) (S.J (v₁ u))‖ = ‖w j‖ := fun j => by
        show _ = ‖(S.right (star (t j))).unop (v₁ u)‖
        rw [S.right_apply, star_star, LinearIsometryEquiv.norm_map]
      have e2 : ‖S.rep (ι₁ 1) (S.J (v₁ u))‖ = ‖u‖ := by
        rw [← hJ₁, hq₁, hJ₁, LinearIsometryEquiv.norm_map, v₁.norm_map]
      simpa only [e1, e2] using h1
    have hs : Summable fun j : ι × ι => ‖R j u‖ ^ 2 :=
      (summable_prod_of_nonneg fun j => sq_nonneg _).2 ⟨fun j => (hfib j).summable,
        hw2.summable.congr fun j => (hfib j).tsum_eq.symm⟩
    convert hs.hasSum using 1
    exact hw2.unique (hs.hasSum.prod_fiberwise hfib)
  · refine ContinuousLinearMap.ext fun u => v₀.injective ?_
    show v₀ (r j (S₁.rep n u)) = v₀ (S₀.rep q (r j u))
    rw [hrep₀, hr, hr, hR, hR, hrep₁, hrr, ← hmull, ← hmull, h]
  · refine ContinuousLinearMap.ext fun u => v₀.injective ?_
    show v₀ (r j ((S₁.right n).unop u)) = v₀ ((S₀.right q).unop (r j u))
    rw [hright₀, hr, hr, hR, hR, hright₁, hrr, ← hmulr, ← hmulr, h']

end VonNeumannAlgebra

namespace FieldTheoryResults.ConformalNets

open ConformalNet

/-- Two Hilbert spaces side by side. -/
theorem exists_sum_space (K X : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X] :
    ∃ (Z : Type) (_ : NormedAddCommGroup Z) (_ : InnerProductSpace ℂ Z) (_ : CompleteSpace Z)
      (i₁ : K →ₗᵢ[ℂ] Z) (i₂ : X →ₗᵢ[ℂ] Z) (p₁ : Z →L[ℂ] K) (p₂ : Z →L[ℂ] X),
      p₁ = i₁.toContinuousLinearMap.adjoint ∧ p₂ = i₂.toContinuousLinearMap.adjoint ∧
      (∀ v, p₁ (i₁ v) = v) ∧ (∀ w, p₂ (i₂ w) = w) ∧ (∀ w, p₁ (i₂ w) = 0) ∧
      (∀ v, p₂ (i₁ v) = 0) ∧ ∀ z, i₁ (p₁ z) + i₂ (p₂ z) = z := by
  let i₁ : K →ₗᵢ[ℂ] WithLp 2 (K × X) :=
    ⟨(WithLp.linearEquiv 2 ℂ (K × X)).symm.toLinearMap ∘ₗ LinearMap.inl ℂ K X, fun v => by
      show ‖WithLp.toLp 2 (v, (0 : X))‖ = ‖v‖
      simp⟩
  let i₂ : X →ₗᵢ[ℂ] WithLp 2 (K × X) :=
    ⟨(WithLp.linearEquiv 2 ℂ (K × X)).symm.toLinearMap ∘ₗ LinearMap.inr ℂ K X, fun v => by
      show ‖WithLp.toLp 2 ((0 : K), v)‖ = ‖v‖
      simp⟩
  have h1 : ∀ z, i₁.toContinuousLinearMap.adjoint z = z.fst := fun z =>
    ext_inner_left ℂ fun v => by
      rw [ContinuousLinearMap.adjoint_inner_right]
      show ⟪WithLp.toLp 2 (v, (0 : X)), z⟫_ℂ = _
      simp [WithLp.prod_inner_apply]
  have h2 : ∀ z, i₂.toContinuousLinearMap.adjoint z = z.snd := fun z =>
    ext_inner_left ℂ fun v => by
      rw [ContinuousLinearMap.adjoint_inner_right]
      show ⟪WithLp.toLp 2 ((0 : K), v), z⟫_ℂ = _
      simp [WithLp.prod_inner_apply]
  refine ⟨WithLp 2 (K × X), inferInstance, inferInstance, inferInstance, i₁, i₂, _, _, rfl, rfl,
    fun v => (h1 _).trans rfl, fun w => (h2 _).trans rfl, fun w => (h1 _).trans rfl,
    fun v => (h2 _).trans rfl, fun z => ?_⟩
  rw [h1, h2]
  show WithLp.toLp 2 (z.fst, (0 : X)) + WithLp.toLp 2 ((0 : K), z.snd) = z
  refine WithLp.ofLp_injective 2 ?_
  simp
  rfl

variable {A : Net} {J D : Interval} {σ τ : Interval.Emb J D}
  {K X : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [TopologicalSpace.SeparableSpace K] [TopologicalSpace.SeparableSpace X]
  (P : VonNeumannAlgebra X) (ρ : P.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K)) {ι : Type}
  {T : ι → (K →L[ℂ] X)} (hT : IsResolution T)
  (hTρ : ∀ i (p : P.toStarSubalgebra) v, T i (ρ p v) = (p : X →L[ℂ] X) (T i v))
  (N : VonNeumannAlgebra K) (hN : ∀ n ∈ N, ∀ p v, ρ p (n v) = n (ρ p v))
  {κ : Type} {R : κ → (K →L[ℂ] K)} (hR : IsResolution R)
  (hRN : ∀ k, ∀ n ∈ N, ∀ v, R k (n v) = n (R k v))
  (hEN : ∀ m : K →L[ℂ] K, (∀ p v, ρ p (m v) = m (ρ p v)) →
    ∃ n ∈ N, ∀ v w, HasSum (fun k => ⟪R k v, m (R k w)⟫_ℂ) ⟪v, n w⟫_ℂ)
  (hfaith : ∀ m : K →L[ℂ] K, (∀ p v, ρ p (m v) = m (ρ p v)) → (∀ k v, m (R k v) = 0) → m = 0)

include hT hTρ hN hR hRN hEN hfaith

/-- **The standard space of `N` resolves into that of the commutant of `P`**, compatibly with the
left and right actions of elements that the resolution `T` intertwines. -/
theorem exists_resolution_standard :
    ∃ (S₁ : StandardForm N) (S₀ : StandardForm P.commutant)
      (r : ι × ι → (S₁.space →L[ℂ] S₀.space)), IsResolution r ∧
      ∀ (n : N.toStarSubalgebra) (x : P.commutant.toStarSubalgebra),
        (∀ i v, T i ((n : K →L[ℂ] K) v) = (x : X →L[ℂ] X) (T i v)) →
        (∀ i v, T i (star (n : K →L[ℂ] K) v) = star (x : X →L[ℂ] X) (T i v)) →
        ∀ j, r j ∘L S₁.rep n = S₀.rep x ∘L r j ∧
          r j ∘L (S₁.right n).unop = (S₀.right x).unop ∘L r j := by
  classical
  obtain ⟨Z, _, _, _, i₁, i₂, p₁, p₂, hp₁, hp₂, h11, h22, h12, h21, hsum⟩ := exists_sum_space K X
  let c₁ := i₁.toContinuousLinearMap
  let c₂ := i₂.toContinuousLinearMap
  have hs₁ : ∀ a : K →L[ℂ] K, star (c₁ ∘L a ∘L p₁) = c₁ ∘L star a ∘L p₁ := fun a => by
    simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp, hp₁,
      ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc, c₁]
  have hs₂ : ∀ b : X →L[ℂ] X, star (c₂ ∘L b ∘L p₂) = c₂ ∘L star b ∘L p₂ := fun b => by
    simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp, hp₂,
      ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc, c₂]
  -- the commutant of `P` on the sum
  let π : P.toStarSubalgebra → (Z →L[ℂ] Z) := fun p =>
    c₁ ∘L ρ p ∘L p₁ + c₂ ∘L (p : X →L[ℂ] X) ∘L p₂
  have hπ : ∀ p z, π p z = i₁ (ρ p (p₁ z)) + i₂ ((p : X →L[ℂ] X) (p₂ z)) := fun p z => rfl
  let M := ofCommutant (Set.range π)
  have hM : ∀ y, y ∈ M ↔ ∀ p z, π p (y z) = y (π p z) := fun y => by
    rw [mem_ofCommutant_of_star_mem (by
      rintro _ ⟨p, rfl⟩
      refine ⟨star p, ?_⟩
      show c₁ ∘L ρ (star p) ∘L p₁ + c₂ ∘L star (p : X →L[ℂ] X) ∘L p₂ = star (π p)
      rw [star_add, hs₁, hs₂, map_star])]
    exact ⟨fun h p z => DFunLike.congr_fun (h _ ⟨p, rfl⟩) z, fun h g ⟨p, hp⟩ => hp ▸
      ContinuousLinearMap.ext (h p)⟩
  have hπ₁ : ∀ p z, p₁ (π p z) = ρ p (p₁ z) := fun p z => by
    rw [hπ, map_add, h11, h12, add_zero]
  have hπ₂ : ∀ p z, p₂ (π p z) = (p : X →L[ℂ] X) (p₂ z) := fun p z => by
    rw [hπ, map_add, h22, h21, zero_add]
  have hπi₁ : ∀ p v, π p (i₁ v) = i₁ (ρ p v) := fun p v => by
    rw [hπ, h11, h21, map_zero, map_zero, add_zero]
  have hπi₂ : ∀ (p : P.toStarSubalgebra) w, π p (i₂ w) = i₂ ((p : X →L[ℂ] X) w) := fun p w => by
    rw [hπ, h22, h12, map_zero, map_zero, zero_add]
  have hcorner₁ : ∀ y ∈ M, ∀ p v,
      ρ p (p₁ (y (i₁ v))) = p₁ (y (i₁ (ρ p v))) := fun y hy p v => by
    rw [← hπi₁, ← (hM _).1 hy, hπ₁]
  let ι₁ : N.toStarSubalgebra → M.toStarSubalgebra := fun n =>
    ⟨c₁ ∘L (n : K →L[ℂ] K) ∘L p₁, (hM _).2 fun p z => by
      show π p (i₁ _) = i₁ ((n : K →L[ℂ] K) (p₁ (π p z)))
      rw [hπi₁, hπ₁]
      exact congrArg i₁ (hN n n.2 p _)⟩
  let ι₂ : P.commutant.toStarSubalgebra → M.toStarSubalgebra := fun x =>
    ⟨c₂ ∘L (x : X →L[ℂ] X) ∘L p₂, (hM _).2 fun p z => by
      show π p (i₂ _) = i₂ ((x : X →L[ℂ] X) (p₂ (π p z)))
      rw [hπi₂, hπ₂]
      exact congrArg i₂ (DFunLike.congr_fun (mem_commutant_iff.1 x.2 p p.2) _)⟩
  let t : ι → M.toStarSubalgebra := fun i =>
    ⟨c₂ ∘L T i ∘L p₁, (hM _).2 fun p z => by
      show π p (i₂ _) = i₂ (T i (p₁ (π p z)))
      rw [hπi₂, hπ₁, hTρ]
      rfl⟩
  have hE₁ : ∀ y : M.toStarSubalgebra, ∃ n : N.toStarSubalgebra, ∀ v w,
      HasSum (fun k => ⟪R k v, p₁ ((y : Z →L[ℂ] Z) (i₁ (R k w)))⟫_ℂ)
        ⟪v, (n : K →L[ℂ] K) w⟫_ℂ := fun y => by
    obtain ⟨n, hn, hn'⟩ := hEN (p₁ ∘L (y : Z →L[ℂ] Z) ∘L c₁) (hcorner₁ y y.2)
    exact ⟨⟨n, hn⟩, hn'⟩
  choose E₁ hE₁ using hE₁
  let E₂ : M.toStarSubalgebra → P.commutant.toStarSubalgebra := fun y =>
    ⟨p₂ ∘L (y : Z →L[ℂ] Z) ∘L c₂, mem_commutant_iff.2 fun p hp =>
      ContinuousLinearMap.ext fun w => by
      show p (p₂ ((y : Z →L[ℂ] Z) (i₂ w))) = p₂ ((y : Z →L[ℂ] Z) (i₂ (p w)))
      rw [← hπi₂ ⟨p, hp⟩, ← (hM _).1 y.2, hπ₂]⟩
  -- a separating family
  obtain ⟨ξ, hξ⟩ := exists_separating_family K
  obtain ⟨η, hη⟩ := exists_separating_family X
  have hs : Summable fun a : ℕ × κ => ‖R a.2 (ξ a.1)‖ ^ 2 :=
    (summable_prod_of_nonneg fun a => sq_nonneg _).2
      ⟨fun n => (hR.hasSum_norm_sq (ξ n)).summable, by
        refine Summable.congr (f := fun n => ‖ξ n‖ ^ 2) ?_ fun n =>
          (hR.hasSum_norm_sq (ξ n)).tsum_eq.symm
        simpa using (lp.hasSum_norm (by norm_num) ξ).summable⟩
  let ζ₁ : lp (fun _ : ℕ × κ => K) 2 :=
    ⟨fun a => R a.2 (ξ a.1), memℓp_gen <| by simpa using hs⟩
  have hζ₁ : ∀ a : ℕ × κ, ζ₁ a = R a.2 (ξ a.1) := fun a => rfl
  obtain ⟨e₁, he₁, he₁0, -⟩ :=
    exists_embedding_families (α := ℕ × κ) (β := (ℕ × κ) ⊕ ℕ) (g := Sum.inl) Sum.inl_injective i₁
  obtain ⟨e₂, he₂, he₂0, -⟩ :=
    exists_embedding_families (α := ℕ) (β := (ℕ × κ) ⊕ ℕ) (g := Sum.inr) Sum.inr_injective i₂
  let ζ := e₁ ζ₁ + e₂ η
  have hζl : ∀ a, ζ (Sum.inl a) = i₁ (ζ₁ a) := fun a => by
    show e₁ ζ₁ (Sum.inl a) + e₂ η (Sum.inl a) = _
    rw [he₁, he₂0 η (Sum.inl a) (by rintro ⟨b, hb⟩; cases hb), add_zero]
  have hζr : ∀ n, ζ (Sum.inr n) = i₂ (η n) := fun n => by
    show e₁ ζ₁ (Sum.inr n) + e₂ η (Sum.inr n) = _
    rw [he₂, he₁0 ζ₁ (Sum.inr n) (by rintro ⟨b, hb⟩; cases hb), zero_add]
  have hsep : ∀ y ∈ M, (∀ c, y (ζ c) = 0) → y = 0 := fun y hy h0 => by
    have hy1 : ∀ v, y (i₁ v) = 0 := fun v => by
      let m : K →L[ℂ] K := p₁ ∘L (star y * y) ∘L c₁
      have hm : m = 0 := hfaith m (hcorner₁ _ (mul_mem (star_mem hy) hy)) fun k v =>
        DFunLike.congr_fun (hξ (m ∘L R k) 0 fun n => by
          show p₁ (star y (y (i₁ (R k (ξ n))))) = 0
          rw [← hζ₁ (n, k), ← hζl, h0, map_zero, map_zero]) v
      have h' : ⟪y (i₁ v), y (i₁ v)⟫_ℂ = 0 := by
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
          ← LinearIsometry.coe_toContinuousLinearMap, ← ContinuousLinearMap.adjoint_inner_right,
          ← hp₁]
        show ⟪v, m v⟫_ℂ = 0
        rw [hm, zero_apply, inner_zero_right]
      exact inner_self_eq_zero.1 h'
    have hy2 : ∀ w, y (i₂ w) = 0 := fun w =>
      DFunLike.congr_fun (hη (y ∘L c₂) 0 fun n => by
        show y (i₂ (η n)) = 0
        rw [← hζr]
        exact h0 _) w
    exact ContinuousLinearMap.ext fun z => by
      rw [← hsum z, map_add, hy1, hy2, add_zero, zero_apply]
  obtain ⟨S, vS, Ω, hΩc, hΩ, hvΩ, hvS⟩ := exists_standardForm_orbit M ζ hsep
  have hvζ : ∀ c, vS Ω c = ζ c := fun c => by simpa using hvΩ 1 c
  have hk : ∀ v w, HasSum (fun k => ⟪R k v, R k w⟫_ℂ) ⟪v, w⟫_ℂ := fun v w => by
    obtain ⟨U, hU⟩ := hR.exists_isometry
    simpa only [hU, U.inner_map_map] using lp.hasSum_inner (𝕜 := ℂ) (U v) (U w)
  have hEid : ∀ (n : N.toStarSubalgebra) (y : M.toStarSubalgebra),
      ∑' a, ⟪(n : K →L[ℂ] K) (ζ₁ a), p₁ ((y : Z →L[ℂ] Z) (i₁ (ζ₁ a)))⟫_ℂ =
        ∑' a, ⟪(n : K →L[ℂ] K) (ζ₁ a), (E₁ y : K →L[ℂ] K) (ζ₁ a)⟫_ℂ := fun n y => by
    have hsum' : ∀ f : K →L[ℂ] K, Summable fun a => ⟪(n : K →L[ℂ] K) (ζ₁ a), f (ζ₁ a)⟫_ℂ :=
      fun f => (lp.hasSum_inner (ampCLM (n : K →L[ℂ] K) ζ₁) (ampCLM f ζ₁)).summable
    have h1 := ((hsum' (p₁ ∘L (y : Z →L[ℂ] Z) ∘L c₁)).hasSum.prod_fiberwise fun l =>
      (hE₁ y ((n : K →L[ℂ] K) (ξ l)) (ξ l)).congr_fun fun k => by
        rw [hζ₁, hRN k n n.2]; rfl)
    exact h1.unique ((hsum' (E₁ y : K →L[ℂ] K)).hasSum.prod_fiberwise fun l =>
      (hk ((n : K →L[ℂ] K) (ξ l)) ((E₁ y : K →L[ℂ] K) (ξ l))).congr_fun fun k => by
        rw [hζ₁, hRN k n n.2, hRN k _ (E₁ y).2])
  have hE₁s : ∀ m, IsSelfAdjoint m → IsSelfAdjoint (E₁ m) := fun m hm => by
    refine Subtype.ext (ContinuousLinearMap.ext fun w => ext_inner_left ℂ fun v => ?_)
    rw [StarMemClass.coe_star, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
    have h1 := (hE₁ m w v).map (starRingEnd ℂ) Complex.continuous_conj
    rw [inner_conj_symm] at h1
    refine h1.unique ((hE₁ m v w).congr_fun fun k => ?_)
    show starRingEnd ℂ ⟪R k w, p₁ ((m : Z →L[ℂ] Z) (i₁ (R k v)))⟫_ℂ = _
    rw [inner_conj_symm, hp₁, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_right]
    exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1
      (congrArg Subtype.val hm : star (m : Z →L[ℂ] Z) = m)) _ _
  have hE₂s : ∀ m, IsSelfAdjoint m → IsSelfAdjoint (E₂ m) := fun m hm => Subtype.ext <| by
    show star (p₂ ∘L (m : Z →L[ℂ] Z) ∘L c₂) = _
    have hms : (m : Z →L[ℂ] Z).adjoint = m := congrArg Subtype.val hm
    simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp, hp₂,
      ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.comp_assoc, hms, c₂, E₂]
  obtain ⟨S₁, v₁, -, -, -, hJ₁, hrep₁, hright₁⟩ := exists_subStandardForm S vS hΩc hΩ hvS N ζ₁
    (fun n hn h0 => hξ n 0 fun l => hR.ext fun k => by
      rw [hRN k n hn, ← hζ₁ (l, k), h0, zero_apply, map_zero])
    (g := Sum.inl) Sum.inl_injective i₁ p₁ hp₁ h11 (fun a => (hvζ _).trans (hζl a))
    (fun b hb => by
      rcases b with a | a
      · exact absurd ⟨a, rfl⟩ hb
      · rw [hvζ, hζr, h12])
    ι₁ (fun n => rfl) E₁ hE₁s hEid
  obtain ⟨S₀, v₀, Ω₀, hΩ₀c, hv₀Ω, hJ₀, hrep₀, hright₀⟩ := exists_subStandardForm S vS hΩc hΩ
    hvS P.commutant η (fun x _ h0 => hη x 0 h0)
    (g := Sum.inr) Sum.inr_injective i₂ p₂ hp₂ h22 (fun a => (hvζ _).trans (hζr a))
    (fun b hb => by
      rcases b with a | a
      · rw [hvζ, hζl, h21]
      · exact absurd ⟨a, rfl⟩ hb)
    ι₂ (fun x => rfl) E₂ hE₂s (fun x y => rfl)
  obtain ⟨r, hr, hrint⟩ := exists_resolution_corner S hΩc hΩ S₁ S₀ hΩ₀c v₁ v₀ ι₁ ι₂
    (Subtype.ext ((hs₂ _).trans (by rw [OneMemClass.coe_one, star_one]; rfl))) hJ₁ hJ₀ hv₀Ω
    hrep₁ hrep₀ hright₁ hright₀ (fun y => ⟨E₂ y, Subtype.ext rfl⟩) t
    (fun i => Subtype.ext <| ContinuousLinearMap.ext fun z => by
      show i₂ (p₂ (i₂ (T i (p₁ z)))) = i₂ (T i (p₁ z))
      rw [h22])
    (fun u => by
      have hcomp : ∀ x : M.toStarSubalgebra, ‖S.rep x u‖ = ‖ampCLM (x : Z →L[ℂ] Z) (vS u)‖ :=
        fun x => (vS.norm_map _).symm.trans (congrArg norm (lp.ext (funext fun c => hvS x u c)))
      simp only [hcomp]
      refine hasSum_norm_sq_amp (fun z => ?_) _
      show HasSum (fun i => ‖i₂ (T i (p₁ z))‖ ^ 2) (‖i₁ (p₁ z)‖ ^ 2)
      simpa only [LinearIsometry.norm_map] using hT.hasSum_norm_sq (p₁ z))
  refine ⟨S₁, S₀, r, hr, fun n x hn hn' => ?_⟩
  have hint : ∀ (a : N.toStarSubalgebra) (b : P.commutant.toStarSubalgebra),
      (∀ i v, T i ((a : K →L[ℂ] K) v) = (b : X →L[ℂ] X) (T i v)) →
      ∀ i, t i * ι₁ a = ι₂ b * t i := fun a b hab i =>
    Subtype.ext <| ContinuousLinearMap.ext fun z => by
      show i₂ (T i (p₁ (i₁ ((a : K →L[ℂ] K) (p₁ z))))) =
        i₂ ((b : X →L[ℂ] X) (p₂ (i₂ (T i (p₁ z)))))
      rw [h11, h22, hab]
  refine hrint n x (hint n x hn) fun i => ?_
  have h1 := congrArg star (hint (star n) (star x) hn' i)
  have e1 : star (ι₁ (star n)) = ι₁ n := Subtype.ext ((hs₁ _).trans (by
    rw [StarMemClass.coe_star, star_star]))
  have e2 : star (ι₂ (star x)) = ι₂ x := Subtype.ext ((hs₂ _).trans (by
    rw [StarMemClass.coe_star, star_star]))
  rw [star_mul, star_mul, e1, e2] at h1
  exact h1

/-- **A double passes along a resolution and an expectation.** `ρ` represents `P` on `K`, the
`T i` resolve `K` into the space of `P` intertwining `P`, and the `R k` give an expectation
`m ↦ ∑ (R k)⋆ m (R k)`, faithful on the commutant of `ρ`, onto `N`. If the two actions of `J`
through `j₀` on the standard form of `P'` extend to the double, so do those through `j₁` on that of
`N`, when the resolution intertwines `j₁` with `j₀`. -/
theorem extendsToDouble_of_expectation (hA : A.IsConformal)
    (hcov : σ.range ∪ τ.range = D.carrier)
    {j₀ : (A.alg J).Elements → P.commutant.toStarSubalgebra}
    {j₁ : (A.alg J).Elements → N.toStarSubalgebra}
    (hj₀ : ∀ a, j₀ (star a) = star (j₀ a)) (hj₁ : ∀ a, j₁ (star a) = star (j₁ a))
    (hj : ∀ i a v, T i ((j₁ a : K →L[ℂ] K) v) = (j₀ a : X →L[ℂ] X) (T i v))
    (h : A.ExtendsToDouble ⟨X, P.commutant⟩ j₀ σ τ) :
    A.ExtendsToDouble ⟨K, N⟩ j₁ σ τ := by
  obtain ⟨S₁, S₀, r, hr, hrint⟩ :=
    exists_resolution_standard P ρ hT hTρ N hN hR hRN hEN hfaith
  have hj' := fun a => hrint (j₁ a) (j₀ a) (fun i => hj i a) fun i v => by
    rw [← StarMemClass.coe_star, ← StarMemClass.coe_star, ← hj₀, ← hj₁]
    exact hj i (star a) v
  obtain ⟨Φ₀, hΦ₀, hσ, hτ⟩ := h.exists_on S₀
  obtain ⟨Φ, hΦ, hΦval⟩ := hr.exists_rep (hA.le_generated σ τ hcov) Φ₀ hΦ₀ fun s hs => by
    rcases hs with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · refine ⟨A.map σ a, rfl, S₁.rep (j₁ a), S₁.rep (j₁ (star a)), fun q => ?_, fun q => ?_⟩
      · rw [hσ, (hj' a q).1]
      · rw [show star (A.map σ a) = A.map σ (star a) from (A.map_star σ a).symm, hσ,
          (hj' (star a) q).1]
    · refine ⟨A.map τ a, rfl, (S₁.right (j₁ a)).unop, (S₁.right (j₁ (star a))).unop,
        fun q => ?_, fun q => ?_⟩
      · rw [hτ, (hj' a q).2]
      · rw [show star (A.map τ a) = A.map τ (star a) from (A.map_star τ a).symm, hτ,
          (hj' (star a) q).2]
  exact ⟨S₁, Φ, hΦ, fun a => hΦval _ _ fun q => by rw [hσ, (hj' a q).1],
    fun a => hΦval _ _ fun q => by rw [hτ, (hj' a q).2]⟩

end FieldTheoryResults.ConformalNets

end
