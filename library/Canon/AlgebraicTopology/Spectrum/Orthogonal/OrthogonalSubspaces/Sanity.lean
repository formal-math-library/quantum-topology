/-
Tests of `TopCat.orthogonalSubspaces`, Segal's `Γ`-space `C(U)` of orthogonal subspaces.
-/
import Canon.AlgebraicTopology.Spectrum.Orthogonal.OrthogonalSubspaces
import Canon.AlgebraicTopology.Spectrum.Orthogonal.LabelledConfiguration
import Canon.AlgebraicTopology.Spectrum.Orthogonal.LabelledConfigurationSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases

noncomputable section

namespace OrthogonalSubspacesSanity

open CategoryTheory TopCat.orthogonalSubspaces
open scoped Topology InnerProductSpace

universe u

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℂ U] {ι κ : Type u}

/-! ### The spaces `C(U, A)` -/

/-- The family whose only member is `L`. -/
def single [Subsingleton ι] (L : Submodule ℂ U) [FiniteDimensional ℂ L] : Family U ι :=
  ⟨fun _ => L, fun _ => inferInstance, fun i j h => absurd (Subsingleton.elim i j) h⟩

/-- The members of a family are pairwise orthogonal. -/
theorem isOrtho_space (E : Family U ι) {a a' : ι} (h : a ≠ a') : E.space a ⟂ E.space a' :=
  E.2.2 h

/-- A subspace may not be used twice: no family of subspaces of the line `ℂ` has the line itself
as two of its members. -/
theorem not_exists_space_top_top :
    ¬ ∃ E : Family ℂ Bool, E.space false = ⊤ ∧ E.space true = ⊤ := by
  rintro ⟨E, h0, h1⟩
  have h := isOrtho_space E (a := false) (a' := true) (by decide)
  rw [h0, h1] at h
  exact top_ne_bot (Submodule.isOrtho_top_left.1 h)

/-- The members of `C(U, α) E` are the sums over the fibres of `α`. -/
theorem push_space [Finite ι] (α : ι → Option κ) (E : Family U ι) (b : κ) :
    (E.push α).space b = ⨆ a : {a // α a = some b}, E.space a :=
  rfl

/-- The fold map `2₊ → 1₊` sends a pair of orthogonal subspaces to their sum. -/
theorem push_fold (E : Family U (ULift.{u} Bool)) :
    (E.push fun _ => some PUnit.unit).space PUnit.unit =
      E.space ⟨false⟩ ⊔ E.space ⟨true⟩ := by
  refine le_antisymm (iSup_le fun a => ?_) (sup_le ?_ ?_)
  · obtain ⟨⟨a⟩, ha⟩ := a
    cases a
    · exact le_sup_left
    · exact le_sup_right
  · exact le_iSup_of_le (f := fun a : {a : ULift.{u} Bool //
      (fun _ => some PUnit.unit) a = some PUnit.unit} => E.space a) ⟨⟨false⟩, rfl⟩ le_rfl
  · exact le_iSup_of_le (f := fun a : {a : ULift.{u} Bool //
      (fun _ => some PUnit.unit) a = some PUnit.unit} => E.space a) ⟨⟨true⟩, rfl⟩ le_rfl

/-- A map to the basepoint forgets the family. -/
theorem push_none [Finite ι] (E : Family U ι) :
    E.push (fun _ => (none : Option κ)) = Family.zero :=
  Subtype.ext (funext fun b => iSup_eq_bot.2 fun a => absurd a.2 (by simp))

/-! ### The topology -/

/-- For a finite-dimensional `U` the space `C(U, A)` is a subspace of a product of Grassmannians
of `U`: its topology is induced by the orthogonal projections onto the members of a family. -/
theorem isInducing_projection [FiniteDimensional ℂ U] :
    Topology.IsInducing fun (E : Family U ι) (a : ι) => E.projection a := by
  refine ⟨le_antisymm (iSup_le fun W => ?_) (le_iSup_of_le ⟨⊤, inferInstance⟩ ?_)⟩
  · exact continuous_iff_coinduced_le.1 (continuous_induced_rng.2 continuous_induced_dom)
  · intro S hS
    obtain ⟨O, hO, hOS⟩ := isOpen_induced_iff.1 (isOpen_coinduced.1 hS)
    refine isOpen_induced_iff.2 ⟨O, hO, Set.ext fun E => ?_⟩
    exact Set.ext_iff.1 hOS ⟨E, fun _ => le_top⟩

/-- Two finite-dimensional subspaces whose orthogonal projections are at distance less than one
have the same dimension. -/
theorem finrank_le_of_norm_sub_lt_one {S T : Submodule ℂ U} [FiniteDimensional ℂ S]
    [FiniteDimensional ℂ T] (h : ‖S.starProjection - T.starProjection‖ < 1) :
    Module.finrank ℂ S ≤ Module.finrank ℂ T := by
  refine LinearMap.finrank_le_finrank_of_injective
    (f := (T.orthogonalProjectionOnto : U →ₗ[ℂ] T) ∘ₗ S.subtype) ?_
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  by_contra hx0
  have hx' : T.starProjection (x : U) = 0 := by
    have := congrArg (Subtype.val : T → U) hx
    simpa using this
  have h1 : ‖(x : U)‖ = ‖(S.starProjection - T.starProjection) (x : U)‖ := by
    rw [sub_apply, hx', sub_zero,
      Submodule.starProjection_eq_self_iff.2 x.2]
  have h2 := (S.starProjection - T.starProjection).le_opNorm (x : U)
  have h3 : 0 < ‖(x : U)‖ := norm_pos_iff.2 fun h0 => hx0 (Subtype.ext h0)
  nlinarith

/-- `C(U, A)` is the disjoint union of its pieces of fixed dimensions: for a finite `A` the
dimensions of the members of a family are locally constant. In particular `C(U, 1₊)` is the
disjoint union of the Grassmannians of `n`-dimensional subspaces of `U`. -/
theorem isOpen_setOf_finrank_eq [Finite ι] (d : ι → ℕ) :
    IsOpen {E : Family U ι | ∀ a, Module.finrank ℂ (E.space a) = d a} := by
  have := Fintype.ofFinite ι
  refine isOpen_iSup_iff.2 fun W => isOpen_coinduced.2 ?_
  let t : TopologicalSpace {E : Family U ι // ∀ a, E.space a ≤ W.1} :=
    TopologicalSpace.induced (fun E a => E.1.projection a) inferInstance
  refine isOpen_iff_forall_mem_open.2 fun E₀ hE₀ => ⟨(fun (E : {E : Family U ι //
    ∀ a, E.space a ≤ W.1}) a => E.1.projection a) ⁻¹'
      Metric.ball (fun a => E₀.1.projection a) 1, fun E hE a => ?_,
    Metric.isOpen_ball.preimage continuous_induced_dom, Metric.mem_ball_self one_pos⟩
  have hE' := (dist_pi_lt_iff one_pos).1 (Metric.mem_ball.1 hE) a
  rw [dist_eq_norm] at hE'
  refine Eq.trans (le_antisymm ?_ ?_) (hE₀ a)
  · exact finrank_le_of_norm_sub_lt_one hE'
  · exact finrank_le_of_norm_sub_lt_one (by rwa [norm_sub_rev])

/-- The orthogonal projection onto a member of a family has that member as its range: a family
is determined by its projections. -/
theorem range_projection (E : Family U ι) (a : ι) : (E.projection a).range = E.space a :=
  haveI := FiniteDimensional.complete ℂ (E.space a)
  Submodule.range_starProjection _

/-- The orthogonal projections onto the lines of two unit vectors differ in norm by at most twice
the distance of the vectors. -/
theorem norm_projection_single_sub_le [Subsingleton ι] (a : ι) {u v : U} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) :
    ‖(single (ι := ι) (ℂ ∙ u)).projection a - (single (ι := ι) (ℂ ∙ v)).projection a‖ ≤
      2 * ‖u - v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have h1 : (single (ι := ι) (ℂ ∙ u)).projection a x = ⟪u, x⟫_ℂ • u :=
    Submodule.starProjection_unit_singleton ℂ hu x
  have h2 : (single (ι := ι) (ℂ ∙ v)).projection a x = ⟪v, x⟫_ℂ • v :=
    Submodule.starProjection_unit_singleton ℂ hv x
  have h : ⟪u, x⟫_ℂ • u - ⟪v, x⟫_ℂ • v = ⟪u - v, x⟫_ℂ • u + ⟪v, x⟫_ℂ • (u - v) := by
    rw [inner_sub_left, sub_smul, smul_sub]
    abel
  rw [sub_apply, h1, h2, h]
  calc ‖⟪u - v, x⟫_ℂ • u + ⟪v, x⟫_ℂ • (u - v)‖
      ≤ ‖⟪u - v, x⟫_ℂ • u‖ + ‖⟪v, x⟫_ℂ • (u - v)‖ := norm_add_le _ _
    _ ≤ ‖u - v‖ * ‖x‖ * 1 + 1 * ‖x‖ * ‖u - v‖ := by
        rw [norm_smul, norm_smul, hu]
        gcongr
        · exact norm_inner_le_norm _ _
        · exact (norm_inner_le_norm v x).trans (by rw [hv])
    _ = 2 * ‖u - v‖ * ‖x‖ := by ring

/-- In a finite-dimensional `U` the line of a unit vector depends continuously on the vector:
a continuous family of unit vectors gives a continuous family of points of `C(U, 1₊)`. -/
theorem continuous_single_span [FiniteDimensional ℂ U] [Subsingleton ι] {X : Type*}
    [TopologicalSpace X] {u : X → U} (hu : Continuous u) (h1 : ∀ x, ‖u x‖ = 1) :
    Continuous fun x => single (ι := ι) (ℂ ∙ u x) := by
  refine isInducing_projection.continuous_iff.2 (continuous_pi fun a => ?_)
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun x => norm_nonneg _)
    (fun x => norm_projection_single_sub_le a (h1 x) (h1 x₀)) ?_)
  have h := (tendsto_iff_norm_sub_tendsto_zero.1 (hu.tendsto x₀)).const_mul 2
  simpa using h

/-- A turning line: `θ ↦ ℂ ∙ (cos θ, sin θ)` is a continuous path in `C(ℂ², 1₊)`, from the first
axis at `θ = 0` to the second at `θ = π / 2`. -/
theorem continuous_single_span_cos_sin {ι : Type} [Subsingleton ι] :
    Continuous fun θ : ℝ => single (ι := ι)
      (ℂ ∙ (!₂[(Real.cos θ : ℂ), (Real.sin θ : ℂ)] : EuclideanSpace ℂ (Fin 2))) := by
  refine continuous_single_span ?_ fun θ => ?_
  · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact Complex.continuous_ofReal.comp Real.continuous_cos
    · exact Complex.continuous_ofReal.comp Real.continuous_sin
  · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    change √(‖(Real.cos θ : ℂ)‖ ^ 2 + ‖(Real.sin θ : ℂ)‖ ^ 2) = 1
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      Real.cos_sq_add_sin_sq, Real.sqrt_one]

/-- The unit vectors `e₀, e₁, …` of `ℓ²` are orthonormal. -/
theorem orthonormal_single_ell2 :
    Orthonormal ℂ fun k : ℕ => (lp.single 2 k (1 : ℂ) : lp (fun _ : ℕ => ℂ) 2) := by
  refine orthonormal_iff_ite.2 fun i j => ?_
  rw [lp.inner_single_left]
  by_cases hij : i = j
  · subst hij
    simp
  · rw [if_neg hij, lp.single_apply_ne (E := fun _ : ℕ => ℂ) 2 j (1 : ℂ) hij, inner_zero_right]

/-- For an infinite-dimensional `U` the topology of `C(U, A)` is the colimit topology, strictly
finer than the topology of the operator norm of the projections: in the Hilbert space `ℓ²` the
lines of the unit vectors `cos θ e₀ + sin θ e_{k+1}`, `θ = 1/(k + 1)`, form a closed set, since
only finitely many of them lie in any finite-dimensional subspace, although their projections
converge in norm to the projection onto the line of `e₀`. -/
theorem not_isInducing_projection_ell2 {ι : Type} [Unique ι] :
    ¬ Topology.IsInducing fun (V : Family (lp (fun _ : ℕ => ℂ) 2) ι) (i : ι) =>
      V.projection i := by
  intro hind
  have he := orthonormal_single_ell2
  set e : ℕ → lp (fun _ : ℕ => ℂ) 2 := fun k => lp.single 2 k (1 : ℂ) with he_def
  set θ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hθ_def
  set u : ℕ → lp (fun _ : ℕ => ℂ) 2 := fun k =>
    (Real.cos (θ k) : ℂ) • e 0 + (Real.sin (θ k) : ℂ) • e (k + 1) with hu_def
  have hθ : Filter.Tendsto θ Filter.atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hsin : ∀ k, Real.sin (θ k) ≠ 0 := fun k =>
    (Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (lt_of_le_of_lt ((div_le_one (by positivity)).2 (by linarith [k.cast_nonneg (α := ℝ)]))
        (by linarith [Real.two_le_pi]))).ne'
  have hu1 : ∀ k, ‖u k‖ = 1 := by
    intro k
    have h := @norm_add_sq ℂ _ _ _ _ ((Real.cos (θ k) : ℂ) • e 0)
      ((Real.sin (θ k) : ℂ) • e (k + 1))
    rw [inner_smul_left, inner_smul_right, he.inner_eq_zero (Nat.succ_ne_zero k).symm, mul_zero,
      mul_zero, map_zero, mul_zero, add_zero, norm_smul, norm_smul, he.norm_eq_one,
      he.norm_eq_one, mul_one, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, Real.cos_sq_add_sin_sq] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  have hu : Filter.Tendsto u Filter.atTop (𝓝 (e 0)) := by
    have h1 : Filter.Tendsto (fun k => (Real.cos (θ k) : ℂ) • e 0) Filter.atTop
        (𝓝 (((1 : ℝ) : ℂ) • e 0)) :=
      ((Complex.continuous_ofReal.tendsto _).comp
        ((Real.continuous_cos.tendsto 0).comp hθ |>.trans (by rw [Real.cos_zero]))).smul_const _
    have h2 : Filter.Tendsto (fun k => (Real.sin (θ k) : ℂ) • e (k + 1)) Filter.atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
      have h3 : (fun k => ‖(Real.sin (θ k) : ℂ) • e (k + 1)‖) = fun k => |Real.sin (θ k)| :=
        funext fun k => by
          rw [norm_smul, he.norm_eq_one, mul_one, Complex.norm_real, Real.norm_eq_abs]
      rw [h3]
      have h4 : Filter.Tendsto (fun k => |Real.sin (θ k)|) Filter.atTop (𝓝 |Real.sin 0|) :=
        ((continuous_abs.comp Real.continuous_sin).tendsto 0).comp hθ
      rwa [Real.sin_zero, abs_zero] at h4
    have h5 := h1.add h2
    rwa [Complex.ofReal_one, one_smul, add_zero] at h5
  set V : ℕ → Family (lp (fun _ : ℕ => ℂ) 2) ι := fun k => single (ℂ ∙ u k) with hV_def
  set V' : Family (lp (fun _ : ℕ => ℂ) 2) ι := single (ℂ ∙ e 0) with hV'_def
  have htend : Filter.Tendsto V Filter.atTop (𝓝 V') := by
    rw [hind.tendsto_nhds_iff]
    refine tendsto_pi_nhds.2 fun i => ?_
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun k => norm_nonneg _)
      (fun k => norm_projection_single_sub_le i (hu1 k) (he.norm_eq_one 0)) ?_)
    have h6 := (tendsto_iff_norm_sub_tendsto_zero.1 hu).const_mul 2
    simpa using h6
  have hnot : V' ∉ Set.range V := by
    rintro ⟨k, hk⟩
    have h8 : (V k).space default = V'.space default := congrArg (fun W => W.space default) hk
    have h7 : u k ∈ V'.space default :=
      h8 ▸ (show u k ∈ (V k).space default from Submodule.mem_span_singleton_self (u k))
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h7
    have hself : ⟪e (k + 1), e (k + 1)⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, he.norm_eq_one]
      simp
    have h9 : ⟪e (k + 1), a • e 0⟫_ℂ = ⟪e (k + 1), (Real.cos (θ k) : ℂ) • e 0 +
        (Real.sin (θ k) : ℂ) • e (k + 1)⟫_ℂ := congrArg (fun x => ⟪e (k + 1), x⟫_ℂ) ha
    rw [inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
      he.inner_eq_zero (Nat.succ_ne_zero k), mul_zero, mul_zero, zero_add, hself, mul_one] at h9
    exact hsin k (Complex.ofReal_eq_zero.1 h9.symm)
  have hclosed : IsClosed (Set.range V) := by
    refine isOpen_compl_iff.1 (isOpen_iSup_iff.2 fun W => isOpen_coinduced.2 ?_)
    let t : TopologicalSpace {X : Family (lp (fun _ : ℕ => ℂ) 2) ι //
        ∀ i, X.space i ≤ W.1} :=
      TopologicalSpace.induced (fun X i => X.1.projection i) inferInstance
    have hinj : Function.Injective fun (X : {X : Family (lp (fun _ : ℕ => ℂ) 2) ι //
        ∀ i, X.space i ≤ W.1}) i => X.1.projection i := by
      intro X Y hXY
      refine Subtype.ext (Subtype.ext (funext fun i => ?_))
      have h10 : X.1.space i = Y.1.space i := by
        rw [← range_projection, ← range_projection]
        exact congrArg (fun f : lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2 => f.range)
          (congrFun hXY i)
      exact h10
    have ht1 : T1Space {X : Family (lp (fun _ : ℕ => ℂ) 2) ι //
        ∀ i, X.space i ≤ W.1} :=
      t1Space_of_injective_of_continuous hinj continuous_induced_dom
    have hW := W.2
    have hfin : {k : ℕ | u k ∈ W.1}.Finite := by
      have hmem : ∀ k : {k : ℕ | u k ∈ W.1}, e (k.1 + 1) ∈ W.1 ⊔ ℂ ∙ e 0 := by
        intro k
        have h11 : e (k.1 + 1) = (Real.sin (θ k.1) : ℂ)⁻¹ •
            (u k.1 - (Real.cos (θ k.1) : ℂ) • e 0) := by
          simp only [hu_def, add_sub_cancel_left]
          rw [smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 (hsin k.1)), one_smul]
        rw [h11]
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.mem_sup_left k.2)
          (Submodule.mem_sup_right (Submodule.smul_mem _ _
            (Submodule.mem_span_singleton_self _))))
      have hli : LinearIndependent ℂ fun k : {k : ℕ | u k ∈ W.1} =>
          (⟨e (k.1 + 1), hmem k⟩ : ↥(W.1 ⊔ ℂ ∙ e 0)) :=
        LinearIndependent.of_comp (W.1 ⊔ ℂ ∙ e 0).subtype
          (he.linearIndependent.comp (fun k : {k : ℕ | u k ∈ W.1} => k.1 + 1)
            fun a b hab => Subtype.ext (Nat.succ_injective hab))
      exact Set.finite_coe_iff.1 hli.finite
    have hsub : (Subtype.val : {X : Family (lp (fun _ : ℕ => ℂ) 2) ι //
        ∀ i, X.space i ≤ W.1} → _) ⁻¹' Set.range V ⊆
        Subtype.val ⁻¹' (V '' {k : ℕ | u k ∈ W.1}) := by
      rintro X ⟨k, hk⟩
      refine ⟨k, ?_, hk⟩
      have h12 : (V k).space default ≤ W.1 := hk ▸ X.2 default
      exact h12 (Submodule.mem_span_singleton_self (u k))
    exact (((hfin.image V).preimage Subtype.val_injective.injOn).subset hsub).isClosed.isOpen_compl
  exact hnot (hclosed.mem_of_tendsto htend
    (Filter.Eventually.of_forall fun k => Set.mem_range_self k))

/-! ### The functor -/

/-- The finite based set `ι₊`: the set `ι` with a basepoint `none` added. -/
def plus (ι : Type u) [Finite ι] :
    ObjectProperty.FullSubcategory (fun A : Pointed.{u} => Finite A) :=
  ⟨Pointed.of (none : Option ι), inferInstanceAs (Finite (Option ι))⟩

/-- The based set `0₊` with the basepoint as its only element. -/
def point : ObjectProperty.FullSubcategory (fun A : Pointed.{u} => Finite A) :=
  ⟨Pointed.of PUnit.unit, inferInstanceAs (Finite PUnit)⟩

instance subsingleton_plus [Subsingleton ι] [Finite ι] :
    Subsingleton {a : (plus ι).obj // a ≠ (plus ι).obj.point} :=
  ⟨fun a b => Subtype.ext (by
    obtain ⟨_ | i, ha⟩ := a
    · exact absurd rfl ha
    obtain ⟨_ | j, hb⟩ := b
    · exact absurd rfl hb
    exact congrArg some (Subsingleton.elim i j))⟩

instance unique_plus [Unique ι] [Finite ι] :
    Unique {a : (plus ι).obj // a ≠ (plus ι).obj.point} where
  default := ⟨some default, fun h => Option.some_ne_none _ h⟩
  uniq _ := Subsingleton.elim _ _

/-- The basepoint of `C(U, A)` is the family in which every subspace is zero. -/
theorem obj_hom_apply (A : ObjectProperty.FullSubcategory (fun A : Pointed.{u} => Finite A))
    (x : PUnit.{u + 1}) :
    ((TopCat.orthogonalSubspaces U).obj A).hom.hom x =
      (Family.zero : Family U {a : A.obj // a ≠ A.obj.point}) :=
  rfl

/-- The partial map of a based map `α` takes the value `b` exactly where `α` does. -/
theorem restrict_eq_some_iff {A B : Pointed.{u}} (α : A ⟶ B) (a : {a : A // a ≠ A.point})
    (b : {b : B // b ≠ B.point}) : Family.restrict α a = some b ↔ α.toFun a.1 = b.1 := by
  unfold Family.restrict
  split_ifs with h
  · exact ⟨fun h' => absurd h' (by simp), fun h' => absurd (h'.symm.trans h) b.2⟩
  · exact ⟨fun h' => congrArg Subtype.val (Option.some_injective _ h'),
      fun h' => congrArg some (Subtype.ext h')⟩

/-- The map `C(U, α)` of a based map `α : A → B` sends `(E_a)` to `(F_b)`, where `F_b` is the sum
of the `E_a` over the `a` with `α a = b`. -/
theorem map_space {A B : ObjectProperty.FullSubcategory (fun A : Pointed.{u} => Finite A)}
    (α : A ⟶ B) (E : Family U {a : A.obj // a ≠ A.obj.point})
    (b : {b : B.obj // b ≠ B.obj.point}) :
    Family.space (((TopCat.orthogonalSubspaces U).map α).right.hom E) b =
      ⨆ a : {a : {a : A.obj // a ≠ A.obj.point} // α.hom.toFun a.1 = b.1}, E.space a.1 := by
  have : Finite A.obj := A.property
  refine le_antisymm (iSup_le fun a => ?_) (iSup_le fun a => ?_)
  · exact le_iSup_of_le (f := fun a : {a : {a : A.obj // a ≠ A.obj.point} //
      α.hom.toFun a.1 = b.1} => E.space a.1) ⟨a.1, (restrict_eq_some_iff α.hom a.1 b).1 a.2⟩ le_rfl
  · exact le_iSup_of_le (f := fun a : {a : {a : A.obj // a ≠ A.obj.point} //
      Family.restrict α.hom a = some b} => E.space a.1)
      ⟨a.1, (restrict_eq_some_iff α.hom a.1 b).2 a.2⟩ le_rfl

/-- The value of `C(U)` at the based set `0₊` is a point. -/
theorem subsingleton_obj_point :
    Subsingleton ((TopCat.orthogonalSubspaces U).obj point).right :=
  ⟨fun _ _ => Subtype.ext (funext fun a => absurd (Subsingleton.elim (α := PUnit) a.1 _) a.2)⟩

/-- The underlying space `C(U, 1₊)` of `C(U)` is the space of the finite-dimensional subspaces of
`U`: every point is the family of exactly one such subspace. -/
theorem existsUnique_eq_single
    (E : ((TopCat.orthogonalSubspaces U).obj (plus PUnit.{u + 1})).right) :
    ∃! L : {L : Submodule ℂ U // FiniteDimensional ℂ L},
      E = haveI := L.2; single (ι := {a : (plus PUnit.{u + 1}).obj //
        a ≠ (plus PUnit.{u + 1}).obj.point}) L.1 := by
  refine ⟨⟨Family.space (U := U) E default, Family.finiteDimensional_space _ _⟩, ?_, ?_⟩
  · exact Subtype.ext (funext fun a => congrArg (Family.space (U := U) E) (Subsingleton.elim a _))
  · rintro ⟨L, hL⟩ rfl
    rfl

/-- A turning line is a continuous path in the space `C(ℂ², 1₊)`, which is therefore not
discrete. -/
theorem continuous_obj_single_span_cos_sin :
    Continuous (X := ℝ)
      (Y := ((TopCat.orthogonalSubspaces (EuclideanSpace ℂ (Fin 2))).obj (plus PUnit.{1})).right)
      fun θ => single
        (ℂ ∙ (!₂[(Real.cos θ : ℂ), (Real.sin θ : ℂ)] : EuclideanSpace ℂ (Fin 2))) :=
  continuous_single_span_cos_sin

/-- The space `C(ℓ², 1₊)` does not carry the topology of the operator norm of the projections,
but the finer colimit topology. -/
theorem not_isInducing_projection_obj_ell2 :
    ¬ Topology.IsInducing fun
      (E : ((TopCat.orthogonalSubspaces (lp (fun _ : ℕ => ℂ) 2)).obj (plus PUnit.{1})).right)
      (a : {a : (plus PUnit.{1}).obj // a ≠ (plus PUnit.{1}).obj.point}) =>
        Family.projection (U := lp (fun _ : ℕ => ℂ) 2) E a :=
  not_isInducing_projection_ell2

/-! ### The configurations `OrthogonalConfiguration` -/

open scoped Classical in
/-- A family as a configuration in the sense of `OrthogonalConfiguration`, which is indexed by
all elements of the based set: the zero subspace at the basepoint. -/
def toConfiguration {A : Type u} {a₀ : A} [Finite A] (E : Family U {a : A // a ≠ a₀}) :
    OrthogonalConfiguration U A a₀ where
  space a := if h : a = a₀ then ⊥ else E.space ⟨a, h⟩
  space_basepoint := dif_pos rfl
  pairwise_isOrtho := by
    intro a b hab
    split_ifs with ha hb hb
    · exact Submodule.isOrtho_bot_left
    · exact Submodule.isOrtho_bot_left
    · exact Submodule.isOrtho_bot_right
    · exact E.2.2 fun h => hab (congrArg Subtype.val h)
  finiteDimensional_iSup := by
    have : ∀ a, FiniteDimensional ℂ
        ↥(if h : a = a₀ then (⊥ : Submodule ℂ U) else E.space ⟨a, h⟩) := by
      intro a
      by_cases h : a = a₀
      · rw [dif_pos h]
        infer_instance
      · rw [dif_neg h]
        infer_instance
    exact Submodule.finiteDimensional_iSup _

/-- The family of a configuration: its subspaces at the elements other than the basepoint. -/
def ofConfiguration {A : Type u} {a₀ : A} (C : OrthogonalConfiguration U A a₀) :
    Family U {a : A // a ≠ a₀} :=
  ⟨fun a => C.space a.1,
    fun a => haveI := C.finiteDimensional_iSup
      Submodule.finiteDimensional_of_le (le_iSup C.space a.1),
    fun _ _ h => C.pairwise_isOrtho fun hab => h (Subtype.ext hab)⟩

/-- A family is the family of its configuration. -/
theorem ofConfiguration_toConfiguration {A : Type u} {a₀ : A} [Finite A]
    (E : Family U {a : A // a ≠ a₀}) : ofConfiguration (toConfiguration E) = E :=
  Subtype.ext (funext fun a => dif_neg a.2)

/-- A configuration is the configuration of its family. -/
theorem toConfiguration_ofConfiguration {A : Type u} {a₀ : A} [Finite A]
    (C : OrthogonalConfiguration U A a₀) : toConfiguration (ofConfiguration C) = C := by
  refine OrthogonalConfiguration.ext (funext fun a => ?_)
  by_cases h : a = a₀
  · subst h
    exact (dif_pos rfl).trans C.space_basepoint.symm
  · exact dif_neg h

/-- The basepoint of `C(U, A)` is the configuration `OrthogonalConfiguration.empty`. -/
theorem ofConfiguration_empty (A : ObjectProperty.FullSubcategory fun A : Pointed.{u} => Finite A)
    (x : PUnit.{u + 1}) :
    ofConfiguration (OrthogonalConfiguration.empty (U := U) (a₀ := A.obj.point)) =
      ((TopCat.orthogonalSubspaces U).obj A).hom.hom x :=
  rfl

/-- The functor `C(U)` acts on configurations as `OrthogonalConfiguration.map` does. -/
theorem ofConfiguration_map {A B : ObjectProperty.FullSubcategory fun A : Pointed.{u} => Finite A}
    (α : A ⟶ B) (C : OrthogonalConfiguration U A.obj A.obj.point) :
    ofConfiguration (C.map (b₀ := B.obj.point) α.hom.toFun) =
      ((TopCat.orthogonalSubspaces U).map α).right.hom (ofConfiguration C) := by
  refine Subtype.ext (funext fun b => ?_)
  refine (if_neg b.2).trans (le_antisymm (iSup_le fun a => ?_) ?_)
  · have ha : a.1 ≠ A.obj.point := fun h =>
      b.2 (a.2.symm.trans ((congrArg α.hom.toFun h).trans α.hom.map_point))
    exact le_iSup_of_le (f := fun a : {a : {a : A.obj // a ≠ A.obj.point} //
      Family.restrict α.hom a = some b} => C.space a.1.1)
      ⟨⟨a.1, ha⟩, (restrict_eq_some_iff α.hom ⟨a.1, ha⟩ b).2 a.2⟩ le_rfl
  · exact iSup_le fun a => le_iSup_of_le (f := fun a : {a : A.obj // α.hom.toFun a = b.1} =>
      C.space a) ⟨a.1.1, (restrict_eq_some_iff α.hom a.1 b).1 a.2⟩ le_rfl

/-- Equal subspaces have equal orthogonal projections. -/
theorem starProjection_congr {S T : Submodule ℂ U} (hS : S.HasOrthogonalProjection)
    (hT : T.HasOrthogonalProjection) (h : S = T) : S.starProjection = T.starProjection := by
  subst h
  rfl

/-- The topology of `C(U, A)` is the one of `OrthogonalConfiguration`. -/
theorem continuous_toConfiguration {A : Type u} {a₀ : A} [Finite A] :
    Continuous (toConfiguration : Family U {a : A // a ≠ a₀} → OrthogonalConfiguration U A a₀) := by
  refine continuous_iSup_dom.2 fun W => continuous_coinduced_dom.2 ?_
  let t₁ : TopologicalSpace {E : Family U {a : A // a ≠ a₀} // ∀ a, E.space a ≤ W.1} :=
    TopologicalSpace.induced (fun E a => E.1.projection a) inferInstance
  let t₂ : TopologicalSpace {C : OrthogonalConfiguration U A a₀ // ∀ a, C.space a ≤ W.1} :=
    TopologicalSpace.induced (fun C a => C.1.projection a) inferInstance
  have h1 : Continuous (Subtype.val : {C : OrthogonalConfiguration U A a₀ //
      ∀ a, C.space a ≤ W.1} → _) :=
    continuous_iSup_rng (i := W) continuous_coinduced_rng
  have hW : ∀ (E : {E : Family U {a : A // a ≠ a₀} // ∀ a, E.space a ≤ W.1}) a,
      (toConfiguration E.1).space a ≤ W.1 := by
    intro E a
    by_cases h : a = a₀
    · exact (dif_pos h).le.trans bot_le
    · exact (dif_neg h).le.trans (E.2 ⟨a, h⟩)
  have h2 : Continuous fun E : {E : Family U {a : A // a ≠ a₀} // ∀ a, E.space a ≤ W.1} =>
      (⟨toConfiguration E.1, hW E⟩ : {C : OrthogonalConfiguration U A a₀ //
        ∀ a, C.space a ≤ W.1}) := by
    refine continuous_induced_rng.2 (continuous_pi fun a => ?_)
    by_cases h : a = a₀
    · have h0 : (fun E : {E : Family U {a : A // a ≠ a₀} // ∀ a, E.space a ≤ W.1} =>
          (toConfiguration E.1).projection a) = fun _ => 0 :=
        funext fun E => (starProjection_congr _ _ (dif_pos h)).trans Submodule.starProjection_bot
      exact h0 ▸ continuous_const
    · have h0 : (fun E : {E : Family U {a : A // a ≠ a₀} // ∀ a, E.space a ≤ W.1} =>
          (toConfiguration E.1).projection a) = fun E => E.1.projection ⟨a, h⟩ :=
        funext fun E => starProjection_congr _ _ (dif_neg h)
      exact h0 ▸ (continuous_apply (⟨a, h⟩ : {a : A // a ≠ a₀})).comp
        (continuous_induced_dom (f := fun (E : {E : Family U {a : A // a ≠ a₀} //
          ∀ a, E.space a ≤ W.1}) a => E.1.projection a))
  exact h1.comp h2

/-- The topology of `OrthogonalConfiguration` is the one of `C(U, A)`. -/
theorem continuous_ofConfiguration {A : Type u} {a₀ : A} :
    Continuous (ofConfiguration : OrthogonalConfiguration U A a₀ → Family U {a : A // a ≠ a₀}) := by
  refine continuous_iSup_dom.2 fun W => continuous_coinduced_dom.2 ?_
  let t₁ : TopologicalSpace {E : Family U {a : A // a ≠ a₀} // ∀ a, E.space a ≤ W.1} :=
    TopologicalSpace.induced (fun E a => E.1.projection a) inferInstance
  let t₂ : TopologicalSpace {C : OrthogonalConfiguration U A a₀ // ∀ a, C.space a ≤ W.1} :=
    TopologicalSpace.induced (fun C a => C.1.projection a) inferInstance
  have h1 : Continuous (Subtype.val : {E : Family U {a : A // a ≠ a₀} //
      ∀ a, E.space a ≤ W.1} → _) :=
    continuous_iSup_rng (i := W) continuous_coinduced_rng
  have h2 : Continuous fun C : {C : OrthogonalConfiguration U A a₀ // ∀ a, C.space a ≤ W.1} =>
      (⟨ofConfiguration C.1, fun a => C.2 a.1⟩ :
        {E : Family U {a : A // a ≠ a₀} // ∀ a, E.space a ≤ W.1}) :=
    continuous_induced_rng.2 (continuous_pi fun a => (continuous_apply a.1).comp
      (continuous_induced_dom (f := fun (C : {C : OrthogonalConfiguration U A a₀ //
        ∀ a, C.space a ≤ W.1}) a => C.1.projection a)))
  exact h1.comp h2

/-- The space `C(U, A)` is the space of configurations `OrthogonalConfiguration U A a₀`, by the
homeomorphism that forgets the zero subspace at the basepoint. -/
theorem exists_homeomorph_orthogonalConfiguration
    (A : ObjectProperty.FullSubcategory fun A : Pointed.{u} => Finite A) :
    ∃ e : OrthogonalConfiguration U A.obj A.obj.point ≃ₜ
        ((TopCat.orthogonalSubspaces U).obj A).right,
      ∀ C, e C = ofConfiguration C :=
  haveI : Finite A.obj := A.property
  ⟨{ toFun := ofConfiguration
     invFun := toConfiguration
     left_inv := toConfiguration_ofConfiguration
     right_inv := ofConfiguration_toConfiguration
     continuous_toFun := continuous_ofConfiguration
     continuous_invFun := continuous_toConfiguration }, fun _ => rfl⟩

/-! ### The tuples of `TopCat.labelledConfiguration` -/

/-- The families indexed by `1, …, n` are the tuples that `TopCat.labelledConfiguration` uses as
the points of `Λ(n₊, U)`, with the same topology and the same maps `α_*`. -/
theorem family_fin_eq (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℂ U] (n : ℕ) :
    ∃ e : Family U (Fin n) ≃ₜ TopCat.labelledConfiguration.OrthogonalTuple U n,
      (∀ E a, (e E).space a = E.space a) ∧
        ∀ (m : ℕ) (α : Fin n → Option (Fin m)) (E : Family U (Fin n)) (b : Fin m),
          (E.push α).space b = ((e E).push α).space b :=
  ⟨Homeomorph.refl _, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

/-! ### The prolongation `TopCat.labelledConfiguration` -/

instance finite_plus [Finite ι] : Finite {a : (plus ι).obj // a ≠ (plus ι).obj.point} :=
  haveI : Finite (plus ι).obj := (plus ι).property
  inferInstance

/-- The element `i` of `ι₊`, which is not the basepoint. -/
def plusMk [Finite ι] (i : ι) : {a : (plus ι).obj // a ≠ (plus ι).obj.point} :=
  ⟨some i, fun h => Option.some_ne_none i h⟩

/-- An element of `ι₊` other than the basepoint, as an element of `Option ι`. -/
def plusVal [Finite ι] (a : {a : (plus ι).obj // a ≠ (plus ι).obj.point}) : Option ι := a.1

/-- The partial map `ι → κ` that a based map `α : ι₊ → κ₊` gives: `none` where `α` takes the
basepoint. -/
def partialMap [Finite ι] [Finite κ] (α : plus ι ⟶ plus κ) (i : ι) : Option κ :=
  α.hom.toFun (some i)

/-- A family indexed by `ι` as a point of `C(U, ι₊)`. -/
def toPlus [Finite ι] (E : Family U ι) : ((TopCat.orthogonalSubspaces U).obj (plus ι)).right :=
  E.push fun i => some (plusMk i)

/-- A point of `C(U, ι₊)` as a family indexed by `ι`. -/
def ofPlus [Finite ι] (E : ((TopCat.orthogonalSubspaces U).obj (plus ι)).right) : Family U ι :=
  Family.push plusVal E

/-- A family is recovered from its point of `C(U, ι₊)`. -/
theorem ofPlus_toPlus [Finite ι] (E : Family U ι) : ofPlus (toPlus E) = E := by
  unfold ofPlus toPlus
  rw [Family.push_push]
  exact Family.push_some E

/-- A point of `C(U, ι₊)` is the point of its family. -/
theorem toPlus_ofPlus [Finite ι] (E : ((TopCat.orthogonalSubspaces U).obj (plus ι)).right) :
    toPlus (ofPlus E) = E := by
  have key : ∀ F : Family U {a : (plus ι).obj // a ≠ (plus ι).obj.point},
      (F.push plusVal).push (fun i => some (plusMk i)) = F := by
    intro F
    rw [Family.push_push]
    refine Eq.trans (congrArg (fun α => Family.push α F) (funext fun a => ?_))
      (Family.push_some F)
    obtain ⟨_ | i, ha⟩ := a
    · exact absurd rfl ha
    · rfl
  exact key E

/-- The space `C(U, ι₊)` is the space of the families indexed by `ι`. -/
theorem exists_homeomorph_plus [Finite ι] :
    ∃ e : ((TopCat.orthogonalSubspaces U).obj (plus ι)).right ≃ₜ Family U ι,
      ∀ E i, (e E).space i = Family.space (U := U) E (plusMk i) :=
  ⟨{ toFun := ofPlus
     invFun := toPlus
     left_inv := toPlus_ofPlus
     right_inv := ofPlus_toPlus
     continuous_toFun := Family.continuous_push plusVal
     continuous_invFun := Family.continuous_push fun i : ι => some (plusMk i) }, fun E i => by
    refine le_antisymm (iSup_le fun a => ?_) ?_
    · obtain ⟨⟨a, ha⟩, haa⟩ := a
      cases haa
      exact le_rfl
    · exact le_iSup_of_le (f := fun a : {a : {a : (plus ι).obj // a ≠ (plus ι).obj.point} //
        plusVal a = some i} => Family.space (U := U) E a.1) ⟨plusMk i, rfl⟩ le_rfl⟩

/-- The map `C(U, α)` of a based map `α : ι₊ → κ₊`, on families indexed by `ι`, sums the
subspaces over the fibres of the partial map of `α`. -/
theorem ofPlus_map_toPlus [Finite ι] [Finite κ] (α : plus ι ⟶ plus κ) (E : Family U ι) :
    ofPlus (((TopCat.orthogonalSubspaces U).map α).right.hom (toPlus E)) =
      E.push (partialMap α) := by
  change Family.push plusVal (Family.push (Family.restrict α.hom)
    (Family.push (fun i : ι => some (plusMk i)) E)) = _
  rw [Family.push_push, Family.push_push]
  refine congrArg (fun β => Family.push β E) (funext fun i => ?_)
  change (Family.restrict α.hom (plusMk i)).bind plusVal = _
  unfold Family.restrict
  split_ifs with h
  · exact h.symm
  · rfl

/-- `TopCat.labelledConfiguration` is the prolongation of `C(U)` by the coend formula: its
relation identifies `(k ∘ α, V)` with `(k, C(U, α) V)` for the based maps `α : m₊ → n₊`, the
morphisms of the source of `C(U)`, where `V` is read as a point of `C(U, m₊)` and `k ∘ α` is
the basepoint `k₀` where `α` is. -/
theorem glue_iff_exists_map (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    {K : Type*} (k₀ : K)
    (p q : Σ n : ℕ, (Fin n → K) × TopCat.labelledConfiguration.OrthogonalTuple U n) :
    TopCat.labelledConfiguration.OrthogonalTuple.Glue k₀ p q ↔
      ∃ α : plus (Fin p.1) ⟶ plus (Fin q.1),
        (p.2.1 = fun i => (partialMap α i).elim k₀ q.2.1) ∧
          q.2.2 = ofPlus (((TopCat.orthogonalSubspaces U).map α).right.hom (toPlus p.2.2)) := by
  constructor
  · rintro ⟨α, h1, h2⟩
    exact ⟨ObjectProperty.homMk ⟨fun o => o.elim none α, rfl⟩, h1, h2.trans
      (ofPlus_map_toPlus (ObjectProperty.homMk ⟨fun o => o.elim none α, rfl⟩) p.2.2).symm⟩
  · rintro ⟨α, h1, h2⟩
    exact ⟨partialMap α, h1, h2.trans (ofPlus_map_toPlus α p.2.2)⟩

end OrthogonalSubspacesSanity

end
