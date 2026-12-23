import Canon.Lemmas.FoundationalLemmas.Hopkins.OrbitSpace
import Canon.Lemmas.FoundationalLemmas.Hopkins.PowerEquiv
import Canon.Lemmas.FoundationalLemmas.IsometryColimitTopology
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Basis.Bilinear
import Mathlib.Topology.Homotopy.Contractible

/-!
# The space of linear isometries into a universe is contractible

A universe `U` has an orthonormal basis `b₀, b₁, …`. The identity of `U` is joined to the isometry
`bₙ ↦ b₂ₙ₊₁` by rotating one basis vector after the other, the later ones first. So every isometry
`V → U` moves, continuously in it, into the span of the odd basis vectors, and from there to a fixed
isometry into the span of the even ones.

## Main statements

* `ComplementaryLemmas.LinearIsometries.contractibleSpace_linearIsometries`: the spaces `ℒ(n) = J(Uⁿ, U)`
  of the linear isometries operad are contractible.
* `ComplementaryLemmas.LinearIsometries.eq_one_of_apply_piLpCongrLeft`: the symmetric group acts freely on
  them.
-/

universe u v

open Topology CoordinateFree FoundationalLemmas FoundationalLemmas.Hopkins

noncomputable section

namespace ComplementaryLemmas.LinearIsometries

variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- A family of linear isometries is continuous if it is jointly continuous on each
finite-dimensional subspace. -/
theorem continuous_linearIsometrySpace {T : Type*} [TopologicalSpace T]
    {Φ : T → LinearIsometrySpace V U}
    (h : ∀ S : Submodule ℝ V, FiniteDimensional ℝ S →
      @Continuous (T × S) U _ (colimitTopology U) fun p => Φ p.1 (p.2 : V)) : Continuous Φ := by
  refine continuous_induced_rng.2
    ((@ContinuousMap.continuous_compactOpen _ V U _ (colimitTopology V)
      (colimitTopology U) _).2 fun C hC O hO => ?_)
  let S : Submodule ℝ V := Submodule.span ℝ C
  have hS : FiniteDimensional ℝ S := finiteDimensional_span_of_isCompact hC
  have hopen : IsOpen ((fun p : T × S => Φ p.1 (p.2 : V)) ⁻¹' O) :=
    (@continuous_def _ _ _ (colimitTopology U) _).1 (h S hS) O hO
  have hCn : IsCompact C := by
    have := @IsCompact.image V V (colimitTopology V) _ C id hC continuous_id_colimitTopology
    rwa [Set.image_id] at this
  have hC' : IsCompact ((Subtype.val : S → V) ⁻¹' C) :=
    S.closed_of_finiteDimensional.isClosedEmbedding_subtypeVal.isCompact_preimage hCn
  refine isOpen_iff_mem_nhds.2 fun t ht => Filter.mem_of_superset
    (hC'.eventually_forall_of_forall_eventually (x₀ := t) (P := fun t x => Φ t (x : V) ∈ O)
      fun x hx => hopen.mem_nhds (x := (t, x)) (ht hx)) ?_
  intro t ht x hx
  exact ht ⟨x, Submodule.subset_span hx⟩ hx

/-- A map on the product of a locally compact space with an inner product space in its colimit
topology is continuous if it is so on each finite-dimensional subspace. -/
theorem continuous_prod_colimitTopology {T Z : Type*} [TopologicalSpace T] [LocallyCompactSpace T]
    [TopologicalSpace Z] {f : T × V → Z}
    (h : ∀ S : Submodule ℝ V, FiniteDimensional ℝ S →
      Continuous fun p : T × S => f (p.1, (p.2 : V))) :
    @Continuous (T × V) Z (@instTopologicalSpaceProd _ _ _ (colimitTopology V)) _ f := by
  have hv : ∀ x : V, Continuous fun t => f (t, x) := fun x =>
    (h (Submodule.span ℝ {x}) inferInstance).comp
      (Continuous.prodMk continuous_id (continuous_const
        (y := (⟨x, Submodule.mem_span_singleton_self x⟩ : Submodule.span ℝ {x}))))
  let g : V → C(T, Z) := fun x => ⟨fun t => f (t, x), hv x⟩
  have hg : @Continuous V C(T, Z) (colimitTopology V) _ g := by
    refine continuous_iSup_dom.2 fun S => continuous_coinduced_dom.2 ?_
    exact ContinuousMap.continuous_of_continuous_uncurry _
      ((h S.1 S.2).comp continuous_swap)
  let := colimitTopology V
  exact (continuous_eval (F := C(T, Z))).comp ((hg.comp continuous_snd).prodMk continuous_fst)

/-- A map into a finite-dimensional subspace that is continuous for the norm is continuous for the
colimit topology. -/
theorem continuous_colimitTopology_of_mem {T : Type*} [TopologicalSpace T] {f : T → U}
    (hf : Continuous f) (W : Submodule ℝ U) [FiniteDimensional ℝ W] (hW : ∀ t, f t ∈ W) :
    @Continuous T U _ (colimitTopology U) f :=
  @Continuous.comp T W U _ _ (colimitTopology U) (fun t => ⟨f t, hW t⟩) Subtype.val
    (continuous_subspace_val W) (hf.subtype_mk hW)

/-- A family of linear isometries is jointly continuous on a finite-dimensional subspace if each
basis vector moves continuously in a finite-dimensional subspace. -/
theorem continuous_apply_of_basis {T ι : Type*} [TopologicalSpace T]
    {h : T → LinearIsometrySpace V U} (b : Module.Basis ι ℝ V)
    (hb : ∀ i, Continuous fun t => h t (b i))
    (hW : ∀ i, ∃ W : Submodule ℝ U, FiniteDimensional ℝ W ∧ ∀ t, h t (b i) ∈ W)
    (S : Submodule ℝ V) [FiniteDimensional ℝ S] :
    @Continuous (T × S) U _ (colimitTopology U) fun p => h p.1 (p.2 : V) := by
  have key : ∀ x : V, Continuous (fun t => h t x) ∧
      ∃ W : Submodule ℝ U, FiniteDimensional ℝ W ∧ ∀ t, h t x ∈ W := fun x => by
    refine Submodule.span_induction (p := fun x _ => Continuous (fun t => h t x) ∧
      ∃ W : Submodule ℝ U, FiniteDimensional ℝ W ∧ ∀ t, h t x ∈ W) ?_ ?_ ?_ ?_
      (b.mem_span x)
    · rintro _ ⟨i, rfl⟩
      exact ⟨hb i, hW i⟩
    · simp only [map_zero]
      exact ⟨continuous_const, ⊥, inferInstance, fun _ => Submodule.zero_mem _⟩
    · rintro x y - - ⟨hx, W, hfW, hxW⟩ ⟨hy, W', hfW', hyW'⟩
      simp only [map_add]
      exact ⟨hx.add hy, W ⊔ W', inferInstance, fun t => Submodule.add_mem_sup (hxW t) (hyW' t)⟩
    · rintro a x - ⟨hx, W, hfW, hxW⟩
      simp only [map_smul]
      exact ⟨hx.const_smul a, W, hfW, fun t => W.smul_mem a (hxW t)⟩
  choose hc W hf hmem using key
  let c := Module.finBasis ℝ S
  have heq : ∀ p : T × S, h p.1 (p.2 : V) = ∑ i, c.repr p.2 i • h p.1 (c i : V) := fun p => by
    conv_lhs => rw [← c.sum_repr p.2]
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul]
  have : ∀ i, FiniteDimensional ℝ (W (c i : V)) := fun i => hf _
  refine continuous_colimitTopology_of_mem ?_ (⨆ i, W (c i : V)) fun p => ?_
  · simp only [heq]
    exact continuous_finsetSum _ fun i _ => ((c.coord i).continuous_of_finiteDimensional.comp
      continuous_snd).smul ((hc _).comp continuous_fst)
  · rw [heq]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.mem_iSup_of_mem i (hmem _ _))

/-- The combination `cos θ f + sin θ g` of two linear isometries with orthogonal images. -/
def turn (f g : V →ₗᵢ[ℝ] U) (h : ∀ x y, inner ℝ (f x) (g y) = 0) (θ : ℝ) :
    LinearIsometrySpace V U :=
  ⟨⟨Real.cos θ • f.toLinearMap + Real.sin θ • g.toLinearMap, fun x => by
    have hs : ‖Real.cos θ • f x + Real.sin θ • g x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_add_sq_real, inner_smul_left, inner_smul_right, h, norm_smul, norm_smul,
        f.norm_map, g.norm_map, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
        sq_abs]
      linear_combination ‖x‖ ^ 2 * Real.cos_sq_add_sin_sq θ
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hs⟩⟩

theorem turn_apply (f g : V →ₗᵢ[ℝ] U) (h : ∀ x y, inner ℝ (f x) (g y) = 0) (θ : ℝ) (x : V) :
    turn f g h θ x = Real.cos θ • f x + Real.sin θ • g x := rfl

/-- The angle of the `n`-th basis vector at time `t`: it grows from `0` to `π / 2` while `t` runs
from `2⁻ⁿ⁻¹` to `2⁻ⁿ`. -/
def angle (n : ℕ) (t : ℝ) : ℝ := Real.pi / 2 * max 0 (min 1 (2 ^ (n + 1) * t - 1))

theorem continuous_angle (n : ℕ) : Continuous (angle n) := by
  unfold angle
  fun_prop

theorem angle_zero (n : ℕ) : angle n 0 = 0 := by
  norm_num [angle]

theorem angle_one (n : ℕ) : angle n 1 = Real.pi / 2 := by
  have h : (2 : ℝ) ≤ 2 ^ (n + 1) := by
    simpa using pow_le_pow_right₀ (one_le_two (α := ℝ)) (Nat.succ_le_succ n.zero_le)
  rw [angle, min_eq_left (by linarith), max_eq_right zero_le_one, mul_one]

/-- A basis vector starts to turn only when all later ones have arrived. -/
theorem angle_eq_zero_or {n m : ℕ} (h : n < m) (t : ℝ) :
    angle n t = 0 ∨ angle m t = Real.pi / 2 := by
  by_cases ht : 2 ^ (n + 1) * t ≤ 1
  · refine Or.inl ?_
    rw [angle, max_eq_left ((min_le_right _ _).trans (by linarith)), mul_zero]
  · refine Or.inr ?_
    push Not at ht
    have h0 : 0 < t := by
      by_contra hn
      exact absurd ht (not_lt.2 ((mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (not_lt.1 hn)).trans zero_le_one))
    have h2 : (2 : ℝ) ^ (n + 1) * 2 ≤ 2 ^ (m + 1) := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ one_le_two (by omega)
    have h3 : 2 ≤ 2 ^ (m + 1) * t := by nlinarith
    rw [angle, min_eq_left (by linarith), max_eq_right zero_le_one, mul_one]

/-- The orthonormal sequence `cos θₙ bₙ + sin θₙ b₂ₙ₊₁`. -/
def path (b : ℕ → U) (t : ℝ) (n : ℕ) : U :=
  Real.cos (angle n t) • b n + Real.sin (angle n t) • b (2 * n + 1)

theorem orthonormal_path {b : ℕ → U} (hb : Orthonormal ℝ b) (t : ℝ) :
    Orthonormal ℝ (path b t) := by
  have hin : ∀ i j, inner ℝ (b i) (b j) = if i = j then 1 else 0 :=
    (orthonormal_iff_ite).1 hb
  have hlt : ∀ {n m : ℕ}, n < m → inner ℝ (path b t n) (path b t m) = 0 := fun {n m} h => by
    rcases angle_eq_zero_or h t with h0 | h1
    · simp only [path, h0, Real.cos_zero, Real.sin_zero, zero_smul, add_zero, one_smul,
        inner_add_right, inner_smul_right, hin]
      rw [if_neg (by omega), if_neg (by omega), mul_zero, mul_zero, add_zero]
    · simp only [path, h1, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, zero_add,
        one_smul, inner_add_left, inner_smul_left, hin]
      rw [if_neg (by omega), if_neg (by omega), mul_zero, mul_zero, add_zero]
  refine ⟨fun n => ?_, fun n m hnm => ?_⟩
  · have hs : ‖path b t n‖ ^ 2 = 1 := by
      rw [path, norm_add_sq_real, inner_smul_left, inner_smul_right, hin,
        if_neg (by omega), norm_smul, norm_smul, hb.1, hb.1, mul_one, mul_one, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, sq_abs]
      linear_combination Real.cos_sq_add_sin_sq (angle n t)
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (hs.trans (one_pow 2).symm)
  · rcases lt_or_gt_of_ne hnm with h | h
    · exact hlt h
    · rw [real_inner_comm]
      exact hlt h

/-- A continuous family of isometries of a universe, composed with an isometry `k` into it, is
continuous in both. -/
theorem continuous_comp_linearIsometrySpace {T : Type*} [TopologicalSpace T]
    [LocallyCompactSpace T] {h : T → LinearIsometrySpace U U}
    (hh : ∀ S : Submodule ℝ U, FiniteDimensional ℝ S →
      @Continuous (T × S) U _ (colimitTopology U) fun p => h p.1 (p.2 : U)) :
    Continuous fun p : T × LinearIsometrySpace V U =>
      (⟨(h p.1).toLinearIsometry.comp p.2.toLinearIsometry⟩ : LinearIsometrySpace V U) := by
  refine continuous_linearIsometrySpace fun S hS => ?_
  let := colimitTopology U
  exact (continuous_prod_colimitTopology (f := fun p : T × U => h p.1 p.2) hh).comp
    ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_linearIsometrySpace_apply S).comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))

/-- Turning an isometry into one orthogonal to it is continuous in the isometry and the angle. -/
theorem continuous_turn_comp (f g : U →ₗᵢ[ℝ] U) (j : V →ₗᵢ[ℝ] U)
    (h : ∀ x y, inner ℝ (f x) (g y) = 0) :
    Continuous fun p : ℝ × LinearIsometrySpace V U =>
      turn (f.comp p.2.toLinearIsometry) (g.comp j) (fun _ _ => h _ _) p.1 := by
  refine continuous_linearIsometrySpace fun S hS => ?_
  have key : @Continuous ((ℝ × S) × U) U
      (@instTopologicalSpaceProd _ _ _ (colimitTopology U)) (colimitTopology U)
      fun p => Real.cos p.1.1 • f p.2 + Real.sin p.1.1 • g (j (p.1.2 : V)) := by
    refine @continuous_prod_colimitTopology U _ _ (ℝ × S) U _ _ (colimitTopology U) _
      fun S' hS' => ?_
    refine continuous_colimitTopology_of_mem ?_
      (S'.map f.toLinearMap ⊔ (S.map j.toLinearMap).map g.toLinearMap) fun p =>
        Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_map_of_mem p.2.2))
          (Submodule.smul_mem _ _ (Submodule.mem_map_of_mem (Submodule.mem_map_of_mem p.1.2.2)))
    fun_prop
  let := colimitTopology U
  exact key.comp (((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
      ((continuous_linearIsometrySpace_apply S).comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))

/-- The identity of a universe is joined, through isometries, to an isometry whose image is
orthogonal to that of another isometry. -/
theorem exists_path_orthogonal [IsUniverse U] :
    ∃ (h : unitInterval → LinearIsometrySpace U U) (g : U →ₗᵢ[ℝ] U),
      (∀ S : Submodule ℝ U, FiniteDimensional ℝ S →
        @Continuous (unitInterval × S) U _ (colimitTopology U) fun p => h p.1 (p.2 : U)) ∧
      (∀ x, h 0 x = x) ∧ ∀ x y, inner ℝ ((h 1).toLinearIsometry x) (g y) = 0 := by
  obtain ⟨b, hb⟩ := exists_orthonormalBasis_nat (U := U)
  have he : Orthonormal ℝ fun n => b (2 * n) := hb.comp _ fun n m hnm => by simpa using hnm
  let h : unitInterval → LinearIsometrySpace U U := fun t =>
    isometryOfSeq hb (orthonormal_path hb t)
  refine ⟨h, (isometryOfSeq hb he).toLinearIsometry, fun S hS => continuous_apply_of_basis (h := h)
    b (fun n => ?_) (fun n => ⟨Submodule.span ℝ {b n, b (2 * n + 1)},
      FiniteDimensional.span_of_finite ℝ (Set.toFinite _), fun t => ?_⟩) S,
    fun x => ?_, fun x y => ?_⟩
  · simp only [h, isometryOfSeq_basis, path]
    have := continuous_angle n
    fun_prop
  · simp only [h, isometryOfSeq_basis, path]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · have : (isometryOfSeq hb (orthonormal_path hb 0)).toLinearIsometry.toLinearMap =
        LinearMap.id := b.ext fun n => by
      change isometryOfSeq hb (orthonormal_path hb 0) (b n) = b n
      rw [isometryOfSeq_basis, path, angle_zero, Real.cos_zero, Real.sin_zero, one_smul, zero_smul,
        add_zero]
    exact congrArg (fun f : U →ₗ[ℝ] U => f x) this
  · have : (innerₗ U).compl₁₂
        (isometryOfSeq hb (orthonormal_path hb 1)).toLinearIsometry.toLinearMap
        (isometryOfSeq hb he).toLinearIsometry.toLinearMap = 0 :=
      LinearMap.ext_basis b b fun n m => by
        change inner ℝ (isometryOfSeq hb (orthonormal_path hb 1) (b n))
          (isometryOfSeq hb he (b m)) = 0
        rw [isometryOfSeq_basis, isometryOfSeq_basis, path, angle_one, Real.cos_pi_div_two,
          Real.sin_pi_div_two, zero_smul, zero_add, one_smul]
        exact hb.2 (by omega)
    exact congrArg (fun B : U →ₗ[ℝ] U →ₗ[ℝ] ℝ => B x y) this

/-- The space of linear isometries from an inner product space into a universe is contractible, if
it is not empty. -/
theorem contractibleSpace_linearIsometrySpace [IsUniverse U] (j : V →ₗᵢ[ℝ] U) :
    ContractibleSpace (LinearIsometrySpace V U) := by
  obtain ⟨h, g, hh, h0, horth⟩ := exists_path_orthogonal (U := U)
  let odd : C(LinearIsometrySpace V U, LinearIsometrySpace V U) :=
    ⟨fun k => ⟨(h 1).toLinearIsometry.comp k.toLinearIsometry⟩,
      (continuous_comp_linearIsometrySpace hh).comp (Continuous.prodMk_right 1)⟩
  have h₁ : (ContinuousMap.id (LinearIsometrySpace V U)).Homotopic odd :=
    ⟨⟨⟨_, continuous_comp_linearIsometrySpace hh⟩,
      fun k => linearIsometrySpace_ext fun x => h0 _, fun k => rfl⟩⟩
  have h₂ : odd.Homotopic (ContinuousMap.const _ ⟨g.comp j⟩) :=
    ⟨⟨⟨_, (continuous_turn_comp (h 1).toLinearIsometry g j horth).comp
        (((continuous_const (y := Real.pi / 2)).mul continuous_subtype_val).prodMap continuous_id)⟩,
      fun k => linearIsometrySpace_ext fun x => by
        change Real.cos (Real.pi / 2 * 0) • h 1 (k x) + Real.sin (Real.pi / 2 * 0) • g (j x) =
          h 1 (k x)
        rw [mul_zero, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero],
      fun k => linearIsometrySpace_ext fun x => by
        change Real.cos (Real.pi / 2 * 1) • h 1 (k x) + Real.sin (Real.pi / 2 * 1) • g (j x) =
          g (j x)
        rw [mul_one, Real.cos_pi_div_two, Real.sin_pi_div_two, one_smul, zero_smul, zero_add]⟩⟩
  exact (contractible_iff_id_nullhomotopic _).2 ⟨_, h₁.trans h₂⟩

/-- The spaces `ℒ(n)` of the linear isometries operad of a universe are contractible. -/
theorem contractibleSpace_linearIsometries [IsUniverse U] (n : ℕ) :
    ContractibleSpace (LinearIsometrySpace (PiLp 2 fun _ : Fin n => U) U) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact contractibleSpace_linearIsometrySpace
      ⟨0, fun x => by rw [Subsingleton.elim x 0, map_zero, norm_zero, norm_zero]⟩
  · exact contractibleSpace_linearIsometrySpace
      (nonempty_isometryEquiv_pi n hn).some.toLinearIsometry

/-- The symmetric group acts freely on `ℒ(n)`, for `U` not zero. -/
theorem eq_one_of_apply_piLpCongrLeft [Nontrivial U] {n : ℕ}
    (f : LinearIsometrySpace (PiLp 2 fun _ : Fin n => U) U) (σ : Equiv.Perm (Fin n))
    (h : ∀ x, f (LinearIsometryEquiv.piLpCongrLeft 2 ℝ U σ x) = f x) : σ = 1 := by
  obtain ⟨u, hu⟩ := exists_ne (0 : U)
  refine Equiv.ext fun i => by_contra fun hi : ¬σ i = i => hu ?_
  have h' := congrArg (fun x : PiLp 2 fun _ : Fin n => U => x (σ i))
    (f.toLinearIsometry.injective (h (WithLp.toLp 2 (Pi.single i u))))
  change Pi.single (M := fun _ : Fin n => U) i u (σ.symm (σ i)) =
    Pi.single (M := fun _ : Fin n => U) i u (σ i) at h'
  rwa [σ.symm_apply_apply, Pi.single_eq_same, Pi.single_eq_of_ne hi] at h'

end ComplementaryLemmas.LinearIsometries
