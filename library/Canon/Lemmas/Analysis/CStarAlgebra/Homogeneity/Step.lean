/-
One step of the equivariant intertwining argument.
-/
import Canon.Lemmas.Analysis.CStarAlgebra.Homogeneity.Embedding
import Canon.Lemmas.Analysis.CStarAlgebra.KadisonTransitivity
import Mathlib.Analysis.CStarAlgebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# One step of equivariant intertwining

Two families of vectors in two covariant representations, permuted by the unitaries up to the
cocycle, agree on a member `C a` of the chain when their matrices of vector functionals on `C a`
are the same.  If they agree on `C a`, then for every `b ≥ a` a self-adjoint element fixed by the
action and commuting with `C a` has an exponential that moves the first family to one agreeing
with the second on `C b`.

## Main results

* `CStarAlgebra.IsEquivariantMatrixChain.exists_exp_agreesOn`.
-/

open scoped InnerProductSpace

namespace CStarAlgebra

variable {B : Type*} [CStarAlgebra B] {G : Type*} [Group G]
  {β : G → B ≃⋆ₐ[ℂ] B} {C : ℕ → StarSubalgebra ℂ B} {c : G → G → ℂ}
  {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {K' : Type*} [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']
  {ρ : B →⋆ₐ[ℂ] (K →L[ℂ] K)} {u : G → unitary (K →L[ℂ] K)}
  {ρ' : B →⋆ₐ[ℂ] (K' →L[ℂ] K')} {u' : G → unitary (K' →L[ℂ] K')}

/-- The unitaries permute the family `v` up to the cocycle. -/
def IsOrbitFamily (c : G → G → ℂ) (u : G → unitary (K →L[ℂ] K)) (v : G → K) : Prop :=
  ∀ g k, (u g : K →L[ℂ] K) (v k) = c g k • v (g * k)

/-- The two families give the same vector functionals on `C`. -/
def AgreesOn (C : StarSubalgebra ℂ B) (ρ : B →⋆ₐ[ℂ] (K →L[ℂ] K)) (v : G → K)
    (ρ' : B →⋆ₐ[ℂ] (K' →L[ℂ] K')) (v' : G → K') : Prop :=
  ∀ b ∈ C, ∀ i j, ⟪v i, ρ b (v j)⟫_ℂ = ⟪v' i, ρ' b (v' j)⟫_ℂ

omit [Group G] in
/-- Agreement is symmetric. -/
theorem AgreesOn.symm {C : StarSubalgebra ℂ B} {v : G → K} {v' : G → K'}
    (h : AgreesOn C ρ v ρ' v') : AgreesOn C ρ' v' ρ v :=
  fun b hb i j => (h b hb i j).symm

/-- The span of the vectors `ρ b (v i)` with `b` in `C`. -/
def orbitSpan (C : StarSubalgebra ℂ B) (ρ : B →⋆ₐ[ℂ] (K →L[ℂ] K)) (v : G → K) : Submodule ℂ K :=
  Submodule.span ℂ {w | ∃ b ∈ C, ∃ i, ρ b (v i) = w}

omit [Group G] in
/-- The members of the family lie in its orbit span. -/
theorem mem_orbitSpan (C : StarSubalgebra ℂ B) (v : G → K) (i : G) : v i ∈ orbitSpan C ρ v :=
  Submodule.subset_span ⟨1, one_mem C, i, by simp⟩

omit [Group G] in
/-- The orbit span is invariant under the subalgebra. -/
theorem rep_mem_orbitSpan (C : StarSubalgebra ℂ B) {v : G → K} {b : B} (hb : b ∈ C) {w : K}
    (hw : w ∈ orbitSpan C ρ v) : ρ b w ∈ orbitSpan C ρ v := by
  refine (Submodule.span_le (p := (orbitSpan C ρ v).comap (ρ b : K →L[ℂ] K).toLinearMap)).2 ?_ hw
  rintro _ ⟨x, hx, i, rfl⟩
  exact Submodule.subset_span ⟨b * x, mul_mem hb hx, i, by simp⟩

/-- A unitary that preserves a finite-dimensional subspace has an adjoint preserving it. -/
theorem star_apply_mem_of_mem_unitary {u : K →L[ℂ] K} (hu : u ∈ unitary (K →L[ℂ] K))
    (S : Submodule ℂ K) [FiniteDimensional ℂ S] (hS : ∀ s ∈ S, u s ∈ S) :
    ∀ s ∈ S, star u s ∈ S := by
  intro s hs
  let R : S →ₗ[ℂ] S := (u : K →ₗ[ℂ] K).restrict hS
  have h1 : ∀ x, star u (u x) = x := fun x =>
    DFunLike.congr_fun (Unitary.star_mul_self_of_mem hu) x
  have hR : Function.Injective R := fun a b hab => Subtype.ext (by
    have h' : u a = u b := congrArg Subtype.val hab
    rw [← h1 a, h', h1])
  obtain ⟨t, ht⟩ := LinearMap.injective_iff_surjective.1 hR ⟨s, hs⟩
  have ht' : u t = s := congrArg Subtype.val ht
  rw [← ht', h1]
  exact t.2

/-- The projection onto a subspace invariant under an operator and its adjoint commutes with the
operator. -/
theorem starProjection_apply_comm (D : Submodule ℂ K) [D.HasOrthogonalProjection]
    {T : K →L[ℂ] K} (hT : ∀ d ∈ D, T d ∈ D) (hT' : ∀ d ∈ D, star T d ∈ D) (x : K) :
    D.starProjection (T x) = T (D.starProjection x) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hT _ (Submodule.starProjection_apply_mem D x)) fun d hd => ?_
  rw [← map_sub, ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
  exact D.starProjection_inner_eq_zero x _ (hT' d hd)

/-- Conjugation of an operator that acts as `π` times a projection by the exponential: the
exponential of `I` times it reflects in the projection. -/
theorem exp_smul_apply_eq_sub {T : K →L[ℂ] K} {Q : K →L[ℂ] K} {v : K}
    (hv : T v = (Real.pi : ℂ) • Q v) (hQv : T (Q v) = (Real.pi : ℂ) • Q v) :
    NormedSpace.exp (Complex.I • T) v = v - (2 : ℂ) • Q v := by
  have hpow : ∀ m : ℕ, ((Complex.I • T) ^ (m + 1)) v = (Complex.I * Real.pi) ^ (m + 1) • Q v := by
    intro m
    induction m with
    | zero => simp [hv, mul_smul]
    | succ m ih =>
      rw [pow_succ' (Complex.I • T), mul_apply_eq_comp, ih, map_smul, smul_apply, hQv, smul_smul,
        smul_smul]
      congr 1
      ring
  have h1 := (ContinuousLinearMap.apply ℂ K v).hasSum
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (Complex.I • T))
  have h2 : HasSum (fun m : ℕ => ((m.factorial : ℂ)⁻¹ * (Complex.I * Real.pi) ^ m) • Q v)
      (Complex.exp (Real.pi * Complex.I) • Q v) := by
    have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (Complex.I * Real.pi : ℂ)
    rw [← Complex.exp_eq_exp_ℂ, mul_comm Complex.I] at h
    have h' := h.smul_const (Q v)
    simpa [mul_comm Complex.I] using h'
  have h3 := h2.add (hasSum_ite_eq (0 : ℕ) (v - Q v))
  have h4 : ∀ m : ℕ, ((m.factorial : ℂ)⁻¹ * (Complex.I * Real.pi) ^ m) • Q v +
      (if m = 0 then v - Q v else 0) =
        (ContinuousLinearMap.apply ℂ K v) ((m.factorial : ℂ)⁻¹ • (Complex.I • T) ^ m) := by
    intro m
    rcases m with _ | m
    · simp
    · rw [map_smul, ContinuousLinearMap.apply_apply, hpow, smul_smul, if_neg (Nat.succ_ne_zero m),
        add_zero]
  rw [funext h4, Complex.exp_pi_mul_I] at h3
  rw [← ContinuousLinearMap.apply_apply (v := v) (f := NormedSpace.exp (Complex.I • T)),
    h1.unique h3]
  rw [neg_one_smul, two_smul]
  abel

namespace IsEquivariantMatrixChain

/-- Orbit spans over members of the chain are finite-dimensional. -/
theorem finiteDimensional_orbitSpan [Finite G] (hC : IsEquivariantMatrixChain β C) (m : ℕ)
    (v : G → K) : FiniteDimensional ℂ (orbitSpan (C m) ρ v) := by
  obtain ⟨N, e, -, -, -, -, -, hspan⟩ := hC.units m
  let w : (Fin (N + 1) × Fin (N + 1)) × G → K := fun p => ρ (Function.uncurry e p.1) (v p.2)
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range w)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range w)
  refine Submodule.finiteDimensional_of_le (Submodule.span_le.2 ?_)
    (S₂ := Submodule.span ℂ (Set.range w))
  rintro _ ⟨b, hb, i, rfl⟩
  have h := hspan b hb
  change ρ b (v i) ∈ Submodule.span ℂ (Set.range w)
  clear hb
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, rfl⟩ := hx
    exact Submodule.subset_span ⟨(p, i), rfl⟩
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, add_apply]
    exact add_mem hx hy
  | smul a x _ hx =>
    rw [map_smul, smul_apply]
    exact Submodule.smul_mem _ _ hx

/-- The orbit span of an orbit family is invariant under the unitaries. -/
theorem unitary_mem_orbitSpan (hC : IsEquivariantMatrixChain β C) (h : IsCovariantPair β c ρ u)
    {v : G → K} (hv : IsOrbitFamily c u v) (m : ℕ) (g : G) {w : K}
    (hw : w ∈ orbitSpan (C m) ρ v) : (u g : K →L[ℂ] K) w ∈ orbitSpan (C m) ρ v := by
  refine (Submodule.span_le
    (p := (orbitSpan (C m) ρ v).comap (u g : K →L[ℂ] K).toLinearMap)).2 ?_ hw
  rintro _ ⟨x, hx, i, rfl⟩
  change (u g : K →L[ℂ] K) (ρ x (v i)) ∈ orbitSpan (C m) ρ v
  rw [h.apply_rep, hv, map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hC.invariant g m x hx, _, rfl⟩)

/-- A self-adjoint operator commuting with a member of the chain and with the unitaries is copied
on an invariant finite-dimensional subspace by a fixed self-adjoint element commuting with the
member. -/
theorem exists_fixed_isSelfAdjoint_apply_eq [Finite G] (hC : IsEquivariantMatrixChain β C)
    (h : IsCovariantPair β c ρ u) (hirr : ρ.IsIrreducibleRep) (m : ℕ) (F : Submodule ℂ K)
    [FiniteDimensional ℂ F] (hF : ∀ b ∈ C m, ∀ x ∈ F, ρ b x ∈ F)
    (hFu : ∀ g, ∀ x ∈ F, (u g : K →L[ℂ] K) x ∈ F) {T : K →L[ℂ] K} (hT : IsSelfAdjoint T)
    (hTC : ∀ b ∈ C m, ∀ x, T (ρ b x) = ρ b (T x))
    (hTu : ∀ g x, T ((u g : K →L[ℂ] K) x) = (u g : K →L[ℂ] K) (T x)) :
    ∃ y : B, IsSelfAdjoint y ∧ (∀ b ∈ C m, Commute b y) ∧ (∀ g, β g y = y) ∧
      ∀ x ∈ F, ρ y x = T x := by
  classical
  have : Fintype G := Fintype.ofFinite G
  obtain ⟨N, e, hmul, hstar, hsum, -, hmem, hspan⟩ := hC.units m
  obtain ⟨y₀, hy₀, hy₀F⟩ := hirr.exists_isSelfAdjoint_apply_eq F hT
  set y₁ := ∑ i, e i 0 * y₀ * e 0 i with hy₁
  have hy₁s : IsSelfAdjoint y₁ := by
    rw [hy₁, IsSelfAdjoint, star_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [star_mul, star_mul, hy₀.star_eq, hstar, hstar, mul_assoc]
  have hy₁F : ∀ x ∈ F, ρ y₁ x = T x := by
    intro x hx
    have h1 : ∀ i, ρ (e i 0 * y₀ * e 0 i) x = T (ρ (e i i) x) := fun i => by
      rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
        hy₀F _ (hF _ (hmem 0 i) x hx), ← hTC _ (hmem i 0), ← mul_apply_eq_comp (ρ (e i 0)), ← map_mul, hmul,
        if_pos rfl]
    rw [hy₁, map_sum, sum_apply, Finset.sum_congr rfl fun i _ => h1 i,
      ← map_sum, ← sum_apply, ← map_sum, hsum, map_one, one_apply_eq_self]
  have hcomm : ∀ b ∈ C m, Commute b y₁ := by
    intro b hb
    have hb' := hspan b hb
    clear hb
    induction hb' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨k, l⟩, rfl⟩ := hx
      simp only [Function.uncurry_apply_pair]
      rw [Commute, SemiconjBy, hy₁, Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single l,
        Finset.sum_eq_single k]
      · rw [mul_assoc _ (e 0 k), hmul, if_pos rfl, ← mul_assoc (e k l), ← mul_assoc (e k l),
          hmul, if_pos rfl]
      · intro i _ hi
        rw [mul_assoc _ (e 0 i), hmul, if_neg hi, mul_zero]
      · simp
      · intro i _ hi
        rw [← mul_assoc, ← mul_assoc, hmul, if_neg (Ne.symm hi), zero_mul, zero_mul]
      · simp
    | zero => exact Commute.zero_left _
    | add x y _ _ hx hy => exact hx.add_left hy
    | smul a x _ hx => exact hx.smul_left a
  refine ⟨((Fintype.card G : ℂ))⁻¹ • ∑ g, β g y₁, ?_, ?_, ?_, ?_⟩
  · refine IsSelfAdjoint.smul (by simp [IsSelfAdjoint]) ?_
    rw [IsSelfAdjoint, star_sum]
    exact Finset.sum_congr rfl fun g _ => by rw [← map_star, hy₁s.star_eq]
  · intro b hb
    refine (Commute.sum_right _ _ _ fun g _ => ?_).smul_right _
    rw [← hC.action_inv g b]
    exact (hcomm _ (hC.invariant g⁻¹ m b hb)).map (β g)
  · intro g
    rw [map_smul, map_sum]
    congr 1
    rw [← Equiv.sum_comp (Equiv.mulLeft g) (fun k => β k y₁)]
    exact Finset.sum_congr rfl fun k _ => (hC.action_mul g k y₁).symm
  · intro x hx
    rw [map_smul, map_sum, smul_apply, sum_apply]
    have h1 : ∀ g, ρ (β g y₁) x = T x := fun g => by
      rw [h.implements, mul_apply_eq_comp, mul_apply_eq_comp,
        hy₁F _ (star_apply_mem_of_mem_unitary (u g).2 F (hFu g) x hx), ← hTu,
        IsCovariantPair.apply_star_apply]
    rw [Finset.sum_congr rfl fun g _ => h1 g, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_smul]

/-- **One step of intertwining.** Families agreeing on `C a` come to agree on `C b` after the
first is moved by the exponential of a fixed self-adjoint element commuting with `C a`. -/
theorem exists_exp_agreesOn [Finite G] (hC : IsEquivariantMatrixChain β C)
    (h : IsCovariantPair β c ρ u) (h' : IsCovariantPair β c ρ' u') (hirr : ρ.IsIrreducibleRep)
    (hinj : Function.Injective ρ) {v : G → K} {v' : G → K'} (hv : IsOrbitFamily c u v)
    (hv' : IsOrbitFamily c u' v') {a b : ℕ} (hab : a ≤ b) (hag : AgreesOn (C a) ρ v ρ' v') :
    ∃ y : B, IsSelfAdjoint y ∧ (∀ x ∈ C a, Commute x y) ∧ (∀ g, β g y = y) ∧
      AgreesOn (C b) ρ (fun i => ρ (NormedSpace.exp (Complex.I • y)) (v i)) ρ' v' := by
  classical
  have := hC.finiteDimensional_orbitSpan (ρ := ρ) a v
  have := hC.finiteDimensional_orbitSpan (ρ := ρ') b v'
  obtain ⟨J, hJi, hJb, hJu, hJF⟩ := hC.exists_equivariant_isometry h h' hinj b
    (orbitSpan (C b) ρ' v') (fun x hx s hs => rep_mem_orbitSpan _ hx hs)
    (fun g s hs => hC.unitary_mem_orbitSpan h' hv' b g hs) (orbitSpan (C a) ρ v)
  let ι' : G → orbitSpan (C b) ρ' v' := fun i => ⟨v' i, mem_orbitSpan _ _ i⟩
  set f : G → K := fun i => J (ι' i) with hf
  have hfu : IsOrbitFamily c u f := by
    intro g k
    rw [hf]
    simp only [ι']
    rw [← hJu, ← map_smul]
    congr 1
    exact Subtype.ext (hv' g k)
  have hfb : ∀ x ∈ C b, ∀ i j, ⟪f i, ρ x (f j)⟫_ℂ = ⟪v' i, ρ' x (v' j)⟫_ℂ := by
    intro x hx i j
    simp only [hf, ι']
    rw [← hJb x hx, hJi]
  -- the subspace of differences
  let D : Submodule ℂ K := Submodule.span ℂ {w | ∃ x ∈ C a, ∃ i, ρ x (v i) - ρ x (f i) = w}
  let F : Submodule ℂ K := orbitSpan (C a) ρ v ⊔ orbitSpan (C a) ρ f
  have := hC.finiteDimensional_orbitSpan (ρ := ρ) a f
  have hF : ∀ x ∈ C a, ∀ w ∈ F, ρ x w ∈ F := by
    intro x hx w hw
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hw
    rw [map_add]
    exact Submodule.add_mem_sup (rep_mem_orbitSpan _ hx hp) (rep_mem_orbitSpan _ hx hq)
  have hFu : ∀ g, ∀ w ∈ F, (u g : K →L[ℂ] K) w ∈ F := by
    intro g w hw
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hw
    rw [map_add]
    exact Submodule.add_mem_sup (hC.unitary_mem_orbitSpan h hv a g hp)
      (hC.unitary_mem_orbitSpan h hfu a g hq)
  have hDF : D ≤ F := Submodule.span_le.2 (by
    rintro _ ⟨x, hx, i, rfl⟩
    exact sub_mem (Submodule.mem_sup_left (Submodule.subset_span ⟨x, hx, i, rfl⟩))
      (Submodule.mem_sup_right (Submodule.subset_span ⟨x, hx, i, rfl⟩)))
  have : FiniteDimensional ℂ D := Submodule.finiteDimensional_of_le hDF
  have hD : ∀ x ∈ C a, ∀ d ∈ D, ρ x d ∈ D := by
    intro x hx d hd
    refine (Submodule.span_le (p := D.comap (ρ x : K →L[ℂ] K).toLinearMap)).2 ?_ hd
    rintro _ ⟨z, hz, i, rfl⟩
    exact Submodule.subset_span ⟨x * z, mul_mem hx hz, i, by simp⟩
  have hDu : ∀ g, ∀ d ∈ D, (u g : K →L[ℂ] K) d ∈ D := by
    intro g d hd
    refine (Submodule.span_le (p := D.comap (u g : K →L[ℂ] K).toLinearMap)).2 ?_ hd
    rintro _ ⟨z, hz, i, rfl⟩
    change (u g : K →L[ℂ] K) (ρ z (v i) - ρ z (f i)) ∈ D
    rw [map_sub, h.apply_rep, h.apply_rep, hv, hfu, map_smul, map_smul, ← smul_sub]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hC.invariant g a z hz, _, rfl⟩)
  set Q := D.starProjection with hQ
  obtain ⟨y, hy, hyC, hyβ, hyT⟩ := hC.exists_fixed_isSelfAdjoint_apply_eq h hirr a F hF hFu
    (T := (Real.pi : ℂ) • Q) (IsSelfAdjoint.smul (Complex.conj_ofReal _)
      (isSelfAdjoint_starProjection D))
    (fun x hx w => by
      rw [smul_apply, smul_apply, map_smul, hQ, starProjection_apply_comm D (hD x hx)
        (by rw [← map_star]; exact hD _ (star_mem hx))])
    (fun g w => by
      rw [smul_apply, smul_apply, map_smul, hQ, starProjection_apply_comm D (hDu g)
        (star_apply_mem_of_mem_unitary (u g).2 D (hDu g))])
  refine ⟨y, hy, hyC, hyβ, fun x hx i j => ?_⟩
  suffices hmove : ∀ i, ρ (NormedSpace.exp (Complex.I • y)) (v i) = f i by
    simp only [hmove]
    exact hfb x hx i j
  intro i
  have hρc : Continuous ρ := AddMonoidHomClass.continuous_of_bound ρ 1 fun a => by
    simpa using NonUnitalStarAlgHom.norm_apply_le ρ a
  let +nondep : NormedAlgebra ℚ B := .restrictScalars ℚ ℂ B
  let +nondep : NormedAlgebra ℚ (K →L[ℂ] K) := .restrictScalars ℚ ℂ (K →L[ℂ] K)
  rw [NormedSpace.map_exp ρ hρc, map_smul]
  have hQv : Q (v i) = (2 : ℂ)⁻¹ • (v i - f i) := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.smul_mem _ _
      (Submodule.subset_span ⟨1, one_mem _, i, by simp⟩)) fun d hd => ?_
    rw [show v i - (2 : ℂ)⁻¹ • (v i - f i) = (2 : ℂ)⁻¹ • (v i + f i) by module, inner_smul_left]
    refine mul_eq_zero_of_right _ ?_
    rw [← inner_conj_symm]
    refine (map_eq_zero _).2 ?_
    induction hd using Submodule.span_induction with
    | mem d hd =>
      obtain ⟨z, hz, k, rfl⟩ := hd
      have hfJ : ρ z (f k) = J ⟨ρ' z (v' k), rep_mem_orbitSpan _ (hC.mono hab hz)
          (mem_orbitSpan _ _ k)⟩ := by
        simp only [hf, ι']
        rw [← hJb z (hC.mono hab hz)]
      have h1 : ⟪ρ z (v k), f i⟫_ℂ = 0 :=
        hJF _ (Submodule.subset_span ⟨z, hz, k, rfl⟩) (ι' i)
      have h2 : ⟪ρ z (f k), v i⟫_ℂ = 0 := by
        rw [hfJ, ← inner_conj_symm, hJF _ (mem_orbitSpan _ _ i), map_zero]
      have h3 : ⟪ρ z (v k), v i⟫_ℂ = ⟪ρ z (f k), f i⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.adjoint_inner_right,
          ← ContinuousLinearMap.star_eq_adjoint, ← map_star, hag _ (star_mem hz),
          hfb _ (hC.mono hab (star_mem hz))]
      rw [inner_sub_left, inner_add_right, inner_add_right, h1, h2, h3]
      ring
    | zero => simp
    | add p q _ _ hp hq => rw [inner_add_left, hp, hq, add_zero]
    | smul r p _ hp => rw [inner_smul_left, hp, mul_zero]
  have hvF : v i ∈ F := Submodule.mem_sup_left (mem_orbitSpan _ _ i)
  have hQD : Q (v i) ∈ D := Submodule.starProjection_apply_mem D _
  rw [exp_smul_apply_eq_sub (Q := Q) (by rw [hyT _ hvF]; rfl)
    (by rw [hyT _ (hDF hQD), smul_apply, Submodule.starProjection_eq_self_iff.2 hQD]), hQv]
  module

end IsEquivariantMatrixChain

end CStarAlgebra
