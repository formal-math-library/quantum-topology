import Canon.AlgebraicTopology.TQFT.Invertible.FreeFermion.Index

/-!
# The components left out of the Fredholm operators in degree three

In degree three a fourth Clifford generator is an invertible operator of the kind considered. It
counts only if both eigenspaces of the volume element have infinite dimension: otherwise it lies in
one of the two contractible components that represent nothing in `K`-theory.
-/

noncomputable section

namespace ContinuousLinearMap.FreeFermionSanity

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗]

/-- The first `k` of `k + 1` Clifford generators. -/
def init {k : ℕ} (c : CliffordGrading 𝓗 (k + 1)) : CliffordGrading 𝓗 k where
  γ := c.γ
  e i := c.e i.castSucc
  γ_mul_self := c.γ_mul_self
  star_γ := c.star_γ
  e_mul_self _ := c.e_mul_self _
  star_e _ := c.star_e _
  e_anticomm _ _ h := c.e_anticomm _ _ fun h' ↦ h (Fin.castSucc_injective _ h')
  e_odd _ := c.e_odd _

/-- The volume element of four Clifford generators, with the grading. -/
def volume (c : CliffordGrading 𝓗 4) : 𝓗 →L[ℝ] 𝓗 :=
  c.e 0 * (c.e 1 * (c.e 2 * (c.e 3 * c.γ)))

/-- The volume element is a self-adjoint involution. -/
theorem volume_mul_self_and_star (c : CliffordGrading 𝓗 4) :
    volume c * volume c = 1 ∧ star (volume c) = volume c := by
  have h (i j : Fin 4) (hij : j < i) (x : 𝓗 →L[ℝ] 𝓗) :
      c.e i * (c.e j * x) = -(c.e j * (c.e i * x)) := by
    rw [← mul_assoc, c.e_anticomm _ _ hij.ne', neg_mul, mul_assoc]
  have g (i : Fin 4) : c.γ * c.e i = -(c.e i * c.γ) := by rw [c.e_odd, neg_neg]
  have g' (i : Fin 4) (x : 𝓗 →L[ℝ] 𝓗) : c.γ * (c.e i * x) = -(c.e i * (c.γ * x)) := by
    rw [← mul_assoc, g, neg_mul, mul_assoc]
  constructor
  · simp [volume, mul_assoc, g', h 1 0 (by decide), h 2 0 (by decide), h 3 0 (by decide),
      h 2 1 (by decide), h 3 1 (by decide), h 3 2 (by decide), c.γ_mul_self, c.e_mul_self]
  · simp [volume, mul_assoc, star_mul, c.star_e, c.star_γ, g, h 1 0 (by decide), h 2 0 (by decide),
      h 3 0 (by decide), h 2 1 (by decide), h 3 1 (by decide), h 3 2 (by decide)]

omit [CompleteSpace 𝓗] in
/-- An involution is essentially positive exactly when its eigenspace at `-1` has finite
dimension. -/
theorem isEssentiallyPositive_iff {ω : 𝓗 →L[ℝ] 𝓗} (hω : ω * ω = 1) :
    IsEssentiallyPositive ω ↔
      Module.Finite ℝ (LinearMap.ker ((ω + 1 : 𝓗 →L[ℝ] 𝓗) : 𝓗 →ₗ[ℝ] 𝓗)) := by
  have hω' (x : 𝓗) : ω (ω x) = x := congrArg (fun f : 𝓗 →L[ℝ] 𝓗 ↦ f x) hω
  constructor
  · rintro ⟨V, hV, h⟩
    refine Module.Finite.of_injective (V.mkQ ∘ₗ Submodule.subtype _) ?_
    refine (injective_iff_map_eq_zero _).2 fun x hx ↦ Subtype.ext ?_
    have hx' : ω x.1 = -x.1 := eq_neg_of_add_eq_zero_left x.2
    have := h x.1 ((Submodule.Quotient.mk_eq_zero V).1 hx)
    rw [hx', inner_neg_left, neg_nonneg, real_inner_self_nonpos] at this
    exact this
  · intro h
    let f : 𝓗 →ₗ[ℝ] LinearMap.ker ((ω + 1 : 𝓗 →L[ℝ] 𝓗) : 𝓗 →ₗ[ℝ] 𝓗) :=
      LinearMap.codRestrict _ ((ω - 1 : 𝓗 →L[ℝ] 𝓗) : 𝓗 →ₗ[ℝ] 𝓗) fun x ↦ by
        simp [LinearMap.mem_ker, hω']
    refine ⟨LinearMap.ker f, Module.Finite.of_injective ((LinearMap.ker f).liftQ f le_rfl)
      (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)), fun x hx ↦ ?_⟩
    have hx' : ω x = x := sub_eq_zero.1 (congrArg Subtype.val (LinearMap.mem_ker.1 hx))
    rw [hx']
    exact real_inner_self_nonneg

/-- **In degree three a fourth Clifford generator counts** exactly when both eigenspaces of the
volume element have infinite dimension. -/
theorem e_three_mem_cliffordFredholm_iff (c : CliffordGrading 𝓗 4) :
    c.e 3 ∈ cliffordFredholm (init c) ↔
      ¬ Module.Finite ℝ (LinearMap.ker ((volume c + 1 : 𝓗 →L[ℝ] 𝓗) : 𝓗 →ₗ[ℝ] 𝓗)) ∧
        ¬ Module.Finite ℝ (LinearMap.ker ((volume c - 1 : 𝓗 →L[ℝ] 𝓗) : 𝓗 →ₗ[ℝ] 𝓗)) := by
  have hv : (List.ofFn (init c).e).prod * c.e 3 * c.γ = volume c := by
    simp [List.ofFn_succ, init, volume, mul_assoc]
  have hn : LinearMap.ker ((-volume c + 1 : 𝓗 →L[ℝ] 𝓗) : 𝓗 →ₗ[ℝ] 𝓗) =
      LinearMap.ker ((volume c - 1 : 𝓗 →L[ℝ] 𝓗) : 𝓗 →ₗ[ℝ] 𝓗) := by
    ext x
    change -volume c x + x = 0 ↔ volume c x - x = 0
    rw [neg_add_eq_zero, sub_eq_zero]
  have h1 := isEssentiallyPositive_iff (volume_mul_self_and_star c).1
  have h2 := isEssentiallyPositive_iff (ω := -volume c)
    ((neg_mul_neg _ _).trans (volume_mul_self_and_star c).1)
  rw [hn] at h2
  rw [← h1, ← h2, ← hv]
  refine ⟨fun h ↦ h.2.2.2.2 rfl, fun h ↦ ⟨?_, c.star_e 3, c.e_odd 3, fun i ↦
    c.e_anticomm _ _ (Fin.castSucc_lt_last i).ne', fun _ ↦ h⟩⟩
  have he (x : 𝓗) : c.e 3 (c.e 3 x) = -x := congrArg (fun f : 𝓗 →L[ℝ] 𝓗 ↦ f x) (c.e_mul_self 3)
  exact .of_isQuasiInverse (v := -c.e 3) (LinearEquiv.ofLinearMap (c.e 3 : 𝓗 →ₗ[ℝ] 𝓗)
    ((-c.e 3 : 𝓗 →L[ℝ] 𝓗) : 𝓗 →ₗ[ℝ] 𝓗) (LinearMap.ext fun x ↦ by simp [he])
    (LinearMap.ext fun x ↦ by simp [he])).isQuasiInverse

/-- In degree three no operator on a space of finite dimension counts. -/
theorem cliffordFredholm_eq_empty [FiniteDimensional ℝ 𝓗] (c : CliffordGrading 𝓗 3) :
    cliffordFredholm c = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun _ h ↦ (h.2.2.2.2 rfl).1 ⟨⊥, inferInstance, fun x hx ↦ by
    rw [(Submodule.mem_bot ℝ).1 hx, inner_zero_right]⟩

end ContinuousLinearMap.FreeFermionSanity

end
