/-
The normalised invariant form of a simple Lie algebra exists and is unique.
-/
import Canon.Lie.RootLength
import Canon.Lemmas.Lie.SimpleInvariantForm
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Weights.RootSystem

/-!
# The normalised invariant form of a simple Lie algebra

On a simple Lie algebra over an algebraically closed field of characteristic zero there is exactly
one symmetric invariant bilinear form for which the long roots have square length `2`.

## Main results

* `Checks.NormalisedForm.existsUnique`: existence and uniqueness.
-/

open Module LieAlgebra LieAlgebra.IsKilling LieModule

namespace Checks.NormalisedForm

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- The form on the dual of a subalgebra, through elements that represent linear forms. -/
theorem dualForm_eq {H : LieSubalgebra K L} {B : LinearMap.BilinForm K L}
    (hB : Function.Bijective (B.compl₁₂ (H.incl : H →ₗ[K] L) (H.incl : H →ₗ[K] L)))
    {l m : Dual K H} {x y : H} (hx : ∀ h : H, B x h = l h) (hy : ∀ h : H, B y h = m h) :
    H.dualForm B l m = B x y := by
  have e1 : B.compl₁₂ (H.incl : H →ₗ[K] L) (H.incl : H →ₗ[K] L) x = l := LinearMap.ext hx
  have e2 : B.compl₁₂ (H.incl : H →ₗ[K] L) (H.incl : H →ₗ[K] L) y = m := LinearMap.ext hy
  rw [← e1, ← e2, LieSubalgebra.dualForm, LinearMap.BilinForm.dualForm, dif_pos hB]
  have h : ∀ z : H, (LinearEquiv.ofBijective _ hB).symm
      (B.compl₁₂ (H.incl : H →ₗ[K] L) (H.incl : H →ₗ[K] L) z) = z :=
    fun z => (LinearEquiv.ofBijective _ hB).symm_apply_apply z
  simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, h]
  rfl

variable [CharZero K] [IsAlgClosed K] [FiniteDimensional K L] [IsKilling K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]

/-- The roots are the weights of the Cartan subalgebra which are not zero. -/
theorem isRootOf_top_iff {β : Dual K H} :
    H.IsRootOf ⊤ β ↔ ∃ α : Weight K H L, α.IsNonZero ∧ β = (α : H →ₗ[K] K) := by
  constructor
  · rintro ⟨hβ, x, -, hx0, hx⟩
    have hmem : x ∈ rootSpace H β :=
      (mem_genWeightSpace L β x).2 fun h => ⟨1, by simpa [sub_eq_zero] using hx h⟩
    have hne : rootSpace H β ≠ ⊥ := fun h => hx0 ((LieSubmodule.mem_bot x).1 (h ▸ hmem))
    exact ⟨⟨β, hne⟩, fun h => hβ (LinearMap.ext fun z => congrFun h z), rfl⟩
  · rintro ⟨α, hα, rfl⟩
    obtain ⟨x, hx, hx0⟩ := α.exists_ne_zero
    exact ⟨fun h => hα (by simpa using h), x, trivial, hx0, lie_eq_smul_of_mem_rootSpace hx⟩

/-- A number that measures the length of the coroot of a root in the Killing form. -/
noncomputable def corootLength (α : Weight K H L) : ℕ :=
  ∑ β ∈ H.root, (chainBotCoeff α β - chainTopCoeff α β : ℤ).natAbs ^ 2

/-- The square length of the coroot of `α` in the Killing form is the whole number
`corootLength H α`. -/
theorem killingForm_coroot (α : Weight K H L) :
    killingForm K L (coroot α) (coroot α) = corootLength H α := by
  have h := LinearMap.congr_fun (LinearMap.congr_fun (restrict_killingForm_eq_sum (K := K) (L := L)
    (H := H)) (coroot α)) (coroot α)
  refine h.trans ?_
  rw [corootLength, Nat.cast_sum, LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun β _ => ?_
  have hβ : (β : H →ₗ[K] K) (coroot α) = (chainBotCoeff α β - chainTopCoeff α β : ℤ) :=
    apply_coroot_eq_cast α β
  rw [LinearMap.smulRight_apply, LinearMap.smul_apply, hβ, smul_eq_mul, Nat.cast_pow, ← sq,
    ← Int.cast_natCast (R := K), ← Int.cast_pow, ← Int.cast_pow, Int.natAbs_sq]

variable {H}

/-- For a root this number is positive. -/
theorem corootLength_pos {α : Weight K H L} (hα : α.IsNonZero) : 0 < corootLength H α := by
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨α, by simpa [LieSubalgebra.root] using hα, ?_⟩
  have h : (α : H →ₗ[K] K) (coroot α) = 2 := root_apply_coroot hα
  have h' : (chainBotCoeff α α - chainTopCoeff α α : ℤ) = 2 := by
    have := apply_coroot_eq_cast α α
    rw [root_apply_coroot hα] at this
    exact_mod_cast this.symm
  rw [h']
  norm_num

/-- The Killing form of the coroot of `α` and an element `h` of the Cartan subalgebra is `α h` times
half the square length of the coroot. -/
theorem killingForm_coroot_apply {α : Weight K H L} (hα : α.IsNonZero) (h : H) :
    killingForm K L (coroot α) h = corootLength H α / 2 * α h := by
  have e (x : H) : killingForm K L (coroot α) x =
      2 * ((α <| (cartanEquivDual H).symm α)⁻¹ * α x) := by
    refine (traceForm_coroot α x).trans ?_
    rw [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  have h1 := (e (coroot α)).symm.trans (killingForm_coroot H α)
  rw [root_apply_coroot hα] at h1
  rw [e h, ← h1]
  ring

/-- The length of a root for a multiple of the Killing form. -/
theorem dualForm_smul_killingForm {c : K} (hc : c ≠ 0) {α : Weight K H L} (hα : α.IsNonZero) :
    H.dualForm (c • killingForm K L) (α : H →ₗ[K] K) (α : H →ₗ[K] K) =
      4 / (c * corootLength H α) := by
  have hN : (corootLength H α : K) ≠ 0 := Nat.cast_ne_zero.2 (corootLength_pos hα).ne'
  have hB : Function.Bijective ((c • killingForm K L).compl₁₂ (H.incl : H →ₗ[K] L)
      (H.incl : H →ₗ[K] L)) :=
    (cartanEquivDual H ≪≫ₗ LinearEquiv.smulOfNeZero K (Dual K H) c hc).bijective
  have hx (h : H) : (c • killingForm K L) ((2 / (c * corootLength H α)) • coroot α : H) h =
      (α : H →ₗ[K] K) h := by
    change c * killingForm K L ((2 / (c * corootLength H α)) • (coroot α : L)) h = α h
    rw [map_smul, LinearMap.smul_apply, killingForm_coroot_apply hα, smul_eq_mul]
    field_simp
  rw [dualForm_eq hB hx hx, hx, map_smul, smul_eq_mul]
  rw [show (α : H →ₗ[K] K) (coroot α) = 2 from root_apply_coroot hα]
  ring

omit [CharZero K] in
variable (H) in
/-- There is a root. -/
theorem exists_isNonZero [Nontrivial L] : ∃ α : Weight K H L, α.IsNonZero := by
  by_contra! h
  have hs := span_weight_isNonZero_eq_top K L H
  rw [show {α : Weight K H L | α.IsNonZero} = ∅ from Set.eq_empty_of_forall_notMem
    fun α hα => hα (h α),
    Set.image_empty, Submodule.span_empty] at hs
  have hd : Subsingleton (Dual K H) :=
    (Submodule.subsingleton_iff K).1 (subsingleton_of_bot_eq_top hs)
  have hH : ∀ x : H, x = 0 := fun x => (Module.forall_dual_apply_eq_zero_iff K x).1 fun f => by
    rw [Subsingleton.elim f 0, LinearMap.zero_apply]
  obtain ⟨y, hy⟩ := exists_ne (0 : L)
  have hyn : y ∈ H.normalizer := (LieSubalgebra.mem_normalizer_iff' H y).2 fun x hx => by
    rw [show x = 0 from congrArg Subtype.val (hH ⟨x, hx⟩), zero_lie]
    exact H.zero_mem
  rw [LieSubalgebra.IsCartanSubalgebra.self_normalizing] at hyn
  exact hy (congrArg Subtype.val (hH ⟨y, hyn⟩))

variable (H) in
/-- The multiples of the Killing form which are normalised: the factor is determined by the least
length of a coroot. -/
theorem isLongRootNormalized_smul_killingForm_iff [IsSimple K L] {c : K} (hc : c ≠ 0)
    {α : Weight K H L} (hα : α.IsNonZero)
    (hmin : ∀ β : Weight K H L, β.IsNonZero → corootLength H α ≤ corootLength H β) :
    H.IsLongRootNormalized (c • killingForm K L) ↔ c * corootLength H α = 2 := by
  have hN {β : Weight K H L} (hβ : β.IsNonZero) : (corootLength H β : K) ≠ 0 :=
    Nat.cast_ne_zero.2 (corootLength_pos hβ).ne'
  have hlong {β : Weight K H L} (hβ : β.IsNonZero) : 4 / (c * corootLength H β) =
      ((corootLength H α / corootLength H β : ℚ) : K) * (4 / (c * corootLength H α)) := by
    have := hN hα
    have := hN hβ
    push_cast
    field_simp
  constructor
  · rintro ⟨-, -, -, -, h⟩
    have := h ⊤ (IsSemisimple.isSimple_of_isAtom ⊤ isAtom_top) α
      ((isRootOf_top_iff H).2 ⟨α, hα, rfl⟩) fun γ hγ => by
        obtain ⟨β, hβ, rfl⟩ := (isRootOf_top_iff H).1 hγ
        refine ⟨corootLength H α / corootLength H β, ?_, ?_⟩
        · rw [div_le_one (by exact_mod_cast corootLength_pos hβ)]
          exact_mod_cast hmin β hβ
        · rw [dualForm_smul_killingForm hc hα, dualForm_smul_killingForm hc hβ, hlong hβ]
    rw [dualForm_smul_killingForm hc hα, div_eq_iff (mul_ne_zero hc (hN hα))] at this
    linear_combination (-1 / 2 : K) * this
  · intro hcα
    refine ⟨inferInstance, inferInstance, ⟨fun x y => ?_⟩, fun x y z => ?_, fun I _ β hβ hl => ?_⟩
    · exact congrArg (c * ·) (traceForm_comm K L L x y)
    · refine (congrArg (c * ·) (traceForm_lieInvariant K L L x y z)).trans ?_
      exact mul_neg c _
    · rcases IsSimple.eq_bot_or_eq_top I with rfl | rfl
      · obtain ⟨-, x, hx, hx0, -⟩ := hβ
        exact absurd ((LieSubmodule.mem_bot x).1 hx) hx0
      obtain ⟨γ, hγ, rfl⟩ := (isRootOf_top_iff H).1 hβ
      obtain ⟨r, hr, h⟩ := hl _ ((isRootOf_top_iff H).2 ⟨α, hα, rfl⟩)
      rw [dualForm_smul_killingForm hc hα, dualForm_smul_killingForm hc hγ, hcα] at h
      have hr' : (corootLength H γ : ℚ) = r * corootLength H α := by
        have h1 := hN hγ
        rw [div_eq_iff two_ne_zero] at h
        have h2 : (corootLength H γ : K) = r * corootLength H α := by
          field_simp at h
          linear_combination (1 / 2 : K) * corootLength H α * h -
            (1 / 2 : K) * corootLength H γ * hcα
        exact_mod_cast h2
      have h3 : corootLength H γ = corootLength H α := by
        refine le_antisymm ?_ (hmin γ hγ)
        have : (corootLength H γ : ℚ) ≤ 1 * corootLength H α :=
          hr' ▸ mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)
        exact_mod_cast (one_mul (corootLength H α : ℚ) ▸ this)
      rw [dualForm_smul_killingForm hc hγ, h3, hcα]
      norm_num

omit [IsKilling K L] in
variable (H) in
/-- **The normalised form of a simple Lie algebra.** For a Cartan subalgebra of a simple Lie algebra
over an algebraically closed field of characteristic zero, exactly one symmetric invariant form is
normalised so that the long roots have square length `2`. -/
theorem existsUnique [IsSimple K L] :
    ∃! B : LinearMap.BilinForm K L, H.IsLongRootNormalized B := by
  have : Nontrivial L := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    exact IsSimple.non_abelian (R := K) (L := L) ⟨fun x y => Subsingleton.elim _ _⟩
  obtain ⟨α₀, hα₀⟩ := exists_isNonZero H
  obtain ⟨α, hα, hmin⟩ := H.root.exists_min_image (corootLength H)
    ⟨α₀, by simpa [LieSubalgebra.root] using hα₀⟩
  replace hα : α.IsNonZero := by simpa [LieSubalgebra.root] using hα
  replace hmin : ∀ β : Weight K H L, β.IsNonZero → corootLength H α ≤ corootLength H β :=
    fun β hβ => hmin β (by simpa [LieSubalgebra.root] using hβ)
  have hN : (corootLength H α : K) ≠ 0 := Nat.cast_ne_zero.2 (corootLength_pos hα).ne'
  have hc : 2 / (corootLength H α : K) ≠ 0 := div_ne_zero two_ne_zero hN
  refine ⟨(2 / (corootLength H α : K)) • killingForm K L,
    (isLongRootNormalized_smul_killingForm_iff H hc hα hmin).2 (div_mul_cancel₀ 2 hN),
    fun B hB => ?_⟩
  have hnd : B.Nondegenerate := by
    have hI := IsSimple.eq_bot_or_eq_top (InvariantForm.orthogonal B hB.2.2.2.1 (⊤ : LieIdeal K L))
    refine hB.2.2.1.isRefl.nondegenerate_iff_separatingRight.2 fun x hx => ?_
    rcases hI with hI | hI
    · exact (LieSubmodule.mem_bot x).1 (hI ▸ (InvariantForm.mem_orthogonal ..).2 fun y _ => hx y)
    · exfalso
      have h0 : B = 0 := LinearMap.ext₂ fun y z =>
        (InvariantForm.mem_orthogonal ..).1 (hI ▸ LieSubmodule.mem_top z) y (LieSubmodule.mem_top y)
      have hd : H.dualForm B = 0 := dif_neg fun hb => by
        have := hb.1 (a₁ := coroot α) (a₂ := 0) (by rw [h0]; rfl)
        exact hα (coroot_eq_zero_iff.1 this)
      have := hB.2.2.2.2 ⊤ (IsSemisimple.isSimple_of_isAtom ⊤ isAtom_top) α
        ((isRootOf_top_iff H).2 ⟨α, hα, rfl⟩) fun γ _ => ⟨0, zero_le_one, by simp [hd]⟩
      simp [hd] at this
  obtain ⟨c, hc0, h⟩ := IsSimple.exists_eq_mul_killingForm hnd hB.2.2.2.1
  obtain rfl : B = c • killingForm K L := LinearMap.ext₂ h
  rw [eq_div_iff hN |>.2 ((isLongRootNormalized_smul_killingForm_iff H hc0 hα hmin).1 hB)]

end Checks.NormalisedForm
