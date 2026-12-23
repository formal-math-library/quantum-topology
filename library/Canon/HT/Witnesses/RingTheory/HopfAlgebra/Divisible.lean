import Canon.RingTheory.HopfAlgebra.Divisible
import Canon.RingTheory.HopfAlgebra.Divisible.Sanity

noncomputable section

universe u

open CategoryTheory Limits TensorProduct Coalgebra

namespace HT.Witnesses.RingTheory.HopfAlgebra.Divisible

section Twist

variable (κ : Type u) [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p] (H : Type u) [CommRing H]
  [HopfAlgebra κ H]

/-- `F(x^(p)) = x^p`. -/
theorem frobeniusMap_twist (x : H) :
    HopfAlgebra.frobeniusMap κ p H (HopfAlgebra.FrobeniusTwist.twist κ p H x) = x ^ p := by
  have : CharP H p := charP_of_injective_algebraMap (Bialgebra.algebraMap_injective (R := κ) H) p
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (PushoutCocone.IsColimit.inr_desc (Algebra.frobeniusTwistIsColimit κ p H)
      (CommRingCat.ofHom (algebraMap κ H)) (CommRingCat.ofHom (frobenius H p))
      (CommRingCat.hom_ext ((algebraMap κ H).frobenius_comm p)))) x

/-- `(λ · 1)^(p) = λ^p · 1` in `H^(p)`. -/
theorem twist_algebraMap (c : κ) :
    HopfAlgebra.FrobeniusTwist.twist κ p H (algebraMap κ H c) =
      algebraMap κ (HopfAlgebra.FrobeniusTwist κ p H) (c ^ p) :=
  (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (Algebra.frobeniusTwist κ p H).condition) c).symm

/-- The twist of a grouplike element is grouplike. -/
theorem comul_twist_of_grouplike (x : H) (hx : comul (R := κ) x = x ⊗ₜ[κ] x) :
    comul (R := κ) (HopfAlgebra.FrobeniusTwist.twist κ p H x) =
      HopfAlgebra.FrobeniusTwist.twist κ p H x ⊗ₜ[κ]
        HopfAlgebra.FrobeniusTwist.twist κ p H x := by
  let alg : Algebra κ κ := (frobenius κ p).toAlgebra
  change Coalgebra.comul (R := κ) (A := HopfAlgebra.FrobeniusTwist κ p H)
    (@TensorProduct.tmul κ _ κ H _ _ alg.toModule _ 1 x : HopfAlgebra.FrobeniusTwist κ p H) = _
  erw [@TensorProduct.comul_tmul κ κ κ H _ _ _ _ alg alg.toModule _ _
    (@IsScalarTower.right κ κ _ _ alg) _ _ 1 x]
  rw [CommSemiring.comul_apply, hx]
  rfl

/-- `H^(p) = κ ⊗_{φ,κ} H` is spanned over `κ` by the `x^(p) = 1 ⊗ x`. -/
theorem twist_mem_span (z : HopfAlgebra.FrobeniusTwist κ p H) :
    z ∈ Submodule.span κ (Set.range (HopfAlgebra.FrobeniusTwist.twist κ p H)) := by
  let alg : Algebra κ κ := (frobenius κ p).toAlgebra
  change @TensorProduct κ _ κ H _ _ alg.toModule _ at z
  induction z using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | add x y hx hy => exact Submodule.add_mem _ hx hy
  | tmul a x =>
    have : (@TensorProduct.tmul κ _ κ H _ _ alg.toModule _ a x :
        HopfAlgebra.FrobeniusTwist κ p H) = a • HopfAlgebra.FrobeniusTwist.twist κ p H x := by
      change _ = @TensorProduct.tmul κ _ κ H _ _ alg.toModule _ (a * 1) x
      rw [mul_one]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)

end Twist

section GroupAlgebra

variable (κ : Type u) [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p] {G : Type u} [AddCommGroup G]

local notation "tw" => HopfAlgebra.FrobeniusTwist.twist κ p (AddMonoidAlgebra κ G)
local notation "F" => HopfAlgebra.frobeniusMap κ p (AddMonoidAlgebra κ G)

/-- `F(g^(p)) = p • g` on grouplikes of `κ[G]`. -/
theorem frobeniusMap_twist_single (g : G) :
    F (tw (AddMonoidAlgebra.single g 1)) = AddMonoidAlgebra.single (p • g) 1 := by
  rw [frobeniusMap_twist, AddMonoidAlgebra.single_pow, one_pow]

/-- `(c · g)^(p) = c^p · g^(p)`. -/
theorem twist_single (g : G) (c : κ) :
    tw (AddMonoidAlgebra.single g c) = (c ^ p) • tw (AddMonoidAlgebra.single g 1) := by
  rw [← mul_one c, ← AddMonoidAlgebra.smul_single', Algebra.smul_def, map_mul,
    twist_algebraMap, ← Algebra.smul_def, mul_one]

/-- `κ[G]^(p)` is spanned by the `g^(p)`, `g ∈ G`. -/
theorem mem_span_twist_single (z : HopfAlgebra.FrobeniusTwist κ p (AddMonoidAlgebra κ G)) :
    z ∈ Submodule.span κ (Set.range fun g : G => tw (AddMonoidAlgebra.single g 1)) := by
  refine Submodule.span_le.2 ?_ (twist_mem_span κ p _ z)
  rintro _ ⟨x, rfl⟩
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | single g c =>
    rw [twist_single]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)

/-- If `p • ·` is surjective on `G`, the Frobenius `F : κ[G]^(p) → κ[G]` is surjective. -/
theorem frobeniusMap_surjective (hG : Function.Surjective fun g : G => p • g) :
    Function.Surjective F := by
  intro y
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ a b⟩
  | single m c =>
    obtain ⟨g, rfl⟩ := hG m
    refine ⟨c • tw (AddMonoidAlgebra.single g 1), ?_⟩
    rw [map_smul, frobeniusMap_twist_single, AddMonoidAlgebra.smul_single', mul_one]

/-- The coefficient of `0` in `κ[G]`. -/
def coeffZero : AddMonoidAlgebra κ G →ₗ[κ] κ :=
  Finsupp.lapply 0 ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv κ).toLinearMap

/-- The projection `b ↦ (id ⊗ coeff₀ ∘ F)(Δ b)` of `κ[G]^(p)`; it fixes the Hopf kernel of `F`. -/
def proj : HopfAlgebra.FrobeniusTwist κ p (AddMonoidAlgebra κ G) →ₗ[κ]
    HopfAlgebra.FrobeniusTwist κ p (AddMonoidAlgebra κ G) :=
  (TensorProduct.rid κ _).toLinearMap ∘ₗ
    ((coeffZero κ ∘ₗ (F : _ →ₗ[κ] AddMonoidAlgebra κ G)).lTensor _) ∘ₗ comul

/-- `proj` is the identity on the Hopf kernel of `F` (there `(id ⊗ F)(Δ b) = b ⊗ 1`). -/
theorem proj_eq_of_mem_hopfKernel {b : HopfAlgebra.FrobeniusTwist κ p (AddMonoidAlgebra κ G)}
    (hb : b ∈ BialgHom.hopfKernel F) : proj κ p b = b := by
  rw [BialgHom.mem_hopfKernel] at hb
  simp only [proj, LinearMap.comp_apply, LinearMap.lTensor_comp_apply, hb,
    LinearMap.lTensor_tmul, LinearEquiv.coe_coe, TensorProduct.rid_tmul]
  simp [coeffZero, AddMonoidAlgebra.one_def]

/-- `proj` lands in the span of the `g^(p)` with `p • g = 0`. -/
theorem proj_mem (z : HopfAlgebra.FrobeniusTwist κ p (AddMonoidAlgebra κ G)) :
    proj κ p z ∈ Submodule.span κ
      ((fun g : G => tw (AddMonoidAlgebra.single g 1)) '' {g : G | p • g = 0}) := by
  classical
  have hz := mem_span_twist_single κ p z
  induction hz using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    have hg : comul (R := κ) (AddMonoidAlgebra.single g (1 : κ)) =
        AddMonoidAlgebra.single g 1 ⊗ₜ[κ] AddMonoidAlgebra.single g 1 := by
      rw [AddMonoidAlgebra.comul_single, CommSemiring.comul_apply, TensorProduct.map_tmul]
      simp
    simp only [proj, LinearMap.comp_apply, comul_twist_of_grouplike κ p _ _ hg,
      LinearMap.lTensor_tmul, LinearEquiv.coe_coe, TensorProduct.rid_tmul]
    change coeffZero κ (F (tw (AddMonoidAlgebra.single g 1))) • _ ∈ _
    rw [frobeniusMap_twist_single]
    by_cases h : p • g = 0
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, h, rfl⟩)
    · simp only [coeffZero, LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply,
        AddMonoidAlgebra.coeffLinearEquiv_apply, AddMonoidAlgebra.coeff_single]
      rw [Finsupp.single_apply, if_neg h, zero_smul]
      exact Submodule.zero_mem _

/-- If the `p`-torsion of `G` is finite, the Hopf kernel of `F` on `κ[G]` is finite-dimensional:
it lies in the span of the `x^(p)` with `x ∈ G[p]`. -/
theorem finiteDimensional_hopfKernel (hT : {g : G | p • g = 0}.Finite) :
    FiniteDimensional κ (BialgHom.hopfKernel F) := by
  have := FiniteDimensional.span_of_finite κ
    (hT.image fun g : G => tw (AddMonoidAlgebra.single g 1))
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span κ
    ((fun g : G => tw (AddMonoidAlgebra.single g 1)) '' {g : G | p • g = 0})) fun b hb => ?_
  rw [← proj_eq_of_mem_hopfKernel κ p hb]
  exact proj_mem κ p b

end GroupAlgebra

section RatModInt

/-- `ℚ/ℤ`, a divisible group whose `p`-torsion `ℤ/p` is finite. -/
abbrev RatModInt : Type := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)

/-- The `n`-torsion of `ℚ/ℤ` is finite: it is `{k/n | 0 ≤ k < n}`. -/
theorem ratModInt_torsion_finite (n : ℕ) (hn : n ≠ 0) :
    {g : RatModInt | n • g = 0}.Finite := by
  refine (Set.finite_range fun k : Fin n => ((k / n : ℚ) : RatModInt)).subset ?_
  rintro g hg
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective g
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hg' : n • (q : RatModInt) = 0 := hg
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
    AddSubgroup.mem_zmultiples_iff] at hg'
  obtain ⟨m, hm⟩ := hg'
  rw [zsmul_one, nsmul_eq_mul] at hm
  have hq : q = (m : ℚ) / n := by rw [hm, mul_div_cancel_left₀ _ hn']
  have hnn : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m (Int.natCast_ne_zero.2 hn)
  refine ⟨⟨(m % (n : ℤ)).toNat, ?_⟩, ?_⟩
  · have := Int.emod_lt_of_pos m (Int.natCast_pos.2 (Nat.pos_of_ne_zero hn))
    omega
  · show ((((m % (n : ℤ)).toNat : ℕ) : ℚ) / n : ℚ) = (q : RatModInt)
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    refine ⟨m / (n : ℤ), ?_⟩
    have hr : (((m % (n : ℤ)).toNat : ℕ) : ℚ) = ((m % (n : ℤ) : ℤ) : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg hnn
    have hdiv : (m : ℚ) = ((m % (n : ℤ) : ℤ) : ℚ) + ((m / (n : ℤ) : ℤ) : ℚ) * n := by
      exact_mod_cast (Int.emod_add_ediv_mul m n).symm
    rw [zsmul_one, hr, hq, hdiv, add_div, mul_div_cancel_right₀ _ hn']
    ring

/-- `n • ·` is surjective on `ℚ/ℤ` for `n ≠ 0`. -/
theorem ratModInt_nsmul_surjective (n : ℕ) (hn : n ≠ 0) :
    Function.Surjective fun g : RatModInt => n • g := fun g => by
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective g
  refine ⟨((q / n : ℚ) : RatModInt), ?_⟩
  show n • ((q / n : ℚ) : RatModInt) = q
  rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn)]

/-- Over any field `κ` of characteristic `p`, the group algebra `κ[ℚ/ℤ]` is F-divisible: `F`
sends `x^(p)` to `x^p = p • x`, which is onto since `ℚ/ℤ` is divisible, and `A[F]` is the span of
the `x^(p)` with `x ∈ ℚ/ℤ[p] ≅ ℤ/p`, of dimension at most `p`. -/
theorem isFDivisible_ratModInt (κ : Type) [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p] :
    HopfAlgebra.IsFDivisible κ p (AddMonoidAlgebra κ RatModInt) where
  surjective_frobeniusMap := frobeniusMap_surjective κ p
    (ratModInt_nsmul_surjective p (Fact.out : p.Prime).ne_zero)
  finiteDimensional_hopfKernel := finiteDimensional_hopfKernel κ p
    (ratModInt_torsion_finite p (Fact.out : p.Prime).ne_zero)

/-- The group algebra `𝔽₂[ℚ/ℤ]` over the prime field `𝔽₂` is F-divisible (`p = 2`): `F` sends
`x^(2)` to `2 • x`, onto since `ℚ/ℤ` is divisible, and `A[F]` lies in the span of the `x^(2)` with
`x ∈ ℚ/ℤ[2] ≅ ℤ/2`. -/
theorem isFDivF2QZ :
    HopfAlgebra.IsFDivisible (ZMod 2) 2 (AddMonoidAlgebra (ZMod 2) RatModInt) :=
  isFDivisible_ratModInt (ZMod 2) 2

/-- The group algebra `𝔽₂[ℚ/ℤ]` is p-divisible for `p = 2`: `[2]` is induced by the surjection
`2 • ·` of `ℚ/ℤ`, and its Hopf kernel lies in `𝔽₂[ℤ/2]`, of dimension 2. -/
theorem isPDivF2QZ :
    HopfAlgebra.IsPDivisible (ZMod 2) 2 (AddMonoidAlgebra (ZMod 2) RatModInt) :=
  HopfAlgebra.DivisibleSanity.isPDivisible_ratModInt (ZMod 2) 2

end RatModInt

end HT.Witnesses.RingTheory.HopfAlgebra.Divisible

