import Mathlib.Algebra.Lie.IdealOperations
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Algebra.Group.Subgroup.Basic

open LieAlgebra

namespace LieAlgebra

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- `(h, f)`, with `h ∈ 𝔤` and `f ∈ 𝔤*`, is an `sl₂`-pair: under some invariant identification
`ι : 𝔤 ≃ 𝔤*`, one that commutes with the action of `𝔤`, the elements `h` and `y = ι⁻¹ f` belong to an
`sl₂`-triple `(h, e, y)`, that is, `⁅h, e⁆ = 2e`, `⁅h, y⁆ = -2y` and `⁅e, y⁆ = h`. It is the same to ask
this of any given invariant identification. `h = 0` is allowed (the trivial `sl₂`). The source writes
the pair as `(ϖ, f)`, for a cocharacter `ϖ` of `[G, G]` with the derivative `h = dϖ(1)`; only `h`
appears here.
See more: ben-zvi-sakellaridis-venkatesh-relative, §3.4.1, unnumbered.
Catalogue: rt-def-sl2-pair. -/
def IsSl2Pair (h : L) (f : Module.Dual R L) : Prop :=
  ∃ (ι : L ≃ₗ⁅R, L⁆ Module.Dual R L) (e : L),
    ⁅h, e⁆ = 2 • e ∧ ⁅h, ι.symm f⁆ = -(2 • ι.symm f) ∧ ⁅e, ι.symm f⁆ = h

/-- The locus `O_J`: the `x = Σ_{i ∈ J} c_i f_i + q` with every `c_i ≠ 0` and `q ∈ 𝔟` that are
nilpotent elements of `L` (`ad x` nilpotent and `x ∈ [L, L]`).
See more: frenkel-gaitsgory-local-geometric-langlands, section 2.9, unnumbered.
Catalogue: rt-def-locus-o-j-nilpotent-elements-support-j. -/
def nilpotentLocusWithSupport {ι : Type*} (b : LieSubalgebra R L) (f : ι → L) (J : Finset ι) :
    Set L :=
  {x | (∃ c : ι → R, (∀ i ∈ J, c i ≠ 0) ∧ x - ∑ i ∈ J, c i • f i ∈ b) ∧
    IsNilpotent (ad R L x) ∧ x ∈ ⁅(⊤ : LieIdeal R L), (⊤ : LieIdeal R L)⁆}

variable (K : Type*) [Field K] [LieAlgebra K L]

/-- The decreasing filtration `𝔤_n = ⨁_{j ≥ n} 𝔤(j)`, where `𝔤(j)` is the `j`-eigenspace of
`ad h`, for `h` the neutral element of an `sl₂`-triple `{e, f, h}`. `ad h` acts on
`𝔤_n / 𝔤_{n+1}` by `n`. Over a field of characteristic zero, so that distinct integer weights
stay distinct in `K`.
See more: beilinson-drinfeld-hitchin, §2.10.3, unnumbered.
Catalogue: rt-con-jacobson-morozov-sl2-triple-associated-parabolic. -/
def jacobsonMorozovFiltration [CharZero K] (h : L) (n : ℤ) : Submodule K L :=
  ⨆ j : {j : ℤ // n ≤ j}, (ad K L h).eigenspace (j.1 : K)

/-- The parabolic `𝔭 = 𝔭_e = 𝔤_0` of the Jacobson–Morozov filtration, as a Lie subalgebra
(`⁅𝔤(i), 𝔤(j)⁆ ⊆ 𝔤(i + j)`).
See more: beilinson-drinfeld-hitchin, §2.10.3, unnumbered.
Catalogue: rt-con-jacobson-morozov-sl2-triple-associated-parabolic. -/
def jacobsonMorozovParabolic [CharZero K] (h : L) : LieSubalgebra K L where
  __ := jacobsonMorozovFiltration K h 0
  lie_mem' {x y} hx hy := by
    simp only [Submodule.carrier_eq_coe, SetLike.mem_coe] at hx hy ⊢
    refine Submodule.iSup_induction _ (motive := fun x => ⁅x, y⁆ ∈ _) hx ?_
      (by simp only [zero_lie, Submodule.zero_mem])
      fun _ _ h₁ h₂ => by simpa only [add_lie] using add_mem h₁ h₂
    intro i x hx
    refine Submodule.iSup_induction _ (motive := fun y => ⁅x, y⁆ ∈ _) hy ?_
      (by simp only [lie_zero, Submodule.zero_mem])
      fun _ _ h₁ h₂ => by simpa only [lie_add] using add_mem h₁ h₂
    intro j y hy
    refine Submodule.mem_iSup_of_mem ⟨i.1 + j.1, by have := i.2; have := j.2; omega⟩ ?_
    rw [Module.End.mem_eigenspace_iff, ad_apply] at hx hy ⊢
    rw [leibniz_lie, hx, hy, smul_lie, lie_smul, ← add_smul]
    congr 1
    push_cast
    ring

end LieAlgebra

namespace Subgroup

variable {G : Type*} [Group G] (P : Subgroup G) (S : Type*) [MulAction P S]
  {k : Type*} [AddCommGroup k]

/-- `X = S ×^P G`: the quotient of `S × G` by `p · (s, g) = (p • s, p g)`, for `P = HU` acting on
the `H`-representation `S = S₊`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §4.1.2, unnumbered prose.
Catalogue: rt-con-ga-bundle-x-built-nilpotent-element-sl2-triple. -/
def InducedSpace : Type _ := MulAction.orbitRel.Quotient P (S × G)

/-- The right action of `G` on `X = S ×^P G`, `[s, g] · g' = [s, g g']`, written as a left action
of `Gᵐᵒᵖ`. It is well defined because `P` acts on the left.
See more: ben-zvi-sakellaridis-venkatesh-relative, §4.1.2, unnumbered prose.
Catalogue: rt-con-ga-bundle-x-built-nilpotent-element-sl2-triple. -/
instance InducedSpace.instMulActionMulOpposite : MulAction Gᵐᵒᵖ (P.InducedSpace S) where
  smul g' := Quotient.map' (fun x => (x.1, x.2 * g'.unop)) fun _ _ ⟨p, hp⟩ =>
    ⟨p, by subst hp; exact Prod.ext rfl (mul_assoc _ _ _).symm⟩
  one_smul x := Quotient.inductionOn' x fun x => congrArg Quotient.mk'' (Prod.ext rfl (mul_one _))
  mul_smul a b x := Quotient.inductionOn' x fun x =>
    congrArg Quotient.mk'' (Prod.ext rfl (mul_assoc _ _ _).symm)

/-- The relation `(s, a, g) ~ (p • s, a + χ p, p g)` on `S × k × G`, `χ : P → 𝔾ₐ` the additive
character.
See more: ben-zvi-sakellaridis-venkatesh-relative, §4.1.2, unnumbered prose.
Catalogue: rt-con-ga-bundle-x-built-nilpotent-element-sl2-triple. -/
def gaBundleSetoid (χ : P →* Multiplicative k) : Setoid (S × k × G) where
  r x y := ∃ p : P, (p • y.1, y.2.1 + (χ p).toAdd, (p : G) * y.2.2) = x
  iseqv := by
    refine ⟨fun x => ⟨1, by simp only [one_smul, map_one, toAdd_one, add_zero,
      OneMemClass.coe_one, one_mul, Prod.mk.eta]⟩, ?_, ?_⟩
    · rintro x y ⟨p, rfl⟩
      exact ⟨p⁻¹, by simp only [inv_smul_smul, map_inv, toAdd_inv, add_neg_cancel_right,
        InvMemClass.coe_inv, inv_mul_cancel_left, Prod.mk.eta]⟩
    · rintro x y z ⟨p, rfl⟩ ⟨q, rfl⟩
      exact ⟨p * q, by simp only [mul_smul, map_mul, toAdd_mul, coe_mul, mul_assoc,
        Prod.mk.injEq, and_true, true_and]; abel⟩

/-- The `𝔾ₐ`-bundle `Ψ = (S × k × G) / P` over `X`, with `P` acting on `k` through `χ`. For `χ`
onto it is `S₊ ×^{HU¹} G`, `HU¹ = ker χ`; for `χ = 0` (`f = 0`) it is the trivial `X × k`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §4.1.2, unnumbered prose.
Catalogue: rt-con-ga-bundle-x-built-nilpotent-element-sl2-triple. -/
abbrev GaBundle (χ : P →* Multiplicative k) : Type _ := Quotient (P.gaBundleSetoid S χ)

/-- The right action of `G` on `Ψ = (S × k × G) / P`, `[s, a, g] · g' = [s, a, g g']`, written as a
left action of `Gᵐᵒᵖ`. It is well defined because `P` acts on the left.
See more: ben-zvi-sakellaridis-venkatesh-relative, §4.1.2, unnumbered prose.
Catalogue: rt-con-ga-bundle-x-built-nilpotent-element-sl2-triple. -/
instance GaBundle.instMulActionMulOpposite (χ : P →* Multiplicative k) :
    MulAction Gᵐᵒᵖ (P.GaBundle S χ) where
  smul g' := Quotient.map' (fun x => (x.1, x.2.1, x.2.2 * g'.unop)) fun _ _ ⟨p, hp⟩ =>
    ⟨p, by subst hp; exact Prod.ext rfl (Prod.ext rfl (mul_assoc _ _ _).symm)⟩
  one_smul x := Quotient.inductionOn' x fun x =>
    congrArg Quotient.mk'' (Prod.ext rfl (Prod.ext rfl (mul_one _)))
  mul_smul a b x := Quotient.inductionOn' x fun x =>
    congrArg Quotient.mk'' (Prod.ext rfl (Prod.ext rfl (mul_assoc _ _ _).symm))

variable {P S}

/-- The bundle projection `Ψ → X`, `[s, a, g] ↦ [s, g]`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §4.1.2, unnumbered prose.
Catalogue: rt-con-ga-bundle-x-built-nilpotent-element-sl2-triple. -/
def GaBundle.proj {χ : P →* Multiplicative k} : P.GaBundle S χ → P.InducedSpace S :=
  Quotient.map' (fun x => (x.1, x.2.2)) fun _ _ ⟨p, hp⟩ => ⟨p, by subst hp; rfl⟩

/-- The action of `𝔾ₐ = k` on `Ψ` along the fibres: `t + [s, a, g] = [s, a + t, g]`.
See more: ben-zvi-sakellaridis-venkatesh-relative, §4.1.2, unnumbered prose.
Catalogue: rt-con-ga-bundle-x-built-nilpotent-element-sl2-triple. -/
def GaBundle.translate {χ : P →* Multiplicative k} (t : k) : P.GaBundle S χ → P.GaBundle S χ :=
  Quotient.map' (fun x => (x.1, x.2.1 + t, x.2.2)) fun _ _ ⟨p, hp⟩ =>
    ⟨p, by subst hp; exact Prod.ext rfl (Prod.ext (by dsimp only; abel) rfl)⟩

end Subgroup
