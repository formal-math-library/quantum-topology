/-
The bound at a character which sees the fibre.
-/
import Canon.Bridge.Proofs.CassonGordon.SliceFilling
import Canon.Lemmas.CassonGordon.Gadget.BallInstance
import Canon.Lemmas.CassonGordon.Gadget.CharacterIndex
import Canon.Lemmas.CassonGordon.Gadget.Holonomy
import Canon.Lemmas.CassonGordon.Gadget.InducedBall
import Canon.Lemmas.CassonGordon.Gadget.InducedGadget
import Canon.Lemmas.CassonGordon.Gadget.ModelBound
import Canon.Lemmas.CassonGordon.Gadget.RootCharacter
import Canon.Lemmas.Knot.PretzelCover.CharacterBetti
import Canon.Lemmas.Knot.SliceRibbon.PretzelCaps

/-!
# The caps at a character which sees the fibre

Let a character of order `d = P ^ (a + 1)` of the double cover of `P(p, q, -r)` have the unit value
`e` on the fibre and let `p k₁ ≡ q k₂ ≡ -r k₃ ≡ 1` modulo `d`, with sum zero and the signs
`+`, `-`, `+`.  The gadget of the three powers, induced to the larger group, has the covering of
the character as its end and defect zero, so closed with a bounded filling it bounds the terms of
the three caps by one.

## Main results

* `Knot.PretzelCover.abs_unitCapTerms_le`.
-/

open Function Set Topology AlgebraicTopology FundamentalGroup CassonGordon PretzelColour
open scoped Manifold ContDiff

noncomputable section

namespace Knot.PretzelCover

/-- The sum of the products of the ratios of the legs is negative. -/
private theorem ratio_products_neg {p q r m k₁ k₂ k₃ : ℤ} (hm : r * (p + q) = p * q + m ^ 2)
    (hm0 : m ≠ 0) (hk : k₁ + k₂ + k₃ = 0) {d e₁ e₂ e₃ : ℚ} (hd : 0 < d) (he₁ : 0 < e₁)
    (he₂ : 0 < e₂) (he₃ : 0 < e₃) (h₁ : e₁ * d = p * k₁ - 1) (h₂ : e₂ * d = -(q * k₂ - 1))
    (h₃ : e₃ * d = -r * k₃ - 1) :
    (-q : ℚ) / e₂ * (p / e₁) + p / e₁ * ((-r : ℚ) / e₃) + (-r : ℚ) / e₃ * ((-q : ℚ) / e₂) < 0 := by
  have hk' : (k₁ : ℚ) + k₂ + k₃ = 0 := mod_cast hk
  have hm' : (r : ℚ) * (p + q) = p * q + (m : ℚ) ^ 2 := mod_cast hm
  have hm2 : (0 : ℚ) < (m : ℚ) ^ 2 := by
    have : (m : ℚ) ≠ 0 := mod_cast hm0
    positivity
  have key : ((-q : ℚ) / e₂ * (p / e₁) + p / e₁ * ((-r : ℚ) / e₃) +
      (-r : ℚ) / e₃ * ((-q : ℚ) / e₂)) * (d * (e₁ * e₂ * e₃)) = -(m : ℚ) ^ 2 := by
    field_simp
    linear_combination (q : ℚ) * r * h₁ - (p : ℚ) * r * h₂ - (p : ℚ) * q * h₃ +
      (p : ℚ) * q * r * hk' - hm'
  by_contra h
  have := mul_nonneg (not_lt.1 h) (mul_pos hd (mul_pos (mul_pos he₁ he₂) he₃)).le
  linarith

/-- **The bound at a character which sees the fibre.**  See the module docstring. -/
theorem abs_unitCapTerms_le {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) {p q r m : ℤ}
    (hm : r * (p + q) = p * q + m ^ 2) (hm0 : m ≠ 0) {P a b : ℕ} (hP : P.Prime) (hodd : Odd P)
    [NeZero (P ^ (b + 1))] {ψ : firstHomology σ ![q, p, -r] →+ ZMod (P ^ (a + 1))}
    {ι : ZMod (P ^ (a + 1)) →+ ZMod (P ^ (b + 1))} (hι : Injective ι)
    (hfill : ∀ (E : Type) [TopologicalSpace E] [T2Space E]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) E] [IsManifold (𝓡 3) ∞ E]
      [MulAction (Multiplicative (ZMod (P ^ (b + 1)))) E],
      (∀ g : Multiplicative (ZMod (P ^ (b + 1))),
        ContMDiff (𝓡 3) (𝓡 3) ∞ (g • · : E → E)) →
      ∀ (π : C(E, space σ ![q, p, -r]))
        (hπ : IsQuotientCoveringMap π (Multiplicative (ZMod (P ^ (b + 1)))))
        (x : space σ ![q, p, -r]) (e₀ : π ⁻¹' {x}),
        (∀ γ : FundamentalGroup (space σ ![q, p, -r]) x,
          hπ.fundamentalGroupToMulOpposite e₀ γ = MulOpposite.op (Multiplicative.ofAdd
            (ι (ψ (intLoopClass x (Additive.ofMul γ)))))) →
        ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : T2Space Z)
          (_ : MulAction (Multiplicative (ZMod (P ^ (b + 1)))) Z)
          (_ : ContinuousConstSMul (Multiplicative (ZMod (P ^ (b + 1)))) Z)
          (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : SigmaCompactSpace N)
          (_ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) N) (_ : IsManifold (𝓡 4) ∞ N)
          (_ : MulAction (Multiplicative (ZMod (P ^ (b + 1)))) N)
          (F : CoverFilling (Multiplicative (ZMod (P ^ (b + 1)))) E Z N),
          F.IsBounded P (P ^ (b + 1)))
    (x₀ : space σ ![q, p, -r]) {e k₁ k₂ k₃ : ℤ} {n₁ n₂ n₃ : ℕ}
    (hf : ∀ g, RepresentsLoop g (fibreLoop hσ hσ1 ![q, p, -r]) →
      ψ (intLoopClass x₀ (Additive.ofMul g)) = e)
    (he : IsCoprime e (P ^ (a + 1) : ℕ)) (hk : k₁ + k₂ + k₃ = 0)
    (h₁ : ((P ^ (a + 1) : ℕ) : ℤ) ∣ p * k₁ - 1) (h₂ : ((P ^ (a + 1) : ℕ) : ℤ) ∣ q * k₂ - 1)
    (h₃ : ((P ^ (a + 1) : ℕ) : ℤ) ∣ -r * k₃ - 1)
    (s₁ : 0 < p * k₁ - 1) (s₂ : q * k₂ - 1 < 0) (s₃ : 0 < -r * k₃ - 1)
    (hn₁ : n₁ = (p * k₁ - 1).natAbs) (hn₂ : n₂ = (q * k₂ - 1).natAbs)
    (hn₃ : n₃ = (-r * k₃ - 1).natAbs) :
    |capTerm n₁ k₁ (e * (n₁ / P ^ (a + 1) : ℕ)) + capTerm n₂ (-k₂) (e * (n₂ / P ^ (a + 1) : ℕ)) +
      capTerm n₃ k₃ (e * (n₃ / P ^ (a + 1) : ℕ))| ≤ 1 := by
  have : NeZero (P ^ (a + 1)) := ⟨pow_ne_zero _ hP.ne_zero⟩
  have hd1 : 1 < P ^ (a + 1) := Nat.one_lt_pow a.succ_ne_zero hP.one_lt
  have hunit : IsUnit (e : ZMod (P ^ (a + 1))) := (ZMod.coe_int_isUnit_iff_isCoprime e _).2 he.symm
  -- the powers, the legs and the gadget
  let Q : BallPowers (P ^ (a + 1)) ![q, p, -r] :=
    { power := ![k₂, k₁, k₃]
      dvd_sub_one := by
        intro i
        fin_cases i
        exacts [h₂, h₁, h₃]
      ne_one := by
        intro i
        fin_cases i
        exacts [(sub_neg.1 s₂).ne, (sub_pos.1 s₁).ne', (sub_pos.1 s₃).ne']
      sum_eq := show k₂ + k₁ + k₃ = 0 by rw [add_comm k₂, hk] }
  have hord0 : Q.order 0 = n₂ := hn₂.symm
  have hord1 : Q.order 1 = n₁ := hn₁.symm
  have hord2 : Q.order 2 = n₃ := hn₃.symm
  have hsg0 : Q.sign 0 = -1 := if_neg (not_le.2 s₂)
  have hsg1 : Q.sign 1 = 1 := if_pos s₁.le
  have hsg2 : Q.sign 2 = 1 := if_pos s₃.le
  have hexp : ∀ i, 0 < Q.exponent i := fun i =>
    Nat.pos_of_ne_zero fun h => NeZero.ne (Q.order i) (by rw [← Q.exponent_mul i, h, zero_mul])
  have hN : ∀ i, (Q.leg i).order ≠ 1 := fun i h => by
    have h' : Q.exponent i * P ^ (a + 1) = 1 := (Q.exponent_mul i).trans h
    exact hd1.ne' (Nat.eq_one_of_mul_eq_one_left h')
  have : ContinuousConstSMul (rootsOfUnity (P ^ (a + 1)) ℂ) BallCentre :=
    ⟨fun g => ((Q.centre hσ hσ1).contMDiff_smul g).continuous⟩
  obtain ⟨W, _, _, _, _, _, _, hWσ, ⟨Γ⟩⟩ := (Q.centre hσ hσ1).exists_gadget
  have : LocallyCompactSpace BallCentre :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 4)) BallCentre
  have : SigmaCompactSpace BallCentre := sigmaCompactSpace_of_locallyCompact_secondCountable
  have : SigmaCompactSpace W := hWσ
  have : LocallyCompactSpace W := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 4)) W
  have : IsCancelSMul (rootsOfUnity (P ^ (a + 1)) ℂ) W :=
    ⟨fun g h x hx => inv_mul_eq_one.1 (Γ.free _ x (by rw [mul_smul, ← hx, inv_smul_smul]))⟩
  have : Nonempty W := ⟨Γ.centre ⟨_, BallCentre.point_mem zero_mem_ballDomain 1⟩⟩
  have := pathConnectedSpace_space hσ hσ1 (p := ![q, p, -r])
  have : Nonempty (space σ ![q, p, -r]) := ⟨x₀⟩
  let D := (Q.endData hσ hσ1).endMaps hσ hσ1
  have hcover := Q.exists_isCompact_cover hσ hσ1
  have : CompactSpace (D.Section Γ) := (Q.endData hσ hσ1).compactSpace_section hσ hσ1 Γ hcover
  let := D.sectionChartedSpace Γ
  -- the induced gadget
  obtain ⟨f, hfi, hfζ⟩ := exists_rootEmbedding ι hι hunit
  obtain ⟨ζ, hζ⟩ := BallEndData.exists_twist_eq (P ^ (a + 1))
  have : IsManifold (𝓡 4) ∞ (InducedQuotient f W) :=
    isManifold_inducedQuotient_of_model Γ.contMDiff_smul
  obtain ⟨M, -, -, -⟩ := D.exists_endedManifold_induced f Γ
    (fun i v (hv : ballLevel < ‖Leg.snd v‖) =>
      one_le_ballLevel.trans (hv.le.trans (Leg.norm_snd_le v)))
    fun t δ hδ _ => (Q.endData hσ hσ1).isCompact_rest hσ hσ1 Γ hcover t hδ
  have : SigmaCompactSpace (InducedQuotient f W) := isSigmaCompact_univ_iff.1 <| by
    have h : (univ : Set (InducedQuotient f W)) = ⋃ g, range (inducedClass f g) :=
      (eq_univ_of_forall fun x => by
        obtain ⟨g, v, rfl⟩ := exists_inducedClass_eq x
        exact mem_iUnion.2 ⟨g, mem_range_self v⟩).symm
    rw [h]
    exact isSigmaCompact_iUnion _ fun g => isSigmaCompact_range (inducedClass f g).continuous
  have := D.isManifold_inducedSection f Γ
  have hπ := D.isQuotientCoveringMap_inducedSectionProj f Γ
  obtain ⟨y₀, hy₀⟩ := hπ.surjective x₀
  have : Nonempty (InducedQuotient f (D.Section Γ)) := ⟨y₀⟩
  -- the holonomy
  have hzp : ∀ j : ℤ, f (ζ ^ j) = Multiplicative.ofAdd (ι (j * (e : ZMod (P ^ (a + 1))))) :=
    fun j => by rw [map_zpow, hfζ ζ hζ, ← ofAdd_zsmul, ← map_zsmul, zsmul_eq_mul]
  have hψc : ∀ (i : Fin 3) g, RepresentsLoop g (centreLoop hσ hσ1 ![q, p, -r] i) →
      ψ (intLoopClass x₀ (Additive.ofMul g)) = ((-Q.power i : ℤ) : ZMod (P ^ (a + 1))) * e := by
    intro i g hg
    obtain ⟨k, hk'⟩ := exists_representsLoop x₀ (fibreLoop hσ hσ1 ![q, p, -r])
    have h := congrArg Multiplicative.toAdd (zpow_mul_eq_one hσ hσ1
      (AddMonoidHom.toMultiplicativeRight (ψ.comp (intLoopClass x₀))) i hg hk')
    simp only [toAdd_mul, toAdd_zpow, toAdd_one, zsmul_eq_mul] at h
    change (![q, p, -r] i : ZMod (P ^ (a + 1))) * ψ (intLoopClass x₀ (Additive.ofMul g)) +
      ψ (intLoopClass x₀ (Additive.ofMul k)) = 0 at h
    rw [hf k hk'] at h
    have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (Q.dvd_sub_one i)
    push_cast at h1 ⊢
    linear_combination (Q.power i : ZMod (P ^ (a + 1))) * h -
      ψ (intLoopClass x₀ (Additive.ofMul g)) * h1
  have hhol : ∀ γ, hπ.fundamentalGroupToMulOpposite ⟨y₀, hy₀⟩ γ = MulOpposite.op
      (Multiplicative.ofAdd (ι (ψ (intLoopClass x₀ (Additive.ofMul γ))))) :=
    fundamentalGroupToMulOpposite_eq_of_values hσ hσ1 hπ ⟨y₀, hy₀⟩
      (AddMonoidHom.toMultiplicativeRight ((ι.comp ψ).comp (intLoopClass x₀)))
      (α := fun i => f (ζ ^ (-Q.power i))) (η := f ζ)
      (fun i g hg => ((congrArg (Multiplicative.ofAdd ∘ ι) (hψc i g hg)).trans (hzp _).symm :))
      (fun g hg => ((congrArg (Multiplicative.ofAdd ∘ ι) (hf g hg)).trans (hfζ ζ hζ).symm :))
      (fun i u hu => D.inducedSectionProj_monodromy f Γ
        ⟨fun s => centreLoop hσ hσ1 ![q, p, -r] i (Circle.exp (2 * Real.pi * s)), by fun_prop⟩
        (ζ ^ (-Q.power i)) (fun v hv => ((Q.endData hσ hσ1).monodromy_centreLoop hσ hσ1 Γ hcover
          i v hv).trans (congrArg (· • v 0) (Q.char_intCast hζ i _))) u hu)
      (fun u hu => D.inducedSectionProj_monodromy f Γ
        ⟨fun s => fibreLoop hσ hσ1 ![q, p, -r] (Circle.exp (2 * Real.pi * s)), by fun_prop⟩ ζ
        (fun v hv => (Q.endData hσ hσ1).monodromy_fibreLoop hσ hσ1 Γ hcover hζ v hv) u hu)
  obtain ⟨Z, _, _, _, _, N, _, _, _, _, _, _, F, hF⟩ := hfill _
    (D.contMDiff_smul_inducedSection f Γ) (D.inducedSectionProj f Γ) hπ x₀ ⟨y₀, hy₀⟩ hhol
  obtain ⟨i, hi, hPi, hmult, hval⟩ := exists_index_of_injective hP hodd ι hι
  have hχ : Injective (ZMod.toCircle (N := P ^ (b + 1))).toMonoidHom :=
    fun x y h => Multiplicative.toAdd.injective (ZMod.injective_toCircle h)
  have hH : ∃ h : rootsOfUnity (P ^ (a + 1)) ℂ,
      ((ZMod.toCircle (N := P ^ (b + 1))).toMonoidHom (f h) : ℂ) ^ i ≠ 1 := by
    have : Fact (1 < P ^ (a + 1)) := ⟨hd1⟩
    refine ⟨ζ, fun h => hunit.ne_zero ?_⟩
    rw [hfζ ζ hζ, hval, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := P ^ (a + 1)))] at h
    exact ZMod.injective_stdAddChar h
  -- the ratios
  have hratio : BallCoords.ratio Q.leg Q.exponent 0 * BallCoords.ratio Q.leg Q.exponent 1 +
      BallCoords.ratio Q.leg Q.exponent 1 * BallCoords.ratio Q.leg Q.exponent 2 +
      BallCoords.ratio Q.leg Q.exponent 2 * BallCoords.ratio Q.leg Q.exponent 0 < 0 := by
    have he' : ∀ i, (Q.exponent i : ℚ) * (P ^ (a + 1) : ℕ) =
        (((Q.sign i : ℤ) * (![q, p, -r] i * ![k₂, k₁, k₃] i - 1) : ℤ) : ℚ) := fun i => by
      rw [← Q.order_eq i, ← Q.exponent_mul i]
      push_cast
      rfl
    have e0 := he' 0
    have e1 := he' 1
    have e2 := he' 2
    simp [hsg0, hsg1, hsg2] at e0 e1 e2
    have key := ratio_products_neg hm hm0 hk (d := ((P ^ (a + 1) : ℕ) : ℚ))
      (Nat.cast_pos.2 (NeZero.pos _)) (Nat.cast_pos.2 (hexp 1)) (Nat.cast_pos.2 (hexp 0))
      (Nat.cast_pos.2 (hexp 2)) (e₁ := Q.exponent 1) (e₂ := Q.exponent 0) (e₃ := Q.exponent 2)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
    simpa [BallCoords.ratio, BallPowers.leg, hsg0, hsg1, hsg2] using key
  -- the bound
  have hc : ∀ l, ((Q.leg l).order : ℤ) ∣
      (Q.leg l).weight * ((Q.sign l : ℤ) * Q.power l) - 1 := fun l => by
    refine ⟨Q.sign l, ?_⟩
    show (Q.sign l : ℤ) * _ * _ - 1 = (Q.order l : ℤ) * _
    rw [Q.order_eq]
    rcases Int.units_eq_one_or (Q.sign l) with h | h <;> rw [h] <;> push_cast <;> ring
  have ht : ∀ l, ((ZMod.toCircle (N := P ^ (b + 1))).toMonoidHom
      (((Q.leg l).along f).char (Multiplicative.ofAdd 1)) : ℂ) ^ i =
      ZMod.stdAddChar ((e * (Q.exponent l : ℤ) : ℤ) : ZMod ((Q.leg l).along f).order) := fun l => by
    have h1 : (Q.leg l).char (Multiplicative.ofAdd 1) = ζ := by
      simpa using Q.char_intCast hζ l 1
    show ((ZMod.toCircle (N := P ^ (b + 1))).toMonoidHom
      (f ((Q.leg l).char (Multiplicative.ofAdd 1))) : ℂ) ^ i = _
    rw [h1, hfζ ζ hζ, hval]
    exact (stdAddChar_mul (Q.exponent_mul l) e).symm
  have hfin : Module.finrank ℚ (primitivePart (P ^ (b + 1))
      (cohomologyRep (Multiplicative (ZMod (P ^ (b + 1)))) (InducedQuotient f (D.Section Γ)) 1
        (Multiplicative.ofAdd 1))) = 0 :=
    finrank_primitivePart_eq_zero hσ hσ1 hπ ⟨y₀, hy₀⟩ (ι.comp ψ) hhol
      (by rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]) fun γ hγ h => by
        have : Fact (1 < P ^ (a + 1)) := ⟨hd1⟩
        rw [AddMonoidHom.comp_apply, hf γ hγ] at h
        exact hunit.ne_zero (hι (h.trans (map_zero ι).symm))
  have hb := M.abs_add_capTerms_le hπ F hχ hi hmult (σ := 0) (n := 0)
    (fun X _ _ _ _ _ O hO hg j hj hjg _ w _ hw hneg hpos =>
      (BallCentre.ballCoords hσ hσ1 Q.leg Q.exponent (fun l => Q.exponent_mul l)
        Q.coe_char).weightDefect_induced_eq_zero Γ hσ hσ1 hexp hN Q.surjective_char hratio f
        (c := inducedClass f 1) (isOpenEmbedding_inducedClass hfi 1)
        (fun h v => inducedClass_one_smul h v)
        (fun g hg => (disjoint_smul_range_inducedClass hg).symm)
        (fun x => by
          obtain ⟨g, v, rfl⟩ := exists_inducedClass_eq x
          exact ⟨g, v, by rw [smul_inducedClass, mul_one]⟩)
        hχ hi hH hO hg hj hjg hw hneg hpos)
    (fun X _ _ _ _ _ O hO hg j hj hjg => ⟨(hF X O hO hg j hj hjg).1,
      fun w hu hw hneg hpos => (hF X O hO hg j hj hjg).2 0 (Multiplicative.ofAdd 1)
        (by rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one])
        (by rw [hfin, zero_mul]) _ hχ w hu hw i hi hPi hneg hpos⟩)
    (c := fun l => (Q.sign l : ℤ) * Q.power l) (t := fun l => e * (Q.exponent l : ℤ)) hc ht
  rw [Fin.sum_univ_three] at hb
  simp only [Int.cast_zero, zero_add, Nat.cast_zero, add_zero] at hb
  change |capTerm (Q.order 0) ((Q.sign 0 : ℤ) * k₂) _ +
    capTerm (Q.order 1) ((Q.sign 1 : ℤ) * k₁) _ +
    capTerm (Q.order 2) ((Q.sign 2 : ℤ) * k₃) _| ≤ 1 at hb
  simp only [BallPowers.exponent, hsg0, hsg1, hsg2, hord0, hord1, hord2] at hb
  simpa [add_comm, add_left_comm] using hb

end Knot.PretzelCover

end
