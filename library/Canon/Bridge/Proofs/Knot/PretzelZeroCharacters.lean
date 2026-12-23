/-
The bound at a character which vanishes on the fibre.
-/
import Canon.Bridge.Proofs.CassonGordon.SliceFilling
import Canon.Lemmas.CassonGordon.Gadget.CharacterIndex
import Canon.Lemmas.CassonGordon.Gadget.End.PantsGadget
import Canon.Lemmas.CassonGordon.Gadget.End.PantsSphere.Basic
import Canon.Lemmas.CassonGordon.Gadget.Gluing
import Canon.Lemmas.CassonGordon.Gadget.Holonomy
import Canon.Lemmas.CassonGordon.Gadget.InducedGadget
import Canon.Lemmas.CassonGordon.Gadget.InducedPants
import Canon.Lemmas.CassonGordon.Gadget.ModelBound
import Canon.Lemmas.CassonGordon.Gadget.PantsInstance
import Canon.Lemmas.CassonGordon.Gadget.RootCharacter
import Canon.Lemmas.Knot.PretzelCover.CharacterBetti
import Canon.Lemmas.Knot.SliceRibbon.PretzelCaps

/-!
# The bound at a character which vanishes on the fibre

Let a character of prime order of the glued space of parameters `q, p, -r` vanish on the fibre,
with the colours `B, A, -(A + B)` round the centres, and let its covers have bounded fillings.
The pants gadget with arms of orders `q, p, r` and weights `-1, -1, 1`, induced along the
inclusion of the colours, has the defect `-4`; closed up by a filling and caps it bounds the
three cap terms.

## Main results

* `Knot.PretzelCover.abs_zeroCapTerms_le`.
-/

open Function Set Topology Manifold AlgebraicTopology FundamentalGroup CassonGordon PretzelColour
open scoped Manifold ContDiff

noncomputable section

namespace Knot.PretzelCover

/-- The value of a colour at the generator of a leg of order `N`. -/
private theorem stdAddChar_colour {d N : ℕ} [NeZero d] [NeZero N] (hd : d.Prime) {x : ℤ}
    (h : (d : ℤ) ∣ N * x) :
    ZMod.stdAddChar ((x % d * (N / d : ℕ) : ℤ) : ZMod N) = ZMod.stdAddChar (x : ZMod d) := by
  by_cases hx : (d : ℤ) ∣ x
  · rw [Int.emod_eq_zero_of_dvd hx, zero_mul, (ZMod.intCast_zmod_eq_zero_iff_dvd x d).2 hx]
    simp
  · have hN : d ∣ N := Int.natCast_dvd_natCast.1 (((Nat.prime_iff_prime_int.1 hd).dvd_or_dvd h
      ).resolve_right hx)
    rw [stdAddChar_mul (Nat.div_mul_cancel hN), ← ZMod.intCast_mod x d]

/-- A cap of the inverse weight. -/
private theorem capTerm_neg_one (N : ℕ) (t : ℤ) : capTerm N (-1) t = -capTerm N 1 t := by
  simp only [capTerm, pairSum_neg]
  push_cast
  ring

/-- A cap at the opposite value. -/
private theorem capTerm_neg_right (N : ℕ) [NeZero N] (c t : ℤ) :
    capTerm N c (-t) = capTerm N c t := by
  simp only [capTerm, pairSum_neg_right]

/-- Where `m ≠ 0` the sum of the slopes is negative. -/
private theorem slope_neg {p q r m : ℤ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hm : r * (p + q) = p * q + m ^ 2) (hm0 : m ≠ 0) :
    ((-1 : ℤ) : ℚ) / (q.natAbs : ℕ) + ((-1 : ℤ) : ℚ) / (p.natAbs : ℕ) +
      ((1 : ℤ) : ℚ) / (r.natAbs : ℕ) < 0 := by
  have hcast : ∀ {x : ℤ}, 0 < x → ((x.natAbs : ℕ) : ℚ) = (x : ℚ) := fun hx => by
    rw [Nat.cast_natAbs, abs_of_pos hx]
  rw [hcast hp, hcast hq, hcast hr]
  have hpQ : (0 : ℚ) < p := Int.cast_pos.2 hp
  have hqQ : (0 : ℚ) < q := Int.cast_pos.2 hq
  have hrQ : (0 : ℚ) < r := Int.cast_pos.2 hr
  have hlt : (p : ℚ) * q < r * (p + q) := by
    have h2 : 0 < m ^ 2 := pow_two_pos_of_ne_zero hm0
    exact_mod_cast (show p * q < r * (p + q) by linarith)
  push_cast
  field_simp
  nlinarith

/-- The count of the colours which do not vanish. -/
private theorem colours_count {d : ℕ} {A B : ℤ} {η : ℕ}
    (hη : η + 2 = (if A % (d : ℤ) = 0 then 0 else 1) + (if B % (d : ℤ) = 0 then 0 else 1) +
      (if (A + B) % (d : ℤ) = 0 then 0 else 1)) :
    (∃ e : PantsEnd, (e.order B A : ZMod d) ≠ 0) ∧
      ((∀ e : PantsEnd, (e.order B A : ZMod d) ≠ 0) → 1 ≤ η) := by
  have hz : ∀ x : ℤ, (x : ZMod d) = 0 ↔ x % (d : ℤ) = 0 := fun x =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd x d).trans
      ⟨Int.emod_eq_zero_of_dvd, Int.dvd_of_emod_eq_zero⟩
  refine ⟨?_, fun hall => ?_⟩
  · by_contra h
    push Not at h
    have h0 : B % (d : ℤ) = 0 := (hz B).1 (h .zero)
    have h1 : A % (d : ℤ) = 0 := (hz A).1 (h .one)
    have h2 : (A + B) % (d : ℤ) = 0 := by rw [Int.add_emod, h0, h1]; simp
    rw [if_pos h0, if_pos h1, if_pos h2] at hη
    omega
  · have h0 : B % (d : ℤ) ≠ 0 := fun h => hall .zero ((hz B).2 h)
    have h1 : A % (d : ℤ) ≠ 0 := fun h => hall .one ((hz A).2 h)
    have h2 : (A + B) % (d : ℤ) ≠ 0 := fun h => hall .infty (by
      show ((-(B + A) : ℤ) : ZMod d) = 0
      rw [Int.cast_neg, add_comm B A, (hz _).2 h, neg_zero])
    rw [if_neg h0, if_neg h1, if_neg h2] at hη
    omega

section Holonomy

variable {n : ℕ} [NeZero n] {a b : ℤ} {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) {p : Fin 3 → ℤ}
  {k : ℂ → ℂ × ℝ} (hk : IsPantsSphere σ k) (arms : ∀ i, PantsArm n a b (PantsCentre.endOf i))
  (ε : Fin 3 → ℤˣ) (hweight : ∀ i, (arms i).weight = (ε i : ℤ))
  (hp : ∀ i, p i = -(ε i : ℤ) * (arms i).order)
  {W : Type} [TopologicalSpace W] [T2Space W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
  [IsManifold (𝓡 4) ∞ W] [MulAction (rootsOfUnity n ℂ) W]
  [ContinuousConstSMul (rootsOfUnity n ℂ) W] [Nonempty W] [Nonempty (space σ p)]
  (Γ : Gadget (PantsCentre.centre arms) W) {G : Type} [CommGroup G] [Finite G]
  (ιH : rootsOfUnity n ℂ →* G)

/-- The holonomy of the induced section of the end of a pants gadget. -/
private theorem holonomy_eq {x₀ : space σ p}
    (hπ : IsQuotientCoveringMap
      ((PantsCentre.endMaps hσ hσ1 hk arms ε hweight hp).inducedSectionProj ιH Γ) G)
    (e₀ : (PantsCentre.endMaps hσ hσ1 hk arms ε hweight hp).inducedSectionProj ιH Γ ⁻¹' {x₀})
    (θ : FundamentalGroup (space σ p) x₀ →* G)
    (hc : ∀ i g, RepresentsLoop g (centreLoop hσ hσ1 p i) →
      θ g = ιH ((arms i).leg.char (Multiplicative.ofAdd 1)))
    (hf : ∀ g, RepresentsLoop g (fibreLoop hσ hσ1 p) → θ g = 1)
    (γ : FundamentalGroup (space σ p) x₀) :
    hπ.fundamentalGroupToMulOpposite e₀ γ = MulOpposite.op (θ γ) := by
  let D := PantsCentre.endMaps hσ hσ1 hk arms ε hweight hp
  have : CompactSpace (D.Section Γ) :=
    PantsCentre.compactSpace_section hσ hσ1 hk arms ε hweight hp Γ
  refine fundamentalGroupToMulOpposite_eq_of_values hσ hσ1 hπ e₀ θ hc hf
    (fun i u hu => ?_) (fun u hu => ?_) γ
  · exact D.inducedSectionProj_monodromy ιH Γ
      ⟨fun t => centreLoop hσ hσ1 p i (Circle.exp (2 * Real.pi * (t : ℝ))), by fun_prop⟩ _
      (fun v hv => PantsCentre.monodromy_centreLoop hσ hσ1 hk arms ε hweight hp Γ i v hv) u hu
  · have h := D.inducedSectionProj_monodromy ιH Γ
      ⟨fun t => fibreLoop hσ hσ1 p (Circle.exp (2 * Real.pi * (t : ℝ))), by fun_prop⟩ 1
      (fun v hv => (PantsCentre.monodromy_fibreLoop hσ hσ1 hk arms ε hweight hp Γ v hv).trans
        (one_smul _ _).symm) u hu
    simpa only [map_one ιH] using h

end Holonomy

/-- **The bound at a character which vanishes on the fibre.**  See the module docstring. -/
theorem abs_zeroCapTerms_le {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) {p q r m : ℤ} (hp : 0 < p)
    (hq : 0 < q) (hr : 0 < r) (hm : r * (p + q) = p * q + m ^ 2) (hm0 : m ≠ 0) {P b : ℕ}
    (hP : P.Prime) (hodd : Odd P) [NeZero (P ^ (b + 1))]
    {ψ : firstHomology σ ![q, p, -r] →+ ZMod (P ^ (0 + 1))}
    {ι : ZMod (P ^ (0 + 1)) →+ ZMod (P ^ (b + 1))} (hι : Injective ι)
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
    (x₀ : space σ ![q, p, -r]) {A B : ℤ} {η : ℕ}
    (hf : ∀ g, RepresentsLoop g (fibreLoop hσ hσ1 ![q, p, -r]) →
      ψ (intLoopClass x₀ (Additive.ofMul g)) = 0)
    (hc₀ : ∀ g, RepresentsLoop g (centreLoop hσ hσ1 ![q, p, -r] 0) →
      ψ (intLoopClass x₀ (Additive.ofMul g)) = B)
    (hc₁ : ∀ g, RepresentsLoop g (centreLoop hσ hσ1 ![q, p, -r] 1) →
      ψ (intLoopClass x₀ (Additive.ofMul g)) = A)
    (hc₂ : ∀ g, RepresentsLoop g (centreLoop hσ hσ1 ![q, p, -r] 2) →
      ψ (intLoopClass x₀ (Additive.ofMul g)) = -(A + B : ℤ))
    (hη : η + 2 = (if A % (P : ℤ) = 0 then 0 else 1) + (if B % (P : ℤ) = 0 then 0 else 1) +
      (if (A + B) % (P : ℤ) = 0 then 0 else 1)) :
    |capTerm r.natAbs 1 ((A + B) % P * (r.natAbs / P : ℕ)) -
      capTerm p.natAbs 1 (A % P * (p.natAbs / P : ℕ)) -
      capTerm q.natAbs 1 (B % P * (q.natAbs / P : ℕ)) - 1| ≤ 1 + η := by
  classical
  -- the colours and the orders
  have hdP : P ^ (0 + 1) = P := by rw [zero_add, pow_one]
  have hdprime : (P ^ (0 + 1)).Prime := hdP.symm ▸ hP
  have : NeZero (P ^ (0 + 1)) := ⟨hdprime.ne_zero⟩
  have : Fact (1 < P ^ (0 + 1)) := ⟨hdprime.one_lt⟩
  have := pathConnectedSpace_space hσ hσ1 (p := ![q, p, -r])
  let col : Fin 3 → ℤ := fun i => (PantsCentre.endOf i).order B A
  let N : Fin 3 → ℕ := ![q.natAbs, p.natAbs, r.natAbs]
  let ε : Fin 3 → ℤˣ := ![-1, -1, 1]
  have hN : ∀ i, NeZero (N i) := fun i => ⟨by fin_cases i <;> simp [N] <;> omega⟩
  have hpN : ∀ i, (![q, p, -r] : Fin 3 → ℤ) i = -(ε i : ℤ) * (N i : ℤ) := fun i => by
    fin_cases i <;> simp [N, ε, abs_of_pos hq, abs_of_pos hp, abs_of_pos hr]
  have hp0 : ∀ i, (![q, p, -r] : Fin 3 → ℤ) i ≠ 0 := fun i => by
    fin_cases i <;> simp [hq.ne', hp.ne', hr.ne']
  have hcol : ∀ i g, RepresentsLoop g (centreLoop hσ hσ1 ![q, p, -r] i) →
      ψ (intLoopClass x₀ (Additive.ofMul g)) = (col i : ZMod (P ^ (0 + 1))) := by
    intro i g hg
    fin_cases i
    · exact hc₀ g hg
    · exact hc₁ g hg
    · refine (hc₂ g hg).trans ?_
      show _ = ((-(B + A) : ℤ) : ZMod (P ^ (0 + 1)))
      push_cast
      ring
  have hdiv : ∀ i, ((P ^ (0 + 1) : ℕ) : ℤ) ∣ (N i : ℤ) * col i := by
    intro i
    obtain ⟨g, hg⟩ := exists_representsLoop x₀ (centreLoop hσ hσ1 ![q, p, -r] i)
    obtain ⟨k, hk⟩ := exists_representsLoop x₀ (fibreLoop hσ hσ1 ![q, p, -r])
    have h := congrArg Multiplicative.toAdd (zpow_mul_eq_one hσ hσ1
      (AddMonoidHom.toMultiplicativeRight (ψ.comp (intLoopClass x₀))) i hg hk)
    rw [toAdd_mul, toAdd_zpow, toAdd_one] at h
    change (![q, p, -r] : Fin 3 → ℤ) i • ψ (intLoopClass x₀ (Additive.ofMul g)) +
      ψ (intLoopClass x₀ (Additive.ofMul k)) = 0 at h
    rw [hcol i g hg, hf k hk, add_zero, zsmul_eq_mul, ← Int.cast_mul,
      ZMod.intCast_zmod_eq_zero_iff_dvd, hpN i, mul_assoc] at h
    rcases Int.units_eq_one_or (ε i) with e | e <;> simpa [e] using h
  obtain ⟨⟨e', he'⟩, hηall⟩ := colours_count (d := P ^ (0 + 1)) (A := A) (B := B) (η := η)
    (by rw [hdP]; exact hη)
  have hunit : IsUnit ((e'.order B A : ℤ) : ZMod (P ^ (0 + 1))) :=
    have : Fact (P ^ (0 + 1)).Prime := ⟨hdprime⟩
    isUnit_iff_ne_zero.2 he'
  have hsurj : Surjective PantsCentre.endOf := fun e => by
    cases e
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  -- the gadget and its end
  let arms : ∀ i, PantsArm (P ^ (0 + 1)) B A (PantsCentre.endOf i) := fun i =>
    have := hN i
    PantsArm.ofOrder (N i) (ε i) (hdiv i)
  have hweight : ∀ i, (arms i).weight = (ε i : ℤ) := fun _ => rfl
  have hslope : ∑ i, ((arms i).weight : ℚ) / (arms i).order < 0 := by
    rw [Fin.sum_univ_three]
    exact slope_neg hp hq hr hm hm0
  obtain ⟨k, hk⟩ := exists_isPantsSphere hσ hσ1
  obtain ⟨W, tW, t2W, csW, imW, actW, ccW, hscW, ⟨Γ⟩⟩ :=
    (PantsCentre.centre arms).exists_gadget
  have : SigmaCompactSpace W := hscW
  have : Nonempty W := ⟨Γ.centre (Classical.arbitrary _)⟩
  have : LocallyCompactSpace W := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 4)) W
  have : IsCancelSMul (rootsOfUnity (P ^ (0 + 1)) ℂ) W := ⟨fun g g' w e => by
    have h := Γ.free (g'⁻¹ * g) w (by rw [mul_smul, e, inv_smul_smul])
    exact (inv_mul_eq_one.1 h).symm⟩
  let D := PantsCentre.endMaps hσ hσ1 hk arms ε hweight hpN
  have : CompactSpace (D.Section Γ) :=
    PantsCentre.compactSpace_section hσ hσ1 hk arms ε hweight hpN Γ
  -- the inclusion of the colours
  let e := MulEquiv.ofBijective (rootsHom (P ^ (0 + 1))) (bijective_rootsHom (P ^ (0 + 1)))
  let ιH : rootsOfUnity (P ^ (0 + 1)) ℂ →* Multiplicative (ZMod (P ^ (b + 1))) :=
    (AddMonoidHom.toMultiplicative ι).comp e.symm.toMonoidHom
  have hιH : ∀ x, ιH (rootsHom (P ^ (0 + 1)) (Multiplicative.ofAdd x)) =
      Multiplicative.ofAdd (ι x) :=
    fun x => congrArg (AddMonoidHom.toMultiplicative ι) (e.symm_apply_apply _)
  have hιinj : Injective ιH := Injective.comp (g := AddMonoidHom.toMultiplicative ι)
    (fun x y h => Multiplicative.toAdd.injective (hι (congrArg Multiplicative.toAdd h :)))
    e.symm.injective
  have hchar : ∀ i, ιH ((arms i).leg.char (Multiplicative.ofAdd 1)) =
      Multiplicative.ofAdd (ι (col i)) := fun i => by
    have := hN i
    exact (congrArg ιH (PantsArm.char_ofOrder_one (N i) (ε i) (hdiv i))).trans (hιH _)
  -- the induced manifold
  have : IsManifold (𝓡 4) ∞ (InducedQuotient ιH W) := isManifold_inducedQuotient Γ.contMDiff_smul
  have : SigmaCompactSpace (InducedQuotient ιH W) := by
    refine isSigmaCompact_univ_iff.1 ?_
    rw [show (univ : Set (InducedQuotient ιH W)) =
        ⋃ g : Multiplicative (ZMod (P ^ (b + 1))), range (inducedClass ιH g) from
      (eq_univ_of_forall fun x => by
        obtain ⟨g, w, rfl⟩ := exists_inducedClass_eq x
        exact mem_iUnion.2 ⟨g, mem_range_self w⟩).symm]
    exact isSigmaCompact_iUnion _ fun g => isSigmaCompact_range (inducedClass ιH g).continuous
  obtain ⟨M, -, -, hMo⟩ := D.exists_endedManifold_induced ιH Γ
    (fun i v hv => by
      have h : (1 : ℝ) < ‖Leg.snd v‖ := hv
      linarith [Leg.norm_snd_le v])
    (fun t δ hδ hδ1 => PantsCentre.isCompact_rest hσ hσ1 hk arms ε hweight hpN Γ t hδ hδ1)
  let := D.sectionChartedSpace Γ
  have := D.isManifold_inducedSection ιH Γ
  have : Nonempty (D.Section Γ) := ⟨(D.surjective_sectionProj Γ x₀).choose⟩
  have hπ : IsQuotientCoveringMap (D.inducedSectionProj ιH Γ)
      (Multiplicative (ZMod (P ^ (b + 1)))) :=
    D.isQuotientCoveringMap_inducedSectionProj ιH Γ
  obtain ⟨y₀, hy₀⟩ := hπ.surjective x₀
  -- the holonomy and the filling
  have hhol : ∀ γ, hπ.fundamentalGroupToMulOpposite (⟨y₀, hy₀⟩ :
      (D.inducedSectionProj ιH Γ) ⁻¹' {x₀}) γ = MulOpposite.op (Multiplicative.ofAdd
        (ι (ψ (intLoopClass x₀ (Additive.ofMul γ))))) :=
    holonomy_eq hσ hσ1 hk arms ε hweight hpN Γ ιH hπ ⟨y₀, hy₀⟩
      (AddMonoidHom.toMultiplicativeRight ((ι.comp ψ).comp (intLoopClass x₀)))
      (fun i g hg => (congrArg (fun x => Multiplicative.ofAdd (ι x)) (hcol i g hg)).trans
        (hchar i).symm)
      (fun g hg => by
        show Multiplicative.ofAdd (ι (ψ (intLoopClass x₀ (Additive.ofMul g)))) = 1
        rw [hf g hg, map_zero, ofAdd_zero])
  obtain ⟨Z, tZ, t2Z, actZ, ccZ, NF, tN, t2N, scN, csN, imN, actN, F, hF⟩ :=
    hfill _ (D.contMDiff_smul_inducedSection ιH Γ) _ hπ x₀ ⟨y₀, hy₀⟩ hhol
  -- the character and the bound on the end
  obtain ⟨i, hi, hPi, hmult, hχι⟩ := exists_index_of_injective hP hodd ι hι
  let χ := (ZMod.toCircle (N := P ^ (b + 1))).toMonoidHom
  have hχ : Injective χ := fun x y h =>
    Multiplicative.toAdd.injective (ZMod.injective_toCircle h)
  have hord : orderOf (Multiplicative.ofAdd (1 : ZMod (P ^ (b + 1)))) = P ^ (b + 1) := by
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  obtain ⟨i₀, hi₀⟩ := hsurj e'
  have hrank := finrank_primitivePart_le_mul hσ hσ1 hπ _ (ι.comp ψ) hhol hord hp0
    (α := fun i => ι (col i)) (fun i g hg => congrArg ι (hcol i g hg))
    (fun g hg => by rw [AddMonoidHom.comp_apply, hf g hg, map_zero]) (i := i₀)
    (fun h => he' (by subst hi₀; exact hι (h.trans (map_zero ι).symm)))
    (η := η) (fun hall => hηall fun e h => by
      obtain ⟨j, rfl⟩ := hsurj e
      exact hall j ((congrArg ι h).trans (map_zero ι)))
  -- the closed model
  have hnontriv : ∃ h, (χ (ιH h) : ℂ) ^ i ≠ 1 := ⟨rootsHom _ (Multiplicative.ofAdd 1), by
    rw [hιH, hχι, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := P ^ (0 + 1)))]
    exact fun h => one_ne_zero (ZMod.injective_stdAddChar h)⟩
  have hmodel := M.abs_add_capTerms_le hπ F hχ hi hmult (σ := -1)
    (fun X _ _ _ _ _ O hO hg j hj hjg hjO w _ hw hneg hpos =>
      PantsCentre.weightDefect_induced_eq_neg_four Γ hunit hslope ιH
        (isOpenEmbedding_inducedClass hιinj 1) (inducedClass_one_smul (ι := ιH))
        (fun g hg => by
          have h := (disjoint_smul_range_inducedClass (Y := W) hg).symm
          rwa [image_smul] at h)
        (fun x => by
          obtain ⟨g, w, rfl⟩ := exists_inducedClass_eq x
          exact ⟨g, w, by rw [smul_inducedClass, mul_one]⟩)
        (OM := fun z x => IsLocalCycleAt M.orientation z x)
        (fun z x hz => hz.push (by simp) (inducedClass ιH 1)
          BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint
          ((contMDiff_inducedClass Γ.contMDiff_smul 1).mdifferentiableAt (by simp)) (hMo 1 x)
          fun _ h => injective_inducedClass hιinj 1 h)
        hχ hi hnontriv hO hg hj hjg hjO hw hneg hpos)
    (n := η)
    (fun X _ _ _ _ _ O hO hg j hj hjg => by
      obtain ⟨h0, h1⟩ := hF X O hO hg j hj hjg
      exact ⟨h0, fun w hu hw hneg hpos =>
        h1 η _ hord hrank χ hχ w hu hw i hi hPi hneg hpos⟩)
    (c := ![-1, -1, 1])
    (t := ![B % (P ^ (0 + 1) : ℕ) * (q.natAbs / P ^ (0 + 1) : ℕ),
      A % (P ^ (0 + 1) : ℕ) * (p.natAbs / P ^ (0 + 1) : ℕ),
      -((A + B) % (P ^ (0 + 1) : ℕ) * (r.natAbs / P ^ (0 + 1) : ℕ))])
    (fun l => by fin_cases l <;> simp [arms, PantsArm.leg, PantsArm.ofOrder, ε])
    (fun l => by
      have := hN l
      show (χ (ιH ((arms l).leg.char (Multiplicative.ofAdd 1))) : ℂ) ^ i = _
      rw [hchar l, hχι]
      fin_cases l
      · exact (stdAddChar_colour hdprime (hdiv 0)).symm
      · exact (stdAddChar_colour hdprime (hdiv 1)).symm
      · have hdiv2 : ((P ^ (0 + 1) : ℕ) : ℤ) ∣ (N 2 : ℤ) * (A + B) := by
          have h := hdiv 2
          rwa [show col 2 = -(A + B) from congrArg Neg.neg (add_comm B A), mul_neg, dvd_neg] at h
        show ZMod.stdAddChar ((-(B + A) : ℤ) : ZMod (P ^ (0 + 1))) = ZMod.stdAddChar
          ((-((A + B) % (P ^ (0 + 1) : ℕ) * (N 2 / P ^ (0 + 1) : ℕ)) : ℤ) : ZMod (N 2))
        rw [Int.cast_neg, Int.cast_neg, AddChar.map_neg_eq_inv, AddChar.map_neg_eq_inv,
          add_comm B A]
        exact congrArg Inv.inv (stdAddChar_colour hdprime hdiv2).symm)
  have : NeZero r.natAbs := hN 2
  have hsum : ((-1 : ℤ) : ℚ) + (capTerm q.natAbs (-1) (B % P * (q.natAbs / P : ℕ)) +
      capTerm p.natAbs (-1) (A % P * (p.natAbs / P : ℕ)) +
      capTerm r.natAbs 1 (-((A + B) % P * (r.natAbs / P : ℕ)))) =
      capTerm r.natAbs 1 ((A + B) % P * (r.natAbs / P : ℕ)) -
        capTerm p.natAbs 1 (A % P * (p.natAbs / P : ℕ)) -
        capTerm q.natAbs 1 (B % P * (q.natAbs / P : ℕ)) - 1 := by
    rw [capTerm_neg_one, capTerm_neg_one, capTerm_neg_right]
    push_cast
    ring
  rw [Fin.sum_univ_three] at hmodel
  have e1 : ((P ^ (0 + 1) : ℕ) : ℤ) = (P : ℤ) := by rw [zero_add, pow_one]
  have e2 : ∀ x : ℕ, x / P ^ (0 + 1) = x / P := fun x => by rw [zero_add, pow_one]
  simp only [e1, e2] at hmodel
  rw [← hsum]
  exact hmodel

end Knot.PretzelCover

end
