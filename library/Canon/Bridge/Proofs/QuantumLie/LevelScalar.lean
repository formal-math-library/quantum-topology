/-
The scalar between the Kirby colour and the colour of a level of `SU(n)`.
-/
import Canon.Other.Proofs.Lemmas.QuantumInvariant.PeriodicTorus.CurlSum
import Canon.Other.Proofs.Lemmas.QuantumInvariant.PeriodicTorus.ModelSum
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LevelKirby.SUn
import Mathlib.GroupTheory.Index

/-!
# The two normalisations of the invariant of a level of `SU(n)`

At the root of the level the colour `Ω_g` has the values of the colour of the alcove times a power
of one scalar, and this scalar does not depend on the level. So the invariant `τ^g_M` of the other
part of the library is Witten's invariant times a constant and a power of `𝒟`.

## Main statements

* `Canon.CartanDatum.natCard_quotient_trivialWeights`: the order of the quotient by the trivial
  weights at a level of a simply-laced datum.
* `Canon.CartanDatum.sum_kirbyCandidate_quantumDimension`: the value of the unknot in the
  colour `Ω_g`.
* `Canon.ClosedOrientedManifold.exists_lieWRTInvariant_eq_wittenSUInvariant`
-/

noncomputable section

open Finset

namespace Canon

namespace CartanDatum

open LusztigSpecialisation

variable {I : Type} [Fintype I] {D : CartanDatum I}

/-- At the level `ℓ` of a simply-laced datum the weights with trivial character are the multiples
by `ℓ` of the root lattice, so the order of the quotient is `ℓ ^ |I|` times its index. -/
theorem natCard_quotient_trivialWeights (hD : D.IsNormalisedSimple) (hd : ∀ i, D.d i = 1)
    {ℓ : ℕ} (hℓ : 0 < ℓ) :
    Nat.card ((I → ℤ) ⧸ D.trivialWeights (D.rMatrixRoot (D.kirbyLevelRoot ℓ))) =
      (AddSubgroup.closure (Set.range D.weightLattice.root)).index * ℓ ^ Fintype.card I := by
  classical
  obtain ⟨i₀⟩ := hD.1.2.1
  have hs : IsPrimitiveRoot (D.rMatrixRoot (D.kirbyLevelRoot ℓ))
      (2 * (ℓ * D.weightDenominator)) := by
    rw [hD.1.1.rMatrixRoot_kirbyLevelRoot]
    exact D.isPrimitiveRoot_levelRoot hℓ
  set f : (I → ℤ) →+ (I → ℤ) := DistribSMul.toAddMonoidHom (I → ℤ) (ℓ : ℤ) with hf
  have hrange : f.range = ((Int.castAddHom (ZMod ℓ)).compLeft I).ker := by
    ext t
    simp only [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
    refine ⟨?_, fun h => ?_⟩
    · rintro ⟨u, rfl⟩
      funext i
      show (((ℓ : ℤ) * u i : ℤ) : ZMod ℓ) = 0
      simp
    · have h' : ∀ i, (ℓ : ℤ) ∣ t i := fun i =>
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun h i)
      exact ⟨fun i => (h' i).choose, funext fun i => (h' i).choose_spec.symm⟩
  have hindex : f.range.index = ℓ ^ Fintype.card I := by
    have : NeZero ℓ := ⟨hℓ.ne'⟩
    rw [hrange, AddSubgroup.index_ker,
      (AddMonoidHom.range_eq_top (f := (Int.castAddHom (ZMod ℓ)).compLeft I)).2 fun x =>
      ⟨fun i => (x i).val, funext fun i => show (((x i).val : ℤ) : ZMod ℓ) = x i by simp⟩,
      AddSubgroup.card_top, Nat.card_pi]
    simp [Nat.card_eq_fintype_card]
  rw [hD.1.1.trivialWeights_eq_affineTranslations (hd i₀) (fun j => by simp [hd j]) hs,
    ← hindex, ← AddSubgroup.index_map_of_injective (AddSubgroup.closure _) (f := f)
      (smul_right_injective (I → ℤ) (Int.natCast_ne_zero.2 hℓ.ne'))]
  refine congrArg AddSubgroup.index ?_
  rw [AddMonoidHom.map_closure, affineTranslations, ← Set.range_comp]
  refine congrArg _ (congrArg Set.range (funext fun i => ?_))
  rw [translationMultiple_two_mul (hd i₀) (by simp [hd i]), hd i, Nat.div_one]
  rfl

/-- At the root of a level of a simply-laced datum the sum over the box of the squares of the
quantum dimensions is the sum over the alcove times a number that does not depend on the level:
the box is a full set of residues, folded onto the alcove by the trivial weights and the Weyl
group. -/
theorem sum_kirbyCandidate_quantumDimension (hD : D.IsNormalisedSimple) (hd : ∀ i, D.d i = 1)
    {ℓ : ℕ} (hℓ : D.lacingNumber * D.dualCoxeterNumber ≤ ℓ)
    [Fintype {w : I → ℕ // (fun i => (w i : ℤ)) ∈ D.fundamentalAlcove ℓ}] :
    (D.kirbyCandidate (D.kirbyLevelRoot ℓ)).sum
        (fun w a => a * D.weylQuantumDimension (D.quantumParameter (D.kirbyLevelRoot ℓ)) w) =
      ((2 * D.connectionIndex : ℕ) : ℂ) ^ Fintype.card I *
          Nat.card D.weightLattice.weylGroup /
        (AddSubgroup.closure (Set.range D.weightLattice.root)).index *
        ∑ w : {w : I → ℕ // (fun i => (w i : ℤ)) ∈ D.fundamentalAlcove ℓ},
          D.weylQuantumDimension (D.quantumParameter (D.kirbyLevelRoot ℓ)) w.1 ^ 2 := by
  classical
  have hfin : D.IsFiniteType := hD.1.1
  obtain ⟨i₀⟩ := hD.1.2.1
  have hℓd : D.lacingNumber ∣ ℓ := by
    simp [hD.1.lacingNumber_eq_one hd]
  have hℓ0 : 0 < ℓ :=
    lt_of_lt_of_le (Nat.mul_pos hfin.lacingNumber_mem.1 (Nat.succ_pos _)) hℓ
  have hcard := natCard_quotient_trivialWeights hD hd hℓ0
  set v := D.quantumParameter (D.kirbyLevelRoot ℓ)
  set s := D.rMatrixRoot (D.kirbyLevelRoot ℓ) with hsdef
  set ρ := D.weylVector
  have hsv : s ^ D.weightDenominator = v := hfin.rMatrixRoot_pow _
  have hs : IsPrimitiveRoot s (2 * (ℓ * D.weightDenominator)) := by
    rw [hsdef, hfin.rMatrixRoot_kirbyLevelRoot]
    exact D.isPrimitiveRoot_levelRoot hℓ0
  let A : Set (I → ℕ) := {n | (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ}
  let _ : Fintype A := ‹Fintype {w : I → ℕ // (fun i => (w i : ℤ)) ∈ D.fundamentalAlcove ℓ}›
  have hρρ : D.alternatingCharacter s ρ ρ ≠ 0 :=
    hD.alternatingCharacter_weylVector_ne_zero (hd i₀) hℓd hℓ0 hs (A := A) (fun n => Iff.rfl)
      (hD.1.zero_mem_fundamentalAlcove hℓd hℓ)
  have hdim : ∀ w : I → ℕ, D.weylQuantumDimension v w * D.alternatingCharacter s ρ ρ =
      D.alternatingCharacter s ρ ((fun i => (w i : ℤ)) + ρ) := fun w => by
    have := finite_weylModule_of_isFiniteType (ζ := v) hfin w
    rw [show D.weylQuantumDimension v w = weightedCharacterSum D v (WeylModule D v w) s ρ from
      trace_pivotalElement_eq_weightedCharacterSum hfin hsv (isTypeOne_weylModule D v w)]
    exact weightedCharacterSum_mul_alternatingCharacter hfin w s ρ
  -- the box has `(2 ℓ N) ^ |I|` points
  set B := 2 * ℓ * D.connectionIndex with hBdef
  have : NeZero B := ⟨by have := hfin.connectionIndex_pos; positivity⟩
  have hB : s ^ B = 1 := by
    obtain ⟨e, he⟩ := hfin.weightDenominator_dvd_connectionIndex
    rw [hBdef, he, show 2 * ℓ * (D.weightDenominator * e) =
      2 * (ℓ * D.weightDenominator) * e by ring, pow_mul, hs.pow_eq_one, one_pow]
  have := finite_quotient_trivialWeights (D := D)
    (isOfFinOrder_iff_pow_eq_one.2 ⟨B, Nat.pos_of_ne_zero (NeZero.ne B), hB⟩)
  cases nonempty_fintype ((I → ℤ) ⧸ D.trivialWeights s)
  set F : (I → ℤ) → ℂ := fun y => D.alternatingCharacter s ρ y ^ 2 with hF
  have hFt : ∀ y, ∀ t ∈ D.trivialWeights s, F (y + t) = F y := fun y t ht => by
    simp only [hF, hfin.alternatingCharacter_add_right _ _ ht]
  have hbox := card_mul_sum_box (D := D) hB F hFt
  rw [hfin.sum_quotient_eq_card_mul (s := s) (fun a : A => (fun i => (a.1 i : ℤ)) + ρ)
    (fun a a' w hw h => by
      obtain ⟨e, rfl⟩ := hD.eq_and_eq_one_of_sub_mem_trivialWeights (hd i₀) hℓd hs a.2 a'.2 hw h
      exact ⟨Subtype.ext (funext fun i => by exact_mod_cast congrFun e i), rfl⟩)
    (fun y => (hD.alternatingCharacter_eq_zero_or_exists (hd i₀) hℓd hℓ0 hs y).imp_right
      fun ⟨n, hn, h⟩ => ⟨⟨n, hn⟩, h⟩)
    F hFt
    (fun w hw y => by
      simp only [hF, hfin.alternatingCharacter_apply_right _ _ hw]
      rcases Int.units_eq_one_or (LinearEquiv.det w) with e | e <;> simp [e])
    fun y hy => by simp [hF, hy], ← Nat.card_eq_fintype_card, hcard] at hbox
  have hsum : (D.kirbyCandidate (D.kirbyLevelRoot ℓ)).sum
      (fun w a => a * D.weylQuantumDimension v w) =
      ∑ w ∈ Fintype.piFinset (fun _ : I => Finset.range B), D.weylQuantumDimension v w ^ 2 := by
    rw [kirbyCandidate, orderOf_kirbyLevelRoot_pow hfin.connectionIndex_pos.ne' hℓ0.ne', ← hBdef,
      ← Finsupp.sum_finsetSum_index (by simp) (by intros; ring)]
    exact Finset.sum_congr rfl fun w _ => by rw [Finsupp.sum_single_index (zero_mul _), sq]
  have hF' : ∀ w : I → ℕ, F ((fun i => (w i : ℤ)) + ρ) =
      D.weylQuantumDimension v w ^ 2 * D.alternatingCharacter s ρ ρ ^ 2 := fun w => by
    simp only [hF, ← hdim, mul_pow]
  simp only [show D.weylVector = ρ from rfl, hF', ← Finset.sum_mul, ← mul_assoc] at hbox
  have hbox' := mul_right_cancel₀ (pow_ne_zero 2 hρρ) hbox
  have hq : (((AddSubgroup.closure (Set.range D.weightLattice.root)).index * ℓ ^ Fintype.card I
      : ℕ) : ℂ) ≠ 0 := by
    rw [← hcard, Nat.card_eq_fintype_card]
    exact Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [hsum]
  refine mul_left_cancel₀ hq ?_
  rw [hbox', hBdef]
  push_cast at hq ⊢
  obtain ⟨hq1, -⟩ := mul_ne_zero_iff.1 hq
  rw [mul_pow, mul_pow, mul_pow]
  field_simp
  rfl

/-- The value of the unknot framed zero in a colour. -/
theorem isColourValue_unknot (hD : D.IsFiniteType) (ζ : ℂˣ) (Ω : Colour I ℂ) :
    D.IsColourValue ζ (1 : BraidGroup 1) (fun _ => ()) (fun _ : Unit => Ω)
      (Ω.sum fun w a => a * D.weylQuantumDimension (D.quantumParameter ζ) w) := by
  classical
  have hone : ∀ g : Unit → I → ℕ, IsColouredInvariant D (D.quantumParameter ζ) (D.rMatrixRoot ζ)
      (fun j => WeylModule D (D.quantumParameter ζ) (g j)) (1 : BraidGroup 1) (fun _ => ())
      (D.weylQuantumDimension (D.quantumParameter ζ) (g ())) := fun g => by
    obtain ⟨x, hx⟩ := exists_isColouredInvariant_weylModule (k := ℂ) g hD
      (hD.rMatrixRoot_pow ζ) (1 : BraidGroup 1) (fun _ => ()) fun _ => rfl
    have e := hx.eq_prod_one
    rw [Fin.prod_univ_one] at e
    rw [e] at hx
    exact hx
  refine ⟨⟨fun j => ⟨0, rfl⟩, fun p q => ?_⟩,
    fun g => D.weylQuantumDimension (D.quantumParameter ζ) (g ()), fun g _ => hone g, ?_⟩
  · simp [Subsingleton.elim p q, Equiv.Perm.SameCycle.refl]
  · rw [Finsupp.sum]
    refine Finset.sum_nbij' (fun w _ => w) (fun g => g ()) (fun w hw => ?_) (fun g hg => ?_)
      (fun w _ => rfl) (fun g _ => funext fun _ => rfl) fun w _ => by simp
    · simpa using hw
    · simp only [Fintype.mem_piFinset] at hg
      exact hg ()

/-- The scale of a level of `SU(m + 1)` is not zero. -/
theorem levelScale_ne_zero (m k : ℕ) [NeZero m] :
    ((levelScale (m + 1) k : ℝ) : ℂ) ≠ 0 := by
  rw [levelScale_eq]
  refine Complex.ofReal_ne_zero.2 (div_ne_zero
    (norm_ne_zero_iff.2 levelPairing_staircase_self_ne_zero) (mul_ne_zero ?_ (pow_ne_zero _ ?_)))
  · exact (Real.sqrt_pos.2 (by exact_mod_cast m.succ_pos)).ne'
  · exact (Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < k + (m + 1)))).ne'

variable (m : ℕ) [NeZero m]

/-- **The scalar between the Kirby colour and the colour of a level of `SU(m + 1)` is the same at
every level.** -/
theorem exists_kirbyCandidate_eq_levelColour :
    ∃ K : ℂ, K ≠ 0 ∧ ∀ (k n : ℕ) (J : Type) [Fintype J] (β : BraidGroup n) (f : Fin n → J)
      (x y : ℂ),
      (typeA m).IsColourValue (suLevelRoot (m + 1) k) β f
        (fun _ => (typeA m).kirbyCandidate (suLevelRoot (m + 1) k)) x →
      (typeA m).IsColourValue (suLevelRoot (m + 1) k) β f (fun _ => levelColour (m + 1) k) y →
      x = K ^ Fintype.card J * y := by
  classical
  set D := typeA m
  have hD : D.IsNormalisedSimple := TypeA.isNormalisedSimple
  have hfin : D.IsFiniteType := hD.1.1
  set q := (AddSubgroup.closure (Set.range D.weightLattice.root)).index
  set K : ℂ :=
    ((2 * D.connectionIndex : ℕ) : ℂ) ^ m * Nat.card D.weightLattice.weylGroup / q
  suffices h : ∀ k, ∃ c : ℂ, c = K ∧ c ≠ 0 ∧ ∀ (n : ℕ) (J : Type) [Fintype J] (β : BraidGroup n)
      (f : Fin n → J) (x y : ℂ),
      D.IsColourValue (suLevelRoot (m + 1) k) β f
        (fun _ => D.kirbyCandidate (suLevelRoot (m + 1) k)) x →
      D.IsColourValue (suLevelRoot (m + 1) k) β f (fun _ => levelColour (m + 1) k) y →
      x = c ^ Fintype.card J * y by
    refine ⟨K, ?_, fun k => ?_⟩
    · obtain ⟨c, rfl, hc, -⟩ := h 0
      exact hc
    · obtain ⟨c, rfl, -, hk⟩ := h k
      exact hk
  intro k
  obtain ⟨c, hc, key⟩ := hD.exists_isColourValue_alcoveColour k
  rw [shiftedLevelRoot_typeA, alcoveColour_typeA] at key
  refine ⟨c, ?_, hc, key⟩
  set ℓ := D.shiftedLevel k
  have hℓd : D.lacingNumber ∣ ℓ := Dvd.intro _ rfl
  have hℓ0 : 0 < ℓ := by
    show 0 < D.shiftedLevel k
    rw [shiftedLevel_typeA]
    omega
  have hroot : suLevelRoot (m + 1) k = D.kirbyLevelRoot ℓ := (shiftedLevelRoot_typeA m k).symm
  have hk0 := key 1 Unit _ _ _ _ (isColourValue_unknot hfin _ _) (isColourValue_unknot hfin _ _)
  rw [Fintype.card_unit, pow_one] at hk0
  set Y := (levelColour (m + 1) k).sum fun w a =>
    a * D.weylQuantumDimension (D.quantumParameter (suLevelRoot (m + 1) k)) w
  have hY : Y = ∑ a ∈ levelWeights (m + 1) k, suQuantumDimension (m + 1) k a ^ 2 := by
    show Finsupp.sum (levelColour (m + 1) k) _ = _
    unfold levelColour
    rw [← Finsupp.sum_finsetSum_index (by simp) (by intros; ring)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finsupp.sum_single_index (zero_mul _), sq]
    rfl
  have hY0 : Y ≠ 0 := by
    rw [hY, sum_suQuantumDimension_sq]
    exact pow_ne_zero _ (inv_ne_zero (levelScale_ne_zero m k))
  refine mul_right_cancel₀ hY0 (hk0.symm.trans ?_)
  let _ : Fintype {w : Fin m → ℕ // (fun i => (w i : ℤ)) ∈ D.fundamentalAlcove ℓ} :=
    (hD.1.finite_natCast_mem_fundamentalAlcove ℓ).fintype
  rw [hroot, sum_kirbyCandidate_quantumDimension hD (fun _ => rfl) (D.le_shiftedLevel k),
    Fintype.card_fin, hY, ← alcoveWeights_typeA]
  refine congrArg (K * ·) (Eq.trans (Finset.sum_congr rfl fun a _ => ?_)
    (Finset.sum_subtype _ (fun w => hD.mem_alcoveWeights_iff k w)
      fun a => suQuantumDimension (m + 1) k a ^ 2).symm)
  rw [← hroot]
  rfl

end CartanDatum

namespace ClosedOrientedManifold

open CartanDatum

/-- **The invariant `τ^g_M` at a level of `SU(n)` in Witten's normalisation**: it is Witten's
invariant times a constant and a power of `𝒟`, neither depending on the level. -/
theorem exists_lieWRTInvariant_eq_wittenSUInvariant (M : ClosedOrientedManifold 3)
    [ConnectedSpace M.carrier] {n : ℕ} (hn : 2 ≤ n) :
    ∃ (K : ℂ) (ν : ℕ), ∀ (k : ℕ) (x z : ℂ),
      M.IsLieWRTInvariant (typeA (n - 1)) (suLevelRoot n k) x → M.IsWittenSUInvariant n k z →
      x = K * ((levelScale n k : ℝ) : ℂ)⁻¹ ^ (1 + ν) * z := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have : NeZero m := ⟨by omega⟩
  obtain ⟨K, hK, hval⟩ := exists_kirbyCandidate_eq_levelColour m
  obtain ⟨L₀, hL₀⟩ := M.exists_isPresentedBy
  set ν := L₀.numComponents - (L₀.sigmaPos + L₀.sigmaNeg)
  refine ⟨K ^ ν, ν, fun k x z hx hz => ?_⟩
  obtain ⟨-, -, L, hL, y, u, ⟨hfin, n, β, f, hl, hy⟩, hu, rfl⟩ := hx
  obtain ⟨z', hz'⟩ := SpatialFramedLink.exists_isKirbyColourValue
    (Ω := levelColour (m + 1) k) (D := typeA m) (ζ := suLevelRoot (m + 1) k)
    (by rw [← alcoveColour_typeA, ← shiftedLevelRoot_typeA]
        exact TypeA.isNormalisedSimple.isKirbyColour_alcoveColour k) L
  rw [hz.2 L z' hL hz']
  obtain ⟨y', u', ⟨-, n', β', f', hl', hy'⟩, hu', rfl⟩ := hz'
  obtain ⟨x', hx'⟩ := exists_isColourValue hfin (suLevelRoot (m + 1) k)
    (fun _ => (typeA m).kirbyCandidate (suLevelRoot (m + 1) k)) hl'
  have hyy : y = K ^ L.numComponents * y' := by
    rw [IsLinkColourValue.unique ⟨hfin, n, β, f, hl, hy⟩ ⟨hfin, n', β', f', hl', hx'⟩,
      hval k n' _ β' f' x' y' hx' hy', Fintype.card_fin]
  have hue : ∀ ε, u ε = K * u' ε := fun ε => by
    rw [hval k 2 Unit _ _ _ _ (hu ε).2 (hu' ε).2, Fintype.card_unit, pow_one]
  have hν : L.numComponents - (L.sigmaPos + L.sigmaNeg) = ν := by
    have h := hL.nullity_eq hL₀
    simp only [ν, SpatialFramedLink.sigmaPos, SpatialFramedLink.sigmaNeg]
    omega
  have hle : L.sigmaPos + L.sigmaNeg ≤ L.numComponents := by
    have h := QuadraticForm.sigPos_add_sigNeg_add_radical
      (Q := IntegralForm.realForm L.linkingMatrix)
    simp only [Module.finrank_pi, Fintype.card_fin] at h
    simp only [SpatialFramedLink.sigmaPos, SpatialFramedLink.sigmaNeg]
    omega
  have hS := levelScale_ne_zero m k
  rw [SpatialFramedLink.wittenSUFactor, hν, hyy, hue, hue,
    show K ^ L.numComponents = K ^ ν * K ^ L.sigmaPos * K ^ L.sigmaNeg by
      rw [← pow_add, ← pow_add, ← hν]; congr 1; omega,
    mul_pow K, mul_pow K, inv_pow]
  have := (hu' 1).1
  have := (hu' (-1)).1
  field_simp

end ClosedOrientedManifold

end Canon

end
