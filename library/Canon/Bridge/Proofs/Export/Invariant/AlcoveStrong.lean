/-
The colour of the alcove is a strong Kirby colour of the older part of the library.
-/
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.LevelKirby.AlcoveColour

/-!
# The colour of the alcove is a strong Kirby colour

At the root of a level the expansion over the fundamental alcove fixes the Weyl modules of the
alcove, so the colour of the alcove has its quantum dimensions as coefficients there. So another
component may be slid over a component of this colour, whatever the colours of the others.

## Main statements

* `Export.exists_alcoveExpansion_single`: the expansion, with the weights of the alcove fixed.
* `Export.isStrongKirbyColour_alcoveColour`: the colour of the alcove is a strong Kirby colour.
-/

noncomputable section

namespace Export

open Canon Canon.CartanDatum Canon.LusztigSpecialisation

variable {I : Type} [Fintype I] {D : Canon.CartanDatum I} {ℓ k : ℕ}

open Classical in
/-- **The expansion over the alcove fixes the alcove.** The matrix that turns colours into
combinations of the weights of the alcove is the identity at these weights. -/
theorem exists_alcoveExpansion_single (hD : D.IsNormalisedSimple) (hℓd : D.lacingNumber ∣ ℓ)
    (hℓ : D.lacingNumber * D.dualCoxeterNumber ≤ ℓ)
    [Fintype {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ}] :
    ∃ a : (I → ℕ) → {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ} → ℂ,
      (∀ w n, a w.1 n = if w = n then 1 else 0) ∧
      ∀ (m : ℕ) (J : Type) [Fintype J] [DecidableEq J] (β : Canon.BraidGroup m) (f : Fin m → J)
        (C : J → Colour I ℂ) (x : ℂ)
        (value : (J → {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ}) → ℂ),
        D.IsColourValue (D.kirbyLevelRoot ℓ) β f C x →
        (∀ h, IsColouredInvariant D (D.quantumParameter (D.kirbyLevelRoot ℓ))
          (D.rMatrixRoot (D.kirbyLevelRoot ℓ))
          (fun j => WeylModule D (D.quantumParameter (D.kirbyLevelRoot ℓ)) (h j).1) β f (value h)) →
        x = ∑ h, (∏ j, (C j).sum fun w r => r * a w (h j)) * value h := by
  obtain ⟨a, ha, hexp⟩ := hD.exists_alcoveReduction hℓd hℓ
  refine ⟨a, fun w n => ?_, fun m J _ _ β f C x value hx hvalue => ?_⟩
  · obtain ⟨φ, hφ⟩ := hD.1.exists_isHighestShortRoot
    obtain ⟨i₀, hi₀'⟩ := exists_form_eq_two_mul_d hφ.mem_positiveRoots
    have hi₀ : D.d i₀ = 1 := by
      have := hD.2 φ hφ.1
      rw [hi₀'] at this
      omega
    have hℓ0 : 0 < ℓ :=
      lt_of_lt_of_le (Nat.mul_pos hD.1.1.lacingNumber_mem.1 (Nat.succ_pos _)) hℓ
    let A : Set (I → ℕ) := {n | (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ}
    let _ : Fintype A := ‹Fintype {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ}›
    have hM := hD.isUnit_weightedCharacterSum_alcove
      (ζ := D.quantumParameter (D.kirbyLevelRoot ℓ)) (s := D.rMatrixRoot (D.kirbyLevelRoot ℓ))
      hi₀ hℓd hℓ0
      (by rw [hD.1.1.rMatrixRoot_kirbyLevelRoot]; exact D.isPrimitiveRoot_levelRoot hℓ0)
      (A := A) (fun n => Iff.rfl) (hD.1.zero_mem_fundamentalAlcove hℓd hℓ)
    let v : A → ℂ := fun n => a w.1 n - if w = n then 1 else 0
    suffices h : v = 0 from sub_eq_zero.1 (congrFun h n)
    refine Matrix.mulVec_injective_iff_isUnit.2 hM ?_
    funext b
    rw [Matrix.mulVec_zero, Pi.zero_apply]
    show ∑ n : A, D.levelCharacter ℓ n.1 b.1 * _ * v n = 0
    have hb : ∑ n : A, D.levelCharacter ℓ n.1 b.1 * v n = 0 := by
      simp only [v, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
      rw [sub_eq_zero, Finset.sum_ite_eq, if_pos (Finset.mem_univ _), ha w.1 b]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [← mul_zero (weightedCharacterSum D (D.quantumParameter (D.kirbyLevelRoot ℓ))
      (WeylModule D (D.quantumParameter (D.kirbyLevelRoot ℓ)) b.1)
      (D.rMatrixRoot (D.kirbyLevelRoot ℓ)) D.weylVector), ← hb, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · obtain ⟨⟨hs, hf⟩, v, hv, rfl⟩ := hx
    refine Eq.trans (Finset.sum_congr (s₂ := Fintype.piFinset fun j => (C j).support)
      (Finset.ext fun g => by simp) fun g hg => congrArg ((∏ j, C j (g j)) * ·)
        (hexp m J β f g value (v g) hs hf (hv g (by simpa using hg)) hvalue)) ?_
    simp only [Finset.mul_sum, Finsupp.sum, Finset.prod_univ_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.prod_mul_distrib]
    ring

/-- **A component of the colour of the alcove may be slid over.** A banding over it leaves the
value as it is, whatever the colours of the other components, when the banded component keeps its
direction. -/
theorem isLinkColourValue_alcoveColour_slide (hD : D.IsNormalisedSimple)
    {A B : SpatialFramedLink} {e : Fin A.numComponents ≃ Fin B.numComponents}
    {i j : Fin A.numComponents} (hAB : A.IsOrientedBandSlide B e i j)
    (C : Fin A.numComponents → Colour I ℂ) {x y : ℂ} (hj : C j = D.alcoveColour k)
    (hx : D.IsLinkColourValue (D.shiftedLevelRoot k) A C x)
    (hy : D.IsLinkColourValue (D.shiftedLevelRoot k) B (C ∘ e.symm) y) : x = y := by
  classical
  set ℓ := D.shiftedLevel k with hℓ
  have hℓd : D.lacingNumber ∣ ℓ := Dvd.intro _ rfl
  have hroot : D.shiftedLevelRoot k = D.kirbyLevelRoot ℓ := rfl
  rw [hroot] at hx hy
  have hfin := hD.1.1
  let _ : Fintype {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ} :=
    (hD.1.finite_natCast_mem_fundamentalAlcove ℓ).fintype
  obtain ⟨a, ha, hexp⟩ := exists_alcoveExpansion_single hD hℓd (D.le_shiftedLevel k)
  have hK : ∀ n, (D.alcoveColour k).sum (fun w r => r * a w n) = 1 * D.levelCharacter ℓ n.1 0 := by
    intro n
    rw [one_mul, hfin.levelCharacter_zero_eq_quantumDimension, ← hroot,
      ← alcoveColour_apply ((hD.mem_alcoveWeights_iff k _).2 n.2), Finsupp.sum,
      Finset.sum_eq_single n.1 (fun w hw hne => ?_) fun hn => ?_]
    · rw [ha n n, if_pos rfl, mul_one]
    · have hwA : w ∈ D.alcoveWeights k := by
        by_contra h
        exact (Finsupp.mem_support_iff.1 hw) (alcoveColour_apply_of_notMem h)
      rw [ha ⟨w, (hD.mem_alcoveWeights_iff k _).1 hwA⟩ n, if_neg fun h => hne (Subtype.ext_iff.1 h),
        mul_zero]
    · rw [Finsupp.notMem_support_iff.1 hn, zero_mul]
  obtain ⟨ε, ψ, hb, hdir⟩ := hAB
  choose v hv using fun h : Fin A.numComponents →
      {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ} =>
    exists_isLinkColourValue hfin (D.kirbyLevelRoot ℓ) A fun l => Finsupp.single (h l).1 1
  choose v' hv' using fun h : Fin B.numComponents →
      {n : I → ℕ // (fun i => (n i : ℤ)) ∈ D.fundamentalAlcove ℓ} =>
    exists_isLinkColourValue hfin (D.kirbyLevelRoot ℓ) B fun l => Finsupp.single (h l).1 1
  rw [hx.eq_sum_alcove hexp hv, hy.eq_sum_alcove hexp hv',
    hb.sum_prod_mul_eq hD hℓd (D.le_shiftedLevel k)
      (fun l n => (C l).sum fun w r => r * a w n) (c := 1)
      (fun n => by rw [hj, hK]) (.inl hdir) hv (fun h => hv' (h ∘ e.symm))]
  refine Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl _)) _ _ fun h => ?_
  refine congrArg (· * _) (Fintype.prod_equiv e _ _ fun l => ?_)
  simp

/-- **The colour of the alcove at a level is a strong Kirby colour.** -/
theorem isStrongKirbyColour_alcoveColour (hD : D.IsNormalisedSimple) (k : ℕ) :
    D.IsStrongKirbyColour (D.shiftedLevelRoot k) (D.alcoveColour k) :=
  ⟨⟨(hD.isKirbyColour_alcoveColour k).1, fun _ _ _ _ _ C _ _ hAB hj _ hx hy =>
    isLinkColourValue_alcoveColour_slide hD hAB C hj hx hy⟩, hD.isKirbyColour_alcoveColour k⟩

end Export

end
