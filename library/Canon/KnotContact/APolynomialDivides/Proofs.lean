/-
The A-polynomial of a knot divides its augmentation polynomial: proof.
-/
import Canon.Braid.Alexander.Proofs
import Canon.KnotContact.APolynomialDivides.Statements
import Canon.Lemmas.Braid.GammaGroup.KnotClosure
import Canon.Lemmas.KnotContact.AugmentationCurve
import Canon.Lemmas.KnotContact.DeformationVariety

/-!
# The A-polynomial and the augmentation polynomial: proof

The representations of the group of a knot in `SL₂` give augmentations at `U = V = 1`, so the map
`(l, m) ↦ (l, -m²)` carries the deformation variety into the augmentation variety, up to finitely
many points; the line `μ = -1` lies in it by the zero character.

## Main result

* `KnotContact.aPolynomial_dvd_augmentationPolynomial_proved`
-/

noncomputable section

namespace KnotContact

open MvPolynomial
open scoped Manifold

-- `ℝ³` is a manifold over itself by its own chart, as in the statement, not as a `TopCat` object.
attribute [local instance 2000] chartedSpaceSelf

/-- The finitely many points where the map `(l, m) ↦ (l, -m²)` leaves a curve are finitely
many. -/
theorem finite_exceptional {F : Set (Fin 2 → ℂ)} (hF : F.Finite) :
    {p : Fin 2 → ℂ | (p 1 ^ 2 = 1 ∧ p 0 ^ 2 = 1) ∨ ![p 0, -p 1 ^ 2] ∈ F}.Finite := by
  have h : ∀ b : Fin 2 → ℂ, {p : Fin 2 → ℂ | ![p 0, -p 1 ^ 2] = b}.Finite := fun b => by
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (-b 1) (n := 2) (by norm_num)
    refine (Set.finite_range fun s : Bool => ![b 0, cond s c (-c)]).subset fun p hp => ?_
    have h0 : p 0 = b 0 := by simpa using congrFun hp 0
    have h1 : p 1 ^ 2 = c ^ 2 := by
      rw [hc, show b 1 = -p 1 ^ 2 from (congrFun hp 1).symm.trans (by simp), neg_neg]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h2 | h2
    · exact ⟨true, by funext i; fin_cases i <;> simp [h0, h2]⟩
    · exact ⟨false, by funext i; fin_cases i <;> simp [h0, h2]⟩
  refine Set.Finite.union ?_ ((hF.biUnion fun b _ => h b).subset fun p hp =>
    Set.mem_biUnion hp rfl)
  refine (Set.finite_range fun s : Bool × Bool =>
    ![cond s.1 (1 : ℂ) (-1), cond s.2 1 (-1)]).subset fun p hp => ?_
  rcases sq_eq_one_iff.1 hp.2 with h0 | h0 <;> rcases sq_eq_one_iff.1 hp.1 with h1 | h1
  · exact ⟨(true, true), by funext i; fin_cases i <;> simp [h0, h1]⟩
  · exact ⟨(true, false), by funext i; fin_cases i <;> simp [h0, h1]⟩
  · exact ⟨(false, true), by funext i; fin_cases i <;> simp [h0, h1]⟩
  · exact ⟨(false, false), by funext i; fin_cases i <;> simp [h0, h1]⟩

/-- A polynomial that vanishes on the line `X 1 = -1` is a multiple of `X 1 + 1`. -/
theorem X_add_one_dvd {g : MvPolynomial (Fin 2) ℂ} (h : ∀ a : ℂ, aeval ![a, -1] g = 0) :
    (X 1 + 1 : MvPolynomial (Fin 2) ℂ) ∣ g := by
  have h0 : bind₁ ![X 0, -1] g = (0 : MvPolynomial (Fin 2) ℂ) := by
    refine MvPolynomial.funext fun x => ?_
    rw [map_zero]
    change aeval x (bind₁ _ g) = 0
    rw [aeval_bind₁]
    convert h (x 0) using 3
    funext i
    fin_cases i <;> simp
  have key : ∀ q : MvPolynomial (Fin 2) ℂ,
      (X 1 + 1 : MvPolynomial (Fin 2) ℂ) ∣ q - bind₁ ![X 0, -1] q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq =>
      rw [map_add, add_sub_add_comm]
      exact dvd_add hp hq
    | mul_X p i hp =>
      rw [map_mul, bind₁_X_right]
      obtain ⟨c, hc⟩ := hp
      rw [sub_eq_iff_eq_add] at hc
      fin_cases i
      · exact ⟨c * X 0, by simp; linear_combination (X 0) * hc⟩
      · exact ⟨c * X 1 + bind₁ ![X 0, -1] p, by simp; linear_combination (X 1) * hc⟩
  simpa [h0] using key g

/-- **The A-polynomial divides the augmentation polynomial.** An oriented knot `K` in `ℝ³` is the
closure of a braid and has an A-polynomial `A`; every braid word that closes to `K` has an
augmentation polynomial `Aug` in two variables, and `(1 - μ²) A(λ, μ)` divides `Aug(λ, -μ²)`.

Route: Ng's argument: a representation in `SL₂` with eigenvalues `(l, m)` gives an augmentation at
`(λ, μ) = (l, -m²)` (`isAugmentablePoint_of_mem_deformationVariety`, the cords being pairings of
rank-one data, `augmentable_of_moved`), and `μ = -1` comes from the zero character
(`isAugmentablePoint_zeroChar`); these lemmas have `-μ` for `μ`. That `μ ± 1` does not divide the
A-polynomial, which Ng takes from Cooper, Culler, Gillet, Long and Shalen, is
`sq_eq_one_of_mem_deformationVariety`: `m² = 1` holds only where `l² = 1`. The A-polynomial exists
by `Knot.exists_isAPolynomial`. Departures: the cord algebra and its comparison with the knot
algebra are replaced by the action of the braid on the rank-one data (`rankOneChar_braidTwist`),
the longitude being read in the Artin presentation of the reversed word
(`exists_peripheral_reverse`); the one-strand word is stabilised (`exists_isClosedBraid_ne_nil`);
existence of a braid word is Alexander's theorem (`Braid.exists_isClosure_proved`). -/
theorem aPolynomial_dvd_augmentationPolynomial_proved
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    (∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
      Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K) ∧
    (∃ A, Knot.IsAPolynomial K.associatedSphereLink A) ∧
    ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
      Braid.IsClosure (Braid.BraidGroup.mk n (FreeGroup.mk w)) K →
      (∃ Aug, IsTwoVariableAugmentationPolynomial n w Aug) ∧
      ∀ A Aug, Knot.IsAPolynomial K.associatedSphereLink A →
        IsTwoVariableAugmentationPolynomial n w Aug →
        (1 - X 1 ^ 2) * map (Int.castRingHom ℚ) A ∣
          aeval ![X 0, -(X 1 : MvPolynomial (Fin 2) ℚ) ^ 2] Aug := by
  have hKs : K.associatedSphereLink = K.toSphere := Knot.Link.eq_of_coe_apply_eq fun i t =>
    (Classical.choose_spec (Knot.Link.exists_sphere_apply_eq K) i t).trans
      (Knot.stereoInv_coe (K i t)).symm
  refine ⟨?_, Knot.exists_isAPolynomial _, fun n w hw =>
    ⟨exists_isTwoVariableAugmentationPolynomial ⟨hw.one_le, hw.sameCycle_toPerm⟩,
      fun A Aug hA hAug => ?_⟩⟩
  · obtain ⟨n, β, h⟩ := Braid.exists_isClosure_proved K
    obtain ⟨x, rfl⟩ := Braid.BraidGroup.mk_surjective n β
    obtain ⟨w, rfl⟩ : ∃ w, FreeGroup.mk w = x := Quot.exists_rep x
    exact ⟨n, w, h⟩
  rw [hKs] at hA
  obtain ⟨hknot, ⟨-, rfl⟩ | ⟨hne, -, -, hzero⟩⟩ :=
    isTwoVariableAugmentationPolynomial_iff.1 hAug
  · simp
  rw [augmentationVariety_eq] at hne hzero
  set T := {p : Fin 2 → ℂ | ![p 0, -p 1, 1, 1] ∈ augmentationSet n w}
  change (purePart ℂ 1 T).Nonempty at hne
  change _ = purePart ℂ 1 T at hzero
  set g := map (Int.castRingHom ℂ) Aug
  obtain ⟨F, hF, hTF⟩ := exists_finite_subset_purePart_one_union hne
  have hgT : ∀ p ∈ T, p ∉ F → aeval p g = 0 := fun p hp hpF => by
    rcases hTF hp with h | h
    · rw [← hzero] at h
      exact h g (Ideal.mem_span_singleton_self g)
    · exact absurd h hpF
  -- the line
  have hline : ∀ a : ℂ, aeval ![a, -1] g = 0 := fun a => by
    refine aeval_eq_zero_of_infinite (Set.Infinite.mono ?_
      (((hF.image fun p => p 0).insert 0).infinite_compl)) a
    intro b hb
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, not_or] at hb
    refine hgT _ ?_ fun h => hb.2 ⟨_, h, by simp⟩
    simpa [T] using line_mem_augmentationPairs hknot (Units.mk0 b hb.1)
  obtain ⟨g₁, hg₁⟩ := X_add_one_dvd hline
  set σ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ := aeval ![X 0, -X 1 ^ 2]
  have hσg : σ g = (1 - X 1 ^ 2) * σ g₁ := by
    rw [hg₁, map_mul]
    congr 1
    simp [σ]
    ring
  have hσeval : ∀ (p : Fin 2 → ℂ) (f : MvPolynomial (Fin 2) ℂ), aeval p (σ f) =
      aeval ![p 0, -p 1 ^ 2] f := fun p f => by
    rw [← AlgHom.comp_apply, comp_aeval]
    congr 2
    funext i
    fin_cases i <;> simp
  -- the curves of the deformation variety
  obtain ⟨x, μ, ℓ, hpp⟩ := Knot.exists_basePoint_isPeripheralPair K.toSphere
  obtain ⟨-, hsq, hAzero⟩ := (Knot.isAPolynomial_iff hpp).1 hA
  rw [APolynomial.deformationVariety, purePart_zeroLocus_vanishingIdeal,
    ← Knot.deformationVariety_eq hpp] at hAzero
  have hh : map (Int.castRingHom ℂ) A ∣ σ g₁ := by
    refine dvd_of_squarefree_of_forall_aeval hsq fun p hp => ?_
    have hp' : p ∈ zeroLocus ℂ (Ideal.span {map (Int.castRingHom ℂ) A}) := by
      intro f hf
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hf
      rw [map_mul, hp, zero_mul]
    rw [hAzero] at hp'
    refine aeval_eq_zero_of_mem_purePart_one (finite_exceptional hF) (fun q hq hqF => ?_) hp'
    simp only [Set.mem_ofPred_eq, not_or] at hqF
    rcases deformationVariety_subset hw hq with h | ⟨hm, lam, μ', hl, hμ, ha⟩
    · exact absurd h hqF.1
    have hT : ![q 0, -q 1 ^ 2] ∈ T := (mem_augmentationSet_iff w _).2
      ⟨hknot, lam, μ', 1, 1, by simp [hl, hμ], ha⟩
    have h0 : aeval q (σ g) = 0 := (hσeval q g).trans (hgT _ hT hqF.2)
    rw [hσg, map_mul] at h0
    exact (mul_eq_zero.1 h0).resolve_left (by simpa using sub_ne_zero.2 (Ne.symm hm))
  -- descend to the rationals
  refine dvd_of_map_algebraMap_dvd (L := ℂ) ?_
  have hmap : ((algebraMap ℚ ℂ).comp (Int.castRingHom ℚ)) = Int.castRingHom ℂ :=
    RingHom.ext_int _ _
  have hAug : map (algebraMap ℚ ℂ) (aeval ![X 0, -(X 1 : MvPolynomial (Fin 2) ℚ) ^ 2] Aug) = σ g :=
    DFunLike.congr_fun (f := (map (algebraMap ℚ ℂ)).comp
        (aeval (R := ℤ) ![X 0, -(X 1 : MvPolynomial (Fin 2) ℚ) ^ 2]).toRingHom)
      (g := σ.toRingHom.comp (map (Int.castRingHom ℂ)))
      (MvPolynomial.ringHom_ext (fun a => by simp [σ]) fun i => by fin_cases i <;> simp [σ]) Aug
  rw [hAug, hσg, map_mul, map_map, hmap]
  refine mul_dvd_mul ?_ hh
  simp

end KnotContact
