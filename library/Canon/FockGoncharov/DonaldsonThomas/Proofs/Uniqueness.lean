import Canon.FockGoncharov.DonaldsonThomas.Proofs.ExchangeRun
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.PositiveRun

/-!
# The cluster Donaldson–Thomas transformation is unique

Two sequences that form cluster Donaldson–Thomas transformations of one seed induce the same
rational map of cluster Poisson coordinates.  Run backwards from the common last seed with
principal coefficients, they end in seeds with the same chamber vectors, so with the same
variables and coefficients, hence with the same coordinates at all positive points.

## Main statements

* `GarsideBaxter.DonaldsonThomas.xMutationRun_eq_of_isClusterDTSequence`: uniqueness.
* `GarsideBaxter.DonaldsonThomas.xMutationRun_generic_eq_of_isClusterDTSequence`: the same, as
  rational functions.
-/

open Cluster Matrix

namespace GarsideBaxter.DonaldsonThomas

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A sequence to the negative basic points, run backwards with principal coefficients: the
variables are the same for all such sequences, and they give the coordinates. -/
theorem xMutationRun_reverse_eq {η ε ε' : Matrix I I ℤ} {ks ks' : List I} {σ σ' : Equiv.Perm I}
    (hη : ∀ i j, η i j = -η j i)
    (h : ks.foldl (matrixMutation id) ε = η) (hσ : ∀ i j, η (σ i) (σ j) = ε i j)
    (hrun : ∀ l, tropicalXRun ε ks (Pi.single l 1) = -Pi.single (σ l) 1)
    (h' : ks'.foldl (matrixMutation id) ε' = η) (hσ' : ∀ i j, η (σ' i) (σ' j) = ε' i j)
    (hrun' : ∀ l, tropicalXRun ε' ks' (Pi.single l 1) = -Pi.single (σ' l) 1)
    {y : I → ℝ} (hy : ∀ i, 0 < y i) (a : I) :
    xMutationRun η ks.reverse y (σ.symm a) = xMutationRun η ks'.reverse y (σ'.symm a) := by
  obtain ⟨B, hB, hsq, hrow⟩ := exists_isScaledFullRank hη
  have hBskew : ∀ i j, squarePart B i j = -squarePart B j i := by rw [hsq]; exact hη
  set x : I ⊕ I → ℝ := Sum.elim (fun _ => 1) fun c => (y c)⁻¹ with hxdef
  have hx : ∀ c, 0 < x c := by
    rintro (c | c)
    · simp [x]
    · simpa [x] using hy c
  have hcoord : coordinateValues B x = y := by
    funext i
    simp [coordinateValues, Fintype.prod_sum_type, x, hrow]
  obtain ⟨v, hv, hch⟩ := exists_isChamberVectors_tropicalXRun inlEquiv ks B hB
    fun i j => congrFun (congrFun (hsq.trans h.symm) i) j
  obtain ⟨v', hv', hch'⟩ := exists_isChamberVectors_tropicalXRun inlEquiv ks' B hB
    fun i j => congrFun (congrFun (hsq.trans h'.symm) i) j
  have hnn : ∀ j i, 0 ≤ B (.inr j) i := fun j i => by
    obtain ⟨i', -, hi'⟩ := Finset.mem_map.1 i.2
    rw [show i = inlIndex i' from Subtype.ext hi'.symm, hrow]
    split_ifs <;> simp
  have hvec : ∀ b, v (.inl (σ.symm b)) = v' (.inl (σ'.symm b)) := fun b => by
    funext c
    rcases c with c | c
    · refine (hv _ c).trans (.trans ?_ (hv' _ c).symm)
      rw [hrun, hrun', Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    · rw [vector_inr_eq_zero hB hch (hnn c), vector_inr_eq_zero hB hch' (hnn c)]
  have formula : ∀ (ε : Matrix I I ℤ) (ks : List I) (σ : Equiv.Perm I),
      ks.foldl (matrixMutation id) ε = η → (∀ i j, η (σ i) (σ j) = ε i j) →
      (∀ l, tropicalXRun ε ks (Pi.single l 1) = -Pi.single (σ l) 1) → ∀ a,
      xMutationRun η ks.reverse y (σ.symm a) = x (.inr a) *
        ∏ b, exchangeRun B (ks.reverse.map inlEquiv) x (.inl (σ.symm b)) ^ (-η b a) := by
    intro ε ks σ h hσ hrun a
    have hrow' : ∀ c i, ks.reverse.foldl mutateExtended B (.inr c) (inlIndex i) =
        -(Pi.single (σ.symm c) 1 : I → ℤ) i := fun c i => by
      have h1 := congrFun (coefficientRow_run ks.reverse B hBskew c) i
      simp only [hsq] at h1
      have h2 : (fun i => B (.inr c) (inlIndex i)) = (Pi.single c 1 : I → ℤ) := by
        funext j
        simp [hrow, Pi.single_apply, eq_comm]
      have h3 := hrun (σ.symm c)
      rw [Equiv.apply_symm_apply] at h3
      rw [h1, h2, ← neg_neg (Pi.single c 1 : I → ℤ), ← h3, tropicalXRun_neg, ← h,
        tropicalXRun_reverse, Pi.neg_apply]
    rw [← hcoord, ← hsq, ← coordinateValues_run ks.reverse B hBskew hx, coordinateValues,
      Fintype.prod_sum_type, mul_comm]
    congr 1
    · rw [Fintype.prod_eq_single a fun c hc => by
        simp [hrow', Pi.single_eq_of_ne (σ.symm.injective.ne hc.symm)]]
      simp [hrow', exchangeRun_inr]
    · refine (Fintype.prod_equiv σ.symm _ _ fun b => ?_).symm
      have h1 : squarePart (ks.reverse.foldl mutateExtended B) = ε := by
        rw [squarePart_foldl, hsq, ← h, foldl_matrixMutation_reverse]
      have h2 : ks.reverse.foldl mutateExtended B (.inl (σ.symm b)) (inlIndex (σ.symm a)) =
          ε (σ.symm b) (σ.symm a) := congrFun (congrFun h1 _) _
      rw [h2, ← hσ, Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← hsq]
  rw [formula ε ks σ h hσ hrun a, formula ε' ks' σ' h' hσ' hrun' a]
  refine congrArg _ (Finset.prod_congr rfl fun b _ => ?_)
  rw [exchangeRun_eq_of_vectors hB hch hch' (hvec b) hx]

/-- Positive points have the same images under all cluster Donaldson–Thomas sequences. -/
theorem xMutationRun_eq_of_pos {ε : Matrix I I ℤ} (hε : ∀ i j, ε i j = -ε j i) {ks ks' : List I}
    {π π' : Equiv.Perm I} (h : IsClusterDTSequence ε ks π) (h' : IsClusterDTSequence ε ks' π')
    {z : I → ℝ} (hz : ∀ i, 0 < z i) (i : I) :
    xMutationRun ε ks z (π i) = xMutationRun ε ks' z (π' i) := by
  set η := ks.foldl (matrixMutation id) ε with hη
  set ρ : Equiv.Perm I := π'.symm.trans π with hρ
  set ε₂ := Matrix.reindex ρ ρ ε
  have hskew := foldl_matrixMutation_skew ks hε
  have hρπ : ∀ j, ρ (π' j) = π j := fun j => by simp [hρ]
  have hend : (ks'.map ρ).foldl (matrixMutation id) ε₂ = η := by
    rw [foldl_matrixMutation_map]
    ext i j
    obtain ⟨i, rfl⟩ := π.surjective i
    obtain ⟨j, rfl⟩ := π.surjective j
    simp [hρ, h.1, h'.1, hη]
  set σ' : Equiv.Perm I := ρ.symm.trans π
  have hrun : ∀ {ks : List I} {π : Equiv.Perm I}, IsClusterDTSequence ε ks π →
      ∀ l, tropicalXRun ε ks (Pi.single l 1) = -Pi.single (π l) 1 := fun {ks π} h l => by
    funext i
    obtain ⟨j, rfl⟩ := π.surjective i
    simp [h.2 l j, Pi.single_apply]
  have hrun' : ∀ l, tropicalXRun ε₂ (ks'.map ρ) (Pi.single l 1) = -Pi.single (σ' l) 1 := fun l => by
    have hcomp : ∀ a, (Pi.single a 1 : I → ℤ) ∘ ρ.symm = Pi.single (ρ a) 1 := fun a => by
      funext b
      simp [Pi.single_apply, Equiv.symm_apply_eq]
    rw [show (Pi.single l 1 : I → ℤ) = Pi.single (ρ.symm l) 1 ∘ ρ.symm by
      rw [hcomp, Equiv.apply_symm_apply], tropicalXRun_map, hrun h']
    funext b
    have := congrFun (hcomp (π' (ρ.symm l))) b
    simp only [Function.comp_apply] at this ⊢
    rw [Pi.neg_apply, Pi.neg_apply, this, hρπ]
    rfl
  have hσ' : ∀ a b, η (σ' a) (σ' b) = ε₂ a b := fun a b => h.1 (ρ.symm a) (ρ.symm b)
  set y₁ := xMutationRun ε ks z
  set y₂ := xMutationRun ε₂ (ks'.map ρ) (z ∘ ρ.symm) with hy₂
  have hy₁pos : ∀ a, 0 < y₁ a := xMutationRun_pos ks ε hz
  have hy₂pos : ∀ a, 0 < y₂ a := xMutationRun_pos _ ε₂ fun a => hz _
  have hG₁ : xMutationRun η (ks'.map ρ).reverse y₁ = z ∘ ρ.symm := by
    funext a
    obtain ⟨b, rfl⟩ := σ'.symm.surjective a
    rw [← xMutationRun_reverse_eq hskew rfl h.1 (hrun h) hend hσ' hrun' hy₁pos b,
      xMutationRun_reverse ks ε hz]
    simp [σ']
  have hG₂ : xMutationRun η (ks'.map ρ).reverse y₂ = z ∘ ρ.symm := by
    rw [hy₂, ← hend]
    exact xMutationRun_reverse _ ε₂ fun a => hz _
  have hinj := congrArg
    (xMutationRun ((ks'.map ρ).reverse.foldl (matrixMutation id) η) (ks'.map ρ).reverse.reverse)
    (hG₁.trans hG₂.symm)
  rw [xMutationRun_reverse _ η hy₁pos, xMutationRun_reverse _ η hy₂pos] at hinj
  have h2 := congrFun hinj (π i)
  rw [hy₂, xMutationRun_map, Function.comp_apply] at h2
  rw [h2, ← hρπ i, Equiv.symm_apply_apply]

open MvPolynomial

/-- **Uniqueness**: two cluster Donaldson–Thomas sequences of one seed give the same
transformation of coordinates, outside the zeros of a non-zero polynomial over every field of
characteristic zero. -/
theorem xMutationRun_eq_of_isClusterDTSequence {ε : Matrix I I ℤ} (hε : ∀ i j, ε i j = -ε j i)
    {ks ks' : List I} {π π' : Equiv.Perm I} (h : IsClusterDTSequence ε ks π)
    (h' : IsClusterDTSequence ε ks' π') :
    ∃ q : MvPolynomial I ℚ, q ≠ 0 ∧ ∀ (K : Type) [Field K] [CharZero K] (x : I → K),
      aeval x q ≠ 0 → ∀ i, xMutationRun ε ks x (π i) = xMutationRun ε ks' x (π' i) := by
  have key : ∀ i, ∃ q : MvPolynomial I ℚ, q ≠ 0 ∧ ∀ (K : Type) [Field K] [CharZero K] (x : I → K),
      aeval x q ≠ 0 → xMutationRun ε ks x (π i) = xMutationRun ε ks' x (π' i) := fun i =>
    IsPositiveRational.exists_eq_of_pos
      (isPositiveRational_run ks ε (fun j _ _ _ x => x j) IsPositiveRational.coord (π i))
      (isPositiveRational_run ks' ε (fun j _ _ _ x => x j) IsPositiveRational.coord (π' i))
      fun x hx => xMutationRun_eq_of_pos hε h h' hx i
  choose q hq hval using key
  refine ⟨∏ i, q i, Finset.prod_ne_zero_iff.2 fun i _ => hq i, fun K _ _ x hx i => ?_⟩
  rw [map_prod, Finset.prod_ne_zero_iff] at hx
  exact hval i K x (hx i (Finset.mem_univ i))

/-- So the two give the same rational functions of the coordinates. -/
theorem xMutationRun_generic_eq_of_isClusterDTSequence {I : Type} [Fintype I] [DecidableEq I]
    {ε : Matrix I I ℤ} (hε : ∀ i j, ε i j = -ε j i) {ks ks' : List I} {π π' : Equiv.Perm I}
    (h : IsClusterDTSequence ε ks π) (h' : IsClusterDTSequence ε ks' π') (i : I) :
    xMutationRun ε ks (fun j => algebraMap (MvPolynomial I ℚ)
        (FractionRing (MvPolynomial I ℚ)) (X j)) (π i) =
      xMutationRun ε ks' (fun j => algebraMap (MvPolynomial I ℚ)
        (FractionRing (MvPolynomial I ℚ)) (X j)) (π' i) := by
  obtain ⟨q, hq, hval⟩ := xMutationRun_eq_of_isClusterDTSequence hε h h'
  have e : ∀ p : MvPolynomial I ℚ, aeval (fun j => algebraMap (MvPolynomial I ℚ)
      (FractionRing (MvPolynomial I ℚ)) (X j)) p = algebraMap _ _ p := fun p => by
    induction p using MvPolynomial.induction_on with
    | C r =>
      rw [aeval_C, eq_ratCast]
      exact (eq_ratCast ((algebraMap _ (FractionRing (MvPolynomial I ℚ))).comp C) r).symm
    | add p r hp hr => rw [map_add, map_add, hp, hr]
    | mul_X p j hp => rw [map_mul, map_mul, hp, aeval_X]
  refine hval _ _ (fun h0 => hq ?_) i
  rw [e] at h0
  exact (map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial I ℚ)
    (FractionRing (MvPolynomial I ℚ)))).1 h0

end GarsideBaxter.DonaldsonThomas
