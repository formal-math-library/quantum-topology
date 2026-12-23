import Canon.AlgebraicTopology.TQFT.OpenClosed.PermutationSymmetry
import Canon.AlgebraicTopology.TQFT.OpenClosed.PermutationSymmetry.Widening.Hexagon
import Canon.AlgebraicTopology.TQFT.OpenClosed.PermutationSymmetry.Widening.OutgoingStrip
import Canon.AlgebraicTopology.TQFT.OpenClosed.PermutationSymmetry.Widening.ReversedPants
import Canon.AlgebraicTopology.TQFT.OpenClosed.FieldTheory.Sanity
import Canon.Lemmas.OpenClosedTFT.WeightedProducts

/-!
Tests for the permutation symmetry axiom of open-closed topological field theories: the
products of every theory obey it, it gives the signs of the exchange of two closed string
boundaries at either end and of a cyclic shift of three open ones, families of weighted
products of the entries, on the odd line and on the even line, at the incoming and at the
outgoing end, obey it exactly for the right weights, and three families which the exchange of
open strings, also of one sector, or their cyclic shift with an open string at the other end,
does change obey it for every weight; two of them do change the product of a disc with three
open string boundaries.
-/

noncomputable section

namespace OpenClosedTopologicalFieldTheory.PermutationSanity

open Set TensorProduct OpenClosedBorderedSurface OpenClosedTopologicalFieldTheory
open scoped Manifold ContDiff

variable {L : Type}

/-- **Every theory with even metrics obeys the permutation symmetry axiom.** -/
theorem isPermutationSymmetric_Φ (T : OpenClosedTopologicalFieldTheory.{0} L)
    (hT : ¬ ComplementaryLemmas.OpenClosedTFT.HasOddMetric T.grading T.Φ) :
    IsPermutationSymmetric T.H T.grading fun {_ _ _ _} S {_ _} h => T.Φ S h :=
  ⟨fun _ _ _ _ _ _ _ σ h h' hσ => (T.perm_in σ h h' hσ).eq hT,
    fun _ _ _ _ _ _ _ τ h h' hτ => (T.perm_out τ h h' hτ).eq hT⟩

section Consequences

variable {H : Option (L × L) → Type} [∀ s, AddCommGroup (H s)] [∀ s, Module ℂ (H s)]
  {G : ∀ s, SuperVectorSpace ℂ (H s)}
  {Φ : ∀ {m n : ℕ} {a : Fin m → Option (L × L)} {b : Fin n → Option (L × L)}
    (S : OpenClosedBorderedSurface.{0} L) {inc : Fin m → Fin S.n} {out : Fin n → Fin S.n},
    IsEnumeration S a b inc out → ((⨂[ℂ] i, H (a i)) →ₗ[ℂ] ⨂[ℂ] j, H (b j))}

/-- **Exchange of two incoming closed strings.**  Listing two incoming closed string
boundaries in the other order changes the product by the exchange of the two states, with the
sign `-1` when both are odd. -/
theorem IsPermutationSymmetric.swap_incoming (hΦ : IsPermutationSymmetric H G Φ)
    {S : OpenClosedBorderedSurface.{0} L} {n : ℕ} {b : Fin n → Option (L × L)}
    {inc : Fin 2 → Fin S.n} {out : Fin n → Fin S.n}
    (h : IsEnumeration S (fun _ => none) b inc out)
    (h' : IsEnumeration S (fun _ => none) b (fun i => inc (Equiv.swap 0 1 i)) out)
    {d : Fin 2 → ZMod 2} {x : Fin 2 → H none} (hx : ∀ i, x i ∈ (G none).part (d i)) :
    Φ S h (⨂ₜ[ℂ] i, x i) =
      (-1 : ℂ) ^ (d 0 * d 1).val • Φ S h' (⨂ₜ[ℂ] i, x (Equiv.swap 0 1 i)) := by
  have hp : Φ S h' ∘ₗ gradedReindex (fun _ : Fin 2 => G none) (Equiv.swap 0 1) = Φ S h :=
    hΦ.1 _ _ _ _ S inc out (Equiv.swap 0 1) h h' (Or.inl fun i hi => Bool.noConfusion hi)
  have hp' := LinearMap.congr_fun hp (⨂ₜ[ℂ] i, x i)
  rw [← hp', LinearMap.comp_apply,
    gradedReindex_tprod (fun _ : Fin 2 => G none) (Equiv.swap 0 1) hx, Sanity.koszulSign_swap,
    map_smul]

/-- **Exchange of two outgoing closed strings.**  When the product of a surface with two
outgoing closed string boundaries sends a tensor to `y₀ ⊗ y₁` with homogeneous states `y₀` and
`y₁`, the product of the same surface with the two listed in the other order sends it to
`y₁ ⊗ y₀`, with the sign `-1` when both are odd. -/
theorem IsPermutationSymmetric.swap_outgoing (hΦ : IsPermutationSymmetric H G Φ)
    {S : OpenClosedBorderedSurface.{0} L} {m : ℕ} {a : Fin m → Option (L × L)}
    {inc : Fin m → Fin S.n} {out : Fin 2 → Fin S.n}
    (h : IsEnumeration S a (fun _ => none) inc out)
    (h' : IsEnumeration S a (fun _ => none) inc fun j => out (Equiv.swap 0 1 j))
    {t : ⨂[ℂ] i, H (a i)} {d : Fin 2 → ZMod 2} {y : Fin 2 → H none}
    (hy : ∀ j, y j ∈ (G none).part (d j)) (ht : Φ S h t = ⨂ₜ[ℂ] j, y j) :
    Φ S h' t = (-1 : ℂ) ^ (d 0 * d 1).val • ⨂ₜ[ℂ] j, y (Equiv.swap 0 1 j) := by
  have hp : Φ S h' = gradedReindex (fun _ : Fin 2 => G none) (Equiv.swap 0 1) ∘ₗ Φ S h :=
    hΦ.2 _ _ _ _ S inc out (Equiv.swap 0 1) h h' (Or.inl fun j hj => Bool.noConfusion hj)
  rw [hp, LinearMap.comp_apply, ht,
    gradedReindex_tprod (fun _ : Fin 2 => G none) (Equiv.swap 0 1) hy, Sanity.koszulSign_swap]

/-- **Graded-cyclic symmetry of open amplitudes.**  On a surface with three incoming open
string boundaries, and no open one among the outgoing string boundaries, listing the three in
cyclically shifted order changes the product by the cyclic shift of the three states; for two
odd states followed by an even one the sign is `-1`. -/
theorem IsPermutationSymmetric.cyclic (hΦ : IsPermutationSymmetric H G @Φ)
    {S : OpenClosedBorderedSurface.{0} L} {n : ℕ} {a : Fin 3 → Option (L × L)}
    {b : Fin n → Option (L × L)} {inc : Fin 3 → Fin S.n} {out : Fin n → Fin S.n}
    (h : IsEnumeration S a b inc out)
    (h' : IsEnumeration S (fun i => a (finRotate 3 i)) b (fun i => inc (finRotate 3 i)) out)
    (ha : ∀ i, (a i).isSome = true) (hb : ∀ j, b j = none) {x : ∀ i, H (a i)}
    (hx : ∀ i, x i ∈ (G (a i)).part (![1, 1, 0] i)) :
    Φ S h (⨂ₜ[ℂ] i, x i) = -Φ S h' (⨂ₜ[ℂ] i, x (finRotate 3 i)) := by
  have hp : Φ S h' ∘ₗ gradedReindex (fun i => G (a i)) (finRotate 3) = Φ S h :=
    hΦ.1 _ _ _ _ S inc out (finRotate 3) h h' (Sanity.isStringAdmissible_finRotate h ha hb)
  have hp' := LinearMap.congr_fun hp (⨂ₜ[ℂ] i, x i)
  rw [← hp', LinearMap.comp_apply,
    Sanity.gradedReindex_finRotate_three (fun i => G (a i)) (hx 0) (hx 1) (hx 2), map_neg]

end Consequences

section OddLine

open OpenClosedPants

/-- The product of the entries as a number. -/
theorem lift_mkPiAlgebra_one (n : ℕ) :
    PiTensorProduct.lift (MultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ) (⨂ₜ[ℂ] _ : Fin n, (1 : ℂ)) =
      1 := by
  simp

/-- **Weighted products on the odd line.**  Every state space is the line `ℂ`, all of whose
vectors are odd, and a surface with `m` incoming and `n` outgoing string boundaries sends
`x₁ ⊗ ⋯ ⊗ x_m` to a multiple of `(x₁ ⋯ x_m) • 1 ⊗ ⋯ ⊗ 1`: by `1` when `m` and `n` are below
two, by `u` when only `n` is, by `v` when only `m` is, and by `0` when neither is.  These
products obey the permutation symmetry axiom exactly when `u = 0` and `v = 0`: the exchange of
two odd states is a sign, at the incoming end on the pants with two incoming circles and at the
outgoing end on the pants with two outgoing circles. -/
theorem isPermutationSymmetric_endWeight_iff (u v : ℂ) :
    IsPermutationSymmetric (fun _ : Option (L × L) => ℂ) (fun _ => oddGrading ℂ)
        (fun {m n _ _} _ {_ _} _ => endWeight u v m n • scalarProduct m n) ↔
      u = 0 ∧ v = 0 := by
  constructor
  · intro hΦ
    constructor
    · have hE := isEnumeration_pants (L := L)
      have hp := hΦ.1 _ _ _ _ _ _ _ (Equiv.swap 0 1) hE
        (Sanity.isEnumeration_comp_inc _ hE (Equiv.swap 0 1))
        (Or.inl fun i hi => Bool.noConfusion hi)
      have hp' := LinearMap.congr_fun hp (⨂ₜ[ℂ] _ : Fin 2, (1 : ℂ))
      change endWeight u v 2 1 • scalarProduct 2 1
          (gradedReindex (fun _ : Fin 2 => oddGrading ℂ) (Equiv.swap 0 1)
            (⨂ₜ[ℂ] _ : Fin 2, (1 : ℂ))) =
        endWeight u v 2 1 • scalarProduct 2 1 (⨂ₜ[ℂ] _ : Fin 2, (1 : ℂ)) at hp'
      have h2 : ((1 : ZMod 2) * 1).val = 1 := rfl
      rw [gradedReindex_oddGrading_tprod, Sanity.koszulSign_swap, map_smul,
        scalarProduct_tprod, h2, pow_one] at hp'
      have hu : endWeight u v 2 1 = u := by norm_num [endWeight]
      have h1 := congrArg (PiTensorProduct.lift (MultilinearMap.mkPiAlgebra ℂ (Fin 1) ℂ)) hp'
      simp only [hu, map_smul, lift_mkPiAlgebra_one, Finset.prod_const_one, smul_eq_mul,
        mul_one] at h1
      linear_combination (-1 / 2 : ℂ) * h1
    · have hE := isEnumeration_pants_reversed (L := L)
      have hp := hΦ.2 _ _ _ _ _ _ _ (Equiv.swap 0 1) hE
        (Sanity.isEnumeration_comp_out _ hE (Equiv.swap 0 1))
        (Or.inl fun j hj => Bool.noConfusion hj)
      have hp' := LinearMap.congr_fun hp (⨂ₜ[ℂ] _ : Fin 1, (1 : ℂ))
      change endWeight u v 1 2 • scalarProduct 1 2 (⨂ₜ[ℂ] _ : Fin 1, (1 : ℂ)) =
        gradedReindex (fun _ : Fin 2 => oddGrading ℂ) (Equiv.swap 0 1)
          (endWeight u v 1 2 • scalarProduct 1 2 (⨂ₜ[ℂ] _ : Fin 1, (1 : ℂ))) at hp'
      have h2 : ((1 : ZMod 2) * 1).val = 1 := rfl
      rw [scalarProduct_tprod, map_smul, map_smul, gradedReindex_oddGrading_tprod,
        Sanity.koszulSign_swap, h2, pow_one] at hp'
      have hv : endWeight u v 1 2 = v := by norm_num [endWeight]
      have h1 := congrArg (PiTensorProduct.lift (MultilinearMap.mkPiAlgebra ℂ (Fin 2) ℂ)) hp'
      simp only [hv, map_smul, lift_mkPiAlgebra_one, Finset.prod_const_one, smul_eq_mul,
        mul_one] at h1
      linear_combination (1 / 2 : ℂ) * h1
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun m n a b S inc out σ h h' _ => ?_, fun m n a b S inc out τ h h' _ => ?_⟩
    · change (endWeight 0 0 m n • scalarProduct m n) ∘ₗ
          gradedReindex (fun _ : Fin m => oddGrading ℂ) σ =
        endWeight 0 0 m n • scalarProduct m n
      by_cases hm : m < 2
      · rw [LinearMap.smul_comp, scalarProduct_comp_gradedReindex_odd hm]
      · have h0 : endWeight 0 0 m n = 0 := by simp [endWeight, hm]
        rw [h0, zero_smul, LinearMap.zero_comp]
    · change endWeight 0 0 m n • scalarProduct m n =
        gradedReindex (fun _ : Fin n => oddGrading ℂ) τ ∘ₗ
          (endWeight 0 0 m n • scalarProduct m n)
      by_cases hn : n < 2
      · rw [LinearMap.comp_smul, ← gradedReindex_odd_comp_scalarProduct m hn]
      · have h0 : endWeight 0 0 m n = 0 := by simp [endWeight, hn]
        rw [h0, zero_smul, LinearMap.comp_zero]

end OddLine

section EvenLine

open OpenClosedHalfStrip

/-- **Weighted products on the even line.**  Every state space is the line `ℂ`, all of whose
vectors are even, and a surface sends `x₁ ⊗ ⋯ ⊗ x_m` to `(x₁ ⋯ x_m) • 1 ⊗ ⋯ ⊗ 1`, times `w`
when its first incoming string boundary is an open string from a curve labelled `p` to a curve
labelled `q`.  For `p ≠ q` these products obey the permutation symmetry axiom exactly when
`w = 1`: on the strip with two incoming open string boundaries, one from `p` to `q` and one
from `q` to `p`, the cyclic shift of the two changes the sector of the first. -/
theorem isPermutationSymmetric_firstSectorWeight_iff {p q : L} (hpq : p ≠ q) (w : ℂ) :
    IsPermutationSymmetric (fun _ : Option (L × L) => ℂ) (fun _ => evenGrading ℂ)
        (fun {m n a _} _ {_ _} _ => firstSectorWeight (some (p, q)) w a • scalarProduct m n) ↔
      w = 1 := by
  constructor
  · intro hΦ
    have hE := isEnumeration_strip_incoming q p fun _ : Fin 0 => (none : Option (L × L))
    have hσ : (Equiv.swap (0 : Fin 2) 1).IsStringAdmissible
        (fun i => ((![some (p, q), some (q, p)] : Fin 2 → Option (L × L)) i).isSome)
        (∀ j : Fin 0, (fun _ : Fin 0 => (none : Option (L × L))) j = none) := by
      have ha : ∀ j : Fin 2,
          ((![some (p, q), some (q, p)] : Fin 2 → Option (L × L)) j).isSome = true := by
        intro j
        fin_cases j <;> rfl
      refine Or.inr ⟨fun j => j.elim0, fun i hi => ?_, 1, fun i _ => ?_⟩
      · have hi' : ((![some (p, q), some (q, p)] : Fin 2 → Option (L × L)) i).isSome = false :=
          hi
        rw [ha i] at hi'
        exact Bool.noConfusion hi'
      · simp only [ha, true_and]
        fin_cases i <;> decide
    have hp := hΦ.1 _ _ _ _ _ _ _ (Equiv.swap 0 1) hE
      (Sanity.isEnumeration_comp_inc _ hE (Equiv.swap 0 1)) hσ
    have hp' := LinearMap.congr_fun hp (⨂ₜ[ℂ] _ : Fin 2, (1 : ℂ))
    change firstSectorWeight (some (p, q)) w
          (fun i => (![some (p, q), some (q, p)] : Fin 2 → Option (L × L)) (Equiv.swap 0 1 i)) •
        scalarProduct 2 0 (gradedReindex (fun _ : Fin 2 => evenGrading ℂ) (Equiv.swap 0 1)
          (⨂ₜ[ℂ] _ : Fin 2, (1 : ℂ))) =
      firstSectorWeight (some (p, q)) w (![some (p, q), some (q, p)] : Fin 2 → Option (L × L)) •
        scalarProduct 2 0 (⨂ₜ[ℂ] _ : Fin 2, (1 : ℂ)) at hp'
    rw [gradedReindex_tprod (fun _ : Fin 2 => evenGrading ℂ) (Equiv.swap 0 1) (d := fun _ => 0)
      (fun _ => Submodule.mem_top), koszulSign_zero, one_smul, scalarProduct_tprod] at hp'
    have hw1 : firstSectorWeight (some (p, q)) w (fun i =>
        (![some (p, q), some (q, p)] : Fin 2 → Option (L × L)) (Equiv.swap 0 1 i)) = 1 := by
      unfold firstSectorWeight
      rw [if_neg]
      rintro ⟨_, h⟩
      have h' : (some (q, p) : Option (L × L)) = some (p, q) := h
      exact hpq (congrArg Prod.snd (Option.some.inj h'))
    have hw2 : firstSectorWeight (some (p, q)) w
        (![some (p, q), some (q, p)] : Fin 2 → Option (L × L)) = w := by
      unfold firstSectorWeight
      rw [if_pos]
      exact ⟨by decide, rfl⟩
    rw [hw1, hw2] at hp'
    have h1 := congrArg (PiTensorProduct.lift (MultilinearMap.mkPiAlgebra ℂ (Fin 0) ℂ)) hp'
    simp only [map_smul, lift_mkPiAlgebra_one, Finset.prod_const_one, smul_eq_mul,
      mul_one] at h1
    exact h1.symm
  · rintro rfl
    refine ⟨fun m n a b S inc out σ h h' _ => ?_, fun m n a b S inc out τ h h' _ => ?_⟩
    · change (firstSectorWeight (some (p, q)) 1 (fun i => a (σ i)) • scalarProduct m n) ∘ₗ
          gradedReindex (fun _ : Fin m => evenGrading ℂ) σ =
        firstSectorWeight (some (p, q)) 1 a • scalarProduct m n
      rw [firstSectorWeight_one, firstSectorWeight_one, one_smul,
        scalarProduct_comp_gradedReindex]
    · change firstSectorWeight (some (p, q)) 1 a • scalarProduct m n =
        gradedReindex (fun _ : Fin n => evenGrading ℂ) τ ∘ₗ
          (firstSectorWeight (some (p, q)) 1 a • scalarProduct m n)
      rw [firstSectorWeight_one, one_smul, ← gradedReindex_comp_scalarProduct]

/-- **Weighted products on the even line, at the outgoing end.**  The same products, with the
weight `w` when the first outgoing string boundary is an open string from a curve labelled `p`
to a curve labelled `q`.  For `p ≠ q` these products obey the permutation symmetry axiom
exactly when `w = 1`: on the strip with two outgoing open string boundaries, one from `p` to
`q` and one from `q` to `p`, and nothing incoming, the cyclic shift of the two changes the
sector of the first. -/
theorem isPermutationSymmetric_firstOutgoingSectorWeight_iff {p q : L} (hpq : p ≠ q) (w : ℂ) :
    IsPermutationSymmetric (fun _ : Option (L × L) => ℂ) (fun _ => evenGrading ℂ)
        (fun {m n _ b} _ {_ _} _ => firstSectorWeight (some (p, q)) w b • scalarProduct m n) ↔
      w = 1 := by
  constructor
  · intro hΦ
    have hE := isEnumeration_strip_outgoing p q fun _ : Fin 0 => (none : Option (L × L))
    have hτ : (Equiv.swap (0 : Fin 2) 1).IsStringAdmissible
        (fun j => ((![some (p, q), some (q, p)] : Fin 2 → Option (L × L)) j).isSome)
        (∀ i : Fin 0, (fun _ : Fin 0 => (none : Option (L × L))) i = none) := by
      have hb : ∀ j : Fin 2,
          ((![some (p, q), some (q, p)] : Fin 2 → Option (L × L)) j).isSome = true := by
        intro j
        fin_cases j <;> rfl
      refine Or.inr ⟨fun i => i.elim0, fun j hj => ?_, 1, fun j _ => ?_⟩
      · have hj' : ((![some (p, q), some (q, p)] : Fin 2 → Option (L × L)) j).isSome = false :=
          hj
        rw [hb j] at hj'
        exact Bool.noConfusion hj'
      · simp only [hb, true_and]
        fin_cases j <;> decide
    have hp : firstSectorWeight (some (p, q)) w
          (fun j => (![some (p, q), some (q, p)] : Fin 2 → Option (L × L)) (Equiv.swap 0 1 j)) •
        scalarProduct 0 2 =
      gradedReindex (fun _ : Fin 2 => evenGrading ℂ) (Equiv.swap 0 1) ∘ₗ
        (firstSectorWeight (some (p, q)) w
          (![some (p, q), some (q, p)] : Fin 2 → Option (L × L)) • scalarProduct 0 2) :=
      hΦ.2 _ _ _ _ _ _ _ (Equiv.swap 0 1) hE
        (Sanity.isEnumeration_comp_out _ hE (Equiv.swap 0 1)) hτ
    have hw1 : firstSectorWeight (some (p, q)) w (fun j =>
        (![some (p, q), some (q, p)] : Fin 2 → Option (L × L)) (Equiv.swap 0 1 j)) = 1 := by
      unfold firstSectorWeight
      rw [if_neg]
      rintro ⟨_, h⟩
      have h' : (some (q, p) : Option (L × L)) = some (p, q) := h
      exact hpq (congrArg Prod.snd (Option.some.inj h'))
    have hw2 : firstSectorWeight (some (p, q)) w
        (![some (p, q), some (q, p)] : Fin 2 → Option (L × L)) = w := by
      unfold firstSectorWeight
      rw [if_pos]
      exact ⟨by decide, rfl⟩
    rw [LinearMap.comp_smul, ← gradedReindex_comp_scalarProduct, hw1, hw2] at hp
    have h1 := congrArg (fun f : (⨂[ℂ] _ : Fin 0, ℂ) →ₗ[ℂ] ⨂[ℂ] _ : Fin 2, ℂ =>
      PiTensorProduct.lift (MultilinearMap.mkPiAlgebra ℂ (Fin 2) ℂ)
        (f (⨂ₜ[ℂ] _ : Fin 0, (1 : ℂ)))) hp
    simp only [LinearMap.smul_apply, scalarProduct_tprod, map_smul, lift_mkPiAlgebra_one,
      Finset.prod_const_one, smul_eq_mul, mul_one] at h1
    exact h1.symm
  · rintro rfl
    refine ⟨fun m n a b S inc out σ h h' _ => ?_, fun m n a b S inc out τ h h' _ => ?_⟩
    · change (firstSectorWeight (some (p, q)) 1 b • scalarProduct m n) ∘ₗ
          gradedReindex (fun _ : Fin m => evenGrading ℂ) σ =
        firstSectorWeight (some (p, q)) 1 b • scalarProduct m n
      rw [firstSectorWeight_one, one_smul, scalarProduct_comp_gradedReindex]
    · change firstSectorWeight (some (p, q)) 1 (fun j => b (τ j)) • scalarProduct m n =
        gradedReindex (fun _ : Fin n => evenGrading ℂ) τ ∘ₗ
          (firstSectorWeight (some (p, q)) 1 b • scalarProduct m n)
      rw [firstSectorWeight_one, firstSectorWeight_one, one_smul,
        ← gradedReindex_comp_scalarProduct]

end EvenLine

section NotAsked

/-- **Exchanges of open strings are not asked to be symmetries.**  Every state space is the
line `ℂ`, all of whose vectors are even, and a surface sends `x₁ ⊗ ⋯ ⊗ x_m` to
`(x₁ ⋯ x_m) • 1 ⊗ ⋯ ⊗ 1`, times `w` when it has three incoming string boundaries whose sectors
are a cyclic shift of three given different sectors `s` of open strings.  These products obey
the permutation symmetry axiom for every `w`, although the exchange of the first two of three
incoming open strings with the sectors `s` changes the weight from `w` to `1`: of the
permutations of open strings only the cyclic ones are asked to be symmetries. -/
theorem isPermutationSymmetric_cyclicWeight {s : Fin 3 → Option (L × L)}
    (hs : ∀ i, (s i).isSome = true) (hinj : Function.Injective s) (w : ℂ) :
    IsPermutationSymmetric (fun _ : Option (L × L) => ℂ) (fun _ => evenGrading ℂ)
        (fun {m n a _} _ {_ _} _ => cyclicWeight s w a • scalarProduct m n) ∧
      cyclicWeight s w s = w ∧ cyclicWeight s w (fun i => s (Equiv.swap 0 1 i)) = 1 := by
  refine ⟨⟨fun m n a b S inc out σ h h' hσ => ?_, fun m n a b S inc out τ h h' _ => ?_⟩,
    ?_, ?_⟩
  · have hw : cyclicWeight s w (fun i => a (σ i)) = cyclicWeight s w a := by
      unfold cyclicWeight
      by_cases hc : IsCyclicShift s a
      · rw [if_pos hc, if_pos ((isCyclicShift_comp_iff hs hσ).2 hc)]
      · rw [if_neg hc, if_neg fun hc' => hc ((isCyclicShift_comp_iff hs hσ).1 hc')]
    change (cyclicWeight s w (fun i => a (σ i)) • scalarProduct m n) ∘ₗ
        gradedReindex (fun _ : Fin m => evenGrading ℂ) σ =
      cyclicWeight s w a • scalarProduct m n
    rw [hw, LinearMap.smul_comp, scalarProduct_comp_gradedReindex]
  · change cyclicWeight s w a • scalarProduct m n =
      gradedReindex (fun _ : Fin n => evenGrading ℂ) τ ∘ₗ
        (cyclicWeight s w a • scalarProduct m n)
    rw [LinearMap.comp_smul, ← gradedReindex_comp_scalarProduct]
  · unfold cyclicWeight
    rw [if_pos (isCyclicShift_self s)]
  · unfold cyclicWeight
    rw [if_neg (not_isCyclicShift_swap hinj)]

/-- **Not even for open strings of one sector.**  Every state space is the line `ℂ`, all of
whose vectors are even, and a surface sends `x₁ ⊗ ⋯ ⊗ x_m` to `(x₁ ⋯ x_m) • 1 ⊗ ⋯ ⊗ 1`, times
`w` when its incoming string boundaries are three open ones which are listed in a cyclic shift
of the order of their places among the pieces of the boundary.  These products obey the
permutation symmetry axiom for every `w`, although for three incoming open strings of one and
the same sector `c`, listed in the order of their places, the exchange of the first two
changes the weight from `w` to `1`: the exchange of open strings is not asked to be a symmetry
even when all open strings bear the same labels. -/
theorem isPermutationSymmetric_orderWeight (w : ℂ) :
    IsPermutationSymmetric (fun _ : Option (L × L) => ℂ) (fun _ => evenGrading ℂ)
        (fun {m n a _} _ {inc _} _ => orderWeight w a inc • scalarProduct m n) ∧
      ∀ (c : L × L) (N : ℕ) (inc : Fin 3 → Fin N), inc 0 < inc 1 → inc 1 < inc 2 →
        orderWeight w (fun _ => some c) inc = w ∧
          orderWeight w (fun _ => some c) (fun i => inc (Equiv.swap 0 1 i)) = 1 := by
  refine ⟨⟨fun m n a b S inc out σ h h' hσ => ?_, fun m n a b S inc out τ h h' _ => ?_⟩,
    fun c N inc h01 h12 => ⟨?_, ?_⟩⟩
  · have hopen : (∀ i, (a (σ i)).isSome = true) ↔ ∀ i, (a i).isSome = true :=
      ⟨fun ha i => by
        have h1 := ha (σ.symm i)
        rwa [Equiv.apply_symm_apply] at h1, fun ha i => ha (σ i)⟩
    have hiff : ((∀ i, (a (σ i)).isSome = true) ∧ IsCyclicallyIncreasing fun i => inc (σ i)) ↔
        (∀ i, (a i).isSome = true) ∧ IsCyclicallyIncreasing inc :=
      ⟨fun hc => ⟨hopen.1 hc.1, (isCyclicallyIncreasing_comp_iff (hopen.1 hc.1) hσ).1 hc.2⟩,
        fun hc => ⟨hopen.2 hc.1, (isCyclicallyIncreasing_comp_iff hc.1 hσ).2 hc.2⟩⟩
    have hw : orderWeight w (fun i => a (σ i)) (fun i => inc (σ i)) = orderWeight w a inc := by
      unfold orderWeight
      by_cases hc : (∀ i, (a i).isSome = true) ∧ IsCyclicallyIncreasing inc
      · rw [if_pos hc, if_pos (hiff.2 hc)]
      · rw [if_neg hc, if_neg fun hc' => hc (hiff.1 hc')]
    change (orderWeight w (fun i => a (σ i)) (fun i => inc (σ i)) • scalarProduct m n) ∘ₗ
        gradedReindex (fun _ : Fin m => evenGrading ℂ) σ =
      orderWeight w a inc • scalarProduct m n
    rw [hw, LinearMap.smul_comp, scalarProduct_comp_gradedReindex]
  · change orderWeight w a inc • scalarProduct m n =
      gradedReindex (fun _ : Fin n => evenGrading ℂ) τ ∘ₗ
        (orderWeight w a inc • scalarProduct m n)
    rw [LinearMap.comp_smul, ← gradedReindex_comp_scalarProduct]
  · unfold orderWeight
    rw [if_pos ⟨fun _ => rfl, isCyclicallyIncreasing_of_lt h01 h12⟩]
  · unfold orderWeight
    rw [if_neg fun hc => not_isCyclicallyIncreasing_swap h01 h12 hc.2]

/-- **No cyclic symmetry when open strings are at both ends.**  Every state space is the line
`ℂ`, all of whose vectors are even, and a surface sends `x₁ ⊗ ⋯ ⊗ x_m` to
`(x₁ ⋯ x_m) • 1 ⊗ ⋯ ⊗ 1`, times `w` when some outgoing string boundary is open and the first
incoming string boundary is an open string from a curve labelled `p` to a curve labelled `q`.
These products obey the permutation symmetry axiom for every `w`, although, with an open
outgoing string boundary of any sector `c`, the cyclic shift of two incoming open strings, one
from `p` to `q` and one from `q` to `p`, changes the weight from `w` to `1`: the cyclic
permutations of the open strings at one end are asked to be symmetries only when no open
string boundary is at the other end. -/
theorem isPermutationSymmetric_mixedWeight {p q : L} (hpq : p ≠ q) (w : ℂ) :
    IsPermutationSymmetric (fun _ : Option (L × L) => ℂ) (fun _ => evenGrading ℂ)
        (fun {m n a b} _ {_ _} _ => mixedWeight (some (p, q)) w a b • scalarProduct m n) ∧
      ∀ c : L × L,
        mixedWeight (some (p, q)) w ![some (p, q), some (q, p)] ![some c] = w ∧
          mixedWeight (some (p, q)) w ![some (q, p), some (p, q)] ![some c] = 1 := by
  refine ⟨⟨fun m n a b S inc out σ h h' hσ => ?_, fun m n a b S inc out τ h h' _ => ?_⟩,
    fun c => ⟨?_, ?_⟩⟩
  · have hw : mixedWeight (some (p, q)) w (fun i => a (σ i)) b =
        mixedWeight (some (p, q)) w a b := by
      rcases hσ with hfix | ⟨hb, -⟩
      · rw [comp_eq_of_fix hfix]
      · unfold mixedWeight
        rw [if_pos hb, if_pos hb]
    change (mixedWeight (some (p, q)) w (fun i => a (σ i)) b • scalarProduct m n) ∘ₗ
        gradedReindex (fun _ : Fin m => evenGrading ℂ) σ =
      mixedWeight (some (p, q)) w a b • scalarProduct m n
    rw [hw, LinearMap.smul_comp, scalarProduct_comp_gradedReindex]
  · have hiff : (∀ j, b (τ j) = none) ↔ ∀ j, b j = none :=
      ⟨fun hb j => by
        have h1 := hb (τ.symm j)
        rwa [Equiv.apply_symm_apply] at h1, fun hb j => hb (τ j)⟩
    have hw : mixedWeight (some (p, q)) w a (fun j => b (τ j)) =
        mixedWeight (some (p, q)) w a b := by
      unfold mixedWeight
      by_cases hc : ∀ j, b j = none
      · rw [if_pos hc, if_pos (hiff.2 hc)]
      · rw [if_neg hc, if_neg fun hc' => hc (hiff.1 hc')]
    change mixedWeight (some (p, q)) w a (fun j => b (τ j)) • scalarProduct m n =
      gradedReindex (fun _ : Fin n => evenGrading ℂ) τ ∘ₗ
        (mixedWeight (some (p, q)) w a b • scalarProduct m n)
    rw [hw, LinearMap.comp_smul, ← gradedReindex_comp_scalarProduct]
  · unfold mixedWeight firstSectorWeight
    rw [if_neg fun hb => Option.some_ne_none c (hb 0), if_pos ⟨by decide, rfl⟩]
  · unfold mixedWeight firstSectorWeight
    rw [if_neg fun hb => Option.some_ne_none c (hb 0), if_neg]
    rintro ⟨_, h⟩
    have h' : (some (q, p) : Option (L × L)) = some (p, q) := h
    exact hpq (congrArg Prod.snd (Option.some.inj h'))

end NotAsked

section OnDiscs

open OpenClosedHalfStrip

/-- Two multiples of the product of the entries are equal only for equal factors. -/
theorem smul_scalarProduct_injective (m n : ℕ) {u v : ℂ}
    (h : u • scalarProduct m n = v • scalarProduct m n) : u = v := by
  have h' := LinearMap.congr_fun h (⨂ₜ[ℂ] _ : Fin m, (1 : ℂ))
  rw [LinearMap.smul_apply, LinearMap.smul_apply, scalarProduct_tprod, Finset.prod_const_one,
    one_smul] at h'
  have h1 := congrArg (PiTensorProduct.lift (MultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ)) h'
  simp only [map_smul, lift_mkPiAlgebra_one, smul_eq_mul, mul_one] at h1
  exact h1

/-- **On a disc the exchange of two of three open strings is not asked to be a symmetry.**
There are products on the even line `ℂ` which obey the permutation symmetry axiom, and a disc
with three incoming open string boundaries, from a boundary curve labelled `r` to one labelled
`p`, from `p` to `q` and from `q` to `r`, on which the product for the list with the first two
exchanged, applied after the exchange of the states, is not the product for the first list. -/
theorem exists_isPermutationSymmetric_swap_ne (p q r : L) :
    ∃ (Φ : ∀ {m n : ℕ} {a : Fin m → Option (L × L)} {b : Fin n → Option (L × L)}
        (S : OpenClosedBorderedSurface.{0} L) {inc : Fin m → Fin S.n} {out : Fin n → Fin S.n},
        IsEnumeration S a b inc out → ((⨂[ℂ] _ : Fin m, ℂ) →ₗ[ℂ] ⨂[ℂ] _ : Fin n, ℂ))
      (S : OpenClosedBorderedSurface.{0} L) (inc : Fin 3 → Fin S.n) (out : Fin 0 → Fin S.n)
      (σ : Equiv.Perm (Fin 3))
      (h : IsEnumeration S ![some (r, p), some (p, q), some (q, r)] ![] inc out)
      (h' : IsEnumeration S (fun i : Fin 3 => ![some (r, p), some (p, q), some (q, r)] (σ i))
        ![] (fun i => inc (σ i)) out),
      IsPermutationSymmetric (fun _ : Option (L × L) => ℂ) (fun _ => evenGrading ℂ) @Φ ∧
        Nonempty (S.W ≃ₜ unitInterval × unitInterval) ∧ σ = Equiv.swap 0 1 ∧
          Φ S h' ∘ₗ gradedReindex (fun _ : Fin 3 => evenGrading ℂ) σ ≠ Φ S h := by
  have hE := isEnumeration_hexagon_incoming p q r (![] : Fin 0 → Option (L × L))
  refine ⟨fun {m n a _} _ {inc _} _ => orderWeight 2 a inc • scalarProduct m n,
    hexagon p q r true, (![0, 2, 4] : Fin 3 → Fin 6), (Fin.elim0 : Fin 0 → Fin 6),
    Equiv.swap 0 1, hE, Sanity.isEnumeration_comp_inc _ hE (Equiv.swap 0 1),
    (isPermutationSymmetric_orderWeight 2).1, nonempty_homeomorph_square, rfl, fun he => ?_⟩
  rw [LinearMap.smul_comp, scalarProduct_comp_gradedReindex] at he
  have h1 := smul_scalarProduct_injective 3 0 he
  have hw1 : orderWeight 2 (![some (r, p), some (p, q), some (q, r)] : Fin 3 → Option (L × L))
      (![0, 2, 4] : Fin 3 → Fin 6) = 2 := by
    unfold orderWeight
    rw [if_pos ⟨fun i => by fin_cases i <;> rfl,
      isCyclicallyIncreasing_of_lt (by decide) (by decide)⟩]
  have hw2 : orderWeight 2
      (fun i => (![some (r, p), some (p, q), some (q, r)] : Fin 3 → Option (L × L))
        (Equiv.swap 0 1 i))
      (fun i => (![0, 2, 4] : Fin 3 → Fin 6) (Equiv.swap 0 1 i)) = 1 := by
    unfold orderWeight
    rw [if_neg fun hc => not_isCyclicallyIncreasing_swap (by decide) (by decide) hc.2]
  have h2 : (2 : ℂ) = 1 := hw1.symm.trans (h1.symm.trans hw2)
  norm_num at h2

/-- **With an outgoing open string the cyclic shift of two incoming ones is not asked to be a
symmetry.**  For `p ≠ q` there are products on the even line `ℂ` which obey the permutation
symmetry axiom, and a disc with two incoming open string boundaries, from a boundary curve
labelled `p` to one labelled `q` and from `q` to `p`, and an outgoing open string boundary, on
which the product for the list with the two incoming ones exchanged, applied after the exchange
of the states, is not the product for the first list. -/
theorem exists_isPermutationSymmetric_shift_ne {p q : L} (hpq : p ≠ q) :
    ∃ (Φ : ∀ {m n : ℕ} {a : Fin m → Option (L × L)} {b : Fin n → Option (L × L)}
        (S : OpenClosedBorderedSurface.{0} L) {inc : Fin m → Fin S.n} {out : Fin n → Fin S.n},
        IsEnumeration S a b inc out → ((⨂[ℂ] _ : Fin m, ℂ) →ₗ[ℂ] ⨂[ℂ] _ : Fin n, ℂ))
      (S : OpenClosedBorderedSurface.{0} L) (inc : Fin 2 → Fin S.n) (out : Fin 1 → Fin S.n)
      (σ : Equiv.Perm (Fin 2))
      (h : IsEnumeration S ![some (p, q), some (q, p)] ![some (p, p)] inc out)
      (h' : IsEnumeration S (fun i : Fin 2 => ![some (p, q), some (q, p)] (σ i))
        ![some (p, p)] (fun i => inc (σ i)) out),
      IsPermutationSymmetric (fun _ : Option (L × L) => ℂ) (fun _ => evenGrading ℂ) @Φ ∧
        Nonempty (S.W ≃ₜ unitInterval × unitInterval) ∧ σ = Equiv.swap 0 1 ∧
          Φ S h' ∘ₗ gradedReindex (fun _ : Fin 2 => evenGrading ℂ) σ ≠ Φ S h := by
  have hE := isEnumeration_hexagon_mixed q p p
  refine ⟨fun {m n a b} _ {_ _} _ => mixedWeight (some (p, q)) 2 a b • scalarProduct m n,
    hexagon q p p false, (![0, 2] : Fin 2 → Fin 6), (![4] : Fin 1 → Fin 6), Equiv.swap 0 1,
    hE, Sanity.isEnumeration_comp_inc _ hE (Equiv.swap 0 1),
    (isPermutationSymmetric_mixedWeight hpq 2).1, nonempty_homeomorph_square, rfl,
    fun he => ?_⟩
  rw [LinearMap.smul_comp, scalarProduct_comp_gradedReindex] at he
  have h1 := smul_scalarProduct_injective 2 1 he
  have hw1 : mixedWeight (some (p, q)) 2
      (![some (p, q), some (q, p)] : Fin 2 → Option (L × L))
      (![some (p, p)] : Fin 1 → Option (L × L)) = 2 := by
    unfold mixedWeight firstSectorWeight
    rw [if_neg fun hb => Option.some_ne_none (p, p) (hb 0), if_pos ⟨by decide, rfl⟩]
  have hw2 : mixedWeight (some (p, q)) 2
      (fun i => (![some (p, q), some (q, p)] : Fin 2 → Option (L × L)) (Equiv.swap 0 1 i))
      (![some (p, p)] : Fin 1 → Option (L × L)) = 1 := by
    unfold mixedWeight firstSectorWeight
    rw [if_neg fun hb => Option.some_ne_none (p, p) (hb 0), if_neg]
    rintro ⟨_, h⟩
    have h' : (some (q, p) : Option (L × L)) = some (p, q) := h
    exact hpq (congrArg Prod.snd (Option.some.inj h'))
  have h2 : (2 : ℂ) = 1 := hw1.symm.trans (h1.symm.trans hw2)
  norm_num at h2

end OnDiscs

end OpenClosedTopologicalFieldTheory.PermutationSanity

end
