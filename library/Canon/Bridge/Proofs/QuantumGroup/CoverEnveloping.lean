/-
The idempotented enveloping algebra over covers with finitely many colours.
-/
import Canon.Lemmas.KacMoody.Enveloping
import Canon.Other.Proofs.QuantumGroup.IdempotentedEnveloping
import Canon.Bridge.Proofs.QuantumGroup.CoverIdeal
import Canon.Bridge.Proofs.QuantumGroup.Halves

/-!
# The idempotented enveloping algebra over covers with finitely many colours

The relations of the idempotented enveloping algebra of a lattice with finitely many colours and
independent simple roots map to relations, every relation comes from one of a large enough such
lattice and the relations are homogeneous; so a combination of products of divided powers that
vanishes out of a weight vanishes, content by content, on such a lattice, hence also in the
algebra of signed sequences of the other part of the library.

## Main definitions

* `KacMoody.IsCartanMatrix.coverDatum`: the root datum of a cover.
* `KacMoody.U1.rationalWordHom`: the free algebra in the combinations of signed sequences.

## Main statements

* `KacMoody.U1.exists_cover_of_sum_eq_zero`.
-/

noncomputable section

namespace KacMoody

open QuantumGroup (signedLetter signedPowers)
open QuantumGroup.Udot (wtDiv)

variable {I : Type*} {X : Type*} [AddCommGroup X]

namespace IsCartanMatrix

variable {a : Matrix I I ℤ} (ha : IsCartanMatrix a)

include ha in
/-- The restriction to a finite set of colours is a Cartan matrix. -/
theorem restrict (s : Finset I) :
    IsCartanMatrix (a.submatrix ((↑) : s → I) ((↑) : s → I)) where
  diag i := ha.diag i
  nonpos i j hij := ha.nonpos i j fun e => hij (Subtype.ext e)
  zero_iff i j := ha.zero_iff i j

/-- The root datum of a cover. -/
def coverDatum (α : I → X) (h : I → X →+ ℤ) (hα : ∀ s t, h s (α t) = a s t) (s : Finset I)
    (lam : X) :
    Canon.GeneralizedRootDatum (ha.restrict s).toOther (QuantumGroup.Cover.Lattice s) where
  root := QuantumGroup.Cover.root s
  coroot i := (QuantumGroup.Cover.coroot α h s lam i).toIntLinearMap
  coroot_root i j := by simp [QuantumGroup.Cover.coroot, hα]

end IsCartanMatrix

namespace U1

open QuantumGroup.Cover (root coroot proj base HasContent mapWords)

/-- The free algebra on the letters with signs in the combinations of signed sequences. -/
def rationalWordHom (J : Type*) :
    FreeAlgebra ℚ (ℤˣ × J) →ₐ[ℚ] Canon.GeneralizedRootDatum.RationalWord J :=
  FreeAlgebra.lift ℚ fun p => Canon.GeneralizedRootDatum.rationalWord [signedLetter p]

/-- The value on a letter. -/
@[simp]
theorem rationalWordHom_ι {J : Type*} (p : ℤˣ × J) :
    rationalWordHom J (FreeAlgebra.ι ℚ p) =
      Canon.GeneralizedRootDatum.rationalWord [signedLetter p] :=
  FreeAlgebra.lift_ι_apply _ _

/-- The value on a word. -/
theorem rationalWordHom_word {J : Type*} (v : List (ℤˣ × J)) :
    rationalWordHom J (QuantumGroup.UdotOver.word ℚ v) =
      Canon.GeneralizedRootDatum.rationalWord (v.map signedLetter) := by
  induction v with
  | nil => simp [QuantumGroup.UdotOver.word]
  | cons p v ih =>
    rw [show QuantumGroup.UdotOver.word ℚ (p :: v) =
        FreeAlgebra.ι ℚ p * QuantumGroup.UdotOver.word ℚ v by simp [QuantumGroup.UdotOver.word],
      map_mul, ih, rationalWordHom_ι, List.map_cons,
      ← Canon.GeneralizedRootDatum.rationalWord_append, List.singleton_append]

/-- The value on a product of divided powers. -/
theorem rationalWordHom_divWordFree {J : Type*} (w : List (ℤˣ × J × ℕ)) :
    rationalWordHom J (divWordFree w) =
      ((signedPowers w).map fun p => ((p.2.factorial : ℕ) : ℚ)⁻¹).prod •
        Canon.GeneralizedRootDatum.rationalWord (Canon.expandDivided (signedPowers w)) := by
  induction w with
  | nil => simp [divWordFree]
  | cons p w ih =>
    have hp : ∀ n : ℕ, Canon.GeneralizedRootDatum.rationalWord [signedLetter (p.1, p.2.1)] ^ n =
        Canon.GeneralizedRootDatum.rationalWord
          (List.replicate n (signedLetter (p.1, p.2.1))) := fun n => by
      induction n with
      | zero => simp
      | succ n hn =>
        rw [pow_succ', hn, List.replicate_succ, ← Canon.GeneralizedRootDatum.rationalWord_append,
          List.singleton_append]
    rw [show divWordFree (p :: w) =
        dividedPowerB (FreeAlgebra.ι ℚ (p.1, p.2.1)) p.2.2 * divWordFree w by simp [divWordFree],
      map_mul, ih, dividedPowerB, map_smul, map_pow, rationalWordHom_ι, hp, smul_mul_smul_comm,
      ← Canon.GeneralizedRootDatum.rationalWord_append]
    simp

/-- Products of divided powers push forward. -/
theorem mapWords_divWordFree (s : Finset I) (w : List (ℤˣ × s × ℕ)) :
    mapWords ℚ s (divWordFree w) = divWordFree (w.map fun p => (p.1, ((p.2.1 : I), p.2.2))) := by
  simp [divWordFree, map_list_prod, Function.comp_def, dividedPowerB]

/-- The weight of a sequence in a cover is its content. -/
theorem wtDiv_root {s : Finset I} (w : List (ℤˣ × s × ℕ)) :
    wtDiv (root s) w = ((wtDiv (root s) w).1, 0) := by
  refine Prod.ext rfl ?_
  exact (map_list_sum (AddMonoidHom.snd (s →₀ ℤ) ℤ) _).trans
    (List.sum_eq_zero (by simp +contextual [root]))

/-- The content of a product of divided powers. -/
theorem hasContent_divWordFree {s : Finset I} (w : List (ℤˣ × s × ℕ)) :
    HasContent (divWordFree w : FreeAlgebra ℚ (ℤˣ × s)) (wtDiv (root s) w).1 := by
  induction w with
  | nil => simpa [divWordFree, wtDiv] using QuantumGroup.Cover.hasContent_one (k := ℚ) (J := s)
  | cons p w ih =>
    have h1 := ((QuantumGroup.Cover.hasContent_ι (k := ℚ) (p.1, p.2.1)).pow p.2.2).smul
      ((p.2.2.factorial : ℚ)⁻¹)
    simpa [divWordFree, dividedPowerB, wtDiv, root, QuantumGroup.Cover.letterContent,
      mul_smul] using h1.mul ih

variable (α : I → X) (h : I → X →+ ℤ)

/-- The relations are homogeneous in the contents. -/
theorem exists_hasContent_rels (mu : X) (r : FreeAlgebra ℚ (ℤˣ × I))
    (hr : r ∈ rels α h mu) : ∃ ν, HasContent r ν := by
  open QuantumGroup.Cover in
  rcases hr with (⟨i, rfl⟩ | ⟨i, j, _, rfl⟩) | ⟨e, i, j, _, rfl⟩
  · refine ⟨0, ((HasContent.sub ?_ ?_).sub (hasContent_algebraMap _))⟩
    · simpa [letterContent] using (hasContent_ι ((1 : ℤˣ), i)).mul (hasContent_ι ((-1 : ℤˣ), i))
    · simpa [letterContent] using (hasContent_ι ((-1 : ℤˣ), i)).mul (hasContent_ι ((1 : ℤˣ), i))
  · refine ⟨_, ((hasContent_ι ((1 : ℤˣ), i)).mul (hasContent_ι ((-1 : ℤˣ), j))).sub ?_⟩
    rw [add_comm]
    exact (hasContent_ι _).mul (hasContent_ι _)
  · refine ⟨((-h i (α j)).toNat + 1) • letterContent (e, i) + letterContent (e, j),
      HasContent.sum _ fun p hp => HasContent.smul ?_ _⟩
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, add_nsmul, add_right_comm]
    exact ((((hasContent_ι (e, i)).pow p.1).smul (p.1.factorial : ℚ)⁻¹).mul
      (hasContent_ι (e, j))).mul (((hasContent_ι (e, i)).pow p.2).smul (p.2.factorial : ℚ)⁻¹)

/-- Every relation is the image of one of every large enough cover. -/
theorem exists_mapWords_eq_rels (lam mu : X) (r : FreeAlgebra ℚ (ℤˣ × I))
    (hr : r ∈ rels α h mu) : ∃ s₀ : Finset I, ∀ s, s₀ ⊆ s → ∀ x, proj α s lam x = mu →
      ∃ r' ∈ rels (root s) (coroot α h s lam) x, mapWords ℚ s r' = r := by
  classical
  rcases hr with (⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩) | ⟨e, i, j, hij, rfl⟩
  · exact ⟨{i}, fun s hs x hx => ⟨_,
      Or.inl (Or.inl ⟨⟨i, hs (Finset.mem_singleton_self _)⟩, rfl⟩), by simp [coroot, hx]⟩⟩
  · exact ⟨{i, j}, fun s hs x _ => ⟨_, Or.inl (Or.inr ⟨⟨i, hs (by simp)⟩, ⟨j, hs (by simp)⟩,
      fun e => hij (congrArg Subtype.val e), rfl⟩), by simp⟩⟩
  · exact ⟨{i, j}, fun s hs x _ => ⟨_, Or.inr ⟨e, ⟨i, hs (by simp)⟩, ⟨j, hs (by simp)⟩,
      fun e => hij (congrArg Subtype.val e), rfl⟩, by simp [map_serreSum, coroot]⟩⟩

open scoped Classical in
/-- A combination that vanishes out of `lam` vanishes content by content on a large enough
cover. -/
theorem exists_cover_of_sum_eq_zero {ι : Type*} (t : Finset ι) (c : ι → ℤ)
    (w : ι → List (ℤˣ × I × ℕ)) (lam : X)
    (hsum : ∑ j ∈ t, c j • mkFrom α h lam (divWordFree (w j)) = 0) :
    ∃ (s : Finset I) (w' : ι → List (ℤˣ × s × ℕ)),
      (∀ j ∈ t, (w' j).map (fun p => (p.1, ((p.2.1 : I), p.2.2))) = w j) ∧
      ∀ ν : s →₀ ℤ, (∑ j ∈ t with (wtDiv (root s) (w' j)).1 = ν, c j • divWordFree (w' j)) ∈
        relIdeal (root s) (coroot α h s lam) (base s) := by
  have hzero : (∑ j ∈ t, c j • divWordFree (w j)) ∈
      QuantumGroup.Cover.idealOf ℚ α (rels α h) lam := by
    refine (mkFrom_eq_zero_iff α h lam _).1 ?_
    rw [map_sum]
    simpa only [map_zsmul] using hsum
  obtain ⟨s₀, hs₀⟩ := QuantumGroup.Cover.exists_forall_mem_idealOf α
    (R' := fun s => rels (root s) (coroot α h s lam))
    (fun μ r hr => exists_mapWords_eq_rels α h lam μ r hr) hzero
  let s := s₀ ∪ t.biUnion fun j => ((w j).map fun p => p.2.1).toFinset
  have hcol : ∀ j, ∃ w' : List (ℤˣ × s × ℕ),
      j ∈ t → w'.map (fun p => (p.1, ((p.2.1 : I), p.2.2))) = w j := fun j => by
    by_cases hj : j ∈ t
    · obtain ⟨w', hw'⟩ := QuantumGroup.Cover.exists_map_eq s (w j) fun p hp =>
        Finset.mem_union_right _ (Finset.mem_biUnion.2
          ⟨j, hj, List.mem_toFinset.2 (List.mem_map_of_mem hp)⟩)
      exact ⟨w', fun _ => hw'⟩
    · exact ⟨[], fun h => absurd h hj⟩
  choose w' hw' using hcol
  refine ⟨s, w', hw', fun ν => ?_⟩
  obtain ⟨b, hb, hbe⟩ := hs₀ s Finset.subset_union_left
  obtain rfl : b = ∑ j ∈ t, c j • divWordFree (w' j) := by
    apply QuantumGroup.Cover.mapWords_injective ℚ s
    rw [hbe, map_sum]
    exact Finset.sum_congr rfl fun j hj => by rw [map_zsmul, mapWords_divWordFree, hw' j hj]
  have hpart := QuantumGroup.Cover.contentPart_mem_idealOf
    (fun y r hr => exists_hasContent_rels (root s) (coroot α h s lam) y r hr) hb ν
  rw [map_sum] at hpart
  rw [Finset.sum_filter]
  refine (congrArg (· ∈ _) (Finset.sum_congr rfl fun j _ => ?_)).mp hpart
  rw [map_zsmul, (hasContent_divWordFree (w' j)).contentPart_eq]
  split_ifs <;> simp

/-- An element of the relation ideal vanishes in the algebra of signed sequences. -/
theorem rationalWordHom_mem_envelopingRelationSpan {J : Type*} {Y : Type*} [AddCommGroup Y]
    {a : Matrix J J ℤ} (ha : IsCartanMatrix a)
    (R : Canon.GeneralizedRootDatum ha.toOther Y) (β : J → Y) (g : J → Y →+ ℤ)
    (hroot : R.root = β) (hcoroot : ∀ i y, R.coroot i y = g i y) {y : Y}
    {x : FreeAlgebra ℚ (ℤˣ × J)} (hx : x ∈ relIdeal β g y) :
    rationalWordHom J x ∈ R.envelopingRelationSpan y := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨v, r, hr, rfl⟩ := hz
    have hwt : R.seqWeight (v.map signedLetter) = QuantumGroup.UdotOver.wt β v := by
      rw [Canon.GeneralizedRootDatum.seqWeight, QuantumGroup.UdotOver.wt, List.map_map]
      refine congrArg List.sum (List.map_congr_left ?_)
      rintro ⟨e, i⟩ _
      rcases Int.units_eq_one_or e with rfl | rfl <;> simp [hroot]
    have key : ∀ r', R.IsEnvelopingRelation (y + QuantumGroup.UdotOver.wt β v) r' →
        rationalWordHom J r = r' →
        rationalWordHom J (r * QuantumGroup.UdotOver.word ℚ v) ∈ R.envelopingRelationSpan y :=
      fun r' hr' e => Submodule.subset_span ⟨[], v.map signedLetter, r', by rwa [hwt],
        by simp [map_mul, rationalWordHom_word, e]⟩
    rcases hr with (⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩) | ⟨e, i, j, hij, rfl⟩
    · refine key _ (.commutator i) ?_
      simp [← Canon.GeneralizedRootDatum.rationalWord_append, hcoroot,
        Algebra.algebraMap_eq_smul_one]
    · exact key _ (.commute i j hij) (by simp [← Canon.GeneralizedRootDatum.rationalWord_append])
    · have hser : ∀ x : J → Canon.GeneralizedRootDatum.RationalWord J,
          Canon.GeneralizedRootDatum.serreElement ha.toOther x i j =
            ha.toOther.serre x i j := fun x => by
        simp only [Canon.GeneralizedRootDatum.serreElement, Canon.GeneralizedCartanMatrix.serre]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← Int.cast_smul_eq_zsmul ℚ]
        push_cast
        rfl
      have hn : g i (β j) = a i j := by
        rw [← hroot, ← hcoroot]
        exact R.coroot_root i j
      have hc : ((-1 : ℚ) ^ ((-a i j).toNat + 1) * (((-a i j).toNat + 1).factorial : ℚ)) ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast Nat.factorial_ne_zero _)
      have hmain : ∀ r', R.IsEnvelopingRelation (y + QuantumGroup.UdotOver.wt β v) r' →
          r' = ((-1 : ℚ) ^ ((-a i j).toNat + 1) * (((-a i j).toNat + 1).factorial : ℚ)) •
            rationalWordHom J (serreSum (FreeAlgebra.ι ℚ (e, i)) (FreeAlgebra.ι ℚ (e, j))
              ((-a i j).toNat + 1)) →
          rationalWordHom J (serreSum (FreeAlgebra.ι ℚ (e, i)) (FreeAlgebra.ι ℚ (e, j))
            ((-a i j).toNat + 1) * QuantumGroup.UdotOver.word ℚ v) ∈
              R.envelopingRelationSpan y := fun r' hr' e' => by
        rw [map_mul, rationalWordHom_word, ← inv_smul_smul₀ hc (rationalWordHom J (serreSum _ _ _)),
          ← e', smul_mul_assoc]
        exact Submodule.smul_mem _ _ (Submodule.subset_span
          ⟨[], v.map signedLetter, r', by rwa [hwt], by simp⟩)
      rw [hn]
      rcases Int.units_eq_one_or e with rfl | rfl
      · refine hmain _ (.serrePos i j hij) ?_
        rw [hser, ha.serre_eq_smul_serreSum _ hij, map_serreSum]
        simp
      · refine hmain _ (.serreNeg i j hij) ?_
        rw [hser, ha.serre_eq_smul_serreSum _ hij, map_serreSum]
        simp
  | zero => simp
  | add u v _ _ hu hv => simpa using add_mem hu hv
  | smul b u _ hu =>
    rw [smul_eq_mul, map_mul]
    induction rationalWordHom J b using MonoidAlgebra.induction_on with
    | of m =>
      exact R.mul_mem_envelopingRelationSpan_left (lam := y) (mu := y)
        (R.rationalWord_mem_span (w := FreeMonoid.toList m) rfl) hu
    | add p q hp hq => simpa [add_mul] using add_mem hp hq
    | smul d p hp => simpa using Submodule.smul_mem _ d hp

end U1

end KacMoody
