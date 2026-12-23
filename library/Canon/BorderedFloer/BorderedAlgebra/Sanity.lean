import Canon.BorderedFloer.BorderedAlgebra
import Canon.BorderedFloer.BorderedAlgebra.Witnesses.Interleaved
import Canon.BorderedFloer.MatchedAlgebra.Sanity
import Canon.Lemmas.BorderedFloer.TorusPart.Algebra
import Canon.Lemmas.Supplements.BorderedFloer.MatchedGrading
import Canon.Lemmas.FurtherNotions.ChordDifferential

/-!
# Tests for the bordered algebra over its idempotents
-/

namespace BorderedFloer.BorderedAlgebraTest

open BorderedFloer Strand MatchedAlgebra Finset
open BorderedFloer.MatchedAlgebraTest hiding idempotent_ne_zero
open BorderedFloer.StrandsAlgebra (single chordSum)
open BorderedFloer.StrandsAlgebraTest (card_target)
open FurtherNotions.ChordDifferential (IsSplitting IsShuffle)

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- The coefficient of a sum in the strands algebra is the sum of the coefficients. -/
theorem sum_coeff {n : ℕ} {γ : Type*} (t : Finset γ) (g : γ → StrandsAlgebra n) (f : Strand n) :
    (∑ i ∈ t, g i) f = ∑ i ∈ t, g i f :=
  map_sum ({ toFun := fun a => a f, map_zero' := rfl, map_add' := fun _ _ => rfl } :
    StrandsAlgebra n →+ ZMod 2) g t

/-- The coefficient of a sum in the algebra is the sum of the coefficients. -/
theorem toStrands_sum_coeff {γ : Type*} (t : Finset γ) (g : γ → MatchedAlgebra Z)
    (f : Strand (4 * k)) : (∑ i ∈ t, g i).toStrands f = ∑ i ∈ t, (g i).toStrands f :=
  map_sum ({ toFun := fun a => a.toStrands f, map_zero' := rfl, map_add' := fun _ _ => rfl } :
    MatchedAlgebra Z →+ ZMod 2) g t

/-- Value. The idempotent of a set of pairs is the sum of the horizontal diagrams on the sets of
points that map bijectively to it. -/
theorem idempotent_expansion (Z : PointedMatchedCircle k) (s : Finset (Fin (2 * k))) :
    ((borderedDGA Z).ι s).toStrands =
      ∑ S ∈ univ.filter (fun S : Finset (Fin (4 * k)) =>
          S.image Z.matching = s ∧ S.card = s.card),
        single (idStrand S) := by
  classical
  ext f
  rw [sum_coeff]
  change (idempotent Z s).toStrands f = _
  rw [idempotent_coeff, Finset.sum_filter]
  by_cases hf : f.IsHorizontal
  · rw [Finset.sum_eq_single f.source]
    · have hsec : Z.IsSection f ↔
          f.source.card = (f.source.image Z.matching).card := by
        rw [PointedMatchedCircle.IsSection,
          show f.target = f.source by rw [hf.eq_idStrand]; simp [target_idStrand], and_self,
          eq_comm, Finset.card_image_iff]
      by_cases hs : f.source.image Z.matching = s
      · subst hs
        simp [hsec, hf, single, ← hf.eq_idStrand]
      · simp [hs]
    · intro S _ hS
      split_ifs <;> try rfl
      exact if_neg fun e => hS (by rw [e, (target_idStrand S).2.1])
    · simp
  · rw [if_neg fun h => hf h.2.1]
    refine (Finset.sum_eq_zero fun S _ => ?_).symm
    split_ifs <;> try rfl
    exact if_neg fun e : f = idStrand S => hf (e ▸ idStrand_isHorizontal S)

/-- Value. On the torus the idempotent of one pair is the sum of its two horizontal strands. -/
theorem idempotent_expansion_torus :
    ((borderedDGA torus).ι ({0} : Finset (Fin 2))).toStrands =
        single (idStrand ({0} : Finset (Fin 4))) + single (idStrand ({2} : Finset (Fin 4))) ∧
      ((borderedDGA torus).ι ({1} : Finset (Fin 2))).toStrands =
        single (idStrand ({1} : Finset (Fin 4))) + single (idStrand ({3} : Finset (Fin 4))) ∧
      ((borderedDGA torus).ι ({0} : Finset (Fin 2))).toStrands ≠
        single (idStrand ({0} : Finset (Fin 4))) := by
  rw [idempotent_expansion, idempotent_expansion]
  decide +kernel

/-- Property. The elements `I(s) a(ρ)` span over the field with two elements. -/
theorem basis_spanning (a : MatchedAlgebra Z) :
    a = ∑ s, ∑ ρ, a.coeffAt s ρ • ((borderedDGA Z).ι s * chordElement Z ρ) := by
  apply toStrands_injective
  ext h
  rw [spanning a h, toStrands_sum_coeff]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [toStrands_sum_coeff]
  rfl

/-- Property. The nonzero elements `I(s) a(ρ)` are linearly independent, so they are a basis. -/
theorem basis_independent
    (c : Finset (Fin (2 * k)) → Finset (Fin (4 * k) × Fin (4 * k)) → ZMod 2)
    (hc : ∀ s ρ, c s ρ ≠ 0 → (borderedDGA Z).ι s * chordElement Z ρ ≠ 0)
    (h : ∑ s, ∑ ρ, c s ρ • ((borderedDGA Z).ι s * chordElement Z ρ) = 0) : c = 0 := by
  classical
  funext s ρ
  by_contra hne
  obtain ⟨f, hf⟩ : ∃ f, ((borderedDGA Z).ι s * chordElement Z ρ).toStrands f ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hc s ρ hne (toStrands_injective (StrandsAlgebra.ext hall))
  change (idempotent Z s * _).toStrands f ≠ 0 at hf
  rw [idempotent_mul_apply, chordElement_apply] at hf
  split_ifs at hf with h1 h2 <;> try exact absurd rfl hf
  subst h1
  obtain ⟨h2, rfl⟩ := h2
  refine hne (Eq.trans ?_ (congrArg (fun a : MatchedAlgebra Z => a.toStrands f) h))
  simp only [toStrands_sum_coeff]
  rw [Finset.sum_eq_single (f.source.image Z.matching), Finset.sum_eq_single f.moving]
  · change _ = c _ _ * (idempotent Z _ * _).toStrands f
    simp [idempotent_mul_apply, chordElement_apply, h2]
  · intro ρ _ hρ
    change c _ ρ * (idempotent Z _ * _).toStrands f = 0
    simp [idempotent_mul_apply, chordElement_apply, Ne.symm hρ]
  · simp
  · intro s _ hs
    refine Finset.sum_eq_zero fun ρ _ => ?_
    change c s ρ * (idempotent Z s * _).toStrands f = 0
    simp [idempotent_mul_apply, Ne.symm hs]
  · simp

/-- Property. The ground ring is the horizontal part of the algebra: an element is supported on
horizontal diagrams exactly when it is a combination of the idempotents. -/
theorem ground_ring (a : MatchedAlgebra Z) :
    (∀ f, ¬ f.IsHorizontal → a.toStrands f = 0) ↔
      ∃ c : Finset (Fin (2 * k)) → ZMod 2, a = ∑ s, c s • (borderedDGA Z).ι s := by
  classical
  constructor
  · intro h
    refine ⟨fun s => a.coeffAt s ∅, toStrands_injective (StrandsAlgebra.ext fun f => ?_)⟩
    rw [toStrands_sum_coeff]
    change _ = ∑ s, a.coeffAt s ∅ * (idempotent Z s).toStrands f
    simp only [idempotent_coeff]
    by_cases hf : f.IsHorizontal
    · by_cases hs : Z.IsSection f
      · rw [Finset.sum_eq_single (f.source.image Z.matching)]
        · rw [← coeffAt_eq a hs, (moving_eq_empty f).2 hf]
          simp [hs, hf]
        · intro s _ hne
          simp [Ne.symm hne]
        · simp
      · simpa [hs] using of_not_not fun e => hs ((isMatched a).1 f e)
    · simp [hf, h f hf]
  · rintro ⟨c, rfl⟩ f hf
    rw [toStrands_sum_coeff]
    refine Finset.sum_eq_zero fun s _ => ?_
    change c s * (idempotent Z s).toStrands f = 0
    simp [idempotent_coeff, hf]

/-- The unit of the summand whose diagrams have `m` strands, which is `A(Z, k - m)`. -/
noncomputable def summand (Z : PointedMatchedCircle k) (m : ℕ) : MatchedAlgebra Z :=
  ∑ s ∈ univ.filter (fun s : Finset (Fin (2 * k)) => s.card = m), (borderedDGA Z).ι s

/-- The unit of a summand keeps, from the left, the diagrams with that number of strands. -/
theorem summand_mul_apply (m : ℕ) (a : MatchedAlgebra Z) (h : Strand (4 * k)) :
    (summand Z m * a).toStrands h = if h.source.card = m then a.toStrands h else 0 := by
  rw [summand, Finset.sum_mul, toStrands_sum_coeff]
  change ∑ s ∈ _, (idempotent Z s * a).toStrands h = _
  simp only [idempotent_mul_apply, Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hh : a.toStrands h = 0
  · simp [hh]
  · rw [Finset.card_image_iff.2 ((isMatched a).1 h hh).1]

/-- Property. Multiplying by `I(s)` on the right keeps the terms whose final pairs are those of
`s`. -/
theorem mul_idempotent_apply (a : MatchedAlgebra Z) (s : Finset (Fin (2 * k)))
    (h : Strand (4 * k)) :
    (a * (borderedDGA Z).ι s).toStrands h =
      if h.target.image Z.matching = s then a.toStrands h else 0 :=
  MatchedAlgebra.mul_idempotent_apply a s h

/-- Property. The algebra is the direct sum of the summands with a fixed number of strands: their
units are central and add up to one, and the differential preserves each. -/
theorem summands (Z : PointedMatchedCircle k) :
    (∀ (m : ℕ) (a : MatchedAlgebra Z), summand Z m * a = a * summand Z m) ∧
      ∑ m ∈ Finset.range (2 * k + 1), summand Z m = 1 ∧
      ∀ (m : ℕ) (a : MatchedAlgebra Z),
        (borderedDGA Z).d (summand Z m * a) = summand Z m * (borderedDGA Z).d a := by
  refine ⟨fun m a => toStrands_injective (StrandsAlgebra.ext fun h => ?_), ?_, fun m a => ?_⟩
  · rw [summand_mul_apply, summand, Finset.mul_sum, toStrands_sum_coeff]
    simp only [mul_idempotent_apply, Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ,
      true_and]
    by_cases hh : a.toStrands h = 0
    · simp [hh]
    · rw [Finset.card_image_iff.2 ((isMatched a).1 h hh).2, card_target]
  · exact (Finset.sum_fiberwise_of_maps_to
      (fun s _ => Finset.mem_range.2 (by have := Finset.card_le_univ s; simp at this; omega))
      (borderedDGA Z).ι).trans (borderedDGA Z).sum_ι
  · have h0 : (borderedDGA Z).d (summand Z m) = 0 := by
      rw [summand, map_sum]
      exact Finset.sum_eq_zero fun s _ => (borderedDGA Z).d_ι s
    rw [(borderedDGA Z).d_mul, h0, zero_mul, zero_add]

local instance (f : Strand (4 * 1)) : Decidable (torus.IsSection f) :=
  decidable_of_iff _ (isSection_iff torus f).symm

/-- Property. The ground ring has an idempotent for every set of pairs, and none vanishes. -/
theorem idempotents_ne_zero (Z : PointedMatchedCircle k) (s : Finset (Fin (2 * k))) :
    (borderedDGA Z).ι s ≠ 0 :=
  (borderedDGA Z).ι_ne_zero s

/-- Non-example. The ground ring is not that of a single number of strands: the empty set of pairs
occurs. -/
theorem all_summands :
    (borderedDGA torus).ι ({0} : Finset (Fin 2)) + (borderedDGA torus).ι ({1} : Finset (Fin 2)) ≠
      1 := by
  intro e
  have := congrArg (fun a : MatchedAlgebra torus =>
    MatchedAlgebraTest.coeff a.toStrands (idStrand ∅)) e
  change (idempotent torus ({0} : Finset (Fin 2))).toStrands _ +
    (idempotent torus ({1} : Finset (Fin 2))).toStrands _ =
      (chordElement torus ∅).toStrands _ at this
  rw [idempotent_coeff, idempotent_coeff, chordElement_apply] at this
  exact absurd this (by decide +kernel)

/-- The chord from the first point to the second goes from the first pair to the second. -/
theorem chord_idempotents :
    (borderedDGA torus).ι ({0} : Finset (Fin 2)) * chordElement torus {((0 : Fin 4), 1)} =
        chordElement torus {((0 : Fin 4), 1)} ∧
      (borderedDGA torus).ι ({1} : Finset (Fin 2)) * chordElement torus {((0 : Fin 4), 1)} = 0 := by
  constructor <;> apply toStrands_injective <;> ext f
  · change (idempotent torus _ * _).toStrands f = _
    rw [idempotent_mul_apply, chordElement_apply]
    revert f
    decide +kernel
  · change (idempotent torus _ * _).toStrands f = (0 : ZMod 2)
    rw [idempotent_mul_apply, chordElement_apply]
    revert f
    decide +kernel

open Classical in
/-- Property. The source's formula for the differential: that of the element of a completable set of
chords is the sum of the elements of its splittings and of its shuffles. -/
theorem differential_chords (Z : PointedMatchedCircle k)
    {ρ : Finset (Fin (4 * k) × Fin (4 * k))} (hρ : chordSum ρ ≠ 0) :
    (borderedDGA Z).d (chordElement Z ρ) =
      ∑ ρ' ∈ univ.filter (fun ρ' => IsSplitting ρ ρ' ∨ IsShuffle ρ ρ'), chordElement Z ρ' := by
  obtain ⟨f, hf⟩ : ∃ f : Strand (4 * k), f.moving = ρ := by
    by_contra h
    push Not at h
    exact hρ (StrandsAlgebra.ext fun f => if_neg (h f))
  exact FurtherNotions.ChordDifferential.differential_chordElement_eq_sum hf

/-- Value. One chord is cut at each point inside it. -/
theorem differential_chord (Z : PointedMatchedCircle k) (a c : Fin (4 * k)) (h : a < c) :
    (borderedDGA Z).d (chordElement Z {(a, c)}) =
      ∑ b ∈ univ.filter (fun b => a < b ∧ b < c), chordElement Z {(a, b), (b, c)} :=
  differential_one_chord (a, c) h

/-- Value. On the torus a chord that crosses a horizontal strand is cut there, and a horizontal
strand outside it is not crossed. -/
theorem differential_torus :
    (borderedDGA torus).d (chordElement torus {((0 : Fin 4), 2)}) =
        chordElement torus {((0 : Fin 4), 1), (1, 2)} ∧
      ((borderedDGA torus).d (chordElement torus {((0 : Fin 4), 2)})).toStrands =
        single (pair 0 1 1 2) ∧
      (borderedDGA torus).d (chordElement torus {((0 : Fin 4), 1)}) = 0 := by
  have h := differential_chord torus (0 : Fin 4) 2 (by decide)
  rw [show (univ.filter fun b : Fin (4 * 1) => (0 : Fin 4) < b ∧ b < (2 : Fin 4)) = {(1 : Fin 4)} by
    decide, Finset.sum_singleton] at h
  refine ⟨h, ?_, differential_short⟩
  rw [h]
  ext f
  rw [chordElement_apply]
  change _ = if f = pair 0 1 1 2 then (1 : ZMod 2) else 0
  revert f
  decide +kernel

/-- Value. The source's example: for the two long chords `x` and `y` of the torus, each with a
horizontal strand, `d(dx · y) = y · x ≠ 0`, so no integer grading makes both homogeneous. -/
theorem differential_product_torus :
    let D := borderedDGA torus
    let x := D.ι ({0, 1} : Finset (Fin 2)) * chordElement torus {((0 : Fin 4), 2)}
    let y := D.ι ({0, 1} : Finset (Fin 2)) * chordElement torus {((1 : Fin 4), 3)}
    D.d (D.d x * y) = y * x ∧ y * x ≠ 0 :=
  grading_example

/-- Value. The source's element of the algebra of a surface of genus two: the horizontal strand
stands at either point of its pair. -/
theorem expansion_genusTwo :
    ((borderedDGA genusTwo).ι ({0, 2} : Finset (Fin 4)) *
        chordElement genusTwo {((2 : Fin 8), 7)}).toStrands =
      single (longStrand 4) + single (longStrand 6) :=
  genusTwo_example

/-- Value. On the torus `A(Z, 1)` is spanned by the empty diagram and `A(Z, 0)` has eight basis
elements, as the torus algebra has. -/
theorem summands_torus :
    summand torus 0 = (borderedDGA torus).ι ∅ ∧
      summand torus 1 = (borderedDGA torus).ι ({0} : Finset (Fin 2)) +
        (borderedDGA torus).ι ({1} : Finset (Fin 2)) ∧
      ((univ.filter fun f : Strand (4 * 1) => torus.IsSection f ∧ f.source.card = 1).image
        fun f => (f.source.image torus.matching, f.moving)).card = 8 := by
  refine ⟨?_, ?_, by decide +kernel⟩ <;> rw [summand]
  · rw [show (univ.filter fun s : Finset (Fin (2 * 1)) => s.card = 0) = {∅} by decide,
      Finset.sum_singleton]
  · rw [show (univ.filter fun s : Finset (Fin (2 * 1)) => s.card = 1) =
        {({0} : Finset (Fin 2)), ({1} : Finset (Fin 2))} by decide]
    exact Finset.sum_pair (by decide)

end BorderedFloer.BorderedAlgebraTest

namespace Supplements.BorderedAlgebraTest

open BorderedFloer Strand MatchedAlgebra Finset
open BorderedFloer.BorderedAlgebraTest (summand summand_mul_apply)
open BorderedFloer.TorusPart BorderedGrading
open BorderedFloer.AnalyticDiagramTest (torusCircle)

variable {k : ℕ}

/-- Value. For a pointed matched circle of the torus the summand with one strand is the torus
algebra, with its idempotents and its Reeb elements, and its differential vanishes. -/
theorem exists_torusAlgebra (Z : PointedMatchedCircle 1)
    (hZ : Z.matching = ![(1 : Fin 2), 0, 1, 0]) :
    ∃ f : MatchedAlgebra Z →ₐ[ZMod 2] TorusAlgebra, Function.Surjective f ∧
      (∀ a, f a = 0 ↔ summand Z 1 * a = 0) ∧ (∀ a, f ((borderedDGA Z).d a) = 0) ∧
      f ((borderedDGA Z).ι {(1 : Fin 2)}) = TorusAlgebra.ι 0 ∧
      f ((borderedDGA Z).ι {(0 : Fin 2)}) = TorusAlgebra.ι 1 ∧
      f (chordElement Z {((0 : Fin 4), 1)}) = TorusAlgebra.ρ {1} ∧
      f (chordElement Z {((1 : Fin 4), 2)}) = TorusAlgebra.ρ {2} ∧
      f (chordElement Z {((2 : Fin 4), 3)}) = TorusAlgebra.ρ {3} := by
  obtain rfl : Z = torusCircle.reverse := by
    refine PointedMatchedCircle.ext (hZ.trans (funext fun i => ?_))
    fin_cases i <;> rfl
  let D := borderedDGA torusCircle.reverse
  have hρ : ∀ c : Fin 4 × Fin 4, c.1 < c.2 →
      algebraPart (chordElement torusCircle.reverse {(c.2.rev, c.1.rev)}) =
        TorusAlgebra.ρ (chordLabels c) := fun c hc => algebraPart_chordElement hc
  have h0 : algebraPart (D.ι ({1} : Finset (Fin 2))) = TorusAlgebra.ι 0 :=
    (algebraPart_idempotent {1}).trans (if_pos rfl)
  have h1 : algebraPart (D.ι ({0} : Finset (Fin 2))) = TorusAlgebra.ι 1 :=
    (algebraPart_idempotent {0}).trans ((if_neg (by decide)).trans (if_pos rfl))
  refine ⟨algebraPart, fun x => ?_, fun a => ?_, algebraPart_differential, h0, h1,
    hρ (2, 3) (by decide), hρ (1, 2) (by decide), hρ (0, 1) (by decide)⟩
  · have key : ∀ x₀ x₁ y₁ y₂ y₃ y₁₂ y₂₃ y₁₂₃ : ZMod 2,
        TorusAlgebra.ofCoeffs x₀ x₁ y₁ y₂ y₃ y₁₂ y₂₃ y₁₂₃ =
          x₀ • TorusAlgebra.ι 0 + x₁ • TorusAlgebra.ι 1 +
            (y₁ • TorusAlgebra.ρ (chordLabels (2, 3)) + y₂ • TorusAlgebra.ρ (chordLabels (1, 2)) +
              y₃ • TorusAlgebra.ρ (chordLabels (0, 1)) + y₁₂ • TorusAlgebra.ρ (chordLabels (1, 3)) +
                y₂₃ • TorusAlgebra.ρ (chordLabels (0, 2)) +
                  y₁₂₃ • TorusAlgebra.ρ (chordLabels (0, 3))) := by
      decide +kernel
    rw [← TorusAlgebra.ofCoeffs_coeff x, key, ← h0, ← h1, ← hρ (2, 3) (by decide),
      ← hρ (1, 2) (by decide), ← hρ (0, 1) (by decide), ← hρ (1, 3) (by decide),
      ← hρ (0, 2) (by decide), ← hρ (0, 3) (by decide)]
    simp only [← map_smul, ← map_add]
    exact ⟨_, rfl⟩
  · refine ⟨fun h => toStrands_injective (StrandsAlgebra.ext fun f => ?_),
      fun h => Subtype.ext (Matrix.ext fun i j => ?_)⟩
    · rw [summand_mul_apply]
      refine ite_eq_right_iff.2 fun hf => ?_
      obtain ⟨i, hi⟩ := card_eq_one.1 hf
      obtain ⟨j, hj⟩ := mem_source.1 (hi ▸ mem_singleton_self i)
      have e : f = oneStrand i j := Strand.ext fun m => by
        rw [oneStrand_apply]
        split_ifs with hm
        · rw [hm.1, hj]
        · rcases hm' : f.1 m with _ | l
          · rfl
          · exact absurd ⟨mem_singleton.1 (hi ▸ mem_source.2 ⟨l, hm'⟩), f.le hj⟩ hm
      have := congrFun (congrFun (congrArg Subtype.val h) i) j
      exact e ▸ (if_pos (f.le hj)).symm.trans this
    · refine ite_eq_right_iff.2 fun hij => ?_
      have := congrArg (fun b : MatchedAlgebra torusCircle.reverse =>
        b.toStrands (oneStrand i j)) h
      rwa [summand_mul_apply, if_pos (by
        rw [source_oneStrand hij, card_singleton])] at this

/-- Property. The algebra is graded by a group: it is the direct sum of its homogeneous parts,
products multiply degrees, the differential divides them by a central element of infinite order,
and the elements `I(s) a(ρ)` are homogeneous.  The proof takes the group of pairs of a half-integer
and a relative homology class. -/
theorem noncommutative_grading (Z : PointedMatchedCircle k) :
    ∃ (G : Type) (_ : Group G) (lam : G) (A : G → Submodule (ZMod 2) (MatchedAlgebra Z)),
      (∀ g, lam * g = g * lam) ∧ (∀ n : ℕ, lam ^ n = 1 → n = 0) ∧ iSupIndep A ∧ iSup A = ⊤ ∧
      (∀ g h, ∀ a ∈ A g, ∀ b ∈ A h, a * b ∈ A (g * h)) ∧
      (∀ g, ∀ a ∈ A g, (borderedDGA Z).d a ∈ A (lam⁻¹ * g)) ∧
      ∀ s ρ, ∃ g, (borderedDGA Z).ι s * chordElement Z ρ ∈ A g := by
  refine ⟨GradingGroup (4 * k), inferInstance, .lambda, fun g => homogeneousPart Z (.ofMul g),
    GradingGroup.lambda_mul, fun n hn => ?_, (isInternal_homogeneousPart Z).submodule_iSupIndep,
    (isInternal_homogeneousPart Z).submodule_iSup_eq_top,
    fun g h a ha b hb => SetLike.mul_mem_graded ha hb,
    fun g a ha => differential_mem_homogeneousPart ha, fun s ρ => ⟨chordDegree ρ, ?_⟩⟩
  · have key : ∀ m : ℕ, (GradingGroup.lambda : GradingGroup (4 * k)) ^ m = ⟨2 * m, 0⟩ := fun m => by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', ih, GradingGroup.mul_def]
        simp only [GradingGroup.lambda, GradingGroup.twiceLinking_zero_left, add_zero]
        push_cast
        congr 1
        ring
    have h : 2 * (n : ℤ) = 0 := congrArg GradingGroup.maslov ((key n).symm.trans hn)
    omega
  · have h := SetLike.mul_mem_graded (idempotent_mem_homogeneousPart Z s)
      (chordElement_mem_homogeneousPart Z ρ)
    rwa [zero_add] at h

/-- Value. On the torus the degrees of the two long chords `x` and `y` do not commute: they obey
the relation that `d(dx · y) = y · x` asks for. -/
theorem grading_torus :
    let x := chordDegree {((0 : Fin 4), (2 : Fin 4))}
    let y := chordDegree {((1 : Fin 4), (3 : Fin 4))}
    GradingGroup.lambda⁻¹ * (GradingGroup.lambda⁻¹ * x * y) = y * x ∧ x * y ≠ y * x := by
  decide

/-- Property. No integer grading: if the algebra of a surface of positive genus is graded by the
integers and the differential lowers degrees by one, some element `I(s) a(ρ)`, with `s` of two
pairs, is not homogeneous.  For genus two it lies in `A(Z, 0)`. -/
theorem no_integer_grading (hk : 0 < k) (Z : PointedMatchedCircle k)
    (A : ℤ → Submodule (ZMod 2) (MatchedAlgebra Z)) [GradedAlgebra A]
    (hA : ∀ n, ∀ a ∈ A n, (borderedDGA Z).d a ∈ A (n - 1)) :
    ∃ s ρ, s.card = 2 ∧ ∀ n, (borderedDGA Z).ι s * chordElement Z ρ ∉ A n := by
  obtain ⟨e, h02, h13, hne⟩ := StrandsEmbedding.exists_interleaved hk Z
  by_contra! h
  have hs : ({Z.matching (e 0), Z.matching (e 1)} : Finset (Fin (2 * k))).card = 2 :=
    card_pair hne.symm
  obtain ⟨i, hx⟩ := h _ {(e 0, e 2)} hs
  obtain ⟨j, hy⟩ := h _ {(e 1, e 3)} hs
  obtain ⟨h1, h2⟩ := StrandsEmbedding.differential_product e h02 h13 hne
  have h3 := hA _ _ (SetLike.mul_mem_graded (hA _ _ hx) hy)
  have h4 := DirectSum.degree_eq_of_mem_mem A (SetLike.mul_mem_graded hy hx)
    (show _ ∈ A (i - 1 + j - 1) from h1 ▸ h3) h2
  omega

end Supplements.BorderedAlgebraTest
