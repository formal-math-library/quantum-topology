/-
Homotopy invariance of the decategorification of complexes of finite type.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Decategorification.GradedRank
import Canon.Lemmas.BarNatan.JonesWenzl.Decategorification.LocallyFiniteTrace
import Canon.Lemmas.BarNatan.JonesWenzl.Decategorification.LaurentGram
import Mathlib.RingTheory.HahnSeries.Summable

/-!
# Decategorification is invariant under homotopy

A complex over formal direct sums of shifted smoothings is given a Laurent series for each
crossingless pairing: the alternating sum of `q ^ (σ shift) (q + q⁻¹) ^ loops` over the summands
with that pairing, for a sign `σ` that says whether the series is read in `q` or in `q⁻¹`.
When the complex has finite type these sums converge, the series are
invariant under homotopy equivalence, and they vanish when the complex is contractible: paired
with each pairing by closing, they give the graded Euler characteristics of the closed complexes,
and this pairing is nondegenerate.

## Main definitions and results

* `BarNatan.CrossinglessPairing`, `BarNatan.Smoothing.arcPairing`: pairings of boundary points.
* `BarNatan.ShiftedDotted.classSeries`: the series of a complex at a pairing.
* `BarNatan.ShiftedDotted.classSeries_eq_of_homotopyEquiv`,
  `BarNatan.ShiftedDotted.classSeries_eq_zero`: invariance and vanishing.
-/

open CategoryTheory HahnSeries

namespace BarNatan

variable {k : ℕ}

/-- A crossingless pairing of `k` points on a circle. -/
abbrev CrossinglessPairing (k : ℕ) : Type :=
  {p : Fin k → Fin k // (∀ i, p (p i) = i) ∧ (∀ i, p i ≠ i) ∧ IsCrossingless p}

/-- The pairing of the boundary points of a smoothing by its arcs. -/
def Smoothing.arcPairing (O : Smoothing k) : CrossinglessPairing k :=
  ⟨O.pair, O.pair_pair, O.pair_ne, O.noncrossing⟩

/-- The smoothing without loops that has a given pairing. -/
def CrossinglessPairing.smoothing (p : CrossinglessPairing k) : Smoothing k where
  pair := p.1
  pair_pair := p.2.1
  pair_ne := p.2.2.1
  noncrossing := p.2.2.2
  Loop := Fin 0

/-- The circles of a closure depend on the pairing of the closed smoothing only. -/
theorem Smoothing.closingCircles_congr (Q : Smoothing k) {O O' : Smoothing k}
    (h : O.pair = O'.pair) : Q.closingCircles O = Q.closingCircles O' := by
  have key : ∀ {Z : Type} [Fintype Z] [DecidableEq Z] (a a' b : Z → Z)
      (ha : Function.Involutive a) (ha' : Function.Involutive a') (hb : Function.Involutive b),
      a = a' → Fintype.card (ClosedCurve ha hb) = Fintype.card (ClosedCurve ha' hb) := by
    intro Z _ _ a a' b ha ha' hb e
    subst e
    rfl
  refine key _ _ _ (ArcDiagram.substArc_involutive Q.closing fun _ : Fin 1 => O.toArcDiagram)
    (ArcDiagram.substArc_involutive Q.closing fun _ : Fin 1 => O'.toArcDiagram) _ ?_
  funext z
  rcases z with x | ⟨i, (p | y)⟩
  · rfl
  · show Sum.inr (⟨i, Sum.inl (O.pair p)⟩ : Σ _ : Fin 1, _) = Sum.inr ⟨i, Sum.inl (O'.pair p)⟩
    rw [h]
  · exact y.1.elim0

namespace ShiftedDotted

variable {R : Type} [CommRing R] {c : ComplexShape ℤ} (σ : ℤˣ)

/-- The smoothing underlying a shifted smoothing. -/
noncomputable abbrev underlying (X : ShiftedDotted R k) : Smoothing k :=
  Cob3Dotl.smoothing R X.obj.obj

/-- The loop value `q + q⁻¹` among Laurent series. -/
noncomputable abbrev loopSeries (R : Type) [CommRing R] : LaurentSeries R :=
  single (1 : ℤ) 1 + single (-1) 1

/-- The least exponent that can occur in the class of a shifted smoothing, read in `q ^ σ`. -/
noncomputable abbrev leastExponent (X : ShiftedDotted R k) : ℤ :=
  (σ : ℤ) * X.obj.shift - Fintype.card (underlying X).Loop

/-- A complex has finite type when below each bound only finitely many summands have their least
exponent. -/
abbrev HasFiniteType (K : HomologicalComplex (Mat_ (ShiftedDotted R k)) c) : Prop :=
  ∀ N : ℤ, {s : Σ r, (K.X r).ι | leastExponent σ ((K.X s.1).X s.2) < N}.Finite

/-- The contribution of a summand to the series at the pairing `p`. -/
noncomputable def classTerm (K : HomologicalComplex (Mat_ (ShiftedDotted R k)) c)
    (p : CrossinglessPairing k) (s : Σ r, (K.X r).ι) : LaurentSeries R :=
  if (underlying ((K.X s.1).X s.2)).arcPairing = p then
    single ((σ : ℤ) * ((K.X s.1).X s.2).obj.shift) ((s.1.negOnePow : ℤ) : R) *
      loopSeries R ^ Fintype.card (underlying ((K.X s.1).X s.2)).Loop
  else 0

/-- Below `-l` the power `l` of the loop value has no coefficient. -/
theorem coeff_loopSeries_pow_eq_zero {l : ℕ} {e : ℤ} (h : e < -(l : ℤ)) :
    (loopSeries R ^ l).coeff e = 0 := by
  have h1 := coeff_loop_pow R (Fin l) e
  rw [Fintype.card_fin] at h1
  rw [h1, Finset.filter_eq_empty_iff.2, Finset.card_empty, Nat.cast_zero]
  intro T _
  have := Finset.card_le_univ T
  rw [Fintype.card_fin] at this
  omega

/-- The coefficient of a monomial times a series. -/
theorem coeff_single_mul' (a e : ℤ) (r : R) (x : LaurentSeries R) :
    (single a r * x).coeff e = r * x.coeff (e - a) := by
  conv_lhs => rw [← sub_add_cancel e a]
  exact coeff_single_mul_add

/-- A contribution has no exponent below the least one. -/
theorem coeff_classTerm_eq_zero (K : HomologicalComplex (Mat_ (ShiftedDotted R k)) c)
    (p : CrossinglessPairing k) (s : Σ r, (K.X r).ι) {e : ℤ}
    (h : e < leastExponent σ ((K.X s.1).X s.2)) : (classTerm σ K p s).coeff e = 0 := by
  unfold classTerm
  split_ifs
  · rw [coeff_single_mul',
      coeff_loopSeries_pow_eq_zero (by unfold leastExponent at h; omega), mul_zero]
  · rfl

variable {σ} {K L : HomologicalComplex (Mat_ (ShiftedDotted R k)) c}

/-- The contributions of the summands of a complex of finite type can be summed. -/
noncomputable def classFamily (hK : HasFiniteType σ K) (p : CrossinglessPairing k) :
    HahnSeries.SummableFamily ℤ R (Σ r, (K.X r).ι) where
  toFun := classTerm σ K p
  isPWO_iUnion_support' := by
    refine (BddBelow.isWF ?_).isPWO
    obtain ⟨B, hB⟩ := ((hK 0).image fun s : Σ r, (K.X r).ι =>
      leastExponent σ ((K.X s.1).X s.2)).bddBelow
    refine ⟨min B 0, fun e he => ?_⟩
    obtain ⟨s, hs⟩ := Set.mem_iUnion.1 he
    have hle : leastExponent σ ((K.X s.1).X s.2) ≤ e := by
      by_contra h
      exact hs (coeff_classTerm_eq_zero σ K p s (not_le.1 h))
    by_cases h : leastExponent σ ((K.X s.1).X s.2) < 0
    · exact le_trans (min_le_left _ _) ((hB ⟨s, h, rfl⟩).trans hle)
    · exact le_trans (min_le_right _ _) ((not_lt.1 h).trans hle)
  finite_co_support' g := (hK (g + 1)).subset fun s hs => by
    by_contra h
    exact hs (coeff_classTerm_eq_zero σ K p s (by
      simp only [Set.mem_ofPred_eq, not_lt] at h
      omega))

/-- The series of a complex of finite type at a pairing. -/
noncomputable def classSeries (hK : HasFiniteType σ K) (p : CrossinglessPairing k) :
    LaurentSeries R :=
  (classFamily hK p).hsum

/-- The trace of a formal direct sum in one degree of the closure by a pairing. -/
noncomputable def degreeTrace (q : CrossinglessPairing k) (e : ℤ)
    (M : Mat_ (ShiftedDotted R k)) : (M ⟶ M) →+ R :=
  matTraceHom (fun X => closingTrace R q.smoothing e X) M

/-- The degree trace is a trace. -/
theorem degreeTrace_comm (q : CrossinglessPairing k) (e : ℤ) {M N : Mat_ (ShiftedDotted R k)}
    (f : M ⟶ N) (g : N ⟶ M) :
    degreeTrace q e M (f ≫ g) = degreeTrace q e N (g ≫ f) :=
  matTraceHom_comm _ (fun f g => closingTrace_comm R q.smoothing e f g) f g

/-- The summands of least exponent above `e + k` are invisible to the trace in degree `σ e`. -/
theorem closingTrace_eq_zero_of_lt (q : CrossinglessPairing k) {e : ℤ} (X : ShiftedDotted R k)
    (h : e + k < leastExponent σ X) : closingTrace R q.smoothing ((σ : ℤ) * e) X = 0 := by
  refine closingTrace_eq_zero R q.smoothing (underlying X) (j := (σ : ℤ) * e) (m := X.obj.shift) ?_
  have : Fintype.card q.smoothing.Loop = 0 := Fintype.card_fin 0
  unfold leastExponent at h
  rcases Int.units_eq_one_or σ with rfl | rfl <;>
    simp only [Units.val_one, Units.val_neg, one_mul, neg_mul] at h ⊢
  · left; omega
  · right; omega

/-- A complex of finite type is trace finite in every degree of every closure. -/
theorem HasFiniteType.isTraceFinite (hK : HasFiniteType σ K) (q : CrossinglessPairing k) (e : ℤ) :
    IsTraceFinite (degreeTrace q ((σ : ℤ) * e)) K := by
  refine ((hK (e + k + 1)).image Sigma.fst).subset fun r hr => ?_
  by_contra hcon
  refine hr (AddMonoidHom.ext fun f => Finset.sum_eq_zero fun i _ => ?_)
  have h1 : e + k < leastExponent σ ((K.X r).X i) := by
    by_contra h
    exact hcon ⟨⟨r, i⟩, by simp only [Set.mem_ofPred_eq]; omega, rfl⟩
  exact DFunLike.congr_fun (closingTrace_eq_zero_of_lt q _ h1) _

/-- The powers of the loop value are symmetric. -/
theorem coeff_loopSeries_pow_neg (l : ℕ) (e : ℤ) :
    (loopSeries R ^ l).coeff (-e) = (loopSeries R ^ l).coeff e := by
  have h := coeff_loop_pow R (Fin l)
  simp only [Fintype.card_fin] at h
  rw [h, h]
  congr 1
  refine Finset.card_bijective compl compl_involutive.bijective fun T => ?_
  have hT := Finset.card_le_univ T
  rw [Fintype.card_fin] at hT
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_compl, Fintype.card_fin]
  omega

/-- Paired with a pairing, the series give the graded Euler characteristic of the closure. -/
theorem coeff_sum_classSeries [Nontrivial R] (hK : HasFiniteType σ K) (q : CrossinglessPairing k)
    (e : ℤ) :
    (∑ p, classSeries hK p *
        loopSeries R ^ q.smoothing.closingCircles p.smoothing).coeff e =
      ∑ᶠ r : ℤ, r.negOnePow • degreeTrace q ((σ : ℤ) * e) (K.X r) (𝟙 (K.X r)) := by
  classical
  set S : Finset (Σ r, (K.X r).ι) := (hK (e + k + 1)).toFinset with hS
  have hmem : ∀ s : Σ r, (K.X r).ι, s ∉ S → e + k < leastExponent σ ((K.X s.1).X s.2) := by
    intro s hs
    rw [hS, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hs
    omega
  -- the left side is a sum over the finitely many summands of `S`
  have hl : ∀ p, (classSeries hK p * loopSeries R ^ q.smoothing.closingCircles p.smoothing).coeff e
      = ∑ s ∈ S, (loopSeries R ^ q.smoothing.closingCircles p.smoothing * classTerm σ K p s).coeff
        e := by
    intro p
    rw [mul_comm, classSeries, ← SummableFamily.hsum_smul,
      SummableFamily.coeff_hsum_eq_sum_of_subset (t := S)]
    · exact Finset.sum_congr rfl fun s _ => rfl
    · intro s hs
      by_contra hsS
      refine hs ?_
      change (loopSeries R ^ _ * classTerm σ K p s).coeff e = 0
      unfold classTerm
      split_ifs with hp
      · have h1 := hmem s hsS
        have h2 := q.smoothing.two_mul_closingCircles_le p.smoothing
        rw [mul_left_comm, ← pow_add, coeff_single_mul',
          coeff_loopSeries_pow_eq_zero (by unfold leastExponent at h1; omega), mul_zero]
      · rw [mul_zero]
        rfl
  rw [HahnSeries.coeff_sum, Finset.sum_congr rfl fun p _ => hl p, Finset.sum_comm]
  -- each summand contributes its trace
  have hs : ∀ s : Σ r, (K.X r).ι,
      ∑ p, (loopSeries R ^ q.smoothing.closingCircles p.smoothing * classTerm σ K p s).coeff e =
        s.1.negOnePow • closingTrace R q.smoothing ((σ : ℤ) * e) ((K.X s.1).X s.2) (𝟙 _) := by
    intro s
    rw [Finset.sum_eq_single (underlying ((K.X s.1).X s.2)).arcPairing]
    · have h1 := closingTrace_id R q.smoothing (underlying ((K.X s.1).X s.2)) ((σ : ℤ) * e)
        ((K.X s.1).X s.2).obj.shift
      rw [q.smoothing.closingCircles_congr
        (O := (underlying ((K.X s.1).X s.2)).arcPairing.smoothing)
        (O' := underlying ((K.X s.1).X s.2)) rfl]
      unfold classTerm
      rw [if_pos rfl, mul_left_comm, ← pow_add, coeff_single_mul']
      rw [show Fintype.card q.smoothing.Loop = 0 from Fintype.card_fin 0, zero_add] at h1
      rw [Units.smul_def, zsmul_eq_mul]
      refine congrArg _ (Eq.trans ?_ h1.symm)
      rw [add_comm (q.smoothing.closingCircles _)]
      rcases Int.units_eq_one_or σ with rfl | rfl
      · simp only [Units.val_one, one_mul]
      · simp only [Units.val_neg, Units.val_one, neg_one_mul]
        rw [← coeff_loopSeries_pow_neg]
        congr 1
        ring
    · intro p _ hp
      unfold classTerm
      rw [if_neg (Ne.symm hp), mul_zero]
      rfl
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl fun s _ => hs s]
  -- the right side is the same sum
  have hr : ∀ r : ℤ, degreeTrace q ((σ : ℤ) * e) (K.X r) (𝟙 (K.X r)) =
      ∑ i, closingTrace R q.smoothing ((σ : ℤ) * e) ((K.X r).X i) (𝟙 _) := fun r =>
    Finset.sum_congr rfl fun i _ => by rw [Mat_.id_apply_self]
  rw [finsum_eq_sum_of_support_subset _ (s := S.image Sigma.fst)]
  · simp_rw [hr, Finset.smul_sum]
    rw [Finset.sum_sigma']
    refine Finset.sum_subset (fun s hs => Finset.mem_sigma.2
      ⟨Finset.mem_image_of_mem _ hs, Finset.mem_univ _⟩) fun s _ hs => ?_
    rw [DFunLike.congr_fun (closingTrace_eq_zero_of_lt q _ (hmem s hs)) _]
    simp
  · intro r hr'
    by_contra h
    refine hr' ?_
    simp only
    rw [hr, Finset.sum_eq_zero, smul_zero]
    intro i _
    exact DFunLike.congr_fun (closingTrace_eq_zero_of_lt q _ (hmem ⟨r, i⟩ fun hm =>
      h (Finset.mem_coe.2 (Finset.mem_image.2 ⟨_, hm, rfl⟩)))) _

/-- The loop-counting matrix of the pairings is nondegenerate. -/
theorem eq_zero_of_closing_pairing (x : CrossinglessPairing k → LaurentSeries R)
    (h : ∀ q : CrossinglessPairing k,
      ∑ p, x p * loopSeries R ^ q.smoothing.closingCircles p.smoothing = 0) : x = 0 := by
  have hdiag : ∀ p : CrossinglessPairing k,
      p.smoothing.closingCircles p.smoothing = k / 2 := fun p => by
    have := p.smoothing.two_mul_closingCircles_of_pair_eq p.smoothing rfl
    omega
  have hlt : ∀ p q : CrossinglessPairing k, p ≠ q →
      q.smoothing.closingCircles p.smoothing < k / 2 := fun p q hpq => by
    have := q.smoothing.two_mul_closingCircles_lt p.smoothing fun e => hpq (Subtype.ext e)
    obtain ⟨m, hm⟩ : Even k := Fintype.card_fin k ▸ even_card_of_involutive _ p.2.1 p.2.2.1
    omega
  have key : ∀ n : CrossinglessPairing k → CrossinglessPairing k → ℕ,
      (∀ q, ∑ p, x p * loopSeries R ^ n p q = 0) → (∀ p, n p p = k / 2) →
      (∀ p q, p ≠ q → n p q < k / 2) → x = 0 := fun n h hd hl =>
    LaurentSeries.eq_zero_of_forall_sum_mul_loop_pow_eq_zero hd hl x h
  exact key _ h hdiag hlt

/-- Homotopy equivalent complexes of finite type have the same series at every pairing. -/
theorem classSeries_eq_of_homotopyEquiv [Nontrivial R]
    (hc : c = ComplexShape.up ℤ ∨ c = ComplexShape.down ℤ)
    (hK : HasFiniteType σ K) (hL : HasFiniteType σ L) (e : HomotopyEquiv K L) :
    classSeries hK = classSeries hL := by
  refine sub_eq_zero.1 (eq_zero_of_closing_pairing _ fun q => ?_)
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
  ext d
  rw [coeff_sum_classSeries hK, coeff_sum_classSeries hL,
    (hK.isTraceFinite q d).eulerChar_eq_of_homotopyEquiv (hL.isTraceFinite q d) hc
      (fun f g => degreeTrace_comm q ((σ : ℤ) * d) f g) e]

/-- A contractible complex of finite type has series zero at every pairing. -/
theorem classSeries_eq_zero [Nontrivial R]
    (hc : c = ComplexShape.up ℤ ∨ c = ComplexShape.down ℤ) (hK : HasFiniteType σ K)
    (h : Homotopy (𝟙 K) 0) : classSeries hK = 0 := by
  refine eq_zero_of_closing_pairing _ fun q => ?_
  ext d
  rw [coeff_sum_classSeries hK,
    (hK.isTraceFinite q d).eulerChar_eq_zero hc (fun f g => degreeTrace_comm q ((σ : ℤ) * d) f g) h]
  rfl

end ShiftedDotted

end BarNatan
