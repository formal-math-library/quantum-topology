import Canon.Bridge.Proofs.ChordDiagram.Unframed
import Canon.Bridge.Proofs.ChordDiagram.Series
import Canon.Bridge.Proofs.Knot.BridgeNumber
import Canon.Kontsevich.Normalized
import Canon.Lemmas.Kontsevich.HumpUnique
import Canon.Lemmas.Kontsevich.Integrand
import Canon.Lemmas.Kontsevich.MirrorImage
import Canon.Lemmas.Kontsevich.Link.BridgeMorse
import Canon.Lemmas.Kontsevich.Invariance.SmallFacts
import Canon.Other.Proofs.FiniteType.Kontsevich.Integral
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Deformation.HeightChange
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.HumpMorse
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.InsertionSplit

/-!
# The preliminary Kontsevich integral in the two parts of the library

For a Morse link the integral of the link of period one, read in this library, is the Kontsevich
integral of the link of period `2π`; the integral of the hump of the other part of the library is that of the
hump of this one.

## Main results

* `Knot.Link.numCriticalPoints_toPeriodOne`
* `Kontsevich.ofUnframedTerms_eq_integral`
* `Kontsevich.ofUnframedTerms_eq_integral_hump`
-/

noncomputable section

open scoped Manifold ContDiff
open Real Set MeasureTheory
open ChordDiagram
open Canon.FiniteType (Skeleton ChordWord)

namespace Knot.Link

variable {n : ℕ}

/-- The derivative of the height after the change to period one. -/
theorem deriv_height_toPeriodOne (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
    (s : ℝ) :
    deriv (Canon.Kontsevich.height ∘ L.toPeriodOne.curve i) s =
      2 * π * deriv (L.height i) (2 * π * s) := by
  rw [height_comp_toPeriodOne, deriv_curve_comp_const_mul, smul_eq_mul]

/-- The change to period one does not change the number of critical points of a component. -/
theorem numCriticalPoints_toPeriodOne (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) :
    L.toPeriodOne.numCriticalPoints i = Kontsevich.numCritical L i := by
  have hc : (0 : ℝ) < 2 * π := by positivity
  have h : {s : ℝ | (0 ≤ s ∧ s < 2 * π) ∧ deriv (L.height i) s = 0} =
      (fun s => 2 * π * s) '' {s ∈ Ico (0 : ℝ) 1 |
        deriv (Canon.Kontsevich.height ∘ L.toPeriodOne.curve i) s = 0} := by
    ext t
    constructor
    · rintro ⟨⟨h0, h1⟩, h2⟩
      refine ⟨t / (2 * π), ⟨⟨div_nonneg h0 hc.le, by rw [div_lt_one hc]; exact h1⟩, ?_⟩,
        mul_div_cancel₀ t hc.ne'⟩
      rw [deriv_height_toPeriodOne, mul_div_cancel₀ t hc.ne', h2, mul_zero]
    · rintro ⟨s, ⟨⟨h0, h1⟩, h2⟩, rfl⟩
      rw [deriv_height_toPeriodOne, mul_eq_zero] at h2
      exact ⟨⟨by positivity, by nlinarith⟩, h2.resolve_left hc.ne'⟩
  rw [Kontsevich.numCritical, h, Set.ncard_image_of_injective _ (mul_right_injective₀ hc.ne')]
  rfl

end Knot.Link

namespace Kontsevich

variable {k m : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k)

/-- The curves of period one of a link of period `2π`. -/
def periodOneCurve (i : Fin k) (s : ℝ) : EuclideanSpace ℝ (Fin 3) := L i (2 * π * s)

/-- The parameter of period `2π` of a point given by its parameter of period one. -/
def scalePoint (a : Fin k × ℝ) : Fin k × ℝ := (a.1, 2 * π * a.2)

/-- A choice of chords, in the parameters of period `2π`. -/
def scalePairing (P : Fin m → (Fin k × ℝ) × (Fin k × ℝ)) :
    Fin m → (Fin k × ℝ) × (Fin k × ℝ) :=
  fun j => (scalePoint (P j).1, scalePoint (P j).2)

theorem scalePairing_injective :
    Function.Injective (scalePairing (k := k) (m := m)) := by
  intro P Q h
  funext j
  have hj := congrFun h j
  have hc : (2 * π : ℝ) ≠ 0 := by positivity
  simp only [scalePairing, scalePoint, Prod.mk.injEq] at hj
  exact Prod.ext (Prod.ext hj.1.1 (mul_left_cancel₀ hc hj.1.2))
    (Prod.ext hj.2.1 (mul_left_cancel₀ hc hj.2.2))

/-- The height of a point read in either parameter. -/
theorem heightAt_toPeriodOne (a : Fin k × ℝ) :
    Canon.Kontsevich.heightAt (periodOneCurve L) a = L.height (scalePoint a).1 (scalePoint a).2 :=
  rfl

/-- The speeds of the height in the two parameters. -/
theorem heightSpeed_toPeriodOne (a : Fin k × ℝ) :
    Canon.Kontsevich.heightSpeed (periodOneCurve L) a =
      2 * π * deriv (L.height (scalePoint a).1) (scalePoint a).2 :=
  L.deriv_height_toPeriodOne a.1 a.2

/-- The sign of a point read in either parameter. -/
theorem downSign_toPeriodOne (a : Fin k × ℝ) :
    Canon.Kontsevich.downSign (periodOneCurve L) a = integral.sign L (scalePoint a) := by
  have h : (Canon.Kontsevich.heightSpeed (periodOneCurve L) a < 0) ↔
      deriv (L.height (scalePoint a).1) (scalePoint a).2 < 0 := by
    rw [heightSpeed_toPeriodOne]
    exact ⟨fun h => neg_of_mul_neg_right h (by positivity),
      fun h => mul_neg_of_pos_of_neg (by positivity) h⟩
  simp only [Canon.Kontsevich.downSign, integral.sign, h]

/-- The rate of a chord read in either parameter. -/
theorem chordRate_toPeriodOne (c : (Fin k × ℝ) × (Fin k × ℝ)) :
    Canon.Kontsevich.chordRate (periodOneCurve L) c =
      integral.chordForm L (scalePoint c.1, scalePoint c.2) := by
  have hb : ∀ a : Fin k × ℝ, Canon.Kontsevich.branchDeriv (periodOneCurve L) a =
      integral.slope L (scalePoint a) := by
    intro a
    have h : deriv (Canon.Kontsevich.horizontal ∘ (periodOneCurve L) a.1) a.2 =
        (2 * π : ℝ) • deriv (integral.planar L a.1) (2 * π * a.2) :=
      Knot.Link.deriv_curve_comp_const_mul (integral.planar L a.1) _ _
    show deriv (Canon.Kontsevich.horizontal ∘ (periodOneCurve L) a.1) a.2 /
        (Canon.Kontsevich.heightSpeed (periodOneCurve L) a : ℂ) = _
    rw [integral.slope, heightSpeed_toPeriodOne]
    erw [h]
    rw [Complex.real_smul]
    push_cast
    exact mul_div_mul_left _ _ (by simp [pi_ne_zero])
  show (Canon.Kontsevich.branchDeriv (periodOneCurve L) c.1 -
      Canon.Kontsevich.branchDeriv (periodOneCurve L) c.2) /
    (Canon.Kontsevich.positionAt (periodOneCurve L) c.1 -
      Canon.Kontsevich.positionAt (periodOneCurve L) c.2) = _
  rw [hb, hb]
  rfl

/-- The weight of a pairing read in either parameter. -/
theorem pairingWeight_toPeriodOne (P : Fin m → (Fin k × ℝ) × (Fin k × ℝ)) :
    Canon.Kontsevich.pairingWeight (periodOneCurve L) P =
      integral.weight L (scalePairing P) := by
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [downSign_toPeriodOne, downSign_toPeriodOne, chordRate_toPeriodOne]
  rfl

/-- A chord of the link is a chord in the parameters of period one. -/
theorem isChord_iff (t : ℝ) (c : (Fin k × ℝ) × (Fin k × ℝ)) :
    c ∈ Canon.Kontsevich.chordsAt (periodOneCurve L) t ↔
      integral.IsChord L t (scalePoint c.1, scalePoint c.2) := by
  have hc : (0 : ℝ) < 2 * π := by positivity
  have hI : ∀ s : ℝ, s ∈ Ico (0 : ℝ) 1 ↔ 0 ≤ 2 * π * s ∧ 2 * π * s < 2 * π := fun s => by
    rw [mem_Ico, mul_nonneg_iff_of_pos_left hc]
    exact and_congr_right' ⟨fun h => by nlinarith, fun h => by nlinarith⟩
  show (_ ∧ _ ∧ _ ∧ _ ∧ (c.1.1 < c.2.1 ∨ c.1.1 = c.2.1 ∧ c.1.2 < c.2.2)) ↔
    (_ ∧ _ ∧ _ ∧ _ ∧ toLex (scalePoint c.1) < toLex (scalePoint c.2))
  rw [hI, hI, Prod.Lex.toLex_lt_toLex]
  simp only [scalePoint, mul_lt_mul_iff_right₀ hc]
  rfl

/-- The pairings of the link with diagram `D`, from those in the parameters of period one. -/
theorem pairings_eq_image (t : Fin m → ℝ) (D : OnCircles k) :
    integral.pairings L D t = scalePairing ''
      {P ∈ Canon.Kontsevich.pairings (periodOneCurve L) t |
        ofEndpoints (fun j b => bif b then (scalePairing P j).2 else (scalePairing P j).1) = D} := by
  have hc : (2 * π : ℝ) ≠ 0 := by positivity
  ext Q
  constructor
  · rintro ⟨hQ, hD⟩
    let P : Fin m → (Fin k × ℝ) × (Fin k × ℝ) := fun j =>
      (((Q j).1.1, (Q j).1.2 / (2 * π)), ((Q j).2.1, (Q j).2.2 / (2 * π)))
    have hP : scalePairing P = Q := funext fun j => by
      simp only [scalePairing, scalePoint, P, mul_div_cancel₀ _ hc]
    refine ⟨P, ⟨fun j => (isChord_iff L _ _).2 ?_, by rw [hP]; exact hD⟩, hP⟩
    have := hQ j
    rw [← hP] at this
    exact this
  · rintro ⟨P, ⟨hP, hD⟩, rfl⟩
    exact ⟨fun j => (isChord_iff L _ _).1 (hP j), hD⟩

/-- The chord diagram drawn by a pairing at distinct levels is the same in the two parts of the library. -/
theorem ofOther_pairingDiagram {t : Fin m → ℝ} (ht : StrictAnti t)
    {P : Fin m → (Fin k × ℝ) × (Fin k × ℝ)}
    (hP : P ∈ Canon.Kontsevich.pairings (periodOneCurve L) t) :
    OnCircles.ofOther (Canon.Kontsevich.pairingDiagram P) =
      ofEndpoints (fun j b => bif b then (scalePairing P j).2 else (scalePairing P j).1) := by
  classical
  set e : Fin m → Bool → Fin k × ℝ :=
    fun j b => bif b then (scalePairing P j).2 else (scalePairing P j).1
  have he : ∀ x, e x.1 x.2 = scalePoint (Canon.Kontsevich.endpoints P x) := by
    rintro ⟨j, _ | _⟩ <;> rfl
  have hinj : Function.Injective (Canon.Kontsevich.endpoints P) := by
    rintro ⟨j, b⟩ ⟨j', b'⟩ h
    have hh : ∀ (i : Fin m) (d : Bool), Canon.Kontsevich.heightAt (periodOneCurve L)
        (Canon.Kontsevich.endpoints P (i, d)) = t i := by
      intro i d
      obtain ⟨-, -, h1, h2, -⟩ := hP i
      cases d
      · exact h1
      · exact h2
    obtain rfl : j = j' := ht.injective ((hh j b).symm.trans (h ▸ hh j' b'))
    obtain ⟨-, -, -, -, hlt⟩ := hP j
    cases b <;> cases b' <;> first
      | rfl
      | (simp only [Canon.Kontsevich.endpoints, Bool.false_eq_true, if_false, if_true] at h
         rcases hlt with hlt | ⟨-, hlt⟩
         · exact absurd (congrArg Prod.fst h) (by first | exact hlt.ne | exact hlt.ne')
         · exact absurd (congrArg Prod.snd h) (by first | exact hlt.ne | exact hlt.ne'))
  rw [Canon.Kontsevich.pairingDiagram, OnCircles.ofOther_mk]
  refine Subtype.ext (congrArg codes (funext fun c => Eq.symm ?_))
  show endpointWords e c = _
  rw [otherWords, Canon.Kontsevich.pairingWord, List.map_map]
  refine endpointWords_eq_map_of_pairwise_lt e c (fun x => ?_) ?_
  · rw [List.mem_mergeSort, Finset.mem_toList, Finset.mem_filter, he]
    simp [scalePoint]
  · have hle : List.Pairwise (fun x y : Fin m × Bool =>
        (Canon.Kontsevich.endpoints P x).2 ≤ (Canon.Kontsevich.endpoints P y).2)
        (((Finset.univ.filter fun x => (Sum.inl (Canon.Kontsevich.endpoints P x).1 :
            (Skeleton.circles k).Component) = Sum.inl c).toList).mergeSort
          fun a b => decide ((Canon.Kontsevich.endpoints P a).2 ≤
            (Canon.Kontsevich.endpoints P b).2)) := by
      refine (List.pairwise_mergeSort (fun a b d h1 h2 => ?_) (fun a b => ?_) _).imp
        fun h => of_decide_eq_true h
      · simp only [decide_eq_true_eq] at h1 h2 ⊢
        exact h1.trans h2
      · simpa using le_total _ _
    refine (hle.and ((List.mergeSort_perm _ _).nodup_iff.2
      (Finset.nodup_toList _))).imp_of_mem fun {x y} hx hy hxy => ?_
    have hc : ∀ z ∈ ((Finset.univ.filter fun x => (Sum.inl (Canon.Kontsevich.endpoints P x).1 :
            (Skeleton.circles k).Component) = Sum.inl c).toList).mergeSort
          (fun a b => decide ((Canon.Kontsevich.endpoints P a).2 ≤
            (Canon.Kontsevich.endpoints P b).2)), (Canon.Kontsevich.endpoints P z).1 = c :=
      fun z hz => Sum.inl_injective
        (Finset.mem_filter.1 (Finset.mem_toList.1 (List.mem_mergeSort.1 hz))).2
    rw [he, he]
    refine mul_lt_mul_of_pos_left (lt_of_le_of_ne hxy.1 fun h => hxy.2 (hinj ?_)) (by positivity)
    exact Prod.ext ((hc x hx).trans (hc y hy).symm) h

/-- At any levels the integrand of a diagram of this library is the sum of the weights of the
pairings of the link of period one with that diagram. -/
theorem integrand_ofOther {τ : Fin m → ℝ}
    (hτ : τ ∈ Canon.Kontsevich.simplex (periodOneCurve L) m)
    (hfin : (Canon.Kontsevich.pairings (periodOneCurve L) τ).Finite)
    (D : Canon.FiniteType.ChordDiagram (Skeleton.circles k) m) :
    integral.integrand L m (OnCircles.ofOther D) τ =
      ∑ P ∈ hfin.toFinset.filter (fun P => Canon.Kontsevich.pairingDiagram P = D),
        Canon.Kontsevich.pairingWeight (periodOneCurve L) P := by
  classical
  have himg : integral.pairings L (OnCircles.ofOther D) τ = scalePairing ''
      ↑(hfin.toFinset.filter fun P => Canon.Kontsevich.pairingDiagram P = D) := by
    rw [pairings_eq_image, Finset.coe_filter]
    refine congrArg _ (Set.ext fun P => ?_)
    simp only [Set.Finite.mem_toFinset, mem_ofPred_eq]
    exact and_congr_right fun hP => by
      rw [← ofOther_pairingDiagram L hτ.1 hP]
      exact OnCircles.ofOther_injective.eq_iff
  rw [integral.integrand, himg, finsum_mem_image scalePairing_injective.injOn,
    finsum_mem_coe_finset]
  exact Finset.sum_congr rfl fun P _ => (pairingWeight_toPeriodOne L P).symm

/-- The integrand vanishes at levels that one of the two domains of integration omits. -/
theorem integrand_eq_zero_of_notMem (D : OnCircles k) {τ : Fin m → ℝ} (hτ : StrictAnti τ)
    (h : τ ∉ integral.levels L m ∨ τ ∉ Canon.Kontsevich.simplex (periodOneCurve L) m) :
    integral.integrand L m D τ = 0 ∨
      ∃ (j : Fin m) (p : Fin k × ℝ), L.height p.1 p.2 = τ j ∧ deriv (L.height p.1) p.2 = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h0, hreg⟩ := hcon
  obtain ⟨Q, hQ⟩ : (integral.pairings L D τ).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro he
    exact h0 (by rw [integral.integrand, he, finsum_mem_empty])
  have hc : (2 * π : ℝ) ≠ 0 := by positivity
  have hatt : ∀ j, L.height (Q j).1.1 (Q j).1.2 = τ j := fun j => (hQ.1 j).2.2.1
  refine h.elim (fun h => h ⟨hτ, fun j => ⟨?_, fun i s hs => hreg j (i, s) hs⟩⟩)
    fun h => h ⟨hτ, fun j => ⟨⟨((Q j).1.1, (Q j).1.2 / (2 * π)), ?_⟩, fun a ha => ?_⟩⟩
  · generalize hp : (Q j).1 = p
    have hp' : L.height p.1 p.2 = τ j := hp ▸ hatt j
    have hd := hreg j p hp'
    have hmin : ¬ IsLocalMin (L.height p.1) p.2 := fun h => hd h.deriv_eq_zero
    have hmax : ¬ IsLocalMax (L.height p.1) p.2 := fun h => hd h.deriv_eq_zero
    obtain ⟨x, hx⟩ := (Filter.not_eventually.1 hmin).exists
    obtain ⟨y, hy⟩ := (Filter.not_eventually.1 hmax).exists
    exact ⟨(p.1, x), (p.1, y), hp' ▸ not_le.1 hx, hp' ▸ not_le.1 hy⟩
  · rw [heightAt_toPeriodOne]
    simpa [scalePoint, mul_div_cancel₀ _ hc] using hatt j
  · rw [heightSpeed_toPeriodOne]
    exact mul_ne_zero hc (hreg j (scalePoint a) (heightAt_toPeriodOne L a ▸ ha))

/-- The two domains of integration give the same integral of the integrand of a diagram. -/
theorem indicator_levels_eq (D : OnCircles k) (τ : Fin m → ℝ) :
    (Canon.Kontsevich.simplex (periodOneCurve L) m).indicator (integral.integrand L m D) τ =
      (integral.levels L m).indicator (integral.integrand L m D) τ := by
  have hc : (2 * π : ℝ) ≠ 0 := by positivity
  by_cases hs : τ ∈ Canon.Kontsevich.simplex (periodOneCurve L) m <;>
    by_cases hl : τ ∈ integral.levels L m
  · rw [indicator_of_mem hs, indicator_of_mem hl]
  · rw [indicator_of_mem hs, indicator_of_notMem hl]
    refine (integrand_eq_zero_of_notMem L D hs.1 (Or.inl hl)).resolve_right ?_
    rintro ⟨j, p, hp, hd⟩
    have hp' : scalePoint (p.1, p.2 / (2 * π)) = p := by
      simp [scalePoint, mul_div_cancel₀ _ hc]
    refine (hs.2 j).2 (p.1, p.2 / (2 * π)) ?_ ?_
    · rw [heightAt_toPeriodOne, hp', hp]
    · rw [heightSpeed_toPeriodOne, hp', hd, mul_zero]
  · rw [indicator_of_notMem hs, indicator_of_mem hl]
    refine ((integrand_eq_zero_of_notMem L D hl.1 (Or.inr hs)).resolve_right ?_).symm
    rintro ⟨j, p, hp, hd⟩
    exact (hl.2 j).2 p.1 p.2 hp hd
  · rw [indicator_of_notMem hs, indicator_of_notMem hl]

/-- The terms of the integral of the curves of period one are those of the link. -/
theorem ofUnframedTerms_eq_integral_of_hasIntegral (hL : L.IsMorse)
    {Z : ∀ m, Canon.FiniteType.ChordSpace ℂ (Skeleton.circles k) m}
    (hZ : Canon.Kontsevich.HasIntegral (periodOneCurve L) Z) :
    Completed.ofUnframedTerms Z = integral L := by
  classical
  funext m
  apply Subtype.ext
  show Space.ofUnframed k m ℂ (Z m) = integral.term L m
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro ψ
  rw [map_sub, sub_eq_zero]
  have hconv := LinkInvariance.isConvergent_of_isMorse hL
  let : Fintype (Canon.FiniteType.ChordDiagram (Skeleton.circles k) m) := Fintype.ofFinite _
  have hsm : ∀ i, ContDiff ℝ ∞ (periodOneCurve L i) := L.toPeriodOne.smooth
  have hms : MeasurableSet (Canon.Kontsevich.simplex (periodOneCurve L) m) :=
    Canon.Kontsevich.measurableSet_simplex hsm L.toPeriodOne.periodic m
  set S := Canon.Kontsevich.simplex (periodOneCurve L) m
  set Φ : Canon.FiniteType.ChordDiagram (Skeleton.circles k) m → ℂ :=
    fun D => ψ (ReducedSpace.of ℂ (OnCircles.ofOther D))
  have hint : ∀ τ ∈ S,
      ψ (Space.ofUnframed k m ℂ (Canon.Kontsevich.integrand (periodOneCurve L) m τ)) =
        ∑ D, Φ D * integral.integrand L m (OnCircles.ofOther D) τ := by
    intro τ hτ
    have hfin := Canon.Kontsevich.finite_pairings hsm hτ.2
    simp only [Canon.Kontsevich.integrand, finsum_mem_eq_finite_toFinset_sum _ hfin, map_sum,
      map_smul, Space.ofUnframed_ofDiagram, smul_eq_mul, integrand_ofOther L hτ hfin,
      Finset.mul_sum]
    rw [← Finset.sum_fiberwise hfin.toFinset Canon.Kontsevich.pairingDiagram]
    refine Finset.sum_congr rfl fun D _ => Finset.sum_congr rfl fun P hP => ?_
    rw [(Finset.mem_filter.1 hP).2, mul_comm]
  have hintegrable : ∀ D, IntegrableOn
      (fun τ => Φ D * integral.integrand L m (OnCircles.ofOther D) τ) S := by
    intro D
    by_cases hiso : (OnCircles.ofOther D).HasIsolatedChord
    · have h0 : Φ D = 0 := by
        simp only [Φ, ReducedSpace.of_eq_zero_of_hasIsolatedChord (R := ℂ) hiso, map_zero]
      simp only [h0, zero_mul]
      exact integrableOn_zero
    · refine Integrable.const_mul ?_ _
      refine IntegrableOn.integrable ((integrable_indicator_iff hms).1 ?_)
      rw [funext (indicator_levels_eq L _)]
      exact (integrable_indicator_iff (integral.measurableSet_levels L m)).2 (hconv m _ hiso)
  have hsum : integral.term L m =
      ∑ D : Canon.FiniteType.ChordDiagram (Skeleton.circles k) m,
        integral.coefficient L m (OnCircles.ofOther D) •
          ReducedSpace.of ℂ (OnCircles.ofOther D) := by
    rw [integral.term, finsum_eq_sum_of_support_subset _ (s := (Finset.univ :
        Finset (Canon.FiniteType.ChordDiagram (Skeleton.circles k) m)).map
      ⟨OnCircles.ofOther, OnCircles.ofOther_injective⟩), Finset.sum_map]
    · refine Finset.sum_congr rfl fun D _ => ?_
      simp only [finsum_eq_if, Function.Embedding.coeFn_mk, OnCircles.order_ofOther, if_true]
    · intro D hD
      rw [Function.mem_support, finsum_eq_if] at hD
      split_ifs at hD with ho
      · obtain ⟨D', rfl⟩ := OnCircles.exists_ofOther_eq D ho
        simp
      · simp at hD
  have hψ := (hZ m (ψ ∘ₗ Space.ofUnframed k m ℂ)).2
  simp only [LinearMap.comp_apply] at hψ
  rw [hψ, setIntegral_congr_fun hms hint, integral_finsetSum _ fun D _ => hintegrable D,
    hsum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [integral_const_mul, ← integral_indicator hms, funext (indicator_levels_eq L _),
    integral_indicator (integral.measurableSet_levels L m), map_smul, smul_eq_mul,
    integral.coefficient_eq, Canon.Kontsevich.prefactor, inv_pow]
  ring

/-- The terms of the integral of the link of period one are those of the link. -/
theorem ofUnframedTerms_eq_integral (hL : L.IsMorse)
    {Z : ∀ m, Canon.FiniteType.ChordSpace ℂ (Skeleton.circles k) m}
    (hZ : L.toPeriodOne.IsKontsevichIntegral Z) :
    Completed.ofUnframedTerms Z = integral L :=
  ofUnframedTerms_eq_integral_of_hasIntegral L hL hZ.2

/-- The hump of this library raised by `u`. -/
def raisedHump (u : ℝ) : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Knot.Link.ofContDiff (fun _ s => humpCurve s + u • EuclideanSpace.single 2 1)
    (fun _ => contDiff_humpCurve.add contDiff_const)
    (fun _ s => by simp only [periodic_humpCurve s])
    (fun _ s => by rw [deriv_add_const]; exact deriv_humpCurve_ne_zero s)
    (fun i j _ _ h => ⟨Subsingleton.elim i j, humpCurve_injective (add_right_cancel h)⟩)

theorem raisedHump_zero : raisedHump 0 = hump :=
  Knot.Link.ext fun _ _ => by simp [raisedHump, hump]

theorem height_raisedHump (u : ℝ) (i : Fin 1) :
    (raisedHump u).height i = fun s => hump.height i s + u := by
  funext s
  show (humpCurve s + u • EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) 2 =
    humpCurve s 2 + u
  simp

theorem isMorse_raisedHump (u : ℝ) : (raisedHump u).IsMorse := by
  intro i s h
  rw [height_raisedHump, deriv_add_const] at h
  rw [height_raisedHump, show deriv (fun s => hump.height i s + u) = deriv (hump.height i) from
    funext fun s => deriv_add_const u]
  exact Invariance.isMorse_hump i s h

theorem isotopicB_raisedHump (u : ℝ) : (raisedHump u).IsotopicB hump := by
  rw [← raisedHump_zero]
  refine Knot.Link.isotopic_of_contMDiffOn_family Set.ordConnected_univ (fun _ => ?_)
    (mem_univ _) (mem_univ _)
  exact ((contDiff_humpCurve.contMDiff.comp contMDiff_snd).add
    (contMDiff_fst.smul contMDiff_const)).contMDiffOn

theorem integral_raisedHump (u : ℝ) : integral (raisedHump u) = integral hump := by
  refine integral_eq_of_isotopic_of_numCritical_eq (isMorse_raisedHump u) Invariance.isMorse_hump
    (isotopicB_raisedHump u) ?_
  simp only [numCritical, height_raisedHump, deriv_add_const]

/-- The integral of the hump of period one is the integral of the hump. -/
theorem ofUnframedTerms_eq_integral_hump
    {H : ∀ m, Canon.FiniteType.ChordSpace ℂ Skeleton.circle m}
    (hH : Canon.Kontsevich.hump.IsKontsevichIntegral H) :
    Completed.ofUnframedTerms (k := 1) H = integral hump := by
  have hcurve : periodOneCurve (raisedHump (1 / 2)) =
      fun _ : Fin 1 => Canon.Kontsevich.hump.curve := by
    funext i s
    show humpCurve (2 * π * s) + (1 / 2 : ℝ) • EuclideanSpace.single 2 1 =
      Canon.Kontsevich.humpCurve s
    ext j
    fin_cases j <;> simp [humpCurve, Canon.Kontsevich.humpCurve, humpHeight]
  rw [← integral_raisedHump (1 / 2)]
  exact ofUnframedTerms_eq_integral_of_hasIntegral _ (isMorse_raisedHump _) (hcurve ▸ hH.2)

end Kontsevich

end
