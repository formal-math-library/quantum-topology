/-
Winding numbers in pictures of planar arc diagrams.
-/
import Canon.Lemmas.BarNatan.ArcPicture.Sides

/-!
# Winding numbers in pictures of planar arc diagrams

Let a flow run through the arcs of a picture so that nothing is gained or lost on any circle.
Continued through the circles it is a cycle of the plane. Its winding number about the points of the
surface is constant off the arcs and changes across an arc by the strength of the flow.

## Main result

* `BarNatan.ArcPicture.exists_winding`
-/

open Set Metric Filter Topology Jordan
open scoped Real

noncomputable section

namespace BarNatan.ArcPicture

/-- A sum over all elements, taken over one element of each pair of an involution. -/
theorem sum_filter_lt {X M : Type*} [Fintype X] [AddCommMonoid M] {N : ℕ} (e : X ≃ Fin N)
    {pair : X → X} (hp : ∀ x, pair (pair x) = x) (hne : ∀ x, pair x ≠ x) (f : X → M) :
    ∑ x with e x < e (pair x), (f x + f (pair x)) = ∑ x, f x := by
  rw [Finset.sum_add_distrib, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun x => e x < e (pair x)) f]
  congr 1
  refine Finset.sum_nbij' pair pair ?_ ?_ (fun x _ => hp x) (fun x _ => hp x) fun x _ => rfl
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hp] at hx ⊢
    exact hx.not_gt
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hp] at hx ⊢
    exact (not_lt.1 hx).lt_of_ne fun h => hne x (e.injective h)

variable {ι : Type} {ks : ι → ℕ} {k : ℕ} (P : ArcPicture ι ks k)

/-- The direction in which a marked point is seen from the centre of its circle. -/
def direction (x : ArcEnd ι ks k) : Circle :=
  P.start (ArcDiagram.circle x) * Circle.exp (P.angle x)

theorem mark_eq (x : ArcEnd ι ks k) :
    P.mark x = P.circleMap (ArcDiagram.circle x) (P.direction x) := rfl

variable [Fintype ι]

/-- **Winding numbers.** A flow through the arcs between marked points, without gain or loss on any
circle, is the difference of an integer function which is constant off these arcs. -/
theorem exists_winding {pair : ArcEnd ι ks k → ArcEnd ι ks k} (hp : ∀ x, pair (pair x) = x)
    {A : ArcEnd ι ks k → Set ℂ} (hA : ∀ x, IsArc (A x) (P.mark x) (P.mark (pair x)))
    (hin : ∀ x, A x \ {P.mark x, P.mark (pair x)} ⊆ P.inner) {Z : ArcEnd ι ks k → ℤ}
    (hZ : ∀ x, Z (pair x) = -Z x) (hhole : ∀ i, ∑ p : Fin (ks i), Z (Sum.inr ⟨i, p⟩) = 0) :
    ∃ n : ℂ → ℤ, (∀ S : Set ℂ, IsPreconnected S → S ⊆ P.surface \ ⋃ x, A x →
      ∀ p ∈ S, ∀ q ∈ S, n p = n q) ∧ ∀ x, ∀ᶠ t in 𝓝[>] (0 : ℝ),
        n (P.point (ArcDiagram.circle x) (P.angle x + HoledDisc.sense (ArcDiagram.circle x) * t)) -
          n (P.point (ArcDiagram.circle x) (P.angle x - HoledDisc.sense (ArcDiagram.circle x) * t))
            = Z x := by
  classical
  choose L hLc hLe _ using fun x => exists_continuousOn_logDiff (hA x).isLogTrivial
    (hA x).isCompact (hA x).isPreconnected (hA x).right_mem (hA x).left_mem
  set e := Fintype.equivFin (ArcEnd ι ks k)
  set V : ℂ → ℂ := fun q => ∑ x with e x < e (pair x), Z x * L x q +
    ∑ x, Z x * P.cutLog (ArcDiagram.circle x) (P.direction x) q with hV
  set a : ℂ := -∑ q : Fin k, Z (Sum.inl q) * Complex.log (P.direction (Sum.inl q)) with ha
  -- the function is an integer, up to a constant
  have hint : ∀ q, (∀ i, q ≠ P.centre i) → (∀ x, q ∉ A x) →
      ∃ n : ℤ, V q = a + n * (2 * π * Complex.I) := by
    intro q hq hqA
    have hmark : ∀ x, P.mark x - q ≠ 0 := fun x =>
      sub_ne_zero.2 (ne_of_mem_of_not_mem (hA x).left_mem (hqA x))
    have hpole : ∀ x, P.pole (ArcDiagram.circle x) (P.direction x) q ≠ 0 := fun x =>
      HoledDisc.pole_ne_zero hq
    have h1 : ∀ x, ∃ m : ℤ, L x q = Complex.log (P.mark (pair x) - q) - Complex.log (P.mark x - q) +
        m * (2 * π * Complex.I) := fun x => by
      rw [← Complex.exp_eq_exp_iff_exists_int, hLe x q (hqA x), Complex.exp_sub,
        Complex.exp_log (hmark _), Complex.exp_log (hmark x)]
    have h2 : ∀ x, ∃ m : ℤ, P.cutLog (ArcDiagram.circle x) (P.direction x) q =
        Complex.log (P.mark x - q) -
          Complex.log (P.pole (ArcDiagram.circle x) (P.direction x) q) +
        m * (2 * π * Complex.I) := fun x => by
      rw [← Complex.exp_eq_exp_iff_exists_int, HoledDisc.exp_cutLog (v := P.direction x) hq
        (ne_of_mem_of_not_mem (hA x).left_mem (hqA x)).symm, Complex.exp_sub,
        Complex.exp_log (hmark x), Complex.exp_log (hpole x), mark_eq]
    choose m hm using h1
    choose m' hm' using h2
    have h3 := sum_filter_lt e hp (fun x h => (hA x).ne (congrArg P.mark h).symm)
      fun x => (Z x : ℂ) * Complex.log (P.mark x - q)
    have h4 : ∑ x, (Z x : ℂ) * Complex.log (P.pole (ArcDiagram.circle x) (P.direction x) q) =
        -a := by
      rw [Fintype.sum_sum_type, Fintype.sum_sigma, ha, neg_neg]
      have h5 : ∀ i, ∑ p : Fin (ks i), (Z (Sum.inr ⟨i, p⟩) : ℂ) *
          Complex.log (P.pole (ArcDiagram.circle (Sum.inr ⟨i, p⟩ : ArcEnd ι ks k))
            (P.direction (Sum.inr ⟨i, p⟩)) q) = 0 := fun i => by
        have h6 : ((∑ p : Fin (ks i), Z (Sum.inr ⟨i, p⟩) : ℤ) : ℂ) = 0 := by
          rw [hhole i, Int.cast_zero]
        rw [Int.cast_sum] at h6
        exact (Finset.sum_mul _ _ (Complex.log (P.centre i - q))).symm.trans (by rw [h6, zero_mul])
      rw [Finset.sum_eq_zero fun i _ => h5 i, add_zero]
      rfl
    refine ⟨∑ x with e x < e (pair x), Z x * m x + ∑ x, Z x * m' x, ?_⟩
    have h5 : ∑ x with e x < e (pair x), (Z x : ℂ) * L x q =
        -(∑ x, (Z x : ℂ) * Complex.log (P.mark x - q)) +
          (∑ x with e x < e (pair x), (Z x : ℂ) * m x) * (2 * π * Complex.I) := by
      rw [← h3, ← Finset.sum_neg_distrib, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hm x, hZ x]
      push_cast
      ring
    have h6 : ∑ x, (Z x : ℂ) * P.cutLog (ArcDiagram.circle x) (P.direction x) q =
        ∑ x, (Z x : ℂ) * Complex.log (P.mark x - q) + a +
          (∑ x, (Z x : ℂ) * m' x) * (2 * π * Complex.I) := by
      rw [← sub_neg_eq_add _ a, ← h4, Finset.sum_mul, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hm' x]
      ring
    simp only [hV]
    rw [h5, h6]
    push_cast
    ring
  have hexp : ∀ q, (∀ i, q ≠ P.centre i) → (∀ x, q ∉ A x) → Complex.exp (V q) = Complex.exp a :=
    fun q hq hqA => Complex.exp_eq_exp_iff_exists_int.2 (hint q hq hqA)
  have hLc' : ∀ {x q}, q ∉ A x → ContinuousAt (fun q => Z x * L x q) q := fun hq =>
    continuousAt_const.mul
      ((hLc _).continuousAt ((hA _).isCompact.isClosed.isOpen_compl.mem_nhds hq))
  have hC : ∀ {x q}, (∀ i, q ≠ P.centre i) →
      (∀ s, 0 ≤ s → q ≠ P.spoke (ArcDiagram.circle x) (P.direction x) s) →
        ContinuousAt (fun q => Z x * P.cutLog (ArcDiagram.circle x) (P.direction x) q) q :=
    fun hq h => continuousAt_const.mul (HoledDisc.continuousAt_cutLog hq h)
  have hcont : ∀ q, (∀ i, q ≠ P.centre i) → (∀ x, q ∉ A x) →
      (∀ x s, 0 ≤ s → q ≠ P.spoke (ArcDiagram.circle x) (P.direction x) s) → ContinuousAt V q :=
    fun q hq hqA h => ContinuousAt.add (tendsto_finsetSum _ fun x _ => hLc' (hqA x))
      (tendsto_finsetSum _ fun x _ => hC hq (h x))
  have hAs : ∀ x, A x ⊆ P.surface := fun x =>
    HoledDisc.subset_surface_of_diff (u := P.direction x) (u' := P.direction (pair x)) (hin x)
  have hX : ∀ {q}, q ∈ P.surface \ ⋃ x, A x → (∀ i, q ≠ P.centre i) ∧ (∀ x, q ∉ A x) ∧
      ∀ x s, 0 ≤ s → q ≠ P.spoke (ArcDiagram.circle x) (P.direction x) s := by
    intro q hq
    refine ⟨HoledDisc.ne_centre (P.surface_subset_collar hq.1),
      fun x h => hq.2 (mem_iUnion.2 ⟨x, h⟩), ?_⟩
    rintro x s hs rfl
    rcases hs.eq_or_lt with rfl | h
    · exact hq.2 (mem_iUnion.2 ⟨x, P.spoke_zero _ _ ▸ (hA x).left_mem⟩)
    · exact P.spoke_notMem_surface _ _ h hq.1
  have hn : ∀ q, ∃ n : ℤ, q ∈ P.surface \ ⋃ x, A x → V q = a + n * (2 * π * Complex.I) := by
    intro q
    by_cases hq : q ∈ P.surface \ ⋃ x, A x
    · obtain ⟨n, hn⟩ := hint q (hX hq).1 (hX hq).2.1
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose n hn using hn
  have hpi : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  refine ⟨n, fun S hS hSX p hpS q hqS => ?_, fun x => ?_⟩
  · obtain ⟨m, hm⟩ := ContinuousLog.exists_int_of_exp_eq hS (φ := V) (ψ := fun _ => a)
      (fun z hz => (hcont z (hX (hSX hz)).1 (hX (hSX hz)).2.1
        (hX (hSX hz)).2.2).continuousWithinAt) continuousOn_const
      (fun z hz => hexp z (hX (hSX hz)).1 (hX (hSX hz)).2.1) hpS
    have h1 := (hn p (hSX hpS)).symm.trans (hm p hpS)
    have h2 := (hn q (hSX hqS)).symm.trans (hm q hqS)
    exact_mod_cast mul_right_cancel₀ hpi (add_left_cancel (h1.trans h2.symm))
  · set c := ArcDiagram.circle x
    -- the circle next to the marked point is off the arcs
    have h1 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ y,
        P.circleMap c (P.direction x * Circle.exp (HoledDisc.sense c * t)) ∉ A y :=
      eventually_all.2 fun y => ((HoledDisc.tendsto_circleMap_diff (u := P.direction y)
        (u' := P.direction (pair y)) (hin y) c (P.direction x)).eventually
          self_mem_nhdsWithin).mono fun t ht => ht.2
    have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        V (P.circleMap c (P.direction x * Circle.exp (HoledDisc.sense c * t))) -
          V (P.circleMap c (P.direction x * Circle.exp (HoledDisc.sense c * -t))) =
            Z x * (2 * π * Complex.I) := by
      refine HoledDisc.eventually_sub_eq (e := Complex.exp a) (h1.mono fun t ht s hs => ?_) ?_
      · have h3 := P.spoke_ne_centre c (P.direction x * Circle.exp (HoledDisc.sense c * t)) hs.1
        have h4 : ∀ y, P.spoke c (P.direction x * Circle.exp (HoledDisc.sense c * t)) s ∉ A y := by
          intro y h
          rcases hs.1.eq_or_lt with rfl | h5
          · exact ht y (P.spoke_zero _ _ ▸ h)
          · exact P.spoke_notMem_surface _ _ h5 (hAs y h)
        exact ⟨hcont _ h3 h4 fun y s' hs' => HoledDisc.spoke_ne_spoke hs.1 hs'
          (ne_of_mem_of_not_mem (hA y).left_mem (ht y)).symm, hexp _ h3 h4⟩
      · have h3 : (fun q => V q - Z x * P.cutLog c (P.direction x) q) =
            fun q => ∑ y with e y < e (pair y), Z y * L y q +
              ∑ y ∈ Finset.univ.erase x,
                Z y * P.cutLog (ArcDiagram.circle y) (P.direction y) q := by
          ext q
          simp only [hV]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
          ring
        rw [h3]
        refine ContinuousAt.add (tendsto_finsetSum _ fun y _ => hLc' fun h =>
          P.spoke_notMem_surface _ _ (by norm_num) (hAs y h)) (tendsto_finsetSum _ fun y hy =>
            hC (P.spoke_ne_centre _ _ (by norm_num)) fun s hs =>
              HoledDisc.spoke_ne_spoke (by norm_num) hs fun h =>
                (Finset.mem_erase.1 hy).1 (P.mark_injective h.symm))
    have hpt : ∀ t, P.point c (P.angle x + HoledDisc.sense c * t) =
        P.circleMap c (P.direction x * Circle.exp (HoledDisc.sense c * t)) := fun t => by
      rw [HoledDisc.point_eq, Circle.exp_add, ← mul_assoc]
      rfl
    filter_upwards [h1.filter_mono (nhdsGT_le_nhdsNE 0),
      HoledDisc.tendsto_neg_nhdsNE.eventually h1, h2] with t ht ht' h
    have h3 : ∀ {w}, (∀ y, P.circleMap c w ∉ A y) → P.circleMap c w ∈ P.surface \ ⋃ x, A x :=
      fun hw => ⟨P.range_circleMap_subset_surface c (mem_range_self _), fun h =>
        (mem_iUnion.1 h).elim hw⟩
    rw [sub_eq_add_neg (P.angle x), ← mul_neg, hpt, hpt]
    rw [hn _ (h3 ht), hn _ (h3 ht')] at h
    have h4 := mul_right_cancel₀ (b := (2 * π * Complex.I : ℂ)) hpi
      (show ((n (P.circleMap c (P.direction x * Circle.exp (HoledDisc.sense c * t))) : ℂ) -
        n (P.circleMap c (P.direction x * Circle.exp (HoledDisc.sense c * -t)))) *
          (2 * π * Complex.I) = Z x * (2 * π * Complex.I) by rw [← h]; ring)
    exact_mod_cast h4

end BarNatan.ArcPicture
