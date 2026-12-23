import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IXFlip.LeafClasses
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IXStates.Leaves

/-!
# The monomial of the main states

Every diagonal piece is counted exactly once in each direction among the closed classes with
their weights and the leaves that join two holes: the monomial of the main states of all the
curves is the monomial of the coordinates.

## Main results

* `exists_reps`: representatives of the classes and of the arcs, with their total exponent.
-/

namespace ConjectureProofs.FGDuality.IXStates

open FockGoncharov FockGoncharov.TrivalentRibbonGraph FockGoncharov.XTropicalPoint IXFlip

variable {E : Type*} [DecidableEq E] {Γ : TrivalentRibbonGraph E} (l : XTropicalPoint Γ)

/-- The exponent of the main states along `n` pieces. -/
def orbitExp (s : (E × Bool) × ℤ) (n : ℕ) : E → ℤ :=
  ∑ i ∈ Finset.range n, mainExp l (l.next^[i] s)

/-- A piece that is not diagonal has no exponent. -/
theorem mainExp_of_not_isSwitch {v : (E × Bool) × ℤ} (h : ¬ l.IsSwitch v) : mainExp l v = 0 := by
  simp [mainExp, h]

/-- Two leaves along the same closed path have the same exponents at the same places. -/
theorem mainExp_iterate_eq {u v : (E × Bool) × ℤ} {P : ℕ} (hu : l.next^[P + 1] u = u)
    (hv : l.next^[P + 1] v = v) (h : orbit l u P = orbit l v P) (i : ℕ) :
    mainExp l (l.next^[i] u) = mainExp l (l.next^[i] v) := by
  have h1 := fst_iterate_eq l hu hv h
  have h2 := isSwitch_iterate_iff l hu hv h i
  have h3 : 0 ≤ (l.next^[i] u).2 ↔ 0 ≤ (l.next^[i] v).2 := by
    rw [← not_lt, ← not_lt, lt_zero_iff_left, lt_zero_iff_left,
      ← Function.iterate_succ_apply' l.next, ← Function.iterate_succ_apply' l.next,
      h1 (i + 1), h1 i]
  simp only [mainExp, h1 i, h2, h3]

/-- The closed path of a leaf is not a proper power of a shorter one. -/
theorem orbit_aperiodic {u : (E × Bool) × ℤ} {P m : ℕ} (h : l.next^[P + 1] u = u)
    (hm : orbit l (l.next^[m] u) P = orbit l u P) : l.next^[m] u = u := by
  have hd := fst_iterate_eq l (iterate_periodic l m h) h hm
  have hshift : ∀ i, (l.next^[i] (l.next^[m] u)).2 - (l.next^[i] u).2 = (l.next^[m] u).2 - u.2 := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      have h1 := hd i
      have h2 := hd (i + 1)
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h2 ⊢
      have key : ∀ v, (l.next v).2 = v.2 + l.coord (l.next v).1.1 := by
        intro v
        unfold XTropicalPoint.next
        split_ifs <;> rfl
      rw [key, key, h2]
      omega
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (l.next^[m] u).2 - u.2 := ⟨_, rfl⟩
  have hk : ∀ k : ℕ, (l.next^[m * k] u).2 = u.2 + k * δ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := hshift (m * k)
      rw [← Function.iterate_add_apply] at h1
      rw [Nat.mul_succ]
      push_cast
      rw [add_mul, one_mul]
      omega
  have h1 := hk (P + 1)
  rw [Function.IsPeriodicPt.const_mul (show Function.IsPeriodicPt l.next (P + 1) u from h) m] at h1
  have hδ0 : δ = 0 := by
    rcases mul_eq_zero.1 (show ((P + 1 : ℕ) : ℤ) * δ = 0 by omega) with h2 | h2
    · omega
    · exact h2
  exact Prod.ext (hd 0) (by omega)

/-- A closed path is not the same path run backwards. -/
theorem orbit_ne_rev {u : (E × Bool) × ℤ} {P m : ℕ} (h : l.next^[P + 1] u = u) :
    orbit l (l.next^[m] u) P ≠ orbit l (l.rev u) P := by
  intro hm
  have hd := fst_iterate_eq l (iterate_periodic l m h) (next_iterate_rev_of_eq l h) hm
  have hper : ∀ i k, l.next^[i + (P + 1) * k] u = l.next^[i] u := fun i k => by
    rw [Function.iterate_add_apply,
      Function.IsPeriodicPt.mul_const (show Function.IsPeriodicPt l.next (P + 1) u from h) k]
  have hrev : ∀ i j k, i + j = (P + 1) * k →
      (l.next^[i] (l.rev u)).1 = otherEnd (l.next^[j] u).1 := by
    intro i j k hij
    have h1 := next_iterate_rev l i (l.next^[j] u)
    rw [← Function.iterate_add_apply, hij,
      Function.IsPeriodicPt.mul_const (show Function.IsPeriodicPt l.next (P + 1) u from h) k] at h1
    rw [h1]
    rfl
  rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
  · have hi : r ≤ (P + 1) * (r + 1) := by nlinarith
    have h1 := hd ((P + 1) * (r + 1) - r)
    rw [← Function.iterate_add_apply, hrev _ r (r + 1) (by omega),
      show (P + 1) * (r + 1) - r + 2 * r = r + (P + 1) * (r + 1) by omega, hper] at h1
    exact otherEnd_ne _ h1.symm
  · have hi : r + 1 ≤ (P + 1) * (r + 1) := Nat.le_mul_of_pos_left _ P.succ_pos
    have h1 := hd ((P + 1) * (r + 1) - (r + 1))
    rw [← Function.iterate_add_apply, hrev _ (r + 1) (r + 1) (by omega),
      show (P + 1) * (r + 1) - (r + 1) + (2 * r + 1) = r + (P + 1) * (r + 1) by omega,
      hper, Function.iterate_succ_apply'] at h1
    generalize l.next^[r] u = v at h1
    obtain ⟨d, j⟩ := v
    simp only [XTropicalPoint.next] at h1
    split_ifs at h1 with hj
    · have h2 : Γ.left d = otherEnd d :=
        ((congrArg otherEnd h1).trans (otherEnd_otherEnd_eq _)).symm
      exact Γ.rot_ne _ ((congrArg Γ.rot h2).symm.trans (rot_left Γ d))
    · have h2 : Γ.right d = otherEnd d :=
        ((congrArg otherEnd h1).trans (otherEnd_otherEnd_eq _)).symm
      exact Γ.rot_ne _ ((right_apply Γ d).symm.trans h2)

variable [Fintype E]

/-- The exponents of the diagonal pieces add up to twice the coordinates. -/
theorem sum_switches_mainExp : ∑ t ∈ l.switches, mainExp l t = 2 • l.coord := by
  unfold XTropicalPoint.switches
  rw [Finset.sum_biUnion fun d _ d' _ hne => Finset.disjoint_left.2 fun x hx hx' => hne (by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨i', -, he⟩ := Finset.mem_image.1 hx'
    exact (congrArg Prod.fst he).symm)]
  have hterm : ∀ d : E × Bool,
      ∑ t ∈ (Finset.Ico (min 0 (l.coord d.1)) (max 0 (l.coord d.1))).image (Prod.mk d),
        mainExp l t = Pi.single d.1 (l.coord d.1) := by
    intro d
    rw [Finset.sum_image fun i _ j _ hij => (Prod.mk.inj hij).2]
    rw [Finset.sum_congr rfl fun i hi => show mainExp l (d, i) =
        (Pi.single d.1 (if 0 ≤ l.coord d.1 then 1 else -1 : ℤ) : E → ℤ) by
      rw [Finset.mem_Ico] at hi
      have hsw : l.IsSwitch (d, i) := by
        simp only [IsSwitch]
        omega
      simp only [mainExp, if_pos hsw]
      congr 1
      split_ifs <;> omega]
    rw [Finset.sum_const, Int.card_Ico, ← Pi.single_smul]
    congr 1
    split_ifs with hc
    · rw [max_eq_right hc, min_eq_left hc]
      simp [Int.toNat_of_nonneg hc]
    · rw [max_eq_left (by omega), min_eq_right (by omega)]
      simp
      omega
  rw [Finset.sum_congr rfl fun d _ => hterm d, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Finset.sum_add_distrib, Finset.univ_sum_single, two_smul]

/-- The exponent of a leaf between two holes does not depend on its direction. -/
theorem orbitExp_rev_lastSwitch {s : (E × Bool) × ℤ} (hs : s ∈ l.initial) :
    orbitExp l (l.rev (l.lastSwitch s)) (l.lastTime (l.rev (l.lastSwitch s)) + 1) =
      orbitExp l s (l.lastTime s + 1) := by
  rw [(rev_lastSwitch_mem_initial l hs).2.1]
  unfold orbitExp
  refine (Finset.sum_congr rfl fun i hi => ?_).trans
    (Finset.sum_range_reflect (fun i => mainExp l (l.next^[i] s)) (l.lastTime s + 1))
  have hi' : i ≤ l.lastTime s := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have h1 := next_iterate_rev l i (l.next^[l.lastTime s - i] s)
  rw [← Function.iterate_add_apply, show i + (l.lastTime s - i) = l.lastTime s by omega] at h1
  rw [show l.lastSwitch s = l.next^[l.lastTime s] s from rfl, h1, mainExp_rev,
    show l.lastTime s + 1 - 1 - i = l.lastTime s - i by omega]

open Classical in
/-- The diagonal pieces of the leaves that join two holes, counted along the leaves from their
first pieces. -/
theorem sum_initial_orbitExp :
    ∑ s ∈ l.initial, orbitExp l s (l.lastTime s + 1) =
      ∑ t ∈ l.switches \ l.closed, mainExp l t := by
  unfold orbitExp
  rw [Finset.sum_sigma', ← Finset.sum_filter_of_ne (p := fun x : (_ : (E × Bool) × ℤ) × ℕ =>
    l.IsSwitch (l.next^[x.2] x.1)) fun x _ hx => by
      by_contra h
      exact hx (mainExp_of_not_isSwitch l h)]
  refine Finset.sum_bij (fun x _ => l.next^[x.2] x.1) ?_ ?_ ?_ fun _ _ => rfl
  · rintro ⟨s, i⟩ hx
    simp only [Finset.mem_filter, Finset.mem_sigma] at hx
    obtain ⟨⟨hs, -⟩, hsw⟩ := hx
    refine Finset.mem_sdiff.2 ⟨(mem_switches l _).2 hsw, fun hc => ?_⟩
    obtain ⟨n, hn, hper⟩ := ((mem_closed_iff l _).1 hc).2
    have h1 : l.next^[n] (l.next^[i] s) = l.next^[i] s := hper
    rw [← Function.iterate_add_apply] at h1
    exact iterate_ne_of_mem_initial l hs (show i < n + i by omega) h1.symm
  · rintro ⟨s, i⟩ hx ⟨t, j⟩ hy hxy
    simp only [Finset.mem_filter, Finset.mem_sigma] at hx hy
    have key : ∀ {s t : (E × Bool) × ℤ} {i j : ℕ}, s ∈ l.initial → t ∈ l.initial → i ≤ j →
        l.next^[i] s = l.next^[j] t → s = t ∧ i = j := by
      intro s t i j hs ht hij he
      rw [show j = i + (j - i) by omega, Function.iterate_add_apply] at he
      have h1 := (next_injective l).iterate i he
      rcases Nat.eq_zero_or_pos (j - i) with h0 | h0
      · rw [h0] at h1
        exact ⟨h1, by omega⟩
      · refine absurd ((isSwitch_rev l t).2 ((mem_initial_iff l t).1 ht).1) ?_
        have h2 := next_iterate_rev l (j - i) t
        rw [← h1, show j - i = j - i - 1 + 1 by omega] at h2
        rw [← h2]
        exact ((mem_initial_iff l s).1 hs).2 _
    rcases le_total i j with hij | hij
    · obtain ⟨rfl, rfl⟩ := key hx.1.1 hy.1.1 hij hxy
      rfl
    · obtain ⟨rfl, rfl⟩ := key hy.1.1 hx.1.1 hij hxy.symm
      rfl
  · intro t ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_sdiff.1 ht
    rw [mem_switches] at ht1
    rcases mem_closed_or_exists_initial l ht1 with h | ⟨s, hs, T, hT⟩
    · exact absurd h ht2
    · refine ⟨⟨s, T⟩, ?_, hT⟩
      simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range]
      refine ⟨⟨hs, ?_⟩, hT ▸ ht1⟩
      by_contra hlt
      have h1 := (lastTime_spec l hs).2 (T - l.lastTime s - 1)
      rw [show l.lastSwitch s = l.next^[l.lastTime s] s from rfl, ← Function.iterate_add_apply,
        show T - l.lastTime s - 1 + 1 + l.lastTime s = T by omega, hT] at h1
      exact h1 ht1

open Classical in
/-- The exponents of the diagonal pieces of one class of parallel closed leaves. -/
theorem sum_class_mainExp {s : (E × Bool) × ℤ} (hs : s ∈ l.closed) :
    ∑ t ∈ l.closed with routeClass (l.route t) = routeClass (l.route s), mainExp l t =
      2 • (l.mult s • orbitExp l s (Function.minimalPeriod l.next s)) := by
  obtain ⟨P, hp, hmin, hmp, hr⟩ := exists_period_of_mem_closed l hs
  let U := l.closed.filter fun t => l.route t ~r l.route s
  have hrot : ∀ {t : (E × Bool) × ℤ}, t ∈ l.closed →
      ((l.route (l.rev t)) ~r ((l.route t).reverse.map otherEnd)) := by
    intro t ht
    obtain ⟨Q, hq, hmin', -, hr'⟩ := exists_period_of_mem_closed l ht
    rw [hr', (route_eq_orbit l (next_iterate_rev_of_eq l hq) (min_period_rev l hmin')).2]
    exact ⟨1, orbit_rev l hq⟩
  have hsplit : (l.closed.filter fun t => routeClass (l.route t) = routeClass (l.route s)) =
      U ∪ U.image l.rev := by
    ext t
    simp only [U, Finset.mem_union, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨ht, h⟩
      unfold routeClass at h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h, -⟩ | ⟨-, h⟩
      · exact Or.inl ⟨ht, Cycle.coe_eq_coe.1 h⟩
      · rw [Cycle.reverse_coe, Cycle.map_coe, Cycle.coe_eq_coe] at h
        exact Or.inr ⟨l.rev t, ⟨(mult_rev l ht).1, (hrot ht).trans h⟩, rev_rev l t⟩
    · rintro (⟨ht, h⟩ | ⟨u, ⟨hu, h⟩, rfl⟩)
      · refine ⟨ht, ?_⟩
        unfold routeClass
        rw [Cycle.coe_eq_coe.2 h]
      · refine ⟨(mult_rev l hu).1, ?_⟩
        have h1 := hrot (mult_rev l hu).1
        rw [rev_rev] at h1
        unfold routeClass
        rw [Sym2.eq_iff]
        refine Or.inr ⟨?_, ?_⟩
        · rw [Cycle.reverse_coe, Cycle.map_coe, Cycle.coe_eq_coe]
          exact (hrot hu).trans (h.reverse.map _)
        · rw [Cycle.reverse_coe, Cycle.map_coe, Cycle.coe_eq_coe]
          exact h1.symm.trans h
  have hdisj : Disjoint U (U.image l.rev) := by
    refine Finset.disjoint_left.2 fun t ht ht' => ?_
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ht'
    simp only [U, Finset.mem_filter] at ht hu
    obtain ⟨Q, hq, hmin', -, hr'⟩ := exists_period_of_mem_closed l hu.1
    obtain ⟨m, hm⟩ := hu.2.trans ht.2.symm
    rw [(route_eq_orbit l (next_iterate_rev_of_eq l hq) (min_period_rev l hmin')).2, hr',
      ← orbit_iterate l m hq] at hm
    exact orbit_ne_rev l hq hm
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_image fun x _ y _ h => by
    rw [← rev_rev l x, ← rev_rev l y, h], Finset.sum_congr rfl fun t _ => mainExp_rev l t,
    ← two_smul ℕ]
  congr 1
  let par := l.closed.filter fun t => l.route t = l.route s
  have hpar : ∀ u ∈ par, l.next^[P + 1] u = u ∧ orbit l u P = orbit l s P := by
    intro u hu
    simp only [par, Finset.mem_filter] at hu
    obtain ⟨Q, hq, -, -, hr'⟩ := exists_period_of_mem_closed l hu.1
    have horb := (hr'.symm.trans hu.2).trans hr
    obtain rfl := eq_of_orbit_eq l horb
    exact ⟨hq, horb⟩
  rw [show l.mult s = par.card from rfl, hmp, orbitExp]
  rw [show par.card • ∑ i ∈ Finset.range (P + 1), mainExp l (l.next^[i] s) =
      ∑ x ∈ par ×ˢ Finset.range (P + 1), mainExp l (l.next^[x.2] x.1) by
    rw [Finset.sum_product, Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun i _ =>
      mainExp_iterate_eq l (hpar u hu).1 hp (hpar u hu).2 i, Finset.sum_const]]
  rw [← Finset.sum_filter_of_ne (s := par ×ˢ Finset.range (P + 1))
    (p := fun x => l.IsSwitch (l.next^[x.2] x.1)) fun x _ hx => by
      by_contra h
      exact hx (mainExp_of_not_isSwitch l h)]
  symm
  refine Finset.sum_bij (fun x _ => l.next^[x.2] x.1) ?_ ?_ ?_ fun _ _ => rfl
  · rintro ⟨u, i⟩ hx
    simp only [Finset.mem_filter, Finset.mem_product] at hx
    obtain ⟨hu1, hu2⟩ := hpar u hx.1.1
    have hmem : l.next^[i] u ∈ l.closed := (mem_closed_iff l _).2
      ⟨hx.2, Function.mk_mem_periodicPts P.succ_pos (iterate_periodic l i hu1)⟩
    obtain ⟨hu, hroute⟩ := Finset.mem_filter.1 hx.1.1
    obtain ⟨Q, hq, hmin', -, hr'⟩ := exists_period_of_mem_closed l hu
    obtain rfl := eq_of_orbit_eq l ((hr'.symm.trans hroute).trans hr)
    simp only [U, Finset.mem_filter]
    refine ⟨hmem, ?_⟩
    rw [(route_eq_orbit l (iterate_periodic l i hq) (min_period_iterate l i hmin')).2, hr,
      orbit_iterate l i hq, hu2]
    exact List.IsRotated.symm ⟨i, rfl⟩
  · rintro ⟨u, i⟩ hx ⟨v, j⟩ hy hxy
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx hy
    have key : ∀ {u v : (E × Bool) × ℤ} {i j : ℕ}, u ∈ par → v ∈ par → i ≤ j → j < P + 1 →
        l.next^[i] u = l.next^[j] v → u = v ∧ i = j := by
      intro u v i j hu hv hij hj he
      rw [show j = i + (j - i) by omega, Function.iterate_add_apply] at he
      have h1 := (next_injective l).iterate i he
      have h2 := orbit_aperiodic l (hpar v hv).1 (m := j - i)
        (by rw [← h1, (hpar u hu).2, (hpar v hv).2])
      rcases Nat.eq_zero_or_pos (j - i) with h0 | h0
      · exact ⟨h1.trans h2, by omega⟩
      · obtain ⟨hv', hroute⟩ := Finset.mem_filter.1 hv
        obtain ⟨Q, hq, hmin', -, hr'⟩ := exists_period_of_mem_closed l hv'
        obtain rfl := eq_of_orbit_eq l ((hr'.symm.trans hroute).trans hr)
        exact absurd (show l.next^[j - i - 1 + 1] v = v by
          rw [show j - i - 1 + 1 = j - i by omega]; exact h2) (hmin' (j - i - 1) (by omega))
    rcases le_total i j with hij | hij
    · obtain ⟨rfl, rfl⟩ := key hx.1.1 hy.1.1 hij hy.1.2 hxy
      rfl
    · obtain ⟨rfl, rfl⟩ := key hy.1.1 hx.1.1 hij hx.1.2 hxy.symm
      rfl
  · intro t ht
    simp only [U, Finset.mem_filter] at ht
    obtain ⟨Q, hq, hmin', -, hr'⟩ := exists_period_of_mem_closed l ht.1
    obtain ⟨k, hk⟩ := ht.2
    rw [hr', hr, ← orbit_iterate l k hq] at hk
    obtain rfl := eq_of_orbit_eq l hk
    have hsw : l.IsSwitch (l.next^[k] t) :=
      (isSwitch_iterate_iff l (iterate_periodic l k hq) hp hk 0).2 ((mem_closed_iff l s).1 hs).1
    have hcl : l.next^[k] t ∈ par := by
      simp only [par, Finset.mem_filter]
      refine ⟨(mem_closed_iff l _).2
        ⟨hsw, Function.mk_mem_periodicPts Q.succ_pos (iterate_periodic l k hq)⟩, ?_⟩
      rw [(route_eq_orbit l (iterate_periodic l k hq) (min_period_iterate l k hmin')).2, hr, hk]
    obtain ⟨i, hi, hi2⟩ : ∃ i < Q + 1, l.next^[i] (l.next^[k] t) = t := by
      refine ⟨((Q + 1) * (k + 1) - k) % (Q + 1), Nat.mod_lt _ Q.succ_pos, ?_⟩
      rw [Function.IsPeriodicPt.iterate_mod_apply
        (show Function.IsPeriodicPt l.next (Q + 1) (l.next^[k] t) from iterate_periodic l k hq),
        ← Function.iterate_add_apply]
      have hle : k + 1 ≤ (Q + 1) * (k + 1) := Nat.le_mul_of_pos_left _ Q.succ_pos
      rw [show (Q + 1) * (k + 1) - k + k = (Q + 1) * (k + 1) by omega]
      exact Function.IsPeriodicPt.mul_const
        (show Function.IsPeriodicPt l.next (Q + 1) t from hq) (k + 1)
    refine ⟨(l.next^[k] t, i), ?_, hi2⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨hcl, hi⟩, hi2.symm ▸ ((mem_closed_iff l t).1 ht.1).1⟩

open Classical in
/-- **Representatives of the curves and their monomial.** The classes of parallel closed leaves
and the leaves that join two holes have representatives such that the exponents of the main
states along them, with the weights of the classes, add up to the coordinates. -/
theorem exists_reps : ∃ R W : Finset ((E × Bool) × ℤ),
    (R ⊆ l.closed ∧ Set.InjOn (fun s => routeClass (l.route s)) R ∧
      R.image (fun s => routeClass (l.route s)) = l.closed.image fun s => routeClass (l.route s)) ∧
    (W ⊆ l.initial ∧ Set.InjOn (fun s => s(s, l.rev (l.lastSwitch s))) W ∧
      W.image (fun s => s(s, l.rev (l.lastSwitch s))) =
        l.initial.image fun s => s(s, l.rev (l.lastSwitch s))) ∧
    ∑ s ∈ R, l.mult s • orbitExp l s (Function.minimalPeriod l.next s) +
      ∑ s ∈ W, orbitExp l s (l.lastTime s + 1) = l.coord := by
  obtain ⟨R, hR, hRinj, hRimg⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn
    (f := fun s => routeClass (l.route s)) (l.closed : Set ((E × Bool) × ℤ))
    (l.closed.image fun s => routeClass (l.route s)) (by
      rw [Finset.coe_image]; exact Set.surjOn_image _ _)
  obtain ⟨W, hW, hWinj, hWimg⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn
    (f := fun s => s(s, l.rev (l.lastSwitch s))) (l.initial : Set ((E × Bool) × ℤ))
    (l.initial.image fun s => s(s, l.rev (l.lastSwitch s))) (by
      rw [Finset.coe_image]; exact Set.surjOn_image _ _)
  refine ⟨R, W, ⟨fun s hs => hR hs, hRinj, hRimg⟩, ⟨fun s hs => hW hs, hWinj, hWimg⟩, ?_⟩
  have hclosed : ∑ t ∈ l.closed, mainExp l t =
      2 • ∑ s ∈ R, l.mult s • orbitExp l s (Function.minimalPeriod l.next s) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun t => routeClass (l.route t))
      (t := R.image fun s => routeClass (l.route s)) (fun t ht => by
        rw [hRimg]; exact Finset.mem_image_of_mem _ ht),
      Finset.sum_image hRinj, Finset.smul_sum]
    exact Finset.sum_congr rfl fun s hs => sum_class_mainExp l (hR hs)
  have harc : ∑ t ∈ l.switches \ l.closed, mainExp l t =
      2 • ∑ s ∈ W, orbitExp l s (l.lastTime s + 1) := by
    rw [← sum_initial_orbitExp, Finset.smul_sum,
      ← Finset.sum_fiberwise_of_maps_to (g := fun t => s(t, l.rev (l.lastSwitch t)))
      (t := W.image fun s => s(s, l.rev (l.lastSwitch s))) (fun t ht => by
        rw [hWimg]; exact Finset.mem_image_of_mem _ ht),
      Finset.sum_image hWinj]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs' : s ∈ l.initial := hW hs
    obtain ⟨hτ1, -, hτ2⟩ := rev_lastSwitch_mem_initial l hs'
    have hfib : (l.initial.filter fun t => s(t, l.rev (l.lastSwitch t)) =
        s(s, l.rev (l.lastSwitch s))) = {s, l.rev (l.lastSwitch s)} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨-, h⟩
        rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h, -⟩
        · exact Or.inl h
        · exact Or.inr h
      · rintro (rfl | rfl)
        · exact ⟨hs', rfl⟩
        · exact ⟨hτ1, by rw [hτ2, Sym2.eq_swap]⟩
    rw [hfib, Finset.sum_pair (rev_lastSwitch_ne l).symm, orbitExp_rev_lastSwitch l hs', two_smul]
  have htot := sum_switches_mainExp l
  rw [← Finset.sum_sdiff (show l.closed ⊆ l.switches from Finset.filter_subset _ _), harc,
    hclosed, ← smul_add, add_comm] at htot
  funext e
  have := congrFun htot e
  simp only [Pi.smul_apply, Pi.add_apply, nsmul_eq_mul, Nat.cast_ofNat] at this ⊢
  linarith

end ConjectureProofs.FGDuality.IXStates
