/-
Sums over the curves of a path that do not change at walls.
-/
import Canon.Lemmas.BareCurves.Walls

/-!
# Sums at the ends of a path of curves

The sum over the curves of a path is the same at both ends of the path, if the curves that are not
good are isolated at their time and do not change the sum, while each compact set of good curves has
an index.

## Main definitions

* `BareCurves.IsCompactIn S K`: compact sets of curves of the path `S`.
* `BareCurves.IsIndexOn S K W I`: the sum over the curves in `K`, also where they are not regular.
* `BareCurves.HasSumOver W T s R x`: the sum over the curves in `R` at the time `s` is `x`.
* `BareCurves.IsSeparatedPath S`: continuous functions separate the curves.

## Main results

* `BareCurves.IsCompactIn.exists_isIndexOn`: the indices of finitely many parts add up.
* `BareCurves.IsCompactPath.exists_isListFor`: the curves that are not good are finitely many.
* `BareCurves.IsCompactPath.exists_wall`: the curves that are not good lie in a wall.
* `BareCurves.IsCompactPath.sum_eq_sum`: **the sums at both ends are equal**.
-/

open Filter Function Set SkeinCount Topology TopologicalSpace

noncomputable section

namespace BareCurves

/-- A function with infinitely many values on `K` avoids each value along an ultrafilter on `K`. -/
theorem exists_ultrafilter_of_infinite {α β : Type*} {f : α → β} {K : Set α}
    (h : (f '' K).Infinite) : ∃ l : Ultrafilter α, K ∈ l ∧ ∀ y, ∀ᶠ x in l, f x ≠ y := by
  have := comap_inf_principal_neBot_of_image_mem (s := K) h.cofinite_inf_principal_neBot
    (mem_inf_of_right (mem_principal_self _))
  have hl := Ultrafilter.of_le (comap f (cofinite ⊓ 𝓟 (f '' K)) ⊓ 𝓟 K)
  exact ⟨_, hl (mem_inf_of_right (mem_principal_self _)), fun y => hl (mem_inf_of_left
    (preimage_mem_comap (mem_inf_of_left (finite_singleton y).compl_mem_cofinite)))⟩

variable {X : Type} [TopologicalSpace X] {L : Set X} (S : ℝ → Set (BareMap L))

/-- The function `f` is constant near each member of `S t`, and zero at those that are not in
`K`. -/
def IsSteadyOn (K : Set (ℝ × BareMap L)) (t : ℝ) (f : ℝ × BareMap L → ℚ) : Prop :=
  ∀ u ∈ S t, (∀ᶠ q in near S t u, f q = f (t, u)) ∧ (f (t, u) ≠ 0 → (t, u) ∈ K)

/-- **An index** on the set `K` for the path `S`: the sum `I f t` of the values of `f` at the curves
at the time `t`, each with its weight, for functions `f` that vanish off `K`.  Here `W t u w` says
that the curve `u` is regular and has the weight `w`.  The index is defined also where curves are
not regular, and does not change with the time. -/
structure IsIndexOn (K : Set (ℝ × BareMap L)) (W : ℝ → BareMap L → ℚ → Prop)
    (I : (ℝ × BareMap L → ℚ) → ℝ → ℚ) : Prop where
  add : ∀ t ∈ Icc (0 : ℝ) 1, ∀ f g, IsSteadyOn S K t f → IsSteadyOn S K t g →
    I (f + g) t = I f t + I g t
  eq_sum : ∀ t ∈ Icc (0 : ℝ) 1, ∀ f, IsSteadyOn S K t f → ∀ R ⊆ S t,
    (∀ v ∈ S t, v ∉ R → f (t, v) = 0) → ∀ (m : ℕ) (u : Fin m → BareMap L) (w : Fin m → ℚ),
      IsListFor R u → (∀ k, W t (u k) (w k)) → I f t = ∑ k, w k * f (t, u k)
  eventually_eq : ∀ t ∈ Icc (0 : ℝ) 1, ∀ f, (∀ᶠ s in 𝓝[Icc 0 1] t, IsSteadyOn S K s f) →
    ∀ᶠ s in 𝓝[Icc 0 1] t, I f s = I f t

/-- The set `K` of curves of the path `S` is **compact**. -/
def IsCompactIn (K : Set (ℝ × BareMap L)) : Prop :=
  ∀ l : Ultrafilter (ℝ × BareMap L), K ∈ l → ∃ q ∈ K, ↑l ≤ near S q.1 q.2

/-- The curves in `R` are regular at the time `s`, finitely many up to isomorphism, and **the sum**
of the values of `T` at them, with their weights, is `x`. -/
def HasSumOver (W : ℝ → BareMap L → ℚ → Prop) (T : ℝ × BareMap L → ℚ) (s : ℝ) (R : Set (BareMap L))
    (x : ℚ) : Prop :=
  ∃ (m : ℕ) (v : Fin m → BareMap L) (w : Fin m → ℚ), IsListFor R v ∧ (∀ k, W s (v k) (w k)) ∧
    ∑ k, w k * T (s, v k) = x

variable {S} {K G U U' : Set (ℝ × BareMap L)} {W : ℝ → BareMap L → ℚ → Prop}
  {T : ℝ × BareMap L → ℚ} {I : (ℝ × BareMap L → ℚ) → ℝ → ℚ} {s t : ℝ}

theorem tendsto_fst_near (t : ℝ) (u : BareMap L) :
    Tendsto Prod.fst (near S t u) (𝓝[Icc 0 1] t) := by
  refine Tendsto.mono_left ?_ (inf_le_left : near S t u ≤ _)
  exact tendsto_iSup.2 fun P => tendsto_map'_iff.2 tendsto_fst

/-- Only the weights of the curves near `u` matter. -/
theorem HasSumNear.mono {W' : ℝ → BareMap L → ℚ → Prop} {u : BareMap L} {x : ℚ}
    (h : HasSumNear S W T t u x)
    (hW : ∀ᶠ q in near S t u, q.1 ≠ t → ∀ c, W q.1 q.2 c → W' q.1 q.2 c) :
    HasSumNear S W' T t u x := by
  obtain ⟨F₀, hF₀, h⟩ := h
  refine ⟨_, inter_mem hF₀ hW, fun F hF hF' => ?_⟩
  filter_upwards [h F hF (hF'.trans inter_subset_left), self_mem_nhdsWithin]
    with s ⟨m, v, w, hv, hw, hx⟩ hs
  exact ⟨m, v, w, hv, fun k => (hF' (hv.1 k).2).2 hs.2 _ (hw k), hx⟩

theorem IsSteadyOn.indicator_inter {f : ℝ × BareMap L → ℚ} (hf : IsSteadyOn S K t f)
    (hU : ∀ u ∈ S t, (t, u) ∈ K → ∀ᶠ q in near S t u, (q ∈ U ↔ (t, u) ∈ U)) :
    IsSteadyOn S (K ∩ U) t (U.indicator f) := fun u hu => by
  by_cases h0 : f (t, u) = 0
  · have h1 : U.indicator f (t, u) = 0 := by
      by_cases h : (t, u) ∈ U
      exacts [(indicator_of_mem h f).trans h0, indicator_of_notMem h f]
    refine ⟨(hf u hu).1.mono fun q hq => ?_, fun h => absurd h1 h⟩
    by_cases h : q ∈ U
    exacts [(indicator_of_mem h f).trans (hq.trans (h0.trans h1.symm)),
      (indicator_of_notMem h f).trans h1.symm]
  · refine ⟨?_, fun h => ⟨(hf u hu).2 h0, mem_of_indicator_ne_zero h⟩⟩
    filter_upwards [(hf u hu).1, hU u hu ((hf u hu).2 h0)] with q hq hq'
    by_cases h : q ∈ U
    · rw [indicator_of_mem h, indicator_of_mem (hq'.1 h), hq]
    · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h (hq'.2 h')]

theorem IsSteadyOn.indicator {f : ℝ × BareMap L → ℚ} (hf : IsSteadyOn S K t f)
    (hU : ∀ u ∈ S t, ∀ᶠ q in near S t u, (q ∈ U ↔ (t, u) ∈ U)) :
    IsSteadyOn S K t (U.indicator f) := fun u hu =>
  (hf.indicator_inter (fun v hv _ => hU v hv) u hu).imp_right fun h h' => (h h').1

/-- What holds near a curve holds at the isomorphic curves. -/
theorem of_isIsomorphic (ht : t ∈ Icc (0 : ℝ) 1) {u v : BareMap L} (hv : v ∈ S t)
    (h : v.IsIsomorphic u) {p : ℝ × BareMap L → Prop} (hp : ∀ᶠ q in near S t u, p q) : p (t, v) :=
  (pure_le_near ht hv).trans (near_le_of_isIsomorphic h) hp

/-- The sums over disjoint sets of curves add up. -/
theorem HasSumOver.iUnion {ι : Type*} [Fintype ι] {R : ι → Set (BareMap L)} {x : ι → ℚ}
    (h : ∀ j, HasSumOver W T s (R j) (x j))
    (hR : ∀ j k, ∀ u ∈ R j, ∀ v ∈ R k, u.IsIsomorphic v → j = k) :
    HasSumOver W T s (⋃ j, R j) (∑ j, x j) := by
  choose m v w hv hw hx using h
  let e := (Fintype.equivFin (Σ j, Fin (m j))).symm
  refine ⟨_, fun k => v (e k).1 (e k).2, fun k => w (e k).1 (e k).2, ⟨fun k => mem_iUnion.2
    ⟨_, (hv _).1 _⟩, fun u hu => ?_⟩, fun k => hw _ _, ?_⟩
  · obtain ⟨j, hu⟩ := mem_iUnion.1 hu
    obtain ⟨k, hk, hk'⟩ := (hv j).2 u hu
    have h1 (q : Σ j, Fin (m j)) : u.IsIsomorphic (v q.1 q.2) ↔ q = ⟨j, k⟩ := by
      refine ⟨fun h => ?_, fun h => h ▸ hk⟩
      obtain ⟨j', k'⟩ := q
      obtain rfl : j = j' := hR j j' u hu _ ((hv j').1 k') h
      rw [hk' k' h]
    exact ⟨e.symm ⟨j, k⟩, (h1 _).2 (e.apply_symm_apply _), fun l hl =>
      (e.symm_apply_eq.2 ((h1 _).1 hl).symm).symm⟩
  · rw [e.sum_comp fun q : Σ j, Fin (m j) => w q.1 q.2 * T (s, v q.1 q.2), Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun j _ => hx j

/-- **The index of the curves off a wall**, together with the sum over the curves in the wall, does
not depend on the wall. -/
theorem IsIndexOn.add_eq_add (hI : IsIndexOn S K W I) (hs : s ∈ Icc (0 : ℝ) 1)
    (hW : ∀ u ∈ S s, ∀ v ∈ S s, u.IsIsomorphic v → ∀ c c', W s u c → W s v c' →
      c * T (s, u) = c' * T (s, v))
    (hU : ∀ u ∈ S s, ∀ᶠ q in near S s u, (q ∈ U ↔ (s, u) ∈ U))
    (hU' : ∀ u ∈ S s, ∀ᶠ q in near S s u, (q ∈ U' ↔ (s, u) ∈ U'))
    (hT : IsSteadyOn S K s (Uᶜ.indicator T)) (hT' : IsSteadyOn S K s (U'ᶜ.indicator T)) {x x' : ℚ}
    (hx : HasSumOver W T s {v | v ∈ S s ∧ (s, v) ∈ U} x)
    (hx' : HasSumOver W T s {v | v ∈ S s ∧ (s, v) ∈ U'} x') :
    I (Uᶜ.indicator T) s + x = I (U'ᶜ.indicator T) s + x' := by
  obtain ⟨m, v, w, hv, hw, rfl⟩ := hx
  obtain ⟨m', v', w', hv', hw', rfl⟩ := hx'
  have hc {U : Set (ℝ × BareMap L)} (hU : ∀ u ∈ S s, ∀ᶠ q in near S s u, (q ∈ U ↔ (s, u) ∈ U)) :
      ∀ u ∈ S s, ∀ᶠ q in near S s u, (q ∈ Uᶜ ↔ (s, u) ∈ Uᶜ) :=
    fun u hu => (hU u hu).mono fun q hq => not_congr hq
  have h1 := hI.add s hs _ _ (hT.indicator hU') (hT.indicator (hc hU'))
  have h2 := hI.add s hs _ _ (hT'.indicator hU) (hT'.indicator (hc hU))
  rw [indicator_self_add_compl] at h1 h2
  have h3 := hI.eq_sum s hs _ (hT.indicator hU') {v | v ∈ S s ∧ (s, v) ∈ U'} (fun v hv => hv.1)
    (fun v hv h => indicator_of_notMem (fun h' => h ⟨hv, h'⟩) _) m' v' w' hv' hw'
  have h4 := hI.eq_sum s hs _ (hT'.indicator hU) {v | v ∈ S s ∧ (s, v) ∈ U} (fun v hv => hv.1)
    (fun v hv h => indicator_of_notMem (fun h' => h ⟨hv, h'⟩) _) m v w hv hw
  have h5 : U'ᶜ.indicator (Uᶜ.indicator T) = Uᶜ.indicator (U'ᶜ.indicator T) := by
    rw [indicator_indicator, indicator_indicator, inter_comm]
  have h6 : ∑ k, w k * U'.indicator T (s, v k) = ∑ j, w' j * U.indicator T (s, v' j) := by
    have h7 {c : ℚ} {U : Set (ℝ × BareMap L)} {u : BareMap L} (h : c * U.indicator T (s, u) ≠ 0) :
        (s, u) ∈ U := not_not.1 fun h' => h (by rw [indicator_of_notMem h', mul_zero])
    have h8 (k) (h : (s, v k) ∈ U') : ∃ j, (v k).IsIsomorphic (v' j) :=
      (hv'.2 _ ⟨(hv.1 k).1, h⟩).exists
    have h9 {k j} (h : (v k).IsIsomorphic (v' j)) : (s, v k) ∈ U' ∧ (s, v' j) ∈ U :=
      ⟨(of_isIsomorphic hs (hv.1 k).1 h (hU' _ (hv'.1 j).1)).2 (hv'.1 j).2,
        (of_isIsomorphic hs (hv'.1 j).1 ((isomorphism L).symm h) (hU _ (hv.1 k).1)).2 (hv.1 k).2⟩
    refine Finset.sum_bij_ne_zero (fun k _ h => (h8 k (h7 h)).choose)
      (fun _ _ _ => Finset.mem_univ _) (fun k _ hk k' _ hk' h => ?_) (fun j _ hj => ?_)
      fun k _ hk => ?_
    · exact (hv.2 _ (hv.1 k)).unique ((isomorphism L).refl _) ((isomorphism L).trans
        (h8 k (h7 hk)).choose_spec (h ▸ (isomorphism L).symm (h8 k' (h7 hk')).choose_spec))
    · obtain ⟨k, hk, -⟩ := hv.2 _ ⟨(hv'.1 j).1, h7 hj⟩
      have hk := (isomorphism L).symm hk
      have h10 : w k * U'.indicator T (s, v k) ≠ 0 := by
        rwa [indicator_of_mem (h9 hk).1, hW _ (hv.1 k).1 _ (hv'.1 _).1 hk _ _ (hw k) (hw' j),
          ← indicator_of_mem (h9 hk).2 T]
      exact ⟨k, Finset.mem_univ _, h10, (hv'.2 _ ⟨(hv.1 k).1, h7 h10⟩).unique
        (h8 k (h7 h10)).choose_spec hk⟩
    · have h10 := (h8 k (h7 hk)).choose_spec
      rw [indicator_of_mem (h9 h10).1, indicator_of_mem (h9 h10).2]
      exact hW _ (hv.1 k).1 _ (hv'.1 _).1 h10 _ _ (hw k) (hw' _)
  have h7 {U U' : Set (ℝ × BareMap L)} {m : ℕ} {v : Fin m → BareMap L} (w : Fin m → ℚ)
      (h : ∀ k, (s, v k) ∈ U) : ∑ k, w k * T (s, v k) = ∑ k, w k * U'.indicator T (s, v k) +
        ∑ k, w k * U.indicator (U'ᶜ.indicator T) (s, v k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [indicator_of_mem (h k), ← mul_add, ← Pi.add_apply, indicator_self_add_compl]
  rw [h7 (U' := U') w fun k => (hv.1 k).2, h7 (U' := U) w' fun k => (hv'.1 k).2]
  rw [h5] at h1
  linarith

/-- **Indices add up**: if the function `χ` is constant near each curve in the compact set `K`, and
the parts of `K` with one value of `χ` have an index, then so does `K`. -/
theorem IsCompactIn.exists_isIndexOn {ι : Type*} (hK : IsCompactIn S K) {χ : ℝ × BareMap L → ι}
    (hχ : ∀ q ∈ K, ∀ᶠ q' in near S q.1 q.2, χ q' = χ q)
    (h : ∀ x, IsCompactIn S (K ∩ χ ⁻¹' {x}) → ∃ I, IsIndexOn S (K ∩ χ ⁻¹' {x}) W I) :
    ∃ I, IsIndexOn S K W I := by
  classical
  have hfin : (χ '' K).Finite := not_not.1 fun hfin => by
    obtain ⟨l, hlK, hl⟩ := exists_ultrafilter_of_infinite hfin
    obtain ⟨q, hq, hlq⟩ := hK l hlK
    obtain ⟨q', h1, h2⟩ := l.nonempty_of_mem (inter_mem (hl (χ q)) (hlq (hχ q hq)))
    exact h1 h2
  choose I hI using fun x => h x fun l hl => by
    obtain ⟨q, hq, hlq⟩ := hK l (mem_of_superset hl inter_subset_left)
    obtain ⟨q', h1, h2⟩ := l.nonempty_of_mem (inter_mem hl (hlq (hχ q hq)))
    exact ⟨q, ⟨hq, h2.symm.trans h1.2⟩, hlq⟩
  have hs {t : ℝ} {f : ℝ × BareMap L → ℚ} (hf : IsSteadyOn S K t f) (x : ι) :
      IsSteadyOn S (K ∩ χ ⁻¹' {x}) t ((χ ⁻¹' {x}).indicator f) :=
    hf.indicator_inter fun u _ huK => (hχ _ huK).mono fun q hq => by
      simp only [mem_preimage, hq]
  refine ⟨fun f t => ∑ x ∈ hfin.toFinset, I x ((χ ⁻¹' {x}).indicator f) t,
    fun t ht f g hf hg => ?_, fun t ht f hf R hR hR' m u w hu hw => ?_, fun t ht f hf => ?_⟩
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← (hI x).add t ht _ _ (hs hf x) (hs hg x), ← indicator_add']
  · have h1 (x) := (hI x).eq_sum t ht _ (hs hf x) R hR (fun v hv hv' => by
      rw [indicator_apply, hR' v hv hv', ite_self]) m u w hu hw
    simp only [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    by_cases h0 : f (t, u k) = 0
    · simp [indicator_apply, h0]
    · have h2 : χ (t, u k) ∈ hfin.toFinset :=
        hfin.mem_toFinset.2 (mem_image_of_mem _ ((hf _ (hR (hu.1 k))).2 h0))
      simp [indicator_apply, h2]
  · have h1 (x) := (hI x).eventually_eq t ht _ (hf.mono fun s hs' => hs hs' x)
    filter_upwards [(eventually_all_finset hfin.toFinset).2 fun x _ => h1 x] with s hs
    exact Finset.sum_congr rfl hs

variable (S) in
/-- The curves of the path `S` are **separated**: a function that is constant near each curve at the
time `t` extends to a continuous function of all curves. -/
def IsSeparatedPath : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, ∀ (g : BareMap L → ℝ) (r : ℝ), (∀ u, |g u| ≤ r) →
    (∀ u ∈ S t, ∀ᶠ q in near S t u, q.1 = t → g q.2 = g u) → ∃ h : ℝ × BareMap L → ℝ,
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ S s, Tendsto h (near S s u) (𝓝 (h (s, u)))) ∧
        ∀ u ∈ S t, h (t, u) = g u

/-- **The curves that are not good are finitely many** at each time, if they are isolated among each
other. -/
theorem IsCompactPath.exists_isListFor (hS : IsCompactPath S) (ht : t ∈ Icc (0 : ℝ) 1)
    (hG : ∀ u ∈ S t, (t, u) ∈ G → ∀ᶠ q in near S t u, q ∈ G)
    (hiso : ∀ u ∈ S t, (t, u) ∉ G → ∀ᶠ q in near S t u, q.1 = t → q ∉ G → q.2.IsIsomorphic u) :
    ∃ (m : ℕ) (b : Fin m → BareMap L), IsListFor {u | u ∈ S t ∧ (t, u) ∉ G} b := by
  refine BareCurves.exists_isListFor (not_not.1 fun hfin => ?_)
  obtain ⟨l, hlB, hl⟩ := exists_ultrafilter_of_infinite hfin
  obtain ⟨u, hu, hlu⟩ := hS t ht (l.map fun v => (t, v))
    (tendsto_map'_iff.2 (tendsto_const_nhdsWithin ht))
    (eventually_map.2 (mem_of_superset hlB fun v hv => hv.1))
  by_cases huG : (t, u) ∈ G
  · obtain ⟨v, hv, hv'⟩ := l.nonempty_of_mem (inter_mem hlB (hlu (hG u hu huG)))
    exact hv.2 hv'
  · obtain ⟨v, hv, hvB, hv'⟩ := l.nonempty_of_mem (inter_mem (hl (Quotient.mk _ u))
      (inter_mem hlB (hlu (hiso u hu huG))))
    exact hv (Quotient.sound (hv' rfl hvB.2))

/-- **A wall** for the curves that are not good at the time `t`: near this time the curves off the
wall are good, and the sum over the curves in the wall does not change. -/
theorem IsCompactPath.exists_wall (hS : IsCompactPath S) (hS' : IsSeparatedPath S)
    (ht : t ∈ Icc (0 : ℝ) 1) (hG : ∀ u ∈ S t, (t, u) ∈ G → ∀ᶠ q in near S t u, q ∈ G)
    (hiso : ∀ u ∈ S t, (t, u) ∉ G → ∀ᶠ q in near S t u, q.1 = t → q.2.IsIsomorphic u)
    (hx : ∀ u ∈ S t, (t, u) ∉ G → ∃ x, HasSumNear S W T t u x ∧
      (t ∈ ({0, 1} : Set ℝ) → ∃ c, W t u c ∧ c * T (t, u) = x)) :
    ∃ (U : Set (ℝ × BareMap L)) (x : ℚ), ∀ᶠ s in 𝓝[Icc 0 1] t,
      (∀ u ∈ S s, ∀ᶠ q in near S s u, (q ∈ U ↔ (s, u) ∈ U)) ∧
      (∀ u ∈ S s, (s, u) ∉ U → (s, u) ∈ G) ∧
      ((s = t → t ∈ ({0, 1} : Set ℝ)) → HasSumOver W T s {v | v ∈ S s ∧ (s, v) ∈ U} x) := by
  classical
  obtain ⟨m, b, hb⟩ := hS.exists_isListFor ht hG fun u hu huG =>
    (hiso u hu huG).mono fun q hq hqt _ => hq hqt
  -- a continuous function that tells these curves from all others
  let g (u : BareMap L) : ℝ := ∑ k, if u.IsIsomorphic (b k) then (k : ℝ) + 1 else 0
  have hg (k : Fin m) {u} (h : u.IsIsomorphic (b k)) : g u = k + 1 := by
    refine (Finset.sum_eq_single k (fun j _ hj => if_neg fun h' => hj ?_)
      fun h => absurd (Finset.mem_univ _) h).trans (if_pos h)
    exact (hb.2 _ (hb.1 k)).unique ((isomorphism L).trans ((isomorphism L).symm h) h')
      ((isomorphism L).refl _)
  have hgG {u} (hu : u ∈ S t) (huG : (t, u) ∈ G) : g u = 0 :=
    Finset.sum_eq_zero fun k _ => if_neg fun hk => (hb.1 k).2
      (of_isIsomorphic ht (hb.1 k).1 ((isomorphism L).symm hk) (hG u hu huG))
  obtain ⟨h, hh, hhg⟩ := hS' t ht g (∑ k : Fin m, ((k : ℝ) + 1))
    (fun u => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => by
      split_ifs
      · exact (abs_of_nonneg (by positivity)).le
      · rw [abs_zero]
        positivity)) fun u hu => by
    by_cases huG : (t, u) ∈ G
    · filter_upwards [hG u hu huG, mem_inf_of_right (mem_principal_self _)]
      rintro ⟨s, v⟩ hv hv' rfl
      rw [hgG hv' hv, hgG hu huG]
    · obtain ⟨k, hk, -⟩ := hb.2 u ⟨hu, huG⟩
      filter_upwards [hiso u hu huG] with q hq hqt
      rw [hg k hk, hg k ((isomorphism L).trans (hq hqt) hk)]
  choose x hx hxt using fun k => hx (b k) (hb.1 k).1 (hb.1 k).2
  choose F₀ hF₀ hx using hx
  let F (k : Fin m) : Set (ℝ × BareMap L) := F₀ k ∩ {q | |h q - (k + 1)| < 1 / 2}
  have hF (k) : F k ∈ near S t (b k) := inter_mem (hF₀ k) ((hh t ht _ (hb.1 k).1).eventually
    ((isOpen_lt (f := fun z : ℝ => |z - (k + 1)|) (by fun_prop) continuous_const).mem_nhds (by
      simp [hhg _ (hb.1 k).1, hg k ((isomorphism L).refl _)])))
  refine ⟨{q | 1 / 2 < h q}, ∑ k, x k, ?_⟩
  have h1 : ∀ᶠ s in 𝓝[Icc 0 1] t, ∀ u ∈ S s, h (s, u) < 1 / 2 ∧ (s, u) ∈ G ∨ ∃ k, (s, u) ∈ F k := by
    refine hS.eventually_forall ht (p := fun q => h q < 1 / 2 ∧ q ∈ G ∨ ∃ k, q ∈ F k) fun u hu => ?_
    by_cases huG : (t, u) ∈ G
    · have h2 := (hh t ht u hu).eventually (Iio_mem_nhds (show h (t, u) < 1 / 2 by
        rw [hhg u hu, hgG hu huG]
        norm_num))
      filter_upwards [h2, hG u hu huG] with q hq hq' using .inl ⟨hq, hq'⟩
    · obtain ⟨k, hk, -⟩ := hb.2 u ⟨hu, huG⟩
      exact mem_of_superset (near_le_of_isIsomorphic hk (hF k)) fun q hq => .inr ⟨k, hq⟩
  have h2 := eventually_nhdsWithin_iff.1
    (eventually_all.2 fun k => hx k (F k) (hF k) inter_subset_left)
  filter_upwards [h1, nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with s h3 h4 hs
  have hk {k : Fin m} {q} (hq : q ∈ F k) : 1 / 2 < h q := by
    have h5 := (abs_lt.1 (show |h q - (k + 1)| < 1 / 2 from hq.2)).1
    have h6 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
    linarith
  refine ⟨fun u hu => ?_, fun u hu huU => ?_, fun hst => ?_⟩
  · rcases h3 u hu with ⟨h5, -⟩ | ⟨k, h5⟩
    · exact ((hh s hs u hu).eventually (Iio_mem_nhds h5)).mono fun q hq =>
        iff_of_false (not_lt.2 (le_of_lt hq)) (not_lt.2 h5.le)
    · exact ((hh s hs u hu).eventually (Ioi_mem_nhds (hk h5))).mono fun q hq =>
        iff_of_true hq (hk h5)
  · exact (h3 u hu).elim (fun h => h.2) fun ⟨k, h5⟩ => absurd (hk h5) huU
  · by_cases hst' : s = t
    · subst hst'
      choose c hc hcx using fun k => hxt k (hst rfl)
      refine ⟨m, b, c, ?_, hc, Finset.sum_congr rfl fun k _ => hcx k⟩
      convert hb using 1
      refine ext fun v => and_congr_right fun hv => ?_
      show 1 / 2 < h (s, v) ↔ (s, v) ∉ G
      refine ⟨fun h5 h6 => ?_, fun h5 => ?_⟩
      · rw [hhg v hv, hgG hv h6] at h5
        norm_num at h5
      · exact (h3 v hv).elim (fun h6 => absurd h6.2 h5) fun ⟨k, h6⟩ => hk h6
    · convert HasSumOver.iUnion (h4 ⟨hs, hst'⟩) fun j k u hu v hv huv => ?_ using 1
      · refine ext fun v => ?_
        rw [mem_iUnion]
        exact ⟨fun ⟨hv, h5⟩ => (h3 v hv).elim (fun h6 => absurd h5 (not_lt.2 h6.1.le))
          fun ⟨k, h6⟩ => ⟨k, hv, h6⟩, fun ⟨k, hv, h5⟩ => ⟨hv, hk h5⟩⟩
      · have h5 : h (s, u) = h (s, v) := tendsto_nhds_unique ((hh s hs u hu.1).mono_left
          ((pure_le_near hs hv.1).trans (near_le_of_isIsomorphic ((isomorphism L).symm huv))))
            (tendsto_pure_nhds _ _)
        have h6 := abs_lt.1 (show |h (s, u) - (j + 1)| < 1 / 2 from hu.2.2)
        have h7 := abs_lt.1 (show |h (s, v) - (k + 1)| < 1 / 2 from hv.2.2)
        rw [h5] at h6
        have h8 : (j : ℝ) < k + 1 := by linarith
        have h9 : (k : ℝ) < j + 1 := by linarith
        have h8 : (j : ℕ) < k + 1 := by exact_mod_cast h8
        have h9 : (k : ℕ) < j + 1 := by exact_mod_cast h9
        exact Fin.ext (by omega)

/-- **The sums at both ends of a path are equal**, if each compact set of good curves has an index,
and the function `T` is constant near these curves, while the other curves are isolated at their
time, and do not change the sum. -/
theorem IsCompactPath.sum_eq_sum (hS : IsCompactPath S) (hS' : IsSeparatedPath S)
    (hG : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ S t, (t, u) ∈ G → ∀ᶠ q in near S t u, q ∈ G ∧ T q = T (t, u))
    (HI : ∀ K ⊆ {q ∈ G | q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ S q.1}, IsCompactIn S K →
      ∃ I, IsIndexOn S K W I)
    (hW : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ S s, ∀ v ∈ S s, u.IsIsomorphic v → ∀ c c', W s u c →
      W s v c' → c * T (s, u) = c' * T (s, v))
    (hiso : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ S t, (t, u) ∉ G →
      ∀ᶠ q in near S t u, q.1 = t → q.2.IsIsomorphic u)
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ S t, (t, u) ∉ G → ∃ x, HasSumNear S W T t u x ∧
      (t ∈ ({0, 1} : Set ℝ) → ∃ c, W t u c ∧ c * T (t, u) = x))
    {m n : ℕ} {u : Fin m → BareMap L} {v : Fin n → BareMap L} {w : Fin m → ℚ} {w' : Fin n → ℚ}
    (hu : IsListFor (S 0) u) (hv : IsListFor (S 1) v) (hw : ∀ k, W 0 (u k) (w k))
    (hw' : ∀ k, W 1 (v k) (w' k)) :
    ∑ k, w k * T (0, u k) = ∑ k, w' k * T (1, v k) := by
  have h1 (t : Icc (0 : ℝ) 1) : ∃ (U : Set (ℝ × BareMap L)) (x : ℚ), ∃ δ > (0 : ℝ),
      ∀ s ∈ Icc (0 : ℝ) 1, |s - t| < 2 * δ →
        (∀ u ∈ S s, ∀ᶠ q in near S s u, (q ∈ U ↔ (s, u) ∈ U)) ∧
        (∀ u ∈ S s, (s, u) ∉ U → (s, u) ∈ G) ∧
        ((s = t → (t : ℝ) ∈ ({0, 1} : Set ℝ)) → HasSumOver W T s {v | v ∈ S s ∧ (s, v) ∈ U} x) := by
    obtain ⟨U, x, h⟩ := hS.exists_wall hS' t.2
      (fun u hu h => (hG t t.2 u hu h).mono fun q hq => hq.1) (hiso t t.2) (hx t t.2)
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhdsWithin_iff.1 h
    exact ⟨U, x, ε / 2, half_pos hε, fun s hs hst => h ⟨show |s - t| < ε by linarith, hs⟩⟩
  choose U x δ hδ hU using h1
  obtain ⟨A, -, hA⟩ := isCompact_univ.elim_nhds_subcover
    (fun t : Icc (0 : ℝ) 1 => Metric.ball t (δ t)) fun t _ => Metric.ball_mem_nhds t (hδ t)
  have hA (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ∃ t ∈ A, |s - t| < δ t := by
    obtain ⟨t, ht, hst⟩ := mem_iUnion₂.1 (hA (mem_univ ⟨s, hs⟩))
    exact ⟨t, ht, hst⟩
  let K : Set (ℝ × BareMap L) :=
    ⋃ t ∈ A, {q | q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ S q.1 ∧ |q.1 - t| ≤ δ t ∧ q ∉ U t}
  obtain ⟨I, hI⟩ : ∃ I, IsIndexOn S K W I := by
    refine HI K (fun q hq => ?_) fun l hl => ?_
    · obtain ⟨t, ht, h1, h2, h3, h4⟩ := mem_iUnion₂.1 hq
      exact ⟨(hU t _ h1 (by linarith [hδ t])).2.1 _ h2 h4, h1, h2⟩
    · obtain ⟨t, ht, hl⟩ := (Ultrafilter.finite_biUnion_mem_iff A.finite_toSet).1 hl
      have h3 : ∀ᶠ q : ℝ × BareMap L in l, q.1 ∈ Icc (0 : ℝ) 1 :=
        mem_of_superset hl fun q hq => hq.1
      obtain ⟨s, hs, hls⟩ := isCompact_Icc.ultrafilter_le_nhds (l.map Prod.fst)
        (le_principal_iff.2 h3)
      obtain ⟨u, hu, hlu⟩ := hS s hs l (tendsto_nhdsWithin_iff.2 ⟨hls, h3⟩)
        (mem_of_superset hl fun q hq => hq.2.1)
      have hst : |s - t| ≤ δ t := le_of_tendsto (f := fun q : ℝ × BareMap L => |q.1 - t|) (x := ↑l)
        ((tendsto_id'.2 hls).sub_const _).abs (mem_of_superset hl fun q hq => hq.2.2.1)
      refine ⟨(s, u), mem_iUnion₂.2 ⟨t, ht, hs, hu, hst, fun huU => ?_⟩, hlu⟩
      obtain ⟨q, hq, hq'⟩ := Filter.nonempty_of_mem (inter_mem hl
        (hlu ((hU t s hs (by linarith [hδ t])).1 u hu)))
      exact hq.2.2.2 (hq'.2 huU)
  have hT {t : Icc (0 : ℝ) 1} (ht : t ∈ A) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hst : |s - t| < δ t) :
      IsSteadyOn S K s ((U t)ᶜ.indicator T) := by
    obtain ⟨h1, h2, -⟩ := hU t s hs (by linarith [hδ t])
    intro u hu
    by_cases huU : (s, u) ∈ U t
    · rw [indicator_of_notMem (not_not.2 huU)]
      exact ⟨(h1 u hu).mono fun q hq => indicator_of_notMem (not_not.2 (hq.2 huU)) _,
        fun h => absurd rfl h⟩
    · rw [indicator_of_mem (show (s, u) ∈ (U t)ᶜ from huU)]
      refine ⟨?_, fun _ => mem_iUnion₂.2 ⟨t, ht, hs, hu, hst.le, huU⟩⟩
      filter_upwards [h1 u hu, hG s hs u hu (h2 u hu huU)] with q hq hq'
      rw [indicator_of_mem (show q ∈ (U t)ᶜ from fun h => huU (hq.1 h)), hq'.2]
  choose! τ hτ hτδ using hA
  let y (s : ℝ) : ℚ := I ((U (τ s))ᶜ.indicator T) s + x (τ s)
  have hy {t : Icc (0 : ℝ) 1} (ht : t ∈ A) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hst : |s - t| < δ t)
      (hsA : ∀ t ∈ A, s = t → (t : ℝ) ∈ ({0, 1} : Set ℝ)) :
      y s = I ((U t)ᶜ.indicator T) s + x t := by
    obtain ⟨h1, -, h2⟩ := hU t s hs (by linarith [hδ t])
    obtain ⟨h3, -, h4⟩ := hU (τ s) s hs (by linarith [hδ (τ s), hτδ s hs])
    exact hI.add_eq_add hs (hW s hs) h3 h1 (hT (hτ s hs) hs (hτδ s hs)) (hT ht hs hst)
      (h4 (hsA _ (hτ s hs))) (h2 (hsA _ ht))
  have key : y 0 = y 1 := by
    refine isPreconnected_Icc.induction₂ (fun s s' => y s = y s') (fun s hs => ?_)
      (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) (left_mem_Icc.2 zero_le_one)
      (right_mem_Icc.2 zero_le_one)
    have h1 : ((A.image Subtype.val : Finset ℝ) \ {s} : Set ℝ)ᶜ ∈ 𝓝 s :=
      (Finset.finite_toSet _).sdiff.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    have h2 : ∀ᶠ s' in 𝓝[Icc 0 1] s, s' ∈ Icc (0 : ℝ) 1 ∧ |s' - τ s| < δ (τ s) :=
      eventually_mem_nhdsWithin.and (mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt (f := fun s' : ℝ => |s' - τ s|) (by fun_prop) continuous_const).mem_nhds
          (hτδ s hs)))
    filter_upwards [h2, hI.eventually_eq s hs _ (h2.mono fun s' h => hT (hτ s hs) h.1 h.2),
      mem_nhdsWithin_of_mem_nhds h1] with s' h3 h4 h5
    obtain rfl | h6 := eq_or_ne s' s
    · rfl
    · rw [hy (hτ s hs) h3.1 h3.2 fun t ht hst =>
        absurd ⟨Finset.mem_coe.2 (hst ▸ Finset.mem_image_of_mem _ ht), h6⟩ h5, h4]
  have hend {s : ℝ} (hs : s ∈ ({0, 1} : Set ℝ)) {m : ℕ} {u : Fin m → BareMap L} {w : Fin m → ℚ}
      (hu : IsListFor (S s) u) (hw : ∀ k, W s (u k) (w k)) : y s = ∑ k, w k * T (s, u k) := by
    have hs' : s ∈ Icc (0 : ℝ) 1 := by
      rcases hs with rfl | rfl <;> simp
    obtain ⟨h1, -, h2⟩ := hU (τ s) s hs' (by linarith [hδ (τ s), hτδ s hs'])
    have h3 : IsSteadyOn S K s ((univ : Set (ℝ × BareMap L))ᶜ.indicator T) := fun u hu => by simp
    have h4 := hI.add_eq_add hs' (hW s hs') h1 (U' := univ) (fun u hu => by simp)
      (hT (hτ s hs') hs' (hτδ s hs')) h3 (h2 fun h => h ▸ hs) ⟨m, u, w, by simpa using hu, hw, rfl⟩
    refine h4.trans ?_
    rw [hI.eq_sum s hs' _ h3 ∅ (empty_subset _) (fun v hv _ => by simp) 0 Fin.elim0 Fin.elim0
      ⟨fun k => k.elim0, fun v hv => hv.elim⟩ fun k => k.elim0]
    simp
  rw [← hend (by simp) hu hw, ← hend (by simp) hv hw', key]

end BareCurves
