/-
Periodic lifts of two families of cuts and finite sets that witness admissibility.
-/
import Canon.Lemmas.FloerAnalysis.ISO.CutFamily

/-!
# Periodic lifts and witnesses

A periodic lift of two families of cuts is a real lift of the circle map given by an integral
combination of their cut functions, normalised at the base points.  Its value off the cuts, the
lift less the combination, is an integer; for transverse families these values are the periodic
domains.  No transversality is assumed here.  A set `Q` off the cuts is a witness when every
lift with values of one sign on `Q` is trivial.  A witness stays one under isotopies of the two
families that fix it and the base points (homotopy lifting), and a family with crossing numbers
`±1` on paths from the base points to `Q` that miss the other family makes `Q` a witness.

## Main results

* `FloerAnalysis.Isotopy.exists_periodicLift_move`: lifts follow isotopies.
* `FloerAnalysis.Isotopy.IsWitness.move`: witnesses follow isotopies.
* `FloerAnalysis.Isotopy.sum_mul_crossing`: the change of a lift along a path.
* `FloerAnalysis.Isotopy.IsPeriodicLift.coeff_eq_zero_of_crossing`: one coefficient.
* `FloerAnalysis.Isotopy.isWitness_of_crossing`: witnesses from crossing numbers.
-/

open Set Filter Topology unitInterval

namespace FloerAnalysis.Isotopy

variable {X : Type*} [TopologicalSpace X] {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The value of the real function `L` for the coefficients `n`, `m`: `L` less the combination of
the cut functions. -/
def liftValue (F : CutFamily X ι) (G : CutFamily X κ) (n : ι → ℤ) (m : κ → ℤ) (L : X → ℝ)
    (x : X) : ℝ :=
  L x - (F.combo n x + G.combo m x)

/-- The continuous function `L` is a periodic lift, with the coefficients `n`, `m`, of the two
families for the base points `b`: its value is an integer everywhere and zero on `b`. -/
def IsPeriodicLift (F : CutFamily X ι) (G : CutFamily X κ) (b : Set X) (n : ι → ℤ) (m : κ → ℤ)
    (L : C(X, ℝ)) : Prop :=
  (∀ x, ((F.combo n x + G.combo m x : ℝ) : AddCircle (1 : ℝ)) = (L x : AddCircle (1 : ℝ))) ∧
    ∀ y ∈ b, liftValue F G n m L y = 0

/-- The set `Q` is a witness for the two families and the base points `b`: a periodic lift whose
values on `Q` are non-negative has zero coefficients. -/
def IsWitness (F : CutFamily X ι) (G : CutFamily X κ) (b Q : Set X) : Prop :=
  ∀ n m L, IsPeriodicLift F G b n m L → (∀ q ∈ Q, 0 ≤ liftValue F G n m L q) → n = 0 ∧ m = 0

variable {F : CutFamily X ι} {G : CutFamily X κ} {b Q : Set X}

/-- A larger set is still a witness. -/
theorem IsWitness.mono (h : IsWitness F G b Q) {Q' : Set X} (hQ : Q ⊆ Q') :
    IsWitness F G b Q' := fun n m L hL hQ' => h n m L hL fun q hq => hQ' q (hQ hq)

/-- A witness does not depend on the order of the two families. -/
theorem IsWitness.symm (h : IsWitness F G b Q) : IsWitness G F b Q := by
  intro m n L hL hQ
  have hc : ∀ x, F.combo n x + G.combo m x = G.combo m x + F.combo n x := fun x => add_comm _ _
  refine (h n m L ⟨fun x => ?_, fun y hy => ?_⟩ fun q hq => ?_).symm
  · rw [hc]
    exact hL.1 x
  · have := hL.2 y hy
    rw [liftValue] at this ⊢
    rwa [hc]
  · have := hQ q hq
    rw [liftValue] at this ⊢
    rwa [hc]

/-- A periodic lift does not depend on the order of the families. -/
theorem IsPeriodicLift.swap {n : ι → ℤ} {m : κ → ℤ} {L : C(X, ℝ)}
    (h : IsPeriodicLift F G b n m L) : IsPeriodicLift G F b m n L :=
  ⟨fun x => by rw [add_comm (G.combo m x)]; exact h.1 x, fun y hy => by
    rw [liftValue, add_comm (G.combo m y)]
    exact h.2 y hy⟩

/-- The value of a periodic lift is an integer everywhere. -/
theorem IsPeriodicLift.exists_int {n : ι → ℤ} {m : κ → ℤ} {L : C(X, ℝ)}
    (h : IsPeriodicLift F G b n m L) (x : X) : ∃ k : ℤ, liftValue F G n m L x = k := by
  have h0 : ((L x - (F.combo n x + G.combo m x) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub, h.1 x, sub_self]
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff 1).1 h0
  exact ⟨k, by simpa [liftValue] using hk.symm⟩

/-- A continuous function with integral values on a connected space is constant. -/
theorem eq_of_forall_exists_int {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    {v : A → ℝ} (hv : Continuous v) (hi : ∀ a, ∃ k : ℤ, v a = k) (a a' : A) : v a = v a' := by
  choose k hk using hi
  have hkc : Continuous k := by
    refine (Int.isClosedEmbedding_coe_real.isInducing).continuous_iff.2 ?_
    exact hv.congr hk
  rw [hk a, hk a', PreconnectedSpace.constant inferInstance hkc (x := a) (y := a')]

/-- A lift with zero coefficients has value zero everywhere. -/
theorem IsPeriodicLift.value_eq_zero [PreconnectedSpace X] {L : C(X, ℝ)}
    (h : IsPeriodicLift F G b 0 0 L) (hb : b.Nonempty) (x : X) : liftValue F G 0 0 L x = 0 := by
  obtain ⟨y, hy⟩ := hb
  have hv : Continuous (liftValue F G 0 0 L) :=
    L.continuous.congr fun z => by simp [liftValue]
  rw [eq_of_forall_exists_int hv h.exists_int x y, h.2 y hy]

/-- **Lifts follow isotopies.**  When the two families move by continuous families of
homeomorphisms that fix the points of `b`, a periodic lift at the time `t₀` gives one at the time
`t₁` with the same coefficients, and the same value at every point that both isotopies fix. -/
theorem exists_periodicLift_move {e : I → X ≃ₜ X} {e' : I → X ≃ₜ X}
    (he : Continuous fun p : I × X => e p.1 p.2) (he' : Continuous fun p : I × X => e' p.1 p.2)
    (hb : ∀ y ∈ b, ∀ t, e t y = y ∧ e' t y = y) (t₀ t₁ : I) {n : ι → ℤ} {m : κ → ℤ}
    {L : C(X, ℝ)} (hL : IsPeriodicLift (F.comap (e t₀)) (G.comap (e' t₀)) b n m L) :
    ∃ L' : C(X, ℝ), IsPeriodicLift (F.comap (e t₁)) (G.comap (e' t₁)) b n m L' ∧
      ∀ q, (∀ t, e t q = q ∧ e' t q = q) →
        liftValue (F.comap (e t₁)) (G.comap (e' t₁)) n m L' q =
          liftValue (F.comap (e t₀)) (G.comap (e' t₀)) n m L q := by
  have hmem : ∀ s : I, (1 - (s : ℝ)) * t₀ + s * t₁ ∈ I := fun s =>
    convex_Icc (0 : ℝ) 1 t₀.2 t₁.2 (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel _ _)
  let ρ : I → I := fun s => ⟨(1 - (s : ℝ)) * t₀ + s * t₁, hmem s⟩
  have hρ : Continuous ρ := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have hρ0 : ρ 0 = t₀ := by ext; simp [ρ]
  have hρ1 : ρ 1 = t₁ := by ext; simp [ρ]
  let H : C(I × X, AddCircle (1 : ℝ)) :=
    ⟨fun p => ((F.combo n (e (ρ p.1) p.2) + G.combo m (e' (ρ p.1) p.2) : ℝ) :
      AddCircle (1 : ℝ)), by
      simp only [AddCircle.coe_add]
      exact ((F.continuous_coe_combo n).comp
          (he.comp ((hρ.comp continuous_fst).prodMk continuous_snd))).add
        ((G.continuous_coe_combo m).comp
          (he'.comp ((hρ.comp continuous_fst).prodMk continuous_snd)))⟩
  have H0 : ∀ x, H (0, x) = (L x : AddCircle (1 : ℝ)) := fun x => by
    show ((F.combo n (e (ρ 0) x) + G.combo m (e' (ρ 0) x) : ℝ) : AddCircle (1 : ℝ)) = _
    rw [hρ0]
    exact hL.1 x
  set cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  set K := cov.liftHomotopy H L H0 with hK
  have hKl : ∀ p, (K p : AddCircle (1 : ℝ)) = H p := fun p =>
    congrFun (cov.liftHomotopy_lifts H L H0) p
  have hK0 : ∀ x, K (0, x) = L x := fun x => cov.liftHomotopy_zero H L H0 x
  let L' : C(X, ℝ) := ⟨fun x => K (1, x), K.continuous.comp (Continuous.prodMk_right 1)⟩
  have hfix : ∀ q, (∀ t, e t q = q ∧ e' t q = q) →
      liftValue (F.comap (e t₁)) (G.comap (e' t₁)) n m L' q =
        liftValue (F.comap (e t₀)) (G.comap (e' t₀)) n m L q := by
    intro q hq
    let v : I → ℝ := fun s => K (s, q) - (F.combo n q + G.combo m q)
    have hv : Continuous v :=
      (K.continuous.comp (continuous_id.prodMk continuous_const)).sub continuous_const
    have hi : ∀ s, ∃ k : ℤ, v s = k := fun s => by
      have h0 : ((K (s, q) - (F.combo n q + G.combo m q) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
        rw [AddCircle.coe_sub, hKl]
        show ((F.combo n (e (ρ s) q) + G.combo m (e' (ρ s) q) : ℝ) : AddCircle (1 : ℝ)) - _ = 0
        rw [(hq (ρ s)).1, (hq (ρ s)).2, sub_self]
      obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff 1).1 h0
      exact ⟨k, by simpa [v] using hk.symm⟩
    have := eq_of_forall_exists_int hv hi 1 0
    simp only [v, hK0] at this
    simp only [liftValue, CutFamily.combo_comap, (hq t₁).1, (hq t₁).2, (hq t₀).1, (hq t₀).2]
    exact this
  refine ⟨L', ⟨fun x => ?_, fun y hy => ?_⟩, hfix⟩
  · show _ = ((K (1, x) : ℝ) : AddCircle (1 : ℝ))
    rw [hKl]
    show _ = ((F.combo n (e (ρ 1) x) + G.combo m (e' (ρ 1) x) : ℝ) : AddCircle (1 : ℝ))
    rw [hρ1]
    rfl
  · rw [hfix y (hb y hy)]
    exact hL.2 y hy

/-- **Witnesses follow isotopies** of the two families which fix the base points and the
witness. -/
theorem IsWitness.move {e : I → X ≃ₜ X} {e' : I → X ≃ₜ X}
    (he : Continuous fun p : I × X => e p.1 p.2) (he' : Continuous fun p : I × X => e' p.1 p.2)
    (hfix : ∀ y ∈ b ∪ Q, ∀ t, e t y = y ∧ e' t y = y) (t₀ t₁ : I)
    (h : IsWitness (F.comap (e t₀)) (G.comap (e' t₀)) b Q) :
    IsWitness (F.comap (e t₁)) (G.comap (e' t₁)) b Q := by
  intro n m L hL hQ
  obtain ⟨L', hL', hv⟩ :=
    exists_periodicLift_move he he' (fun y hy => hfix y (Or.inl hy)) t₁ t₀ hL
  exact h n m L' hL' fun q hq => (hv q (hfix q (Or.inr hq))).symm ▸ hQ q hq

/-- A lift of the collapse map of a cut along a path. -/
theorem exists_lift_cut {C : Set X} {c : X → ℝ} (hc : IsCutFunction C c) {x y : X}
    (γ : Path x y) : ∃ h : C(I, ℝ), ∀ t, (h t : AddCircle (1 : ℝ)) = hc.circleMap (γ t) := by
  have hp : (hc.circleMap.comp γ.toContinuousMap) 0 = ((c x : ℝ) : AddCircle (1 : ℝ)) := by simp
  exact ⟨_, fun t => congrFun ((AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath_lifts
    (hc.circleMap.comp γ.toContinuousMap) (c x) hp) t⟩

/-- **The change along a path.**  If `h` lifts the class of a combination along a path, then the
change of `h` less the combination is the crossing numbers weighted by the coefficients.  This
applies whenever the rest of a domain is continuous along the path, whatever its other curves
are. -/
theorem sum_mul_crossing (F : CutFamily X ι) (n : ι → ℤ) {x y : X} (γ : Path x y) (h : C(I, ℝ))
    (hh : ∀ t, (h t : AddCircle (1 : ℝ)) = (F.combo n (γ t) : AddCircle (1 : ℝ))) :
    ∑ i, (n i : ℝ) * crossing (F.isCut i) γ =
      (h 1 - F.combo n y) - (h 0 - F.combo n x) := by
  choose l hl using fun i => exists_lift_cut (F.isCut i) γ
  have hch : ∀ i, change (F.isCut i).circleMap γ = l i 1 - l i 0 := fun i =>
    change_eq_sub _ γ (l i) (hl i)
  let s : C(I, ℝ) := ⟨fun t => ∑ i, (n i : ℝ) * l i t,
    continuous_finsetSum _ fun i _ => continuous_const.mul (l i).continuous⟩
  have hs : ∀ t, (s t : AddCircle (1 : ℝ)) = (h t : AddCircle (1 : ℝ)) := fun t => by
    rw [hh t]
    simp only [s, CutFamily.combo, ContinuousMap.coe_mk, ← zsmul_eq_mul]
    rw [show ((∑ i, n i • l i t : ℝ) : AddCircle (1 : ℝ)) = ∑ i, n i • (l i t : AddCircle (1 : ℝ))
        from map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) _ Finset.univ,
      show ((∑ i, n i • F.cut i (γ t) : ℝ) : AddCircle (1 : ℝ)) =
          ∑ i, n i • (F.cut i (γ t) : AddCircle (1 : ℝ))
        from map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) _ Finset.univ]
    exact Finset.sum_congr rfl fun i _ => by rw [hl i t, IsCutFunction.circleMap_apply]
  have hdiff := sub_eq_sub_of_coe_eq hs
  simp only [s, ContinuousMap.coe_mk] at hdiff
  simp only [crossing, hch, CutFamily.combo, mul_sub, Finset.sum_sub_distrib] at hdiff ⊢
  linarith

/-- The difference of the values of a periodic lift at the ends of a path off the second family
is the weighted sum of the crossing numbers of the first. -/
theorem IsPeriodicLift.value_sub_value {n : ι → ℤ} {m : κ → ℤ} {L : C(X, ℝ)}
    (hL : IsPeriodicLift F G b n m L) {x y : X} (γ : Path x y) (hγ : ∀ t, γ t ∉ G.union) :
    liftValue F G n m L y - liftValue F G n m L x =
      ∑ i, (n i : ℝ) * crossing (F.isCut i) γ := by
  have hG : Continuous fun t => G.combo m (γ t) := continuous_iff_continuousAt.2 fun t =>
    ContinuousAt.comp (g := G.combo m) (f := fun t => γ t)
      (G.continuousAt_combo_of_notMem m (hγ t)) γ.continuous.continuousAt
  let h : C(I, ℝ) := ⟨fun t => L (γ t) - G.combo m (γ t),
    (L.continuous.comp γ.continuous).sub hG⟩
  have hh : ∀ t, (h t : AddCircle (1 : ℝ)) = (F.combo n (γ t) : AddCircle (1 : ℝ)) := fun t => by
    show ((L (γ t) - G.combo m (γ t) : ℝ) : AddCircle (1 : ℝ)) = _
    rw [AddCircle.coe_sub, ← hL.1 (γ t), AddCircle.coe_add, add_sub_cancel_right]
  rw [sum_mul_crossing F n γ h hh]
  simp [h, liftValue]
  ring

/-- A periodic lift with zero coefficients on the first family has zero coefficients, when every
point off the second family is joined to a base point off it. -/
theorem IsPeriodicLift.eq_zero_of_joinedIn {m : κ → ℤ} {L : C(X, ℝ)}
    (hL : IsPeriodicLift F G b 0 m L)
    (hG : ∀ x, x ∉ G.union → ∃ y ∈ b, JoinedIn G.unionᶜ y x) : m = 0 := by
  classical
  funext j
  have hzero : ∀ x, x ∉ G.union → L x = G.combo m x := by
    intro x hx
    obtain ⟨y, hy, hj⟩ := hG x hx
    have h := hL.value_sub_value hj.somePath hj.somePath_mem
    rw [hL.2 y hy] at h
    simp [liftValue] at h
    linarith
  obtain ⟨q, hq⟩ := (G.isConnected j).nonempty
  refine G.eq_zero_of_tendsto_combo m hq isClosed_empty (notMem_empty q) (L := L q) ?_
  refine ((L.continuous.tendsto q).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact hzero x fun h => hx (Or.inl h)

/-- A periodic lift that is non-negative on `Q` has coefficient zero on a cut of the first family
that two paths from base points to points of `Q`, missing the second family, cross once with
either sign, and cross the others zero times. -/
theorem IsPeriodicLift.coeff_eq_zero_of_crossing {n : ι → ℤ} {m : κ → ℤ} {L : C(X, ℝ)}
    (hL : IsPeriodicLift F G b n m L) (hQ : ∀ q ∈ Q, 0 ≤ liftValue F G n m L q) (i : ι)
    (hF : ∀ e : ℝ, e = 1 ∨ e = -1 → ∃ x ∈ b, ∃ y ∈ Q, ∃ γ : Path x y,
      (∀ t, γ t ∉ G.union) ∧ crossing (F.isCut i) γ = e ∧
        ∀ j, j ≠ i → crossing (F.isCut j) γ = 0) : n i = 0 := by
  classical
  have key : ∀ e : ℝ, e = 1 ∨ e = -1 → 0 ≤ (n i : ℝ) * e := by
    intro e he
    obtain ⟨x, hx, y, hy, γ, hγ, hγi, hγj⟩ := hF e he
    have h := hL.value_sub_value γ hγ
    rw [hL.2 x hx, sub_zero, Finset.sum_eq_single i (fun j _ hj => by rw [hγj j hj, mul_zero])
      (fun h => absurd (Finset.mem_univ i) h), hγi] at h
    exact h ▸ hQ y hy
  have h1 := key 1 (Or.inl rfl)
  have h2 := key (-1) (Or.inr rfl)
  have : (n i : ℝ) = 0 := by linarith
  exact_mod_cast this

/-- **A witness from crossing numbers.**  Suppose that for every cut of the first family two
paths from base points to points of `Q`, missing the second family, cross it once positively and
once negatively and cross the others zero times, and that every point off the second family is
joined to a base point off it.  Then `Q` is a witness. -/
theorem isWitness_of_crossing
    (hF : ∀ i, ∀ e : ℝ, e = 1 ∨ e = -1 → ∃ x ∈ b, ∃ y ∈ Q, ∃ γ : Path x y,
      (∀ t, γ t ∉ G.union) ∧ crossing (F.isCut i) γ = e ∧
        ∀ j, j ≠ i → crossing (F.isCut j) γ = 0)
    (hG : ∀ x, x ∉ G.union → ∃ y ∈ b, JoinedIn G.unionᶜ y x) : IsWitness F G b Q := by
  intro n m L hL hQ
  obtain rfl : n = 0 := funext fun i => hL.coeff_eq_zero_of_crossing hQ i (hF i)
  exact ⟨rfl, hL.eq_zero_of_joinedIn hG⟩

end FloerAnalysis.Isotopy
