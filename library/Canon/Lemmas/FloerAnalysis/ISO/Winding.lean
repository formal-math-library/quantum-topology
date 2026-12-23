/-
Winding fingers: witnesses whose values grow with the coefficients.
-/
import Canon.Lemmas.FloerAnalysis.ISO.Fingers

/-!
# Winding

A finger dragged `N` times round a loop that crosses one cut once and no other gives, after the
drag, a short path from the base point that crosses the moved cut `N` times.  So the tips of such
fingers bound the coefficients of every periodic lift by its values divided by `N`: this is the
witness behind strong admissibility for one `Spin^c` structure.

## Main definitions

* `FloerAnalysis.Isotopy.IsWindingWitness F G b Q N`: the tips of fingers winding `N` times.

## Main results

* `FloerAnalysis.Isotopy.IsWindingWitness.exists_lt`: the bound on the values.
* `FloerAnalysis.Isotopy.exists_loop_crossing`: loops with any crossing number with one cut.
* `FloerAnalysis.Isotopy.exists_windingFingers`: the fingers, for every cut and sign.
* `FloerAnalysis.Isotopy.IsWindingWitness.move`: winding witnesses follow isotopies.
* `FloerAnalysis.Isotopy.exists_windingFingers_isWindingWitness`: the witness.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace FloerAnalysis.Isotopy

section Witness

open unitInterval

variable {X : Type*} [TopologicalSpace X] {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The set `Q` is a witness winding `N` times for the moved family `F` against the family `G`:
for every periodic lift, every cut of `F` and each sign, some point of `Q` has as its value `N`
times the coefficient with that sign, and a lift with no coefficient on `F` has none on `G`. -/
def IsWindingWitness (F : CutFamily X ι) (G : CutFamily X κ) (b Q : Set X) (N : ℕ) : Prop :=
  ∀ n m L, IsPeriodicLift F G b n m L →
    (∀ i, ∀ e : ℝ, e = 1 ∨ e = -1 → ∃ q ∈ Q, liftValue F G n m L q = e * N * n i) ∧
      (n = 0 → m = 0)

variable {F : CutFamily X ι} {G : CutFamily X κ} {b Q : Set X} {N : ℕ}

/-- The value of a lift does not depend on the order of the families. -/
theorem liftValue_swap (n : ι → ℤ) (m : κ → ℤ) (L : X → ℝ) (x : X) :
    liftValue G F m n L x = liftValue F G n m L x := by
  rw [liftValue, liftValue, add_comm]

/-- A winding witness is a witness. -/
theorem IsWindingWitness.isWitness (h : IsWindingWitness F G b Q N) (hN : 0 < N) :
    IsWitness F G b Q := by
  intro n m L hL hQ
  obtain ⟨hv, hm⟩ := h n m L hL
  have hn : n = 0 := funext fun i => by
    obtain ⟨p, hp, hpv⟩ := hv i 1 (Or.inl rfl)
    obtain ⟨q, hq, hqv⟩ := hv i (-1) (Or.inr rfl)
    have h1 := hQ p hp
    have h2 := hQ q hq
    rw [hpv] at h1
    rw [hqv] at h2
    have : (N : ℝ) * n i = 0 := by linarith
    exact_mod_cast (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 hN.ne')
  exact ⟨hn, hm hn⟩

/-- A lift which is not trivial has a value greater than every number bounded by a multiple
less than `N` of the sum of the absolute values of the coefficients of the moved family. -/
theorem IsWindingWitness.exists_lt (h : IsWindingWitness F G b Q N) {n : ι → ℤ} {m : κ → ℤ}
    {L : C(X, ℝ)} (hL : IsPeriodicLift F G b n m L) (hne : ¬(n = 0 ∧ m = 0)) {C k : ℕ}
    (hN : C * Fintype.card ι < N) (hk : (k : ℝ) ≤ C * ∑ i, |(n i : ℝ)|) :
    ∃ q ∈ Q, (k : ℝ) < liftValue F G n m L q := by
  obtain ⟨hv, hm⟩ := h n m L hL
  have hn : ∃ i, n i ≠ 0 := Function.ne_iff.1 fun hn => hne ⟨hn, hm hn⟩
  obtain ⟨i₀, hi₀⟩ := hn
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => |(n i : ℝ)|)
    ⟨i₀, Finset.mem_univ _⟩
  have hpos : (0 : ℝ) < |(n i : ℝ)| :=
    lt_of_lt_of_le (abs_pos.2 (Int.cast_ne_zero.2 hi₀)) (hi i₀ (Finset.mem_univ _))
  have hsum : ∑ j, |(n j : ℝ)| ≤ (Fintype.card ι : ℝ) * |(n i : ℝ)| := by
    refine (Finset.sum_le_card_nsmul _ _ _ hi).trans_eq ?_
    rw [nsmul_eq_mul, Finset.card_univ]
  obtain ⟨q, hq, hqv⟩ : ∃ q ∈ Q, liftValue F G n m L q = (N : ℝ) * |(n i : ℝ)| := by
    rcases le_or_gt 0 (n i : ℝ) with h0 | h0
    · obtain ⟨q, hq, hqv⟩ := hv i 1 (Or.inl rfl)
      exact ⟨q, hq, by rw [hqv, abs_of_nonneg h0, one_mul]⟩
    · obtain ⟨q, hq, hqv⟩ := hv i (-1) (Or.inr rfl)
      exact ⟨q, hq, by rw [hqv, abs_of_neg h0]; ring⟩
  refine ⟨q, hq, ?_⟩
  rw [hqv]
  refine (hk.trans (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg C))).trans_lt ?_
  rw [← mul_assoc, ← Nat.cast_mul]
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.2 hN) hpos

/-- **Winding witnesses follow isotopies** which fix the base points and the witness. -/
theorem IsWindingWitness.move {e : I → X ≃ₜ X} {e' : I → X ≃ₜ X}
    (he : Continuous fun p : I × X => e p.1 p.2) (he' : Continuous fun p : I × X => e' p.1 p.2)
    (hfix : ∀ y ∈ b ∪ Q, ∀ t, e t y = y ∧ e' t y = y) (t₀ t₁ : I)
    (h : IsWindingWitness (F.comap (e t₀)) (G.comap (e' t₀)) b Q N) :
    IsWindingWitness (F.comap (e t₁)) (G.comap (e' t₁)) b Q N := by
  intro n m L hL
  obtain ⟨L', hL', hv⟩ :=
    exists_periodicLift_move he he' (fun y hy => hfix y (Or.inl hy)) t₁ t₀ hL
  refine ⟨fun i s hs => ?_, (h n m L' hL').2⟩
  obtain ⟨q, hq, hqv⟩ := (h n m L' hL').1 i s hs
  exact ⟨q, hq, by rw [← hv q (hfix q (Or.inr hq)), hqv]⟩

/-- Along an isotopy from the identity a combination changes, modulo integers, by a continuous
real function. -/
theorem exists_combo_comap_eq {e : I → X ≃ₜ X} (he : Continuous fun p : I × X => e p.1 p.2)
    (he0 : ∀ z, e 0 z = z) (n : ι → ℤ) :
    ∃ g : C(X, ℝ), ∀ x, ((F.comap (e 1)).combo n x : AddCircle (1 : ℝ)) =
      ((g x + F.combo n x : ℝ) : AddCircle (1 : ℝ)) := by
  let K : C(I × X, AddCircle (1 : ℝ)) :=
    ⟨fun p => (F.combo n (e p.1 p.2) : AddCircle (1 : ℝ)) - (F.combo n p.2 : AddCircle (1 : ℝ)),
      ((F.continuous_coe_combo n).comp he).sub ((F.continuous_coe_combo n).comp continuous_snd)⟩
  have K0 : ∀ x, K (0, x) = ((ContinuousMap.const X (0 : ℝ)) x : AddCircle (1 : ℝ)) := fun x => by
    simp [K, he0]
  set cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  set L := cov.liftHomotopy K (ContinuousMap.const X (0 : ℝ)) K0 with hL
  refine ⟨⟨fun x => L (1, x), L.continuous.comp (Continuous.prodMk_right 1)⟩, fun x => ?_⟩
  have h : (L (1, x) : AddCircle (1 : ℝ)) = K (1, x) :=
    congrFun (cov.liftHomotopy_lifts K _ K0) (1, x)
  show (F.combo n (e 1 x) : AddCircle (1 : ℝ)) = _
  rw [ContinuousMap.coe_mk, AddCircle.coe_add, h]
  simp [K]

/-- **A winding witness from crossing numbers.** -/
theorem isWindingWitness_of_crossing
    (hF : ∀ i, ∀ e : ℝ, e = 1 ∨ e = -1 → ∃ x ∈ b, ∃ y ∈ Q, ∃ γ : Path x y,
      (∀ t, γ t ∉ G.union) ∧ crossing (F.isCut i) γ = e * N ∧
        ∀ j, j ≠ i → crossing (F.isCut j) γ = 0)
    (hG : ∀ x, x ∉ G.union → ∃ y ∈ b, JoinedIn G.unionᶜ y x) :
    IsWindingWitness F G b Q N := by
  classical
  intro n m L hL
  refine ⟨fun i e he => ?_, fun hn => (hn ▸ hL).eq_zero_of_joinedIn hG⟩
  obtain ⟨x, hx, y, hy, γ, hγ, hγi, hγj⟩ := hF i e he
  have h := hL.value_sub_value γ hγ
  rw [hL.2 x hx, sub_zero, Finset.sum_eq_single i (fun j _ hj => by rw [hγj j hj, mul_zero])
    (fun h => absurd (Finset.mem_univ i) h), hγi] at h
  exact ⟨y, hy, h.trans (mul_comm _ _)⟩

end Witness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [FiniteDimensional ℝ E] [BoundarylessManifold I M]
  [LocallyPathConnectedSpace M] {ι : Type*} [Fintype ι]

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] in
include I in
/-- **Loops round one cut.**  When the complement of the cuts is connected there are loops off a
finite set with any crossing number with one cut and none with the others. -/
theorem exists_loop_crossing (hE : 1 < Module.rank ℝ E) (F : CutFamily M ι) {P : Set M}
    (hP : P.Finite) (hPF : Disjoint P F.union) (hF : IsPreconnected F.unionᶜ) {q : M}
    (hqP : q ∉ P) (hqF : q ∉ F.union) (i : ι) {e : ℝ} (he : e = 1 ∨ e = -1) (N : ℕ) :
    ∃ ℓ : Path q q, (∀ t, ℓ t ∉ P) ∧ crossing (F.isCut i) ℓ = e * N ∧
      ∀ j, j ≠ i → crossing (F.isCut j) ℓ = 0 := by
  obtain ⟨a, a', haP, haF, ha'P, ha'F, σ, hσ, hσi, hσj⟩ :=
    exists_crossing_path F hP.isClosed hPF i he
  have hTP : IsPathConnected (F.unionᶜ \ P) := by
    rw [← (F.isClosed_union.isOpen_compl.sdiff hP.isClosed).isConnected_iff_isPathConnected]
    exact ⟨⟨q, hqF, hqP⟩, Manifold.isPreconnected_diff_finite (I := I) hE
      F.isClosed_union.isOpen_compl hF (fun _ _ => BoundarylessManifold.isInteriorPoint (I := I))
      hP⟩
  have hin := hTP.joinedIn q ⟨hqF, hqP⟩ a ⟨haF, haP⟩
  have hout := hTP.joinedIn a' ⟨ha'F, ha'P⟩ q ⟨hqF, hqP⟩
  have hzero : ∀ {x y : M} (h : JoinedIn (F.unionᶜ \ P) x y) j,
      crossing (F.isCut j) h.somePath = 0 := fun h j =>
    crossing_eq_zero _ _ fun t ht => (h.somePath_mem t).1 (F.mem_union.2 ⟨j, ht⟩)
  induction N with
  | zero =>
    exact ⟨Path.refl q, fun _ => hqP,
      by rw [crossing_eq_zero _ _ fun _ h => hqF (F.mem_union.2 ⟨i, h⟩)]; simp,
      fun j _ => crossing_eq_zero _ _ fun _ h => hqF (F.mem_union.2 ⟨j, h⟩)⟩
  | succ N ih =>
    obtain ⟨ℓ, hℓ, hi, hj⟩ := ih
    refine ⟨((hin.somePath.trans σ).trans hout.somePath).trans ℓ, fun t => ?_, ?_,
      fun j hne => ?_⟩
    · have h1 : range (((hin.somePath.trans σ).trans hout.somePath).trans ℓ) ⊆ Pᶜ := by
        simp only [Path.trans_range, union_subset_iff, range_subset_iff]
        exact ⟨⟨⟨fun t => (hin.somePath_mem t).2, fun t => (hσ t).1⟩, fun t => (hout.somePath_mem t).2⟩, hℓ⟩
      exact h1 (mem_range_self t)
    · simp only [crossing_trans, hzero, hσi, hi]
      push_cast
      ring
    · simp only [crossing_trans, hzero, hσj j hne, hj j hne, add_zero]

/-- **One winding finger.**  An isotopy fixing `P` carries the cuts so that a short path from the
base point `x` crosses one moved cut `e * N` times and no other. -/
theorem exists_windingFinger (hE : 1 < Module.rank ℝ E) (F : CutFamily M ι) {P : Set M}
    (hP : P.Finite) (hPF : Disjoint P F.union) (hF : IsPreconnected F.unionᶜ) {x : M}
    (hx : x ∈ P) {U : Set M} (hU : IsOpen U) (hxU : x ∈ U) (i : ι) {e : ℝ}
    (he : e = 1 ∨ e = -1) (N : ℕ) :
    ∃ (D : AmbientIsotopy I P) (q : M), q ∉ P ∧ D.back 1 q ∉ F.union ∧ q ∈ U ∧
      ∃ γ : Path x q, (∀ t, γ t ∈ U) ∧ crossing ((F.comap (D.back 1)).isCut i) γ = e * N ∧
        ∀ j, j ≠ i → crossing ((F.comap (D.back 1)).isCut j) γ = 0 := by
  have : Nontrivial E := rank_pos_iff_nontrivial.1 (zero_lt_one.trans hE)
  have hxF : x ∉ F.union := fun h => disjoint_left.1 hPF hx h
  set V := pathComponentIn (U ∩ F.unionᶜ) x
  have hVo : IsOpen V := (hU.inter F.isClosed_union.isOpen_compl).pathComponentIn x
  obtain ⟨q, hqP, hqV⟩ := (dense_compl_of_finite I hP).exists_mem_open hVo
    ⟨x, mem_pathComponentIn_self ⟨hxU, hxF⟩⟩
  have hxq : JoinedIn (U ∩ F.unionᶜ) x q := hqV
  obtain ⟨ℓ, hℓ, hi, hj⟩ :=
    exists_loop_crossing (I := I) hE F hP hPF hF hqP hxq.target_mem.2 i he N
  obtain ⟨Δ⟩ := exists_drag (I := I) (W := Pᶜ) hP.isClosed.isOpen_compl ℓ.symm fun t => hℓ _
  let D : AmbientIsotopy I P :=
    { map := Δ.map
      contMDiff_map := Δ.contMDiff_map
      contMDiff_symm := Δ.contMDiff_symm
      map_zero := Δ.map_zero
      map_eq_self := fun t z hz => Δ.map_of_notMem t z fun h => h hz }
  have hback : D.back 1 q = q := by
    conv_lhs => rw [← Δ.map_one]
    exact D.back_one_map q
  refine ⟨D, q, hqP, by rw [hback]; exact hxq.target_mem.2, hxq.target_mem.1, hxq.somePath,
    fun t => (hxq.somePath_mem t).1, ?_⟩
  have key : ∀ j, crossing ((F.comap (D.back 1)).isCut j) hxq.somePath =
      crossing (F.isCut j) ℓ := fun j => by
    rw [crossing_comap_drag F D Δ (fun _ => rfl) hx hxq.somePath j, crossing_symm,
      crossing_eq_zero (F.isCut j) hxq.somePath fun t h =>
        (hxq.somePath_mem t).2 (F.mem_union.2 ⟨j, h⟩), zero_sub, neg_neg]
  exact ⟨(key i).trans hi, fun j hne => (key j).trans (hj j hne)⟩

/-- **Winding fingers for every cut and sign**, fixing a finite set. -/
theorem exists_windingFingers (hE : 1 < Module.rank ℝ E) (F : CutFamily M ι) {P : Set M}
    (hP : P.Finite) (hPF : Disjoint P F.union) (hF : IsPreconnected F.unionᶜ) {x : M}
    (hx : x ∈ P) {U : Set M} (hU : IsOpen U) (hxU : x ∈ U) (N : ℕ) :
    ∃ (A : AmbientIsotopy I P) (Q : Set M), Q.Finite ∧ Disjoint Q P ∧
      Disjoint Q (F.comap (A.back 1)).union ∧ Q ⊆ U ∧
      ∀ i, ∀ e : ℝ, e = 1 ∨ e = -1 → ∃ y ∈ Q, ∃ γ : Path x y,
        (∀ t, γ t ∈ U) ∧ crossing ((F.comap (A.back 1)).isCut i) γ = e * N ∧
        ∀ j, j ≠ i → crossing ((F.comap (A.back 1)).isCut j) γ = 0 := by
  classical
  let sgn : Bool → ℝ := fun s => if s then 1 else -1
  suffices h : ∀ s : Finset (ι × Bool),
      ∃ (A : AmbientIsotopy I P) (Q : Set M), Q.Finite ∧ Disjoint Q P ∧
        Disjoint Q (F.comap (A.back 1)).union ∧ Q ⊆ U ∧
        ∀ k ∈ s, ∃ y ∈ Q, ∃ γ : Path x y, (∀ t, γ t ∈ U) ∧
          crossing ((F.comap (A.back 1)).isCut k.1) γ = sgn k.2 * N ∧
          ∀ j, j ≠ k.1 → crossing ((F.comap (A.back 1)).isCut j) γ = 0 by
    obtain ⟨A, Q, hQ, hQP, hQF, hQU, h⟩ := h Finset.univ
    refine ⟨A, Q, hQ, hQP, hQF, hQU, fun i e he => ?_⟩
    rcases he with rfl | rfl
    · simpa [sgn] using h (i, true) (Finset.mem_univ _)
    · simpa [sgn] using h (i, false) (Finset.mem_univ _)
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨AmbientIsotopy.refl, ∅, finite_empty, by simp, by simp, by simp, by simp⟩
  | insert k s _ ih =>
    obtain ⟨A, Q, hQ, hQP, hQF, hQU, hw⟩ := ih
    have hdis : Disjoint (P ∪ Q) (F.comap (A.back 1)).union := by
      refine disjoint_union_left.2 ⟨disjoint_left.2 fun z hz h => ?_, hQF⟩
      rw [F.union_comap, mem_preimage, A.back_eq_self 1 hz] at h
      exact disjoint_left.1 hPF hz h
    have hF' : IsPreconnected (F.comap (A.back 1)).unionᶜ := by
      rw [F.union_comap, ← preimage_compl, Homeomorph.isPreconnected_preimage]
      exact hF
    have hsgn : sgn k.2 = 1 ∨ sgn k.2 = -1 := by cases k.2 <;> simp [sgn]
    obtain ⟨D, q, hqP, hqF, hqU, γ, hγU, hγi, hγj⟩ :=
      exists_windingFinger (I := I) hE (F.comap (A.back 1)) (hP.union hQ) hdis hF'
        (Or.inl hx) hU hxU k.1 hsgn N
    obtain ⟨B, hB⟩ := A.exists_trans subset_union_left D
    have hfun : ∀ j, (F.comap (B.back 1)).cut j = ((F.comap (A.back 1)).comap (D.back 1)).cut j :=
      fun j => funext fun z => congrArg (F.cut j) (hB z).2
    refine ⟨B, insert q Q, hQ.insert q, disjoint_left.2 fun z hz hzP => ?_,
      disjoint_left.2 fun z hz hzF => ?_, insert_subset hqU hQU, fun k' hk' => ?_⟩
    · rcases hz with rfl | hz
      · exact hqP (Or.inl hzP)
      · exact disjoint_left.1 hQP hz hzP
    · rw [F.union_comap, mem_preimage, (hB z).2] at hzF
      rcases hz with rfl | hz
      · exact hqF (by rw [F.union_comap]; exact hzF)
      · rw [D.back_eq_self 1 (Or.inr hz)] at hzF
        exact disjoint_left.1 hQF hz (by rw [F.union_comap]; exact hzF)
    · rcases Finset.mem_insert.1 hk' with rfl | hk'
      · refine ⟨q, mem_insert _ _, γ, hγU, ?_, fun j hj => ?_⟩
        · rw [crossing_congr _ (((F.comap (A.back 1)).comap (D.back 1)).isCut k'.1) (hfun _) γ]
          exact hγi
        · rw [crossing_congr _ (((F.comap (A.back 1)).comap (D.back 1)).isCut j) (hfun _) γ]
          exact hγj j hj
      · obtain ⟨y, hy, γ', hγ', h1, h2⟩ := hw k' hk'
        have hkeep : ∀ j, crossing ((F.comap (B.back 1)).isCut j) γ' =
            crossing ((F.comap (A.back 1)).isCut j) γ' := fun j => by
          refine (crossing_congr ((F.comap (B.back 1)).isCut j)
            (((F.comap (A.back 1)).comap (D.back 1)).isCut j) (hfun j) γ').trans ?_
          exact crossing_comp_eq_self (e := D.back) D.continuous_back D.back_zero
            ((F.comap (A.back 1)).isCut j) (fun t => D.back_eq_self t (Or.inl hx))
            (fun t => D.back_eq_self t (Or.inr hy)) γ'
        exact ⟨y, mem_insert_of_mem _ hy, γ', hγ', (hkeep _).trans h1,
          fun j hj => (hkeep j).trans (h2 j hj)⟩

/-- **Winding fingers give a winding witness** against every family which misses the
neighbourhood of the base point and has connected complement. -/
theorem exists_windingFingers_isWindingWitness (hE : 1 < Module.rank ℝ E) (F : CutFamily M ι)
    {P : Set M} (hP : P.Finite) (hPF : Disjoint P F.union) (hF : IsPreconnected F.unionᶜ) {x : M}
    (hx : x ∈ P) {U : Set M} (hU : IsOpen U) (hxU : x ∈ U) (N : ℕ) :
    ∃ (A : AmbientIsotopy I P) (Q : Set M), Q.Finite ∧ Disjoint Q P ∧
      Disjoint Q (F.comap (A.back 1)).union ∧ Q ⊆ U ∧
      ∀ {κ : Type} [Fintype κ] (G : CutFamily M κ), Disjoint U G.union →
        IsPreconnected G.unionᶜ →
        IsWindingWitness (F.comap (A.back 1)) G {x} Q N := by
  obtain ⟨A, Q, hQ, hQP, hQF, hQU, h⟩ :=
    exists_windingFingers (I := I) hE F hP hPF hF hx hU hxU N
  refine ⟨A, Q, hQ, hQP, hQF, hQU, fun G hUG hG => isWindingWitness_of_crossing
    (fun i e he => ?_) fun y hy => ⟨x, rfl, ?_⟩⟩
  · obtain ⟨y, hy, γ, hγ, h1, h2⟩ := h i e he
    exact ⟨x, rfl, y, hy, γ, fun t h' => disjoint_left.1 hUG (hγ t) h', h1, h2⟩
  · have hxG : x ∉ G.union := disjoint_left.1 hUG hxU
    exact (G.isClosed_union.isOpen_compl.isConnected_iff_isPathConnected.1
      ⟨⟨x, hxG⟩, hG⟩).joinedIn x hxG y hy

end FloerAnalysis.Isotopy
