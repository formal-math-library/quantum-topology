/-
Currents from curves with multiplicities and finitely many ends.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.DiscFamily
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Resolution

/-!
# Curves with finitely many ends

A curve with multiplicities in the product of the line with a compact contact manifold is a
holomorphic current if it has finitely many ends, each at a cover of a closed orbit.

## Main results

* `EmbeddedContact.exists_isResolution_sum`: curves with multiplicities form a current.
* `EmbeddedContact.IsWeightedCurve.finite_not_hasOneBranch`: the points with several branches.
* `EmbeddedContact.IsWeightedCurve.exists_isResolution`: curves with finitely many ends.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Relation FarFloer.Taubes

noncomputable section

namespace EmbeddedContact

variable {M : Type*}

open Classical in
/-- The multiplicity of a sum. -/
theorem currentWeight_sum {κ : Type*} [Fintype κ] (S : κ → Set (ℝ × M)) (k : κ → ℕ) (p : ℝ × M) :
    currentWeight (∑ c, Finsupp.single (S c) (k c)) p = ∑ c with p ∈ S c, k c := by
  let F (S : Set (ℝ × M)) (n : ℕ) : ℕ := if p ∈ S then n else 0
  have h1 (𝒞 : Set (ℝ × M) →₀ ℕ) : currentWeight 𝒞 p = 𝒞.sum F := by
    rw [currentWeight, Finset.sum_filter, Finsupp.sum]
  rw [h1, Finset.sum_filter, ← Finsupp.sum_finsetSum_index (by simp [F])
    (by intros; simp only [F]; split_ifs <;> simp)]
  exact Finset.sum_congr rfl fun c _ => Finsupp.sum_single_index (by simp [F])

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {m : ℝ × M → ℕ}

/-- **Curves with different images** form a current. -/
theorem exists_isResolution_sum {κ : Type*} [Fintype κ] {u : κ → Parametrisation M}
    {P N : κ → Set M →₀ ℕ} {k : κ → ℕ} (hk : ∀ c, 0 < k c)
    (hu : ∀ c, (u c).IsTamedCurve α X ∧ (u c).HasEnds α (P c) (N c))
    (hi : Function.Injective fun c => (u c).image) (hf : {q | ¬(fibre u q).Subsingleton}.Finite) :
    ∃ v, IsResolution α X (∑ c, k c • P c) (∑ c, k c • N c)
      (∑ c, Finsupp.single (u c).image (k c)) v := by
  classical
  set 𝒞 := ∑ c, Finsupp.single (u c).image (k c) with h𝒞
  have h1 (c : κ) : 𝒞 (u c).image = k c := by
    rw [h𝒞, Finsupp.finsetSum_apply, Finset.sum_eq_single c _ (by simp), Finsupp.single_eq_same]
    exact fun c' _ hc' => Finsupp.single_eq_of_ne (hi.ne hc'.symm)
  have h2 (c : κ) : (u c).image ∈ 𝒞.support := Finsupp.mem_support_iff.2 (h1 c ▸ (hk c).ne')
  let e : κ ≃ ↥𝒞.support := Equiv.ofBijective (fun c => ⟨(u c).image, h2 c⟩)
    ⟨fun c c' h => hi (congrArg Subtype.val h), fun ⟨T, hT⟩ => by
      by_contra h
      refine Finsupp.mem_support_iff.1 hT ?_
      rw [h𝒞, Finsupp.finsetSum_apply]
      exact Finset.sum_eq_zero fun c _ =>
        Finsupp.single_eq_of_ne fun hc => h ⟨c, Subtype.ext hc.symm⟩⟩
  have h3 (T : ↥𝒞.support) : (u (e.symm T)).image = (T : Set (ℝ × M)) :=
    congrArg Subtype.val (e.apply_symm_apply T)
  have h4 (P : κ → Set M →₀ ℕ) : ∑ c, k c • P c =
      ∑ T : ↥𝒞.support, 𝒞 (T : Set (ℝ × M)) • P (e.symm T) := by
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [e.symm_apply_apply, ← h1]
    rfl
  refine ⟨fun T => u (e.symm T), fun T => (hu _).1, h3,
    ⟨fun T => P (e.symm T), fun T => N (e.symm T), fun T => (hu _).2, h4 P, h4 N⟩,
    hf.subset fun q hq h => hq fun ⟨T, x⟩ hx ⟨T', x'⟩ hx' => ?_⟩
  obtain ⟨h5, h6⟩ := Sigma.mk.inj (@h ⟨e.symm T, x⟩ hx ⟨e.symm T', x'⟩ hx')
  obtain rfl := e.symm.injective h5
  rw [eq_of_heq h6]

namespace IsDiscAtlas

variable {ι : Type*} {φ : ι → ℂ → ℝ × M} {σ : ι → ℤˣ} {C : ι → Set M} {d : ι → ℕ}

/-- **A family of discs** that covers the support of `m` is a current. -/
theorem exists_isResolution [T2Space M] [Fintype ι] (hX : IsInvariantStructure X)
    (hm : IsWeightedCurve X univ m) (hf : {x | ¬HasOneBranch X m x}.Finite)
    (h : IsDiscAtlas α X m φ σ C d) {k : ι → ℕ}
    (hk : ∀ i, 0 < k i ∧ ∀ z ∈ ball (0 : ℂ) 1 \ {0}, m (φ i z) = k i)
    (hmem : ∀ p, m p ≠ 0 → ∃ i, ∃ a ∈ ball (0 : ℂ) 1, (d i = 0 ∨ a ≠ 0) ∧ φ i a = p) :
    ∃ 𝒞 v, IsResolution α X (∑ i with σ i = 1, Finsupp.single (C i) (k i * d i))
        (∑ i with σ i = -1, Finsupp.single (C i) (k i * d i)) 𝒞 v ∧
      (∀ x, currentWeight 𝒞 x = 0 ↔ m x = 0) ∧
      ∀ x, ∀ᶠ y in 𝓝[≠] x, currentWeight 𝒞 y = m y := by
  classical
  have : Std.Symm (DiscsMeet φ) :=
    ⟨fun i j ⟨a, ha, b, hb, h⟩ => ⟨b, hb, a, ha, fun h' => h h'.symm⟩⟩
  let s : Setoid ι :=
    ⟨ReflTransGen (DiscsMeet φ), fun _ => .refl, ReflTransGen.stdSymm.symm _ _, .trans⟩
  have hs {i j : ι} (hij : DiscsMeet φ i j) : (⟦i⟧ : Quotient s) = ⟦j⟧ :=
    Quotient.sound (ReflTransGen.single hij)
  -- the multiplicity of a class
  have hkm {i j : ι} (hij : DiscsMeet φ i j) : k i = k j := by
    obtain ⟨a, ha, b, hb, hab⟩ := hij
    have h1 {i : ι} {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) : m ⁻¹' {k i} ∈ map (φ i) (𝓝[≠] a) :=
      mem_map.2 (mem_of_superset (sdiff_singleton_mem_nhdsNE (isOpen_ball.mem_nhds ha) 0) (hk i).2)
    by_contra hne
    exact hab (Filter.disjoint_iff.2 ⟨_, h1 ha, _, h1 hb, disjoint_left.2 fun p hp hp' =>
      hne (hp.symm.trans hp')⟩)
  let k' : Quotient s → ℕ := Quotient.lift k fun i j (hij : ReflTransGen (DiscsMeet φ) i j) => by
    induction hij with
    | refl => rfl
    | tail _ h1 h2 => exact h2.trans (hkm h1)
  have hk' : ∀ c, 0 < k' c := Quotient.ind fun i => (hk i).1
  -- the curve of a class
  have h1 (c : Quotient s) : ∃ u : Parametrisation M, u.IsTamedCurve α X ∧
      u.image = {p | ∃ i, ⟦i⟧ = c ∧ ∃ a ∈ ball (0 : ℂ) 1, (d i = 0 ∨ a ≠ 0) ∧ φ i a = p} ∧
      u.HasEnds α (∑ i ∈ {i | σ i = 1} with ⟦i⟧ = c, Finsupp.single (C i) (d i))
        (∑ i ∈ {i | σ i = -1} with ⟦i⟧ = c, Finsupp.single (C i) (d i)) ∧
      ∀ x ∈ u.interior, ∀ y ∈ u.interior, HasOneBranch X m (u.map x) → u.map y = u.map x →
        y = x := by
    let S : Set ι := {i | ⟦i⟧ = c}
    have h1 := h.restrict (c := S) fun i hi j hij => (hs hij).symm.trans hi
    have : Nonempty S := ⟨c.out, c.out_eq⟩
    have h2 (i j : S) : ReflTransGen (DiscsMeet fun i : S => φ i) i j := by
      have h3 (j : ι) (hj : ReflTransGen (DiscsMeet φ) i j) (hjc : j ∈ S) :
          ReflTransGen (DiscsMeet fun i : S => φ i) i ⟨j, hjc⟩ := by
        induction hj with
        | refl => rfl
        | tail _ h1 h2 => exact (h2 ((hs h1).trans hjc)).tail h1
      exact h3 j (Quotient.exact (i.2.trans j.2.symm)) j.2
    obtain ⟨u, h3, h4, h5, h7⟩ := h1.exists_isTamedCurve hX hm h2
    refine ⟨u, h3, h4.trans (Set.ext fun p => ⟨fun ⟨i, hi⟩ => ⟨i, i.2, hi⟩, fun ⟨i, hi, hp⟩ =>
      ⟨⟨i, hi⟩, hp⟩⟩), ?_, h7⟩
    have h6 (ε : ℤˣ) : ∑ i ∈ Finset.univ.filter fun i : S => σ i = ε, Finsupp.single (C i) (d i) =
        ∑ i ∈ {i | σ i = ε} with ⟦i⟧ = c, Finsupp.single (C i) (d i) := by
      rw [show (Finset.univ.filter fun i : S => σ i = ε) =
        Finset.subtype (⟦·⟧ = c) {i | σ i = ε} by ext; simp]
      exact Finset.sum_subtype_eq_sum_filter (fun i => Finsupp.single (C i) (d i))
    rwa [h6, h6] at h5
  choose u hu hui hue huf using h1
  -- the curve through a point
  have h0 {y : ℝ × M} (hy : HasOneBranch X m y) (i : ι) (a : ℂ) (ha : a ∈ ball (0 : ℂ) 1)
      (hia : d i = 0 ∨ a ≠ 0) (hiy : φ i a = y) (c : Quotient s) :
      y ∈ (u c).image ↔ ⟦i⟧ = c := by
    rw [hui]
    refine ⟨fun ⟨j, hj, b, hb, hjb, hjy⟩ => (hs ⟨a, ha, b, hb, ?_⟩).trans hj,
      fun hi => ⟨i, hi, a, ha, hia, hiy⟩⟩
    rw [hy _ _ _ _ (h.isSupportDisc i a ha hia) (h.isSupportDisc j b hb hjb) hiy hjy, disjoint_self]
    exact (inferInstance : (map (φ j) (𝓝[≠] b)).NeBot).ne
  have h1 (x : ℝ × M) := (hm.eventually_hasOneBranch hX x).mono fun y hy => h0 hy
  have h2 : Function.Injective fun c => (u c).image := fun c c' hcc' => by
    obtain ⟨a, ha, ha0⟩ : ∃ a ∈ ball (0 : ℂ) 1, a ≠ 0 := ⟨1 / 2, by norm_num, by norm_num⟩
    have h2 := h.isSupportDisc c.out a ha (Or.inr ha0)
    obtain ⟨z, hz, hzb, hz0⟩ := ((h2.tendsto_nhdsNE.eventually (h1 _)).and
      (sdiff_singleton_mem_nhdsNE (isOpen_ball.mem_nhds ha) 0)).exists
    have h3 := hz c.out z hzb (Or.inr hz0) rfl
    have h4 : (u c).image = (u c').image := hcc'
    exact c.out_eq.symm.trans ((h3 c').1 (h4 ▸ (h3 c).2 c.out_eq))
  have h3 (x : ℝ × M) : currentWeight (∑ c, Finsupp.single (u c).image (k' c)) x = 0 ↔ m x = 0 := by
    rw [currentWeight_sum, Finset.sum_eq_zero_iff]
    refine ⟨fun h4 => by_contra fun hx => ?_, fun hx c hc => ?_⟩
    · obtain ⟨i, a, ha, hia, hiy⟩ := hmem x hx
      exact (hk' ⟦i⟧).ne' (h4 _ (Finset.mem_filter.2 ⟨Finset.mem_univ _,
        hui ⟦i⟧ ▸ ⟨i, rfl, a, ha, hia, hiy⟩⟩))
    · obtain ⟨i, -, a, ha, hia, rfl⟩ := hui c ▸ (Finset.mem_filter.1 hc).2
      exact ((h.isSupportDisc i a ha hia).ne_zero hx).elim
  have h5 : {q | ¬(fibre u q).Subsingleton}.Finite := hf.subset fun q hq h => hq ?_
  swap
  · intro ⟨c, x⟩ ⟨hx, hxq⟩ ⟨c', y⟩ ⟨hy, hyq⟩
    obtain ⟨i, hi, a, ha, hia, hiq⟩ : q ∈ {p | ∃ i, ⟦i⟧ = c ∧ ∃ a ∈ ball (0 : ℂ) 1,
        (d i = 0 ∨ a ≠ 0) ∧ φ i a = p} := hui c ▸ ⟨x, hx, hxq⟩
    obtain rfl : c = c' := hi.symm.trans ((h0 h i a ha hia hiq c').1 ⟨y, hy, hyq⟩)
    rw [huf c y hy x hx (hyq.symm ▸ h) (hxq.trans hyq.symm)]
  obtain ⟨v, hv⟩ := exists_isResolution_sum hk' (fun c => ⟨hu c, hue c⟩) h2 h5
  refine ⟨_, v, ?_, h3, fun x => ?_⟩
  · have h4 (ε : ℤˣ) : ∑ i with σ i = ε, Finsupp.single (C i) (k i * d i) =
        ∑ c, k' c • ∑ i ∈ {i | σ i = ε} with ⟦i⟧ = c, Finsupp.single (C i) (d i) := by
      rw [← Finset.sum_fiberwise _ fun i => (⟦i⟧ : Quotient s)]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finsupp.smul_single, ← (Finset.mem_filter.1 hi).2]
      rfl
    rwa [h4, h4]
  · filter_upwards [h1 x, nhdsNE_le_cofinite x (finite_range fun i => φ i 0).compl_mem_cofinite]
      with y hy hy0
    by_cases hmy : m y = 0
    · rw [hmy, h3, hmy]
    · obtain ⟨i, a, ha, hia, hiy⟩ := hmem y hmy
      rw [currentWeight_sum, Finset.sum_filter]
      simp only [hy i a ha hia hiy, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [← hiy]
      exact ((hk i).2 a ⟨ha, fun h => hy0 ⟨i, h ▸ hiy⟩⟩).symm

end IsDiscAtlas

variable [T2Space M] [CompactSpace M] (hX : IsInvariantStructure X) (hm : IsWeightedCurve X univ m)
  {p q : Set M →₀ ℕ} (hp : HasCurveEnds α X m 1 p) (hq : HasCurveEnds α X m (-1) q)
include hX hm

omit [CompactSpace M] in
/-- **At an end** there is one branch at each point. -/
theorem IsWeightedCurve.exists_forall_hasOneBranch {σ : ℤˣ} (h : HasCurveEnds α X m σ q) :
    ∃ R : ℝ, ∀ y : ℝ × M, R < (σ : ℤ) * y.1 → HasOneBranch X m y := by
  obtain ⟨l, ψ, k, d, C, R, hψ, hψi, hψR, -⟩ := h
  refine ⟨R, fun y hy => hm.hasOneBranch hX (fun j => (hψ j).2.1) hψi (fun j z hz =>
    (hψ j).2.2.2 z hz ▸ (hψ j).1.ne') (fun j => (hψ j).2.2.1.disjoint_nhds y) ?_⟩
  have h1 : ContinuousAt (fun q : ℝ × M => ((σ : ℤ) : ℝ) * q.1) y := by fun_prop
  filter_upwards [h1.eventually (lt_mem_nhds hy)] with q hq hmq
  obtain ⟨j, z, hz, h⟩ := hψR q hq hmq
  exact ⟨j, z, hz.1, h⟩

include hp hq

/-- **Finitely many points** of a curve with finitely many ends have more than one branch. -/
theorem IsWeightedCurve.finite_not_hasOneBranch : {x | ¬HasOneBranch X m x}.Finite := by
  obtain ⟨R, hR⟩ := hm.exists_forall_hasOneBranch hX hp
  obtain ⟨R', hR'⟩ := hm.exists_forall_hasOneBranch hX hq
  obtain ⟨t, -, ht⟩ := (isCompact_Icc (a := -R') (b := R)).prod (isCompact_univ (X := M))
    |>.elim_nhds_subcover _ fun x _ =>
      eventually_nhdsWithin_iff.1 (hm.eventually_hasOneBranch hX x)
  refine t.finite_toSet.subset fun y hy => ?_
  have h1 : y.1 ∈ Icc (-R') R := ⟨not_lt.1 fun h => hy (hR' y (by simpa using lt_neg_of_lt_neg h)),
    not_lt.1 fun h => hy (hR y (by simpa using h))⟩
  obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (ht ⟨h1, mem_univ y.2⟩)
  by_contra hyt
  exact hy (hxy fun h => hyt (h ▸ hx))

/-- **A curve with finitely many ends** is a current. -/
theorem IsWeightedCurve.exists_isResolution :
    ∃ 𝒞 v, IsResolution α X p q 𝒞 v ∧ (∀ x, currentWeight 𝒞 x = 0 ↔ m x = 0) ∧
      ∀ x, ∀ᶠ y in 𝓝[≠] x, currentWeight 𝒞 y = m y := by
  classical
  have hQ (s : ℤˣ) : HasCurveEnds α X m s (if s = 1 then p else q) := by
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact hp
    · exact hq
  choose l ψ k d C R hψ hψi hψR hψs using hQ
  choose n χ r hχ hχi hχr hχn hχs using fun x => hm x (mem_univ x)
  let R₀ := max (R 1) (R (-1))
  have hR {y : ℝ × M} (h : y.1 ∉ Icc (-R₀) R₀) : ∃ s : ℤˣ, R s < (s : ℤ) * y.1 := by
    rcases not_and_or.1 h with h | h
    · exact ⟨-1, by simpa using (le_max_right _ _).trans_lt (lt_neg_of_lt_neg (not_le.1 h))⟩
    · exact ⟨1, by simpa using (le_max_left _ _).trans_lt (not_le.1 h)⟩
  obtain ⟨t, -, ht⟩ := (isCompact_Icc (a := -R₀) (b := R₀)).prod (isCompact_univ (X := M))
    |>.elim_nhds_subcover _ fun x _ => hχn x _ (ball_mem_nhds 0 one_half_pos)
  let ι := (Σ s : ℤˣ, Fin (l s)) ⊕ Σ x : t, Fin (n x)
  let φ : ι → ℂ → ℝ × M := Sum.elim (fun e => ψ e.1 e.2) fun b => χ b.1 b.2
  let σ : ι → ℤˣ := Sum.elim (fun e => e.1) fun _ => 1
  let C' : ι → Set M := Sum.elim (fun e => C e.1 e.2) fun _ => ∅
  let d' : ι → ℕ := Sum.elim (fun e => d e.1 e.2) fun _ => 0
  let k' : ι → ℕ := Sum.elim (fun e => k e.1 e.2) fun b => r b.1 b.2
  have hk' (i : ι) : 0 < k' i ∧ ∀ z ∈ ball (0 : ℂ) 1 \ {0}, m (φ i z) = k' i := by
    rcases i with e | b
    · exact ⟨(hψ e.1 e.2).1, (hψ e.1 e.2).2.2.2⟩
    · exact ⟨(hχ b.1 b.2).1, fun z hz => (hχr b.1 b.2 z hz).2⟩
  have hcov (y : ℝ × M) (hy : m y ≠ 0) : ∃ i, ∃ z ∈ closedBall (0 : ℂ) (1 / 2),
      (d' i = 0 ∨ z ≠ 0) ∧ φ i z = y := by
    by_cases h : y.1 ∈ Icc (-R₀) R₀
    · obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 (ht ⟨h, mem_univ y.2⟩)
      obtain ⟨j, z, hz, hzy⟩ := hxy hy
      exact ⟨Sum.inr ⟨⟨x, hx⟩, j⟩, z, ball_subset_closedBall hz, Or.inl rfl, hzy⟩
    · obtain ⟨s, hs⟩ := hR h
      obtain ⟨j, z, hz, hzy⟩ := hψR s y hs hy
      exact ⟨Sum.inl ⟨s, j⟩, z, hz.1, Or.inr hz.2, hzy⟩
  have hinj (i : ι) : InjOn (φ i) (ball 0 1 \ {0}) := by
    rcases i with e | b
    · exact fun z hz w hw h => congrArg Prod.snd (hψi e.1 (x₁ := (e.2, z)) hz (x₂ := (e.2, w)) hw h)
    · exact fun z hz w hw h => congrArg Prod.snd (hχi b.1 (x₁ := (b.2, z)) hz (x₂ := (b.2, w)) hw h)
  have hsup (i : ι) (a : ℂ) (ha : a ∈ ball (0 : ℂ) 1) (hia : d' i = 0 ∨ a ≠ 0) :
      IsSupportDisc X m (φ i) a := by
    rcases i with e | b
    · exact ⟨_, isOpen_ball.sdiff isClosed_singleton,
        ⟨ha, hia.resolve_left (hψ e.1 e.2).2.2.1.1.ne'⟩, (hψ e.1 e.2).2.1, hinj (Sum.inl e),
        fun z hz => (hk' (Sum.inl e)).2 z hz ▸ (hk' _).1.ne'⟩
    · refine ⟨_, isOpen_ball, ha, (hχ b.1 b.2).2.2, ?_, fun z hz => ?_⟩
      · rw [← insert_sdiff_self_of_mem (mem_ball_self one_pos), injOn_insert (by simp)]
        exact ⟨hinj (Sum.inr b), fun ⟨z, hz, h⟩ =>
          (hχr b.1 b.2 z hz).1 (h.trans (hχ b.1 b.2).2.1)⟩
      · by_cases h0 : z = 0
        · change m (χ b.1 b.2 z) ≠ 0
          rw [h0, (hχ b.1 b.2).2.1, hχs]
          exact (Finset.sum_pos (fun j _ => (hχ b.1 j).1) ⟨b.2, Finset.mem_univ _⟩).ne'
        · exact (hk' (Sum.inr b)).2 z ⟨hz, h0⟩ ▸ (hk' _).1.ne'
  have hfam : IsDiscAtlas α X m φ σ C' d' := by
    refine ⟨hinj, hsup, fun i hi => ?_, fun i j hi hj hij => ?_, fun i a ha => ?_⟩
    · rcases i with e | b
      · exact (hψ e.1 e.2).2.2.1
      · exact (hi rfl).elim
    · rcases i with ⟨s, i⟩ | b
      · rcases j with ⟨s', j⟩ | b
        · by_cases hs : s = s'
          · subst hs
            have h1 := sdiff_singleton_mem_nhdsNE (ball_mem_nhds (0 : ℂ) one_pos) 0
            refine Filter.disjoint_iff.2
              ⟨_, image_mem_map h1, _, image_mem_map h1, disjoint_left.2 ?_⟩
            rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, h⟩
            obtain rfl : j = i := congrArg Prod.fst (hψi s (x₁ := (j, w)) hw (x₂ := (i, z)) hz h)
            exact hij rfl
          · have h1 (s : ℤˣ) (j : Fin (l s)) :
                {y : ℝ × M | 0 < ((s : ℤ) : ℝ) * y.1} ∈ map (ψ s j) (𝓝[≠] 0) :=
              mem_map.2 (eventually_nhdsWithin_iff.2 ((hψ s j).2.2.1.eventually_height 0))
            refine Filter.disjoint_iff.2 ⟨_, h1 s i, _, h1 s' j, disjoint_left.2 fun y hy hy' => ?_⟩
            have h2 : 0 < (((-s' : ℤˣ) : ℤ) : ℝ) * y.1 := Int.units_ne_iff_eq_neg.1 hs ▸ hy
            have h3 : 0 < ((s' : ℤ) : ℝ) * y.1 := hy'
            push_cast at h2
            linarith
        · exact (hj rfl).elim
      · exact (hi rfl).elim
    · by_cases hia : d' i = 0 ∨ a ≠ 0
      · refine exists_not_disjoint (hsup i a ha hia).compl_singleton_mem (isCompact_closedBall _ _)
          (mem_map.2 (mem_of_superset (sdiff_singleton_mem_nhdsNE (isOpen_ball.mem_nhds ha) 0)
            fun z hz => ?_))
        obtain ⟨j, w, hw, -, h⟩ := hcov (φ i z) ((hk' i).2 z hz ▸ (hk' i).1.ne')
        exact ⟨j, w, hw, h⟩
      · obtain ⟨-, rfl⟩ := not_or.1 hia |>.imp_right not_not.1
        exact ⟨i, 0, by simp, fun h =>
          (inferInstance : (map (φ i) (𝓝[≠] 0)).NeBot).ne (disjoint_self.1 h)⟩
  have hsum (s : ℤˣ) : ∑ i with σ i = s, Finsupp.single (C' i) (k' i * d' i) =
      if s = 1 then p else q := by
    rw [hψs, Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sigma]
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp [σ, C', k', d']
  have h1 := hfam.exists_isResolution hX hm (hm.finite_not_hasOneBranch hX hp hq) hk' fun y hy => by
    obtain ⟨i, z, hz, h⟩ := hcov y hy
    exact ⟨i, z, closedBall_subset_ball (by norm_num) hz, h⟩
  rwa [hsum, hsum, if_pos rfl, if_neg (by decide)] at h1

end EmbeddedContact
