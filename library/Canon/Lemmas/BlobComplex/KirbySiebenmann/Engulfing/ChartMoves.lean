/-
Homotopies as sequences of moves in charts.
-/
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.PartitionOfUnity

/-!
# Homotopies and moves in charts

A property of maps from a compact space to a manifold that can be traced back along changes in one
direction of one chart can be traced back along homotopies.

## Main definitions

* `KirbySiebenmann.HasMoves φ A M E`: changes in one direction of a chart lead back to `E`.

## Main results

* `KirbySiebenmann.HasMoves.mem_of_homotopyRel`: then homotopies lead back to `E`.
-/

open Set Filter Topology Metric

noncomputable section

namespace KirbySiebenmann

variable {X W : Type*} [TopologicalSpace X] [TopologicalSpace W]

section Change

variable {E : Type*} [TopologicalSpace E] (φ : OpenPartialHomeomorph W E) {K : Set X}

open Classical in
/-- A map can be replaced, on a closed set that it takes to the domain of a chart, by one with given
coordinates. -/
theorem exists_eqOn_chart (hK : IsClosed K) {f : C(X, W)} (hf : MapsTo f K φ.source) {u : X → E}
    (hu : ContinuousOn u K) (hut : MapsTo u K φ.target)
    (h : ∀ x ∈ K ∩ closure Kᶜ, u x = φ (f x)) :
    ∃ g : C(X, W), EqOn g f Kᶜ ∧ ∀ x ∈ K, g x = φ.symm (u x) := by
  refine ⟨⟨fun x => if x ∈ K then φ.symm (u x) else f x, ?_⟩, fun x hx => if_neg hx,
    fun x hx => if_pos hx⟩
  rw [← continuousOn_univ]
  refine ContinuousOn.if (fun x hx => ?_) ?_ (map_continuous f).continuousOn
  · rw [h x ⟨hK.frontier_subset hx.2, frontier_subset_closure (frontier_compl K ▸ hx.2)⟩]
    exact φ.left_inv (hf (hK.frontier_subset hx.2))
  · rw [univ_inter, ofPred_mem_eq, hK.closure_eq]
    exact φ.continuousOn_symm.comp hu hut

variable [AddCommGroup E] [IsTopologicalAddGroup E] [CompactSpace X] [T2Space W]

/-- The difference of two maps in a chart can be added to all maps near the first one. -/
theorem exists_translate (hK : IsClosed K) {k k' : C(X, W)} (h : EqOn k' k Kᶜ)
    (hk : MapsTo k K φ.source) (hk' : MapsTo k' K φ.source) :
    ∃ T : C(X, W) → C(X, W), T k = k' ∧ ContinuousAt T k ∧
      ∀ᶠ f in 𝓝 k, EqOn (T f) f Kᶜ ∧ MapsTo f K φ.source ∧ MapsTo (T f) K φ.source ∧
        ∀ x ∈ K, φ (T f x) = φ (f x) + (φ (k' x) - φ (k x)) := by
  classical
  let d : X → E := fun x => φ (k' x) - φ (k x)
  let S : Set C(X, W) := {f | ∀ x ∈ K, f x ∈ φ.source ∧ φ (f x) + d x ∈ φ.target}
  have hc : ∀ {f : C(X, W)}, MapsTo f K φ.source → ContinuousOn (fun x => φ (f x)) K := fun hf =>
    φ.continuousOn.comp (map_continuous _).continuousOn hf
  have hd : ContinuousOn d K := (hc hk').sub (hc hk)
  have hd0 : ∀ x ∈ K ∩ closure Kᶜ, d x = 0 := fun x hx => by
    simp only [d, h.closure (map_continuous k') (map_continuous k) hx.2, sub_self]
  have key : ∀ f ∈ S, ∃ g : C(X, W), EqOn g f Kᶜ ∧ ∀ x ∈ K, g x = φ.symm (φ (f x) + d x) :=
    fun f hf => exists_eqOn_chart φ hK (fun x hx => (hf x hx).1)
      ((hc fun x hx => (hf x hx).1).add hd) (fun x hx => (hf x hx).2) fun x hx => by
        rw [hd0 x hx, add_zero]
  choose! T hTK hT using key
  have hφ : ContinuousOn (fun p : C(X, W) × X => φ (p.1 p.2) + d p.2)
      {p | p.1 p.2 ∈ φ.source ∧ p.2 ∈ K} :=
    (φ.continuousOn.comp continuous_eval.continuousOn fun p hp => hp.1).add
      (hd.comp continuousOn_snd fun p hp => hp.2)
  have hS : S ∈ 𝓝 k := by
    refine (hK.isCompact.eventually_forall_of_forall_eventually (P := fun f x => x ∈ K →
      f x ∈ φ.source ∧ φ (f x) + d x ∈ φ.target) fun x hx => ?_).mono fun f hf x hx => hf x hx hx
    have h1 : ∀ᶠ p : C(X, W) × X in 𝓝 (k, x), p.1 p.2 ∈ φ.source :=
      continuous_eval.continuousAt.eventually (φ.open_source.mem_nhds (hk hx))
    have h2 := (hφ (k, x) ⟨hk hx, hx⟩).eventually (φ.open_target.mem_nhds (by
      simpa [d] using φ.map_source (hk' hx)))
    filter_upwards [h1, eventually_nhdsWithin_iff.1 h2] with p hp hp' hpK
    exact ⟨hp, hp' ⟨hp, hpK⟩⟩
  have hkS := mem_of_mem_nhds hS
  refine ⟨T, ?_, ?_, ?_⟩
  · ext x
    by_cases hx : x ∈ K
    · rw [hT k hkS x hx, add_sub_cancel, φ.left_inv (hk' hx)]
    · rw [hTK k hkS hx, h hx]
  · refine (ContinuousMap.continuousOn_of_continuousOn_uncurry T ?_).continuousAt hS
    have : EqOn (Function.uncurry fun f x => T f x) (fun p : C(X, W) × X =>
        if p.2 ∈ K then φ.symm (φ (p.1 p.2) + d p.2) else p.1 p.2) (S ×ˢ univ) := fun p hp => by
      by_cases hx : p.2 ∈ K
      · exact (hT p.1 hp.1 _ hx).trans (if_pos hx).symm
      · exact (hTK p.1 hp.1 hx).trans (if_neg hx).symm
    have hP : IsClosed {p : C(X, W) × X | p.2 ∈ K} := hK.preimage continuous_snd
    refine ContinuousOn.congr
      (ContinuousOn.if (fun p hp => ?_) ?_ continuous_eval.continuousOn) this
    · have hpK : p.2 ∈ K := hP.frontier_subset hp.2
      have : p.2 ∈ closure Kᶜ := continuous_snd.closure_preimage_subset _
        (frontier_subset_closure (frontier_compl {p : C(X, W) × X | p.2 ∈ K} ▸ hp.2))
      rw [hd0 _ ⟨hpK, this⟩, add_zero, φ.left_inv (hp.1.1 _ hpK).1]
    · rw [hP.closure_eq]
      exact φ.continuousOn_symm.comp (hφ.mono fun p hp => ⟨(hp.1.1 _ hp.2).1, hp.2⟩)
        fun p hp => (hp.1.1 _ hp.2).2
  · filter_upwards [hS] with f hf
    refine ⟨hTK f hf, fun x hx => (hf x hx).1, fun x hx => ?_, fun x hx => ?_⟩
    · rw [hT f hf x hx]
      exact φ.map_target (hf x hx).2
    · rw [hT f hf x hx, φ.right_inv (hf x hx).2]

end Change

variable {ι : Type*} {n : ℕ}

/-- **Moves in charts** that fix `A` lead back to `E`: if a map `f'` differs from a map `f` of `M`
only on a closed set that both take to the domain of one chart, and there only in the direction `v`,
then some map of `M` as near to `f'` as one likes is in `E` only if `f` is. -/
def HasMoves (φ : ι → OpenPartialHomeomorph W (Fin n → ℝ)) (A : Set X) (M E : Set C(X, W)) : Prop :=
  ∀ i, ∀ f ∈ M, ∀ (f' : C(X, W)) (v : Fin n → ℝ) (K : Set X), IsClosed K → EqOn f' f Kᶜ →
    EqOn f' f A → MapsTo f K (φ i).source → MapsTo f' K (φ i).source →
    (∀ x ∈ K, ∃ t : ℝ, 0 ≤ t ∧ φ i (f' x) = φ i (f x) + t • v) →
    ∀ N ∈ 𝓝 f', ∃ g ∈ M ∩ N, g ∈ E → f ∈ E

namespace HasMoves

variable [CompactSpace X] [T2Space W] {φ : ι → OpenPartialHomeomorph W (Fin n → ℝ)} {A K : Set X}
  {M E : Set C(X, W)} {f₀ f₁ k k' : C(X, W)}

/-- One move. -/
theorem eventually_of_direction (h : HasMoves φ A M E) (i : ι) (v : Fin n → ℝ) (hK : IsClosed K)
    (hkK : EqOn k' k Kᶜ) (hkA : EqOn k' k A) (hk : MapsTo k K (φ i).source)
    (hk' : MapsTo k' K (φ i).source)
    (hv : ∀ x ∈ K, ∃ t : ℝ, 0 ≤ t ∧ φ i (k' x) = φ i (k x) + t • v)
    (hE : ∀ᶠ g in 𝓝 k', g ∈ M → g ∈ E) :
    ∀ᶠ g in 𝓝 k, g ∈ M → g ∈ E := by
  obtain ⟨T, hTk, hT, hT'⟩ := exists_translate (φ i) hK hkK hk hk'
  rw [← hTk] at hE
  filter_upwards [hT.eventually (eventually_eventually_nhds.2 hE), hT'] with f hfE hf hfM
  obtain ⟨hfK, hfs, hTs, hd⟩ := hf
  have hTA : EqOn (T f) f A := fun x hx => by
    by_cases hxK : x ∈ K
    · refine (φ i).injOn (hTs hxK) (hfs hxK) ?_
      rw [hd x hxK, hkA hx, sub_self, add_zero]
    · exact hfK hxK
  have hTv : ∀ x ∈ K, ∃ t : ℝ, 0 ≤ t ∧ φ i (T f x) = φ i (f x) + t • v := fun x hx => by
    obtain ⟨t, ht, htv⟩ := hv x hx
    exact ⟨t, ht, by rw [hd x hx, htv, add_sub_cancel_left]⟩
  obtain ⟨g, hg, hgE⟩ := h i f hfM (T f) v K hK hfK hTA hfs hTs hTv _ hfE
  exact hgE (hg.2 hg.1)

omit [CompactSpace X] in
/-- Two maps can be mixed in a chart. -/
theorem exists_between (i : ι) (hφ : (φ i).target = ball 0 1) (hK : IsClosed K)
    (hkK : EqOn k' k Kᶜ) (hk : MapsTo k K (φ i).source) (hk' : MapsTo k' K (φ i).source)
    {u : X → Fin n → ℝ} (hu : ContinuousOn u K)
    (h : ∀ x ∈ K, ∀ l, u x l ∈ uIcc (φ i (k x) l) (φ i (k' x) l)) :
    ∃ g : C(X, W), (∀ x, k' x = k x → g x = k x) ∧ MapsTo g K (φ i).source ∧
      ∀ x ∈ K, φ i (g x) = u x := by
  have hb : ∀ {f : C(X, W)}, MapsTo f K (φ i).source → ∀ x ∈ K, ∀ l, φ i (f x) l ∈ Ioo (-1 : ℝ) 1 :=
    fun hf x hx l => abs_lt.1 <| (pi_norm_lt_iff one_pos).1
      (mem_ball_zero_iff.1 (hφ ▸ (φ i).map_source (hf hx))) l
  have hut : MapsTo u K (φ i).target := fun x hx => by
    rw [hφ, mem_ball_zero_iff, pi_norm_lt_iff one_pos]
    exact fun l => abs_lt.2 (ordConnected_Ioo.uIcc_subset (hb hk x hx l) (hb hk' x hx l) (h x hx l))
  have hue : ∀ x ∈ K, k' x = k x → u x = φ i (k x) := fun x hx he => funext fun l => by
    simpa [he] using h x hx l
  obtain ⟨g, hgK, hg⟩ := exists_eqOn_chart (φ i) hK hk hu hut fun x hx =>
    hue x hx.1 (hkK.closure (map_continuous k') (map_continuous k) hx.2)
  refine ⟨g, fun x he => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ K
    · rw [hg x hx, hue x hx he, (φ i).left_inv (hk hx)]
    · exact hgK hx
  · rw [hg x hx]
    exact (φ i).map_target (hut hx)
  · rw [hg x hx, (φ i).right_inv (hut hx)]

/-- Moves along the coordinates in `s`, all upwards or all downwards. -/
theorem eventually_of_sign (h : HasMoves φ A M E) (i : ι) (hφ : (φ i).target = ball 0 1)
    (hK : IsClosed K) {ε : ℝ} (hε : ε * ε = 1) (s : Finset (Fin n)) :
    ∀ {k k' : C(X, W)}, EqOn k' k Kᶜ → EqOn k' k A → MapsTo k K (φ i).source →
      MapsTo k' K (φ i).source → (∀ x ∈ K, ∀ j, 0 ≤ ε * (φ i (k' x) j - φ i (k x) j)) →
      (∀ x ∈ K, ∀ j ∉ s, φ i (k' x) j = φ i (k x) j) →
      (∀ᶠ g in 𝓝 k', g ∈ M → g ∈ E) → ∀ᶠ g in 𝓝 k, g ∈ M → g ∈ E := by
  induction s using Finset.induction with
  | empty =>
    intro k k' hkK _ hk hk' _ hs hE
    convert hE using 2
    ext x
    by_cases hx : x ∈ K
    · exact (φ i).injOn (hk hx) (hk' hx) (funext fun j => (hs x hx j (by simp)).symm)
    · exact (hkK hx).symm
  | insert j s hj ih =>
    intro k k' hkK hkA hk hk' hsgn hs hE
    have hc : ∀ {f : C(X, W)}, MapsTo f K (φ i).source → ContinuousOn (fun x => φ i (f x)) K :=
      fun hf => (φ i).continuousOn.comp (map_continuous _).continuousOn hf
    obtain ⟨g, hgk, hgs, hg⟩ := exists_between i hφ hK hkK hk hk'
      (u := fun x l => if l = j then φ i (k' x) l else φ i (k x) l)
      (continuousOn_pi.2 fun l => by
        split_ifs
        exacts [continuousOn_pi.1 (hc hk') l, continuousOn_pi.1 (hc hk) l])
      fun x hx l => by
        split_ifs
        exacts [right_mem_uIcc, left_mem_uIcc]
    have hgK : EqOn g k Kᶜ := fun x hx => hgk x (hkK hx)
    have hgA : EqOn g k A := fun x hx => hgk x (hkA hx)
    refine h.eventually_of_direction i (ε • Pi.single j 1) hK hgK hgA hk hgs
      (fun x hx => ⟨ε * (φ i (k' x) j - φ i (k x) j), hsgn x hx j, ?_⟩)
      (ih (hkK.trans hgK.symm) (hkA.trans hgA.symm) hgs hk' (fun x hx l => ?_)
      (fun x hx l hl => ?_) hE)
    · ext l
      rw [hg x hx]
      by_cases hl : l = j
      · subst hl
        simp only [if_true, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
        linear_combination (φ i (k x) l - φ i (k' x) l) * hε
      · simp [hl]
    · rw [hg x hx]
      dsimp only
      split_ifs
      exacts [by simp, hsgn x hx l]
    · rw [hg x hx]
      dsimp only
      split_ifs with hlj
      exacts [rfl, hs x hx l (by simp [hlj, hl])]

/-- Several moves in one chart. -/
theorem eventually_of_chart (h : HasMoves φ A M E) (i : ι) (hφ : (φ i).target = ball 0 1)
    (hK : IsClosed K) (hkK : EqOn k' k Kᶜ) (hkA : EqOn k' k A) (hk : MapsTo k K (φ i).source)
    (hk' : MapsTo k' K (φ i).source) (hE : ∀ᶠ g in 𝓝 k', g ∈ M → g ∈ E) :
    ∀ᶠ g in 𝓝 k, g ∈ M → g ∈ E := by
  have hc : ∀ {f : C(X, W)}, MapsTo f K (φ i).source → ContinuousOn (fun x => φ i (f x)) K :=
    fun hf => (φ i).continuousOn.comp (map_continuous _).continuousOn hf
  obtain ⟨g, hgk, hgs, hg⟩ := exists_between i hφ hK hkK hk hk'
    (u := fun x l => max (φ i (k x) l) (φ i (k' x) l))
    (continuousOn_pi.2 fun l => (continuousOn_pi.1 (hc hk) l).sup (continuousOn_pi.1 (hc hk') l))
    fun x hx l => ⟨min_le_max, le_rfl⟩
  have hgK : EqOn g k Kᶜ := fun x hx => hgk x (hkK hx)
  have hgA : EqOn g k A := fun x hx => hgk x (hkA hx)
  refine h.eventually_of_sign i hφ hK (one_mul 1) Finset.univ hgK hgA hk hgs (fun x hx l => ?_)
    (by simp) (h.eventually_of_sign i hφ hK (ε := -1) (by norm_num) Finset.univ (hkK.trans hgK.symm)
    (hkA.trans hgA.symm) hgs hk' (fun x hx l => ?_) (by simp) hE)
  · rw [hg x hx, one_mul, sub_nonneg]
    exact le_max_left _ _
  · rw [hg x hx, neg_one_mul, neg_sub, sub_nonneg]
    exact le_max_right _ _

/-- **Homotopies are sequences of moves in charts.** -/
theorem mem_of_homotopyRel [T2Space X] (h : HasMoves φ A M E) (hφ : ∀ i, (φ i).target = ball 0 1)
    (F : f₀.HomotopyRel f₁ A) (hF : ∀ x ∈ closure Aᶜ, ∀ t, ∃ i, F (t, x) ∈ (φ i).source)
    (h₀ : f₀ ∈ M) (h₁ : ∀ᶠ g in 𝓝 f₁, g ∈ M → g ∈ E) : f₀ ∈ E := by
  have key : ∀ᶠ g in 𝓝 f₀, g ∈ M → g ∈ E := by
    suffices H : ∀ s t : unitInterval, (∀ᶠ g in 𝓝 (F.curry t), g ∈ M → g ∈ E) →
        ∀ᶠ g in 𝓝 (F.curry s), g ∈ M → g ∈ E by
      simpa using H 0 1 (by simpa using h₁)
    refine PreconnectedSpace.induction₂' _ (fun t₀ => ?_) ⟨fun r s t hrs hst => hrs ∘ hst⟩
    have loc : ∀ x ∈ closure Aᶜ, ∃ i, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∀ᶠ t in 𝓝 t₀,
        ∀ s, dist s t₀ ≤ dist t t₀ → ∀ y ∈ V, F (s, y) ∈ (φ i).source := fun x hx => by
      obtain ⟨i, hi⟩ := hF x hx t₀
      obtain ⟨U, V, hU, htU, hV, hxV, hUV⟩ := mem_nhds_prod_iff'.1
        ((map_continuous F).continuousAt.preimage_mem_nhds ((φ i).open_source.mem_nhds hi))
      obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU t₀ htU
      refine ⟨i, V, hV, hxV, ?_⟩
      filter_upwards [ball_mem_nhds t₀ hδ] with t ht s hs y hy
      exact hUV ⟨hδU (hs.trans_lt ht), hy⟩
    choose! i V hV hxV hloc using loc
    obtain ⟨T, hTA, hTV⟩ := isClosed_closure.isCompact.elim_nhds_subcover V
      fun x hx => (hV x hx).mem_nhds (hxV x hx)
    let p : Fin T.card → X := fun j => T.equivFin.symm j
    have hp : ∀ j, p j ∈ closure Aᶜ := fun j => hTA _ (T.equivFin.symm j).2
    obtain ⟨ρ, hρV, hρ1, hρ, -⟩ := exists_continuous_sum_one_of_isOpen_isCompact
      (s := fun j => V (p j)) (fun j => hV _ (hp j)) isClosed_closure.isCompact (hTV.trans
      (iUnion₂_subset fun x hx => subset_iUnion_of_subset (T.equivFin ⟨x, hx⟩) (by simp [p])))
    replace hρ1 : ∀ x ∉ A, ∑ l, ρ l x = 1 := fun x hx => by
      simpa using hρ1 (subset_closure hx)
    filter_upwards [eventually_all.2 fun j => hloc _ (hp j)] with t ht
    let G : C(X, ℝ) → C(X, W) := fun θ =>
      ⟨fun x => F (projIcc 0 1 zero_le_one (t₀ + θ x * (t - t₀)), x), by fun_prop⟩
    have hGA : ∀ θ, ∀ x ∈ A, G θ x = f₀ x := fun θ x hx => F.eq_fst _ hx
    have hG : ∀ S : Finset (Fin T.card), ∀ j, ∀ x ∈ V (p j),
        G (∑ l ∈ S, ρ l) x ∈ (φ (i _ (hp j))).source := fun S j x hx => by
      by_cases hxA : x ∈ A
      · rw [hGA _ x hxA, ← F.eq_fst t₀ hxA]
        exact ht j t₀ (by simp) x hx
      · have h0 : 0 ≤ (∑ l ∈ S, ρ l) x := by
          rw [ContinuousMap.sum_apply]
          exact Finset.sum_nonneg fun l _ => (hρ l x).1
        have h1 : (∑ l ∈ S, ρ l) x ≤ 1 := by
          rw [ContinuousMap.sum_apply, ← hρ1 x hxA]
          exact Finset.sum_le_univ_sum_of_nonneg fun l => (hρ l x).1
        refine ht j _ ?_ x hx
        have := abs_projIcc_sub_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)
          (c := t₀ + (∑ l ∈ S, ρ l) x * (t - t₀)) (d := t₀)
        rw [projIcc_val, add_sub_cancel_left, abs_mul, abs_of_nonneg h0] at this
        exact this.trans (mul_le_of_le_one_left (abs_nonneg _) h1)
    have hE : ∀ S : Finset (Fin T.card), (∀ᶠ g in 𝓝 (G (∑ l ∈ S, ρ l)), g ∈ M → g ∈ E) ↔
        ∀ᶠ g in 𝓝 (F.curry t₀), g ∈ M → g ∈ E := fun S => by
      induction S using Finset.induction with
      | empty =>
        have : G (∑ l ∈ ∅, ρ l) = F.curry t₀ := by
          ext x
          simp [G]
        rw [this]
      | insert j S hj ih =>
        have hK : EqOn (G (∑ l ∈ insert j S, ρ l)) (G (∑ l ∈ S, ρ l)) (tsupport (ρ j))ᶜ :=
          fun x hx => by
            simp [G, Finset.sum_insert hj, image_eq_zero_of_notMem_tsupport hx]
        have hA : EqOn (G (∑ l ∈ insert j S, ρ l)) (G (∑ l ∈ S, ρ l)) A := fun x hx => by
          rw [hGA _ x hx, hGA _ x hx]
        rw [← ih]
        exact ⟨h.eventually_of_chart _ (hφ _) (isClosed_tsupport _) hK hA
          (fun x hx => hG S j x (hρV j hx)) fun x hx => hG _ j x (hρV j hx),
          h.eventually_of_chart _ (hφ _) (isClosed_tsupport _) hK.symm hA.symm
          (fun x hx => hG _ j x (hρV j hx)) fun x hx => hG S j x (hρV j hx)⟩
    have h0 := hE Finset.univ
    have h1 : G (∑ l, ρ l) = F.curry t := by
      ext x
      by_cases hxA : x ∈ A
      · rw [hGA _ x hxA]
        exact (F.eq_fst t hxA).symm
      · simp [G, hρ1 x hxA]
    rw [h1] at h0
    exact ⟨h0.1, h0.2⟩
  exact key.self_of_nhds h₀

end HasMoves

end KirbySiebenmann

end
