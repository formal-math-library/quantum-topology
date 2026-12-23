/-
Where the orbits of a pair between two ends come from.
-/
import Canon.Bridge.Proofs.Sutured.EndFlow.Ends
import Canon.Bridge.Proofs.Sutured.EndFlow.Pair
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.BranchStep
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.ZeroIndex
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.ZeroCoordinates
import Canon.Other.Proofs.Lemmas.Topology.Flow.Branches

/-!
# The origins of the orbits of a pair

With the two ends collapsed the flow of a pair has finitely many rest points and the height
increases along every other orbit.  So every orbit of the interior comes from the bottom end or
from a zero, those that come from the bottom end or from a source are dense, and the sources
together with the branches into saddles of index one are closed as soon as these branches come
from below.

## Main definitions

* `Sutured.EndFlow.ComesFromBelow ι v f φ y`: the orbit of `y` comes from the bottom end or from
  a source.

## Main results

* `Sutured.EndFlow.IsPairFlow.exists_tendsto_atBot`: every orbit has an origin.
* `Sutured.EndFlow.IsPairFlow.dense_comesFromBelow`: those from below are dense.
* `Sutured.EndFlow.IsPairFlow.isClosed_branches`: the lower graph is closed.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured.EndFlow

open Canon.FlowAttractor Canon.MorseDynamics

universe u

variable {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M] {P : Type u} [TopologicalSpace P]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) P] [IsManifold (𝓡 n) ∞ P] {ι : P → M}
  {v : M → EuclideanSpace ℝ (Fin n)} {f : M → ℝ} {Θ : Flow ℝ M} {φ : ℝ → P → P}

/-- The orbit of `y` comes from the bottom end. -/
def ComesFromBottom (ι : P → M) (f : M → ℝ) (φ : ℝ → P → P) (y : P) : Prop :=
  Tendsto (fun t => f (ι (φ t y))) atBot (𝓝 (-1))

/-- The orbit of `y` comes from the bottom end or from a source. -/
def ComesFromBelow (ι : P → M) (v : M → EuclideanSpace ℝ (Fin n)) (f : M → ℝ) (φ : ℝ → P → P)
    (y : P) : Prop :=
  ComesFromBottom ι f φ y ∨
    ∃ p, Canon.IsLinearZero (pullField ι v) p 0 ∧ Tendsto (fun t => φ t y) atBot (𝓝 p)

/-- The lower graph of some saddles: the sources, the saddles and the branches into them. -/
def lowBranches (ι : P → M) (v : M → EuclideanSpace ℝ (Fin n)) (φ : ℝ → P → P) (Q : Set P) :
    Set P :=
  {p | Canon.IsLinearZero (pullField ι v) p 0} ∪ {y | ∃ q ∈ Q, Tendsto (fun t => φ t y) atTop (𝓝 q)}

/-- The bottom end and the sources, in the collapsed space. -/
def lowEnds (ι : P → M) (v : M → EuclideanSpace ℝ (Fin n)) (f : M → ℝ) : Set (Ends f) :=
  {c | Ends.height c = -1} ∪
    (fun y => Ends.mk f (ι y)) '' {p | Canon.IsLinearZero (pullField ι v) p 0}

/-- Coordinates at a rest point are carried along an equivariant open embedding. -/
def mapRestPoint {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {a : Flow ℝ A}
    {b : Flow ℝ B} {Eu Es : Type*} [NormedAddCommGroup Eu] [NormedSpace ℝ Eu]
    [NormedAddCommGroup Es] [NormedSpace ℝ Es] {p : A} {j : A → B}
    (hj : Topology.IsOpenEmbedding j) (heq : ∀ t x, j (a t x) = b t (j x))
    (ψ : LinearRestPoint a p Eu Es) : LinearRestPoint b (j p) Eu Es where
  toFun := j ∘ ψ.toFun
  radius := ψ.radius
  radius_pos := ψ.radius_pos
  isOpenEmbedding := hj.comp ψ.isOpenEmbedding
  map_zero := congrArg j ψ.map_zero
  map_flow x y t ht hx hy := by
    rw [Function.comp_apply, Function.comp_apply, ← heq, ψ.map_flow x y t ht hx hy]

variable [T2Space M] [T2Space P] [CompactSpace M]

namespace IsEndPair

variable (h : IsEndPair ι v f)
include h

omit [IsManifold (𝓡 n) ∞ P] [T2Space M] [T2Space P] [CompactSpace M] in
/-- The model lies in the collapsed space as an open subspace. -/
theorem isOpenEmbedding_mk : Topology.IsOpenEmbedding fun y => Ends.mk f (ι y) := by
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (Ends.continuous_mk.comp h.isInteriorModel.contMDiff.continuous) (fun y z hyz => ?_)
    fun U hU => ?_
  · exact h.isInteriorModel.isOpenEmbedding.injective
      (Ends.eq_of_mk_eq (h.abs_lt y).ne hyz)
  · rw [show (fun y => Ends.mk f (ι y)) '' U = Ends.mk f '' (ι '' U) from (image_image _ _ _).symm]
    exact Ends.isOpen_image (h.isInteriorModel.isOpenEmbedding.isOpenMap U hU)
      (by rintro _ ⟨y, -, rfl⟩; exact (h.abs_lt y).ne)

omit [T2Space P] [T2Space M] [CompactSpace M] in
/-- The bottom end and the sources are finitely many. -/
theorem finite_lowEnds : (lowEnds ι v f).Finite := by
  refine Set.Finite.union (Set.Subsingleton.finite ?_)
    ((h.finite_zero.subset fun p hp => ?_).image _)
  · intro c hc d hd
    obtain ⟨x, rfl⟩ := Ends.mk_surjective c
    obtain ⟨y, rfl⟩ := Ends.mk_surjective d
    exact Ends.mk_eq_of_abs (show |f x| = 1 by rw [show f x = -1 from hc]; norm_num)
      (show f x = f y from (show f x = -1 from hc).trans (show f y = -1 from hd).symm)
  · obtain ⟨χ, hχ⟩ := Canon.IsLinearZero.exists_chart hp
    exact (hχ.eq_zero_iff hχ.mem_source).2 rfl

end IsEndPair

namespace IsPairFlow

variable (h : IsEndPair ι v f) (hF : IsPairFlow ι v Θ φ)
include h hF

/-- The flow on the collapsed space. -/
abbrev endsFlow : Flow ℝ (Ends f) :=
  endFlow h.contMDiff_height.continuous Θ fun _ hq => hF.eq_self_of_abs h hq

omit [T2Space P] in
/-- The collapsed flow over the model. -/
theorem endsFlow_reverse_mk (t : ℝ) (y : P) :
    (hF.endsFlow h).reverse t (Ends.mk f (ι y)) = Ends.mk f (ι (φ (-t) y)) := by
  rw [hF.map_flow]
  rfl

omit [T2Space P] in
/-- Backwards the height decreases strictly along the orbits that are not rest points. -/
theorem isStrictlyDecreasing :
    IsStrictlyDecreasing (hF.endsFlow h).reverse (Ends.height (f := f)) := by
  intro c hc t ht
  obtain ⟨x, rfl⟩ := Ends.mk_surjective c
  have hx : v x ≠ 0 := fun h0 => hc fun s => by
    show Ends.mk f (Θ (-s) x) = Ends.mk f x
    rw [hF.eq_self h h0]
  show f (Θ (-t) x) < f x
  have := hF.strictMono_height h hx (show -t < 0 by linarith)
  simpa using this

omit [T2Space P] in
/-- The collapsed flow has finitely many rest points. -/
theorem finite_restPoints : (restPoints (hF.endsFlow h).reverse).Finite := by
  have hsub : ∀ r : ℝ, |r| = 1 → {c : Ends f | Ends.height c = r}.Subsingleton := by
    intro r hr c hc d hd
    obtain ⟨x, rfl⟩ := Ends.mk_surjective c
    obtain ⟨y, rfl⟩ := Ends.mk_surjective d
    exact Ends.mk_eq_of_abs (show |f x| = 1 by rw [show f x = r from hc, hr])
      (show f x = f y from (show f x = r from hc).trans (show f y = r from hd).symm)
  refine (((hsub (-1) (by norm_num)).finite.union (hsub 1 (by norm_num)).finite).union
    (h.finite_zero.image fun y => Ends.mk f (ι y))).subset fun c hc => ?_
  obtain ⟨x, rfl⟩ := Ends.mk_surjective c
  have hx : v x = 0 := by
    by_contra hne
    have h1 := congrArg Ends.height (hc (-1 : ℝ))
    have h2 := hF.strictMono_height h hne (show (0 : ℝ) < 1 from one_pos)
    simp at h1 h2
    linarith
  by_cases ha : |f x| = 1
  · rcases (abs_eq (zero_le_one (α := ℝ))).1 ha with e | e
    · exact Or.inl (Or.inr e)
    · exact Or.inl (Or.inl e)
  · obtain ⟨y, rfl, hy⟩ := h.exists_of_eq_zero hx ha
    exact Or.inr ⟨y, hy, rfl⟩

omit [T2Space P] in
/-- A point of the collapsed space that comes near an inner point is an inner point. -/
theorem mem_range_of_tendsto {c : Ends f} {y : P} {l : Filter ℝ} [l.NeBot]
    (hc : Tendsto (fun t => (hF.endsFlow h).reverse t c) l (𝓝 (Ends.mk f (ι y)))) :
    c ∈ range fun y => Ends.mk f (ι y) := by
  obtain ⟨t, z, hz⟩ := (hc.eventually (h.isOpenEmbedding_mk.isOpen_range.mem_nhds
    (mem_range_self y))).exists
  refine ⟨φ t z, ?_⟩
  have := congrArg ((hF.endsFlow h).reverse (-t)) hz
  simp only [hF.endsFlow_reverse_mk h, neg_neg] at this
  rw [← (hF.endsFlow h).reverse.map_add, neg_add_cancel,
    (hF.endsFlow h).reverse.map_zero_apply] at this
  exact this

omit [T2Space P] in
/-- Convergence in the collapsed space is convergence on the model. -/
theorem tendsto_mk_iff {y z : P} {l : Filter ℝ} :
    Tendsto (fun t => (hF.endsFlow h).reverse t (Ends.mk f (ι y))) l (𝓝 (Ends.mk f (ι z))) ↔
      Tendsto (fun t => φ (-t) y) l (𝓝 z) := by
  simp only [hF.endsFlow_reverse_mk h]
  exact (h.isOpenEmbedding_mk.isEmbedding.tendsto_nhds_iff).symm

omit [T2Space P] in
/-- Every orbit comes from the bottom end or from a zero. -/
theorem exists_tendsto_atBot (y : P) :
    ComesFromBottom ι f φ y ∨
      ∃ z, pullField ι v z = 0 ∧ Tendsto (fun t => φ t y) atBot (𝓝 z) := by
  have := Ends.t2Space h.contMDiff_height.continuous
  obtain ⟨c, hc, hlim⟩ := (hF.isStrictlyDecreasing h).exists_tendsto
    (Ends.continuous_height h.contMDiff_height.continuous) (hF.finite_restPoints h)
    (Ends.mk f (ι y))
  have hht : Tendsto (fun t => f (ι (φ t y))) atBot (𝓝 (Ends.height c)) := by
    have h1 := ((Ends.continuous_height h.contMDiff_height.continuous).tendsto c).comp hlim
    simpa [Function.comp_def, hF.map_flow] using h1.comp tendsto_neg_atBot_atTop
  have hlt : Ends.height c < 1 :=
    (le_of_tendsto hht ((eventually_le_atBot 0).mono fun t ht => hF.monotone_comp h y ht)).trans_lt
      (by simp only [hF.isFlowOf.map_zero]; exact (abs_lt.1 (h.abs_lt y)).2)
  obtain ⟨x, rfl⟩ := Ends.mk_surjective c
  rw [Ends.height_mk] at hlt hht
  by_cases ha : |f x| = 1
  · left
    rcases (abs_eq (zero_le_one (α := ℝ))).1 ha with e | e
    · exact absurd e hlt.ne
    · rw [e] at hht; exact hht
  · right
    have hx : v x = 0 := by
      by_contra hne
      have h1 := congrArg Ends.height (hc (-1 : ℝ))
      have h2 := hF.strictMono_height h hne (show (0 : ℝ) < 1 from one_pos)
      simp at h1 h2
      linarith
    obtain ⟨z, rfl, hz⟩ := h.exists_of_eq_zero hx ha
    refine ⟨z, hz, ?_⟩
    simpa [Function.comp_def] using ((hF.tendsto_mk_iff h).1 hlim).comp tendsto_neg_atBot_atTop

omit [T2Space P] in
/-- The bottom end is stable for the backward flow. -/
theorem isStable_bottom {c : Ends f} (hc : Ends.height c = -1) :
    IsStable (hF.endsFlow h).reverse c := by
  intro U hU
  obtain ⟨V, hVU, hV, hcV⟩ := mem_nhds_iff.1 hU
  have hcont := Ends.continuous_height h.contMDiff_height.continuous
  have hpos : ∀ d ∈ Vᶜ, -1 < Ends.height d := fun d hd => by
    obtain ⟨x, rfl⟩ := Ends.mk_surjective d
    obtain ⟨x', rfl⟩ := Ends.mk_surjective c
    rcases (neg_le_of_abs_le (h.abs_le x)).lt_or_eq with h1 | h1
    · exact h1
    · exact absurd (Ends.mk_eq_of_abs (f := f) (show |f x| = 1 by rw [← h1]; norm_num)
        (show f x = f x' by rw [← h1]; exact hc.symm) ▸ hcV) hd
  obtain ⟨a, ha, hle⟩ := hV.isClosed_compl.isCompact.exists_forall_le' hcont.continuousOn hpos
  refine ⟨{d | Ends.height d < a}, (isOpen_lt hcont continuous_const).mem_nhds
    (show Ends.height c < a by rw [hc]; exact ha), fun d hd t ht => hVU ?_⟩
  by_contra hd'
  have := (hF.isStrictlyDecreasing h).antitone d ht
  simp only [Flow.map_zero_apply] at this
  exact absurd ((hle _ hd').trans this) (not_le.2 hd)

/-- Zeros are linear rest points of the collapsed flow. -/
theorem exists_linearRestPoint {p : P} {i : ℕ} (hp : Canon.IsLinearZero (pullField ι v) p i) :
    Nonempty (LinearRestPoint (hF.endsFlow h).reverse (Ends.mk f (ι p)) (Expanded n i (-1))
      (Contracted n i (-1))) := by
  obtain ⟨χ, hχ⟩ := hp.exists_chart
  obtain ⟨r, hr, hsub⟩ := Canon.exists_coordBox_subset
    (χ.open_target.mem_nhds (hχ.map_center ▸ χ.map_source hχ.mem_source))
  refine ⟨mapRestPoint (a := directedFlow hF.isFlowOf (-1)) (j := fun y => Ends.mk f (ι y))
    h.isOpenEmbedding_mk (fun t y => ?_)
    (linearRestPoint hχ hF.isFlowOf h.contMDiff_pull (Or.inr rfl) (half_pos hr)
      (by rw [mul_div_cancel₀ _ two_ne_zero]; exact hsub))⟩
  rw [hF.endsFlow_reverse_mk h]
  simp

/-- The bottom end and the sources are stable for the backward flow. -/
theorem isStable_lowEnds {c : Ends f} (hc : c ∈ lowEnds ι v f) :
    IsStable (hF.endsFlow h).reverse c := by
  rcases hc with hc | ⟨p, hp, rfl⟩
  · exact hF.isStable_bottom h hc
  · obtain ⟨ψ⟩ := hF.exists_linearRestPoint h hp
    have : IsEmpty {l : Fin n // Canon.morseSign 0 l = (-1 : ℝ)} :=
      ⟨fun l => by have := l.2; simp [Canon.morseSign] at this; linarith⟩
    exact ψ.isStable

omit [T2Space P] in
/-- An orbit from below has a backward limit among the low ends. -/
theorem exists_tendsto_lowEnds {y : P} (hy : ComesFromBelow ι v f φ y) :
    ∃ c ∈ lowEnds ι v f,
      Tendsto (fun t => (hF.endsFlow h).reverse t (Ends.mk f (ι y))) atTop (𝓝 c) := by
  have := Ends.t2Space h.contMDiff_height.continuous
  rcases hy with hy | ⟨p, hp, hlim⟩
  · obtain ⟨c, -, hlim⟩ := (hF.isStrictlyDecreasing h).exists_tendsto
      (Ends.continuous_height h.contMDiff_height.continuous) (hF.finite_restPoints h)
      (Ends.mk f (ι y))
    refine ⟨c, Or.inl (tendsto_nhds_unique ?_ (hy.comp tendsto_neg_atTop_atBot)), hlim⟩
    have h1 := ((Ends.continuous_height h.contMDiff_height.continuous).tendsto c).comp hlim
    simpa [Function.comp_def, hF.map_flow] using h1
  · exact ⟨_, Or.inr ⟨p, hp, rfl⟩, (hF.tendsto_mk_iff h).2 (hlim.comp tendsto_neg_atTop_atBot)⟩

/-- The orbits that come from below are dense. -/
theorem dense_comesFromBelow : Dense {y | ComesFromBelow ι v f φ y} := by
  have := Ends.t2Space h.contMDiff_height.continuous
  let κ := {p // pullField ι v p = 0 ∧ ¬Canon.IsLinearZero (pullField ι v) p 0}
  have : Countable κ := (h.finite_zero.subset fun p hp => hp.1).countable.to_subtype
  have hz : ∀ q : κ, ∃ i, 0 < i ∧ Canon.IsLinearZero (pullField ι v) q.1 i := fun q => by
    obtain ⟨i, hi⟩ := h.linear q.1 q.2.1
    exact ⟨i, Nat.pos_of_ne_zero fun h0 => q.2.2 (h0 ▸ hi), hi⟩
  choose idx hpos hlin using hz
  have : ∀ q : κ, Nontrivial (Expanded n (idx q) (-1)) := fun q => by
    have : Nonempty {l : Fin n // Canon.morseSign (idx q) l = (-1 : ℝ)} :=
      ⟨⟨⟨0, (hpos q).trans_le (hlin q).1⟩, by simp [Canon.morseSign, hpos q]⟩⟩
    infer_instance
  refine ((dense_setOf_forall_not_tendsto fun q : κ =>
    (hF.exists_linearRestPoint h (hlin q)).some).preimage h.isOpenEmbedding_mk.isOpenMap).mono
    fun y hy => ?_
  rcases hF.exists_tendsto_atBot h y with hb | ⟨z, hz, hlim⟩
  · exact Or.inl hb
  · refine Or.inr ⟨z, by_contra fun h0 => hy ⟨z, hz, h0⟩ ?_, hlim⟩
    exact (hF.tendsto_mk_iff h).2 (hlim.comp tendsto_neg_atTop_atBot)

/-- The lower graph of saddles of index one whose branches come from below is the trace on the
model of an attractor of the backward flow. -/
theorem exists_attractor {Q : Set P} (hQ : Q.Finite)
    (hQ1 : ∀ q ∈ Q, Canon.IsLinearZero (pullField ι v) q 1)
    (hb : ∀ y, ∀ q ∈ Q, y ≠ q → Tendsto (fun t => φ t y) atTop (𝓝 q) →
      ComesFromBelow ι v f φ y) :
    ∃ ψ : ∀ q : Q, LinearRestPoint (hF.endsFlow h).reverse (Ends.mk f (ι (q : P)))
        (Expanded n 1 (-1)) (Contracted n 1 (-1)),
      (∀ q a, ‖a‖ = (ψ q).radius → ∃ c ∈ lowEnds ι v f,
        Tendsto (fun t => (hF.endsFlow h).reverse t ((ψ q).toFun (a, 0))) atTop (𝓝 c)) ∧
      attractor ψ (lowEnds ι v f) =
        {c | Ends.height c = -1} ∪ (fun y => Ends.mk f (ι y)) '' lowBranches ι v φ Q := by
  have := hQ.to_subtype
  let ψ := fun q : Q => (hF.exists_linearRestPoint h (hQ1 q q.2)).some
  have hinner : ∀ (c : Ends f) (q : Q),
      Tendsto (fun t => (hF.endsFlow h).reverse t c) atBot (𝓝 (Ends.mk f (ι q))) →
      ∃ y, Ends.mk f (ι y) = c ∧ Tendsto (fun t => φ t y) atTop (𝓝 (q : P)) := fun c q hc => by
    obtain ⟨y, rfl⟩ := hF.mem_range_of_tendsto h hc
    refine ⟨y, rfl, ?_⟩
    simpa [Function.comp_def] using ((hF.tendsto_mk_iff h).1 hc).comp tendsto_neg_atTop_atBot
  refine ⟨ψ, forall_branch ψ fun q c hne hlim => ?_, ?_⟩
  · obtain ⟨y, rfl, hy⟩ := hinner c q hlim
    exact hF.exists_tendsto_lowEnds h (hb y q q.2 (fun e => hne (by rw [e])) hy)
  · rw [attractor_eq, lowEnds, lowBranches, image_union, union_assoc]
    congr 1
    refine congrArg _ (Subset.antisymm ?_ ?_)
    · rintro c ⟨q, hc⟩
      obtain ⟨y, rfl, hy⟩ := hinner c q hc
      exact mem_image_of_mem _ ⟨q, q.2, hy⟩
    · rintro _ ⟨y, ⟨q, hq, hy⟩, rfl⟩
      exact ⟨⟨q, hq⟩, (hF.tendsto_mk_iff h).2 (hy.comp tendsto_neg_atBot_atTop)⟩

/-- The lower graph of saddles of index one whose branches come from below is closed. -/
theorem isClosed_branches {Q : Set P} (hQ : Q.Finite)
    (hQ1 : ∀ q ∈ Q, Canon.IsLinearZero (pullField ι v) q 1)
    (hb : ∀ y, ∀ q ∈ Q, y ≠ q → Tendsto (fun t => φ t y) atTop (𝓝 q) →
      ComesFromBelow ι v f φ y) :
    IsClosed (lowBranches ι v φ Q) := by
  have := Ends.t2Space h.contMDiff_height.continuous
  have := hQ.to_subtype
  obtain ⟨ψ, hbr, he⟩ := hF.exists_attractor h hQ hQ1 hb
  have hcl := (isCompact_attractor ψ (fun c hc => hF.isStable_lowEnds h hc) hbr
    h.finite_lowEnds).isClosed.preimage h.isOpenEmbedding_mk.continuous
  rw [he, preimage_union, preimage_image_eq _ h.isOpenEmbedding_mk.injective] at hcl
  rwa [show (fun y => Ends.mk f (ι y)) ⁻¹' {c | Ends.height c = -1} = (∅ : Set P) from
    eq_empty_of_forall_notMem fun y hy => (abs_lt.1 (h.abs_lt y)).1.ne' hy, empty_union] at hcl

end IsPairFlow

end Sutured.EndFlow
