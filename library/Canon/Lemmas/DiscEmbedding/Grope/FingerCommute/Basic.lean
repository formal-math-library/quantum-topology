/-
Plumbed discs moved inside a compact set, and meridian classes.
-/
import Canon.Lemmas.DiscEmbedding.Grope.Basic
import Canon.Lemmas.FundamentalGroup.FreeLoop

/-!
# Discs moved inside a compact set

A finger move changes plumbed discs inside a compact set `K`: near a core point off `K` the
thickening is the old one, and a core point either stays or moves within `K`.  If `K` lies in an
open set off `X` then attachment to `X` and collars persist.  A meridian class at a point of a
disc is one represented by all small circles about the disc at that point; such classes survive
moves inside sets avoiding the point.

## Main definitions

* `DiscEmbedding.PlumbedDiscs.IsMovedIn`.
* `DiscEmbedding.PlumbedDiscs.IsMeridianClass`.
-/

open Set Metric Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding.PlumbedDiscs

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
  {D D' D'' : PlumbedDiscs J M ι} {K K' W X : Set M}

/-- The discs `D'` are the discs `D` moved inside `K`. -/
structure IsMovedIn (D D' : PlumbedDiscs J M ι) (K : Set M) : Prop where
  /-- The fibres do not grow. -/
  radius_le : D'.radius ≤ D.radius
  /-- Near a core point off `K` nothing changes. -/
  eventuallyEq : ∀ i, ∀ x : ℂ, ‖x‖ ≤ 1 → D.toFun i (x, 0) ∉ K →
    D'.toFun i =ᶠ[𝓝 (x, 0)] D.toFun i
  /-- A core point stays or moves within `K`. -/
  core : ∀ i, ∀ x : ℂ, ‖x‖ ≤ 1 → D'.toFun i (x, 0) = D.toFun i (x, 0) ∨
    (D.toFun i (x, 0) ∈ K ∧ D'.toFun i (x, 0) ∈ K)
  /-- Near the rims nothing changes. -/
  rim : ∃ δ > 0, ∀ i x v, 1 - δ < ‖x‖ → D'.toFun i (x, v) = D.toFun i (x, v)

namespace IsMovedIn

/-- Nothing moved. -/
theorem refl (D : PlumbedDiscs J M ι) (K : Set M) : D.IsMovedIn D K :=
  ⟨le_rfl, fun _ _ _ _ => EventuallyEq.rfl, fun _ _ _ => Or.inl rfl, 1, one_pos,
    fun _ _ _ _ => rfl⟩

/-- Moves compose. -/
theorem trans (h : D.IsMovedIn D' K) (h' : D'.IsMovedIn D'' K') : D.IsMovedIn D'' (K ∪ K') := by
  refine ⟨h'.radius_le.trans h.radius_le, fun i x hx hK => ?_, fun i x hx => ?_, ?_⟩
  · simp only [mem_union, not_or] at hK
    have h1 := h.eventuallyEq i x hx hK.1
    exact (h'.eventuallyEq i x hx (h1.eq_of_nhds ▸ hK.2)).trans h1
  · rcases h.core i x hx with e | ⟨m, m'⟩ <;> rcases h'.core i x hx with e' | ⟨n, n'⟩
    · exact Or.inl (e'.trans e)
    · exact Or.inr ⟨Or.inr (e ▸ n), Or.inr n'⟩
    · exact Or.inr ⟨Or.inl m, Or.inl (e' ▸ m')⟩
    · exact Or.inr ⟨Or.inl m, Or.inr n'⟩
  · obtain ⟨δ, hδ, hr⟩ := h.rim
    obtain ⟨δ', hδ', hr'⟩ := h'.rim
    refine ⟨min δ δ', lt_min hδ hδ', fun i x v hx => ?_⟩
    have h1 : 1 - δ' < ‖x‖ := lt_of_le_of_lt (by linarith [min_le_right δ δ']) hx
    have h2 : 1 - δ < ‖x‖ := lt_of_le_of_lt (by linarith [min_le_left δ δ']) hx
    rw [hr' i x v h1, hr i x v h2]

/-- Off `K` the new discs are the old ones. -/
theorem support_diff (h : D.IsMovedIn D' K) : D'.support \ K = D.support \ K := by
  ext y
  constructor <;> rintro ⟨hy, hK⟩ <;> refine ⟨?_, hK⟩ <;>
    obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hy <;>
    refine mem_iUnion.2 ⟨i, x, hx, ?_⟩ <;>
    rcases h.core i x (mem_closedBall_zero_iff.1 hx) with e | ⟨m, m'⟩
  exacts [e.symm, absurd m' hK, e, absurd m hK]

/-- Attachment persists. -/
theorem attachedTo (h : D.IsMovedIn D' K) (hKX : Disjoint K X) (hX : D.AttachedTo X) :
    D'.AttachedTo X := fun i x hx => by
  rcases h.core i x (mem_closedBall_zero_iff.1 hx) with e | ⟨m, m'⟩
  · rw [e]
    exact hX i x hx
  · rw [← hX i x hx]
    exact ⟨fun h' => absurd h' (disjoint_left.1 hKX m'),
      fun h' => absurd h' (disjoint_left.1 hKX m)⟩

/-- Collars persist. -/
theorem hasCollar (h : D.IsMovedIn D' K) {i : ι} {C : ℂ × ℂ → M} (hC : D.HasCollar i C) :
    D'.HasCollar i C := by
  obtain ⟨δ, hδ, hc⟩ := hC
  obtain ⟨δ', hδ', hr⟩ := h.rim
  refine ⟨min δ δ', lt_min hδ hδ', fun s ρ v hρ hv => ?_⟩
  rw [hr i _ v, hc s ρ v (hρ.trans_le (min_le_left _ _)) (hv.trans_le (min_le_left _ _))]
  rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one]
  refine lt_of_lt_of_le ?_ (le_abs_self _)
  linarith [le_abs_self ρ, hρ.trans_le (min_le_right δ δ')]

end IsMovedIn

/-- The element `a` is represented by all small circles about the disc `i` at `x` in `W` off the
discs. -/
def IsMeridianClass (D : PlumbedDiscs J M ι) (W : Set M) (i : ι) (x : ℂ)
    {y : ↥(W \ D.support)} (a : FundamentalGroup ↥(W \ D.support) y) : Prop :=
  D.toFun i (x, 0) ∈ W ∧ ∃ ε > (0 : ℝ), ∀ r : ℝ, 0 < r → r ≤ ε →
    ∃ γ : C(Circle, ↥(W \ D.support)),
      (∀ z : Circle, (γ z : M) = D.toFun i (x, (r : ℂ) * (z : ℂ))) ∧
        FundamentalGroup.RepresentsLoop a γ

/-- The free loops off `K` are carried along by `φ`. -/
def KeepsLoops {S S' : Set M} (K : Set M) {y : S} {y' : S'}
    (φ : FundamentalGroup S y →* FundamentalGroup S' y') : Prop :=
  ∀ (g : FundamentalGroup S y) (γ : C(Circle, S)) (γ' : C(Circle, S')),
    (∀ z, (γ' z : M) = γ z) → (∀ z, (γ z : M) ∉ K) → FundamentalGroup.RepresentsLoop g γ →
      FundamentalGroup.RepresentsLoop (φ g) γ'

/-- A meridian class at a point off `K` is carried to one. -/
theorem IsMeridianClass.map {i : ι} {x : ℂ} {y : ↥(W \ D.support)} {y' : ↥(W \ D'.support)}
    {a : FundamentalGroup ↥(W \ D.support) y} (ha : D.IsMeridianClass W i x a)
    (h : D.IsMovedIn D' K) (hK : IsClosed K) (hx : ‖x‖ ≤ 1) (hxK : D.toFun i (x, 0) ∉ K)
    {φ : FundamentalGroup ↥(W \ D.support) y →* FundamentalGroup ↥(W \ D'.support) y'}
    (hφ : KeepsLoops K φ) : D'.IsMeridianClass W i x (φ a) := by
  obtain ⟨hxW, ε, hε, ha⟩ := ha
  have hev := h.eventuallyEq i x hx hxK
  refine ⟨hev.eq_of_nhds.symm ▸ hxW, ?_⟩
  have hc : ContinuousAt (D.toFun i) (x, 0) :=
    (D.contMDiffOn i).continuousOn.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds
      ⟨mem_ball_zero_iff.2 (by linarith), mem_ball_self D.radius_pos⟩)
  obtain ⟨ε', hε', hball⟩ := Metric.mem_nhds_iff.1
    (inter_mem hev (hc.preimage_mem_nhds (hK.isOpen_compl.mem_nhds hxK)))
  refine ⟨min ε (ε' / 2), lt_min hε (half_pos hε'), fun r hr hrε => ?_⟩
  obtain ⟨γ, hγ, hrep⟩ := ha r hr (hrε.trans (min_le_left _ _))
  have hmem : ∀ z : Circle, D'.toFun i (x, (r : ℂ) * z) = D.toFun i (x, (r : ℂ) * z) ∧
      D.toFun i (x, (r : ℂ) * z) ∉ K := fun z => by
    refine hball (?_ : (x, (r : ℂ) * z) ∈ ball (x, (0 : ℂ)) ε')
    rw [mem_ball, Prod.dist_eq, dist_self, dist_zero_right, norm_mul, Complex.norm_real,
      Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_pos hr, max_eq_right hr.le]
    linarith [hrε.trans (min_le_right _ _)]
  have hin : ∀ z : Circle, (γ z : M) ∈ W \ D'.support := fun z => by
    refine ⟨(γ z).2.1, fun hs => (γ z).2.2 ?_⟩
    exact ((Set.ext_iff.1 h.support_diff _).1 ⟨hs, hγ z ▸ (hmem z).2⟩).1
  refine ⟨⟨fun z => ⟨γ z, hin z⟩, by fun_prop⟩, fun z => (hγ z).trans (hmem z).1.symm,
    hφ a γ _ (fun z => rfl) (fun z => hγ z ▸ (hmem z).2) hrep⟩

end DiscEmbedding.PlumbedDiscs
