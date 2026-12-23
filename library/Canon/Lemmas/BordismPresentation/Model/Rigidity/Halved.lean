/-
Surfaces made of two discs along arcs between their ends.
-/
import Canon.Lemmas.BordismPresentation.Model.Rigidity.GlueHalves

/-!
# Halved surfaces

A surface is halved by two sets when they are discs whose rims consist of the ends and of the
other disc, and meet in finitely many disjoint arcs between the ends.  An isomorphism of bordisms
carries halvings to halvings.  A homeomorphism onto a halved surface which keeps the real points,
those of both halves, keeps the halves as soon as it keeps a point of each open half.

## Main definitions

* `BordismPresentation.Rigidity.IsHalvedIn`: halved parts of a space.
* `BordismPresentation.Rigidity.IsHalved`: halved surfaces.

## Main results

* `IsHalved.of_collarDiffeo`: transport along an isomorphism.
* `IsHalved.subset_arc`: connected sets of real points lie in single arcs.
* `IsHalved.halves_eq_of_real`: keeping real points is keeping halves.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Function Metric BordismB Manifold BallCut

noncomputable section

namespace BordismPresentation.Rigidity

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- The sets `H` halve their union, whose rim lies in `E`, along the arcs `e`. -/
structure IsHalvedIn {X : Type*} [TopologicalSpace X] (E : Set X) (H : Bool → Set X) {κ : Type*}
    (e : κ → Set X) : Prop where
  /-- The halves meet in the arcs. -/
  meet : H true ∩ H false = ⋃ k, e k
  /-- The arcs are disjoint. -/
  disjoint : Pairwise fun j k => Disjoint (e j) (e k)
  /-- The halves are discs with the rim and the other half on their rims. -/
  disc : ∀ b, IsBallPair ℂ (H b) (E ∪ H (!b))
  /-- The arcs run between points of the rim. -/
  arc : ∀ k, IsBallPair ℝ (e k) E

/-- The sets `H` halve the bordism `S` along the arcs `e`: they halve all of it, with the ends as
the rim. -/
structure IsHalved (S : BordismB M N) (H : Bool → Set S.carrier) {κ : Type*}
    (e : κ → Set S.carrier) : Prop extends IsHalvedIn (endsSet S) H e where
  /-- The halves cover. -/
  cover : H true ∪ H false = univ

/-- A ball minus its sphere is preconnected and dense in the ball. -/
theorem isPreconnected_diff_sphere {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {A T : Set X} (h : IsBallPair E A T) :
    IsPreconnected (A \ T) ∧ A ⊆ closure (A \ T) := by
  obtain ⟨a, ha⟩ := h
  let g : closedBall (0 : E) 1 → X := fun v => a.symm v
  have hg : Continuous g := continuous_subtype_val.comp a.symm.continuous
  let U : Set (closedBall (0 : E) 1) := {v | ‖(v : E)‖ < 1}
  have himg : g '' U = A \ T := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨(a.symm v).2, fun hT => ?_⟩
      have e := (ha (a.symm v)).1 hT
      rw [a.apply_symm_apply] at e
      exact hv.ne e
    · rintro ⟨hx, hxT⟩
      refine ⟨a ⟨x, hx⟩, ?_, congrArg Subtype.val (a.symm_apply_apply _)⟩
      exact lt_of_le_of_ne (mem_closedBall_zero_iff.1 (a ⟨x, hx⟩).2) fun e => hxT ((ha ⟨x, hx⟩).2 e)
  have hU : Subtype.val '' U = ball (0 : E) 1 := by
    ext v
    exact ⟨fun ⟨w, hw, hv⟩ => hv ▸ mem_ball_zero_iff.2 hw,
      fun hv => ⟨⟨v, ball_subset_closedBall hv⟩, mem_ball_zero_iff.1 hv, rfl⟩⟩
  refine ⟨himg ▸ ?_, fun x hx => ?_⟩
  · refine IsPreconnected.image ?_ g hg.continuousOn
    exact Topology.IsInducing.subtypeVal.isPreconnected_image.1
      (hU ▸ (convex_ball (0 : E) 1).isPreconnected)
  · have hd : closure U = univ := by
      refine eq_univ_of_forall fun v => ?_
      rw [closure_subtype, hU, closure_ball (0 : E) one_ne_zero]
      exact v.2
    rw [← himg]
    have := image_closure_subset_closure_image hg (s := U)
    rw [hd] at this
    exact this ⟨a ⟨x, hx⟩, mem_univ _, congrArg Subtype.val (a.symm_apply_apply _)⟩

variable {S T : BordismB M N}

/-- An isomorphism of bordisms carries the ends to the ends. -/
theorem mem_endsSet_apply_iff (p : CollarDiffeo S T) (x : S.carrier) :
    p x ∈ endsSet T ↔ x ∈ endsSet S := by
  obtain ⟨ε, hε, h⟩ := p.inCollar
  obtain ⟨ε', hε', h'⟩ := p.outCollar
  have h0 : ∀ {δ : ℝ}, 0 < δ → (halfLineMk 0).1 0 < δ := fun hδ => by simpa [halfLineMk] using hδ
  have e₁ : ∀ y, p (S.inCollar (halfLineMk 0, y)) = T.inCollar (halfLineMk 0, y) :=
    fun y => h (halfLineMk 0, y) (h0 hε)
  have e₂ : ∀ y, p (S.outCollar (halfLineMk 0, y)) = T.outCollar (halfLineMk 0, y) :=
    fun y => h' (halfLineMk 0, y) (h0 hε')
  constructor
  · rintro (⟨y, hy⟩ | ⟨y, hy⟩)
    · exact .inl ⟨y, p.toDiffeomorph.injective ((e₁ y).trans hy)⟩
    · exact .inr ⟨y, p.toDiffeomorph.injective ((e₂ y).trans hy)⟩
  · rintro (⟨y, rfl⟩ | ⟨y, rfl⟩)
    exacts [.inl ⟨y, (e₁ y).symm⟩, .inr ⟨y, (e₂ y).symm⟩]

variable {κ : Type*} {H : Bool → Set S.carrier} {e : κ → Set S.carrier}

/-- A halving is transported along an isomorphism of bordisms. -/
theorem IsHalved.of_collarDiffeo {H' : Bool → Set T.carrier} {e' : κ → Set T.carrier}
    (h : IsHalved T H' e') (p : CollarDiffeo S T) :
    IsHalved S (fun b => p ⁻¹' H' b) fun k => p ⁻¹' e' k := by
  let q : S.carrier ≃ₜ T.carrier := p.toDiffeomorph.toHomeomorph
  have himg : ∀ Z : Set T.carrier, q.symm '' Z = p ⁻¹' Z :=
    fun Z => congrFun q.image_symm Z
  refine ⟨⟨by rw [← preimage_inter, h.meet, preimage_iUnion],
    fun j k hjk => (h.disjoint hjk).preimage _, fun b => ?_, fun k => ?_⟩,
    by rw [← preimage_union, h.cover, preimage_univ]⟩
  · have := (h.disc b).image q.symm
    rw [himg, himg] at this
    refine isBallPair_congr this fun x _ => ?_
    simp only [preimage_union, mem_union, mem_preimage]
    rw [mem_endsSet_apply_iff p x]
  · have := (h.arc k).image q.symm
    rw [himg, himg] at this
    exact isBallPair_congr this fun x _ => mem_endsSet_apply_iff p x

/-- The arcs are closed. -/
theorem IsHalved.isClosed_arc (h : IsHalved S H e) (k : κ) : IsClosed (e k) :=
  (h.arc k).isClosed

/-- A preconnected set of real points lies in the arc of any of its points. -/
theorem IsHalved.subset_arc [Finite κ] (h : IsHalved S H e) {C : Set S.carrier}
    (hC : IsPreconnected C) (hsub : C ⊆ H true ∩ H false) {k : κ} {x : S.carrier} (hx : x ∈ C)
    (hk : x ∈ e k) : C ⊆ e k := by
  let rest : Set S.carrier := ⋃ j ∈ {j : κ | j ≠ k}, e j
  have hrest : IsClosed rest := (toFinite {j : κ | j ≠ k}).isClosed_biUnion fun j _ =>
    h.isClosed_arc j
  have hcover : C ⊆ e k ∪ rest := fun y hy => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (h.meet.subset (hsub hy))
    by_cases hjk : j = k
    exacts [.inl (hjk ▸ hj), .inr (mem_iUnion₂.2 ⟨j, hjk, hj⟩)]
  have hdisj : C ∩ (e k ∩ rest) = ∅ := by
    refine eq_empty_of_forall_notMem fun y hy => ?_
    obtain ⟨j, hjk, hj⟩ := mem_iUnion₂.1 hy.2.2
    exact disjoint_left.1 (h.disjoint hjk) hj hy.2.1
  intro y hy
  by_contra hy'
  obtain ⟨z, hz⟩ := isPreconnected_closed_iff.1 hC _ _ (h.isClosed_arc k) hrest hcover
    ⟨x, hx, hk⟩ ⟨y, hy, (hcover hy).resolve_left hy'⟩
  exact (hdisj.subset hz).elim

/-- **Keeping real points is keeping halves.**  A homeomorphism onto a halved surface which
carries the common part of two closed sets covering its source onto the real points, and a point
of each of them off the common part into the half of the same sign, carries the sets onto the
halves. -/
theorem IsHalved.halves_eq_of_real (h : IsHalved S H e) {X : Type*} [TopologicalSpace X]
    {K : Bool → Set X} (hK : ∀ b, IsClosed (K b)) (hKcover : K true ∪ K false = univ)
    (c : X ≃ₜ S.carrier)
    (hreal : ∀ y, c y ∈ H true ∩ H false ↔ y ∈ K true ∩ K false)
    (hpt : ∀ b, ∃ y, y ∈ K b ∧ y ∉ K (!b) ∧ c y ∈ H b) (b : Bool) (y : X) :
    c y ∈ H b ↔ y ∈ K b := by
  have hboth : ∀ (b : Bool) (y : X), y ∈ K b → y ∈ K (!b) → y ∈ K true ∩ K false := fun b y h₁ h₂ =>
    by cases b <;> exact ⟨by assumption, by assumption⟩
  have hbothS : ∀ (b : Bool) (z : S.carrier), z ∈ H b → z ∈ H (!b) → z ∈ H true ∩ H false :=
    fun b z h₁ h₂ => by cases b <;> exact ⟨by assumption, by assumption⟩
  have hmem : ∀ (b : Bool) (z : S.carrier), z ∈ H b ∨ z ∈ H (!b) := fun b z => by
    have hz := h.cover.symm.subset (mem_univ z)
    cases b
    exacts [hz.symm, hz]
  have hmemK : ∀ (b : Bool) (y : X), y ∈ K b ∨ y ∈ K (!b) := fun b y => by
    have hy := hKcover.symm.subset (mem_univ y)
    cases b
    exacts [hy.symm, hy]
  -- the open half goes to the open half
  have hopen : ∀ b, ∀ y, c y ∈ H b → c y ∉ H (!b) → y ∈ K b := fun b y hy hy' => by
    obtain ⟨hcon, hden⟩ := isPreconnected_diff_sphere (h.disc b)
    have hU : IsPreconnected (H b \ H (!b)) := hcon.subset_closure
      (fun z hz => ⟨hz.1, fun h' => hz.2 (.inr h')⟩) fun z hz => hden hz.1
    have hpre : IsPreconnected (c ⁻¹' (H b \ H (!b))) := c.isPreconnected_preimage.2 hU
    obtain ⟨y₀, h₀, h₀', h₀''⟩ := hpt b
    have hy₀ : y₀ ∈ c ⁻¹' (H b \ H (!b)) := ⟨h₀'', fun h' => h₀'
      (by
        have := (hreal y₀).1 (hbothS b _ h₀'' h')
        cases b
        exacts [this.1, this.2])⟩
    rcases hmemK b y with hb | hb
    · exact hb
    · exfalso
      obtain ⟨z, hz, hz₁, hz₂⟩ := isPreconnected_closed_iff.1 hpre _ _ (hK b) (hK (!b))
        (fun z _ => hmemK b z) ⟨y₀, hy₀, h₀⟩ ⟨y, ⟨hy, hy'⟩, hb⟩
      have := (hreal z).2 (hboth b z hz₁ hz₂)
      cases b
      exacts [hz.2 this.1, hz.2 this.2]
  constructor
  · intro hy
    by_cases hy' : c y ∈ H (!b)
    · have := (hreal y).1 (hbothS b _ hy hy')
      cases b
      exacts [this.2, this.1]
    · exact hopen b y hy hy'
  · intro hy
    by_contra hn
    have hy' : y ∈ K (!b) := hopen (!b) y ((hmem b (c y)).resolve_left hn) (by rwa [Bool.not_not])
    have := (hreal y).2 (hboth b y hy hy')
    cases b
    exacts [hn this.2, hn this.1]

end BordismPresentation.Rigidity
