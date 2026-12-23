/-
Shifts and tameness in disjoint unions of representatives of 2-morphisms.
-/
import Canon.Lemmas.BordismPresentation.Signature.ShiftClasses
import Canon.Lemmas.BordismPresentation.Signature.Shifted
import Canon.Lemmas.BordismPresentation.Signature.WeightSummand

/-!
# Shifts of disjoint unions

Shifts of the two summands of a disjoint union give the shift of the union by the sum of the two
functions pushed to it.  So a shift of a union is one of the summands, and a summand of a tame
union is tame.

## Main results

* `BordismPresentation.Signature.IsTame.of_isDisjointUnion`: the summands of a tame union.
* `BordismPresentation.Signature.exists_shiftsBy_union`: shifts of the summands give one of the
  union.
* `BordismPresentation.Signature.exists_trace_summand`: parts of a summand in the union.
-/

open scoped Manifold ContDiff
open Set Function Topology TopologicalSpace

noncomputable section

namespace BordismPresentation.Signature

open BordismB BordismB.CSig

/-- A diffeomorphism of disjoint unions glued from diffeomorphisms of the summands. -/
theorem exists_diffeomorph_of_summands {m : ℕ} {M₁ N₁ M₂ N₂ M₃ N₃ : ClosedOrientedManifold m}
    {S₁ T₁ : BordismB M₁ N₁} {S₂ T₂ : BordismB M₂ N₂} {S₃ T₃ : BordismB M₃ N₃}
    {X X' : TwoBordism S₁ T₁} {Y Y' : TwoBordism S₂ T₂} {Z Z' : TwoBordism S₃ T₃}
    {j₁ : X.carrier → Z.carrier} {j₂ : Y.carrier → Z.carrier}
    {j₁' : X'.carrier → Z'.carrier} {j₂' : Y'.carrier → Z'.carrier}
    (h : BordismB.IsDisjointUnion ((𝓡∂ 1).prod (𝓡∂ (m + 1))) X.orientation Y.orientation
      Z.orientation j₁ j₂)
    (h' : BordismB.IsDisjointUnion ((𝓡∂ 1).prod (𝓡∂ (m + 1))) X'.orientation Y'.orientation
      Z'.orientation j₁' j₂')
    (ψ₁ : X.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ X'.carrier)
    (ψ₂ : Y.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ Y'.carrier)
    (hψ₁ : X.orientation.Preserves X'.orientation ψ₁)
    (hψ₂ : Y.orientation.Preserves Y'.orientation ψ₂) :
    ∃ Φ : Z.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ Z'.carrier,
      Z.orientation.Preserves Z'.orientation Φ ∧ (∀ p, Φ (j₁ p) = j₁' (ψ₁ p)) ∧
        ∀ q, Φ (j₂ q) = j₂' (ψ₂ q) := by
  have key : ∀ {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
      [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) A]
      [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))) B]
      [IsManifold ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ A] [IsManifold ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ B]
      {oA : Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ (m + 1))) A}
      {oB : Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ (m + 1))) B} {W : TwoBordism S₃ T₃}
      {a : A → W.carrier} {b : B → W.carrier},
      BordismB.IsDisjointUnion ((𝓡∂ 1).prod (𝓡∂ (m + 1))) oA oB W.orientation a b →
      ∃ e : (A ⊕ B) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W.carrier,
        (oA.sum oB).Preserves W.orientation e ∧ ⇑e = Sum.elim a b := by
    intro A B _ _ _ _ _ _ oA oB W a b ⟨⟨ha, hb⟩, hc, ⟨hda, hoa⟩, hdb, hob⟩
    have hbij : Bijective (Sum.elim a b) := by
      refine ⟨ha.sumElim hb fun p q e => disjoint_left.1 hc.disjoint ⟨p, e⟩ ⟨q, rfl⟩, fun w => ?_⟩
      rcases hc.sup_eq_top.ge (mem_univ w) with ⟨p, rfl⟩ | ⟨p, rfl⟩
      exacts [⟨Sum.inl p, rfl⟩, ⟨Sum.inr p, rfl⟩]
    refine ⟨IsLocalDiffeomorph.diffeomorphOfBijective (f := Sum.elim a b) ?_ hbij, ?_, rfl⟩
    · rintro (p | p)
      · exact isLocalDiffeomorphAt_comp_inl_iff.1 (hda p)
      · exact isLocalDiffeomorphAt_comp_inr_iff.1 (hdb p)
    · exact (Manifold.Orientation.preserves_sum_iff _ _ _ (Sum.elim a b)).2 ⟨hoa, hob⟩
  obtain ⟨e, he, hef⟩ := key h
  obtain ⟨e', he', hef'⟩ := key h'
  have hsum : (X.orientation.sum Y.orientation).Preserves (X'.orientation.sum Y'.orientation)
      (ψ₁.sumCongr ψ₂) :=
    Manifold.Orientation.Preserves.sumMap hψ₁ hψ₂
  refine ⟨e.symm.trans ((ψ₁.sumCongr ψ₂).trans e'),
    he.diffeomorph_symm.diffeomorph_trans (hsum.diffeomorph_trans he'), fun p => ?_, fun q => ?_⟩
  · show e' (ψ₁.sumCongr ψ₂ (e.symm (j₁ p))) = _
    rw [show j₁ p = e (Sum.inl p) by rw [hef]; rfl, e.symm_apply_apply, hef']
    rfl
  · show e' (ψ₁.sumCongr ψ₂ (e.symm (j₂ q))) = _
    rw [show j₂ q = e (Sum.inr q) by rw [hef]; rfl, e.symm_apply_apply, hef']
    rfl

/-- The end of an object's bounding surface over a disjoint union comes from one of the
summands. -/
theorem exists_outEnd_eq {A B C : Obj} {s : A.bounding.carrier → C.bounding.carrier}
    {t : B.bounding.carrier → C.bounding.carrier}
    (h : BordismB.IsDisjointUnion (𝓡∂ (1 + 1)) A.bounding.orientation B.bounding.orientation
      C.bounding.orientation s t) (c : C.manifold.carrier) :
    (∃ a, C.bounding.outEnd c = s (A.bounding.outEnd a)) ∨
      ∃ b, C.bounding.outEnd c = t (B.bounding.outEnd b) := by
  have key : ∀ (D : Obj) (s : D.bounding.carrier → C.bounding.carrier),
      IsLocalDiffeomorph (𝓡∂ (1 + 1)) (𝓡∂ (1 + 1)) ∞ s → ∀ w, s w = C.bounding.outEnd c →
      ∃ a, C.bounding.outEnd c = s (D.bounding.outEnd a) := by
    intro D s hs w hw
    have hc : C.bounding.outEnd c ∈ (𝓡∂ (1 + 1)).boundary C.bounding.carrier := by
      rw [C.bounding.boundary_eq]
      exact Or.inr ⟨(Manifold.halfLineMk 0, c), (halfLine_coord_eq_zero_iff _).2 rfl, rfl⟩
    have := ((hs w).isBoundaryPoint_iff (by simp)).2 (hw ▸ hc)
    obtain ⟨⟨u, a⟩, ha, rfl⟩ | ⟨⟨u, a⟩, ha, rfl⟩ := D.bounding.boundary_eq.le this
    · exact (IsEmpty.false a).elim
    · obtain rfl : u = Manifold.halfLineMk 0 := (halfLine_coord_eq_zero_iff _).1 ha
      exact ⟨a, hw.symm⟩
  rcases h.2.1.sup_eq_top.ge (mem_univ (C.bounding.outEnd c)) with ⟨w, hw⟩ | ⟨w, hw⟩
  exacts [Or.inl (key A s h.2.2.1.1 w hw), Or.inr (key B t h.2.2.2.1 w hw)]

/-- A summand of a tame bordism is tame, if its end points in the union come from its own. -/
theorem IsTame.of_summand {m : ℕ} {M N M' N' : ClosedOrientedManifold m} {S T : BordismB M N}
    {S' T' : BordismB M' N'} {X : TwoBordism S T} {Z : TwoBordism S' T'} (hZ : IsTame Z)
    {j : X.carrier → Z.carrier} (hj : Injective j)
    (hd : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ((𝓡∂ 1).prod (𝓡∂ (m + 1))) ∞ j)
    (hends : ∀ p, j p ∈ Z.endPoints → p ∈ X.endPoints) : IsTame X := by
  have hcomp : ∀ v, connectedComponent (j v) ⊆ j '' connectedComponent v := fun v =>
    IsClopen.connectedComponent_subset
      ⟨(isClosed_connectedComponent.isCompact.image hd.contMDiff.continuous).isClosed,
        hd.isOpenMap _ isOpen_connectedComponent⟩
      (mem_image_of_mem j _root_.mem_connectedComponent)
  have key : ∀ v, IsFloating X v → IsFloating Z (j v) := fun v hv q hq hqv => by
    obtain ⟨p, hp, rfl⟩ := hcomp v hqv
    exact hv p (hends p hq) hp
  intro v w hv hw
  exact hj.mem_set_image.1 (hcomp v (hZ _ _ (key v hv) (key w hw)))

variable {A B A' B' A'' B'' : Obj} {f f' : CSig.Hom A B} {g g' : CSig.Hom A' B'}
  {h h' : CSig.Hom A'' B''} {x x' : TwoHom f f'} {y y' : TwoHom g g'} {z z' : TwoHom h h'}
  {s₁ : A.bounding.carrier → A''.bounding.carrier}
  {s₂ : A'.bounding.carrier → A''.bounding.carrier}
  {t₁ : B.bounding.carrier → B''.bounding.carrier}
  {t₂ : B'.bounding.carrier → B''.bounding.carrier}
  {k₁ : f.bounding.carrier → h.bounding.carrier} {k₂ : g.bounding.carrier → h.bounding.carrier}
  {l₁ : f'.bounding.carrier → h'.bounding.carrier}
  {l₂ : g'.bounding.carrier → h'.bounding.carrier}
  {j₁ : x.bordism.carrier → z.bordism.carrier} {j₂ : y.bordism.carrier → z.bordism.carrier}
  {i₁ : x.bounding.carrier → z.bounding.carrier} {i₂ : y.bounding.carrier → z.bounding.carrier}

/-- The summands of a tame disjoint union are tame. -/
theorem IsTame.of_isDisjointUnion
    (hu : x.IsDisjointUnion y z s₁ s₂ t₁ t₂ k₁ k₂ l₁ l₂ j₁ j₂ i₁ i₂) (hz : IsTame z.bordism) :
    IsTame x.bordism ∧ IsTame y.bordism := by
  obtain ⟨⟨m₁, m₂, hm, hs, hs'⟩, ⟨n₁, n₂, hn, ht, ht'⟩, hj, -⟩ := hu
  obtain ⟨⟨hj₁, hj₂⟩, hjc, ⟨hd₁, -⟩, hd₂, -⟩ := hj
  refine ⟨hz.of_summand hj₁ hd₁ fun p hp => ?_, hz.of_summand hj₂ hd₂ fun p hp => ?_⟩
  · rcases hp with ⟨q, hq⟩ | ⟨q, hq⟩
    · rcases hm.2.1.2.1.sup_eq_top.ge (mem_univ q) with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · exact Or.inl ⟨a, hj₁ ((hs _ a).symm.trans hq)⟩
      · exact (disjoint_left.1 hjc.disjoint ⟨p, rfl⟩ ⟨_, (hs' _ a).symm.trans hq⟩).elim
    · rcases hn.2.1.2.1.sup_eq_top.ge (mem_univ q) with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · exact Or.inr ⟨a, hj₁ ((ht _ a).symm.trans hq)⟩
      · exact (disjoint_left.1 hjc.disjoint ⟨p, rfl⟩ ⟨_, (ht' _ a).symm.trans hq⟩).elim
  · rcases hp with ⟨q, hq⟩ | ⟨q, hq⟩
    · rcases hm.2.1.2.1.sup_eq_top.ge (mem_univ q) with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · exact (disjoint_left.1 hjc.disjoint ⟨_, (hs _ a).symm.trans hq⟩ ⟨p, rfl⟩).elim
      · exact Or.inl ⟨a, hj₂ ((hs' _ a).symm.trans hq)⟩
    · rcases hn.2.1.2.1.sup_eq_top.ge (mem_univ q) with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · exact (disjoint_left.1 hjc.disjoint ⟨_, (ht _ a).symm.trans hq⟩ ⟨p, rfl⟩).elim
      · exact Or.inr ⟨a, hj₂ ((ht' _ a).symm.trans hq)⟩

/-- A part of one summand is a part of the union, with the trace of the summand. -/
theorem exists_trace_summand
    (hu : x.IsDisjointUnion y z s₁ s₂ t₁ t₂ k₁ k₂ l₁ l₂ j₁ j₂ i₁ i₂)
    (U : Opens x.bounding.carrier) (hU : IsClosed (U : Set x.bounding.carrier))
    (U' : Opens y.bounding.carrier) (hU' : IsClosed (U' : Set y.bounding.carrier)) :
    ∃ V : Opens z.bounding.carrier, IsClosed (V : Set z.bounding.carrier) ∧
      j₁ ⁻¹' boundingTrace z V = boundingTrace x U ∧ j₂ ⁻¹' boundingTrace z V = boundingTrace y U'
          := by
  obtain ⟨-, -, -, -, -, -, -, hi, hb₁, hb₂, -⟩ := hu
  obtain ⟨⟨hi₁, hi₂⟩, hic, ⟨hd₁, -⟩, hd₂, -⟩ := hi
  refine ⟨⟨i₁ '' U ∪ i₂ '' U', (hd₁.isOpenMap _ U.2).union (hd₂.isOpenMap _ U'.2)⟩,
    ((hU.isCompact.image hd₁.contMDiff.continuous).union
      (hU'.isCompact.image hd₂.contMDiff.continuous)).isClosed, Set.ext fun p => ?_,
    Set.ext fun p => ?_⟩
  · show z.boundaryIncl (z.inclBordism (j₁ p)) ∈ i₁ '' U ∪ i₂ '' U' ↔ _
    rw [show z.boundaryIncl (z.inclBordism (j₁ p)) = _ from hb₁ _ p]
    refine ⟨?_, fun h => Or.inl ⟨_, h, rfl⟩⟩
    rintro (⟨w, hw, e⟩ | ⟨w, -, e⟩)
    · obtain rfl := hi₁ e
      exact hw
    · exact (disjoint_left.1 hic.disjoint ⟨_, rfl⟩ ⟨w, e⟩).elim
  · show z.boundaryIncl (z.inclBordism (j₂ p)) ∈ i₁ '' U ∪ i₂ '' U' ↔ _
    rw [show z.boundaryIncl (z.inclBordism (j₂ p)) = _ from hb₂ _ p]
    refine ⟨?_, fun h => Or.inr ⟨_, h, rfl⟩⟩
    rintro (⟨w, -, e⟩ | ⟨w, hw, e⟩)
    · exact (disjoint_left.1 hic.disjoint ⟨w, e⟩ ⟨_, rfl⟩).elim
    · obtain rfl := hi₂ e
      exact hw

/-- The signature of a part of a disjoint union is the sum of those of its traces. -/
theorem isSignature_part_union
    (hu : x.IsDisjointUnion y z s₁ s₂ t₁ t₂ k₁ k₂ l₁ l₂ j₁ j₂ i₁ i₂)
    {V : Opens z.bounding.carrier} (hV : IsClosed (V : Set z.bounding.carrier))
    {U : Opens x.bounding.carrier} {U' : Opens y.bounding.carrier}
    (hU : ∀ w, w ∈ U ↔ i₁ w ∈ V) (hU' : ∀ w, w ∈ U' ↔ i₂ w ∈ V) {a b : ℤ}
    (ha : Manifold.IsSignature 1 (x.bounding.orientation.restrictOpens U) a)
    (hb : Manifold.IsSignature 1 (y.bounding.orientation.restrictOpens U') b) :
    Manifold.IsSignature 1 (z.bounding.orientation.restrictOpens V) (a + b) := by
  obtain ⟨-, -, -, -, -, -, -, hi, -⟩ := hu
  obtain ⟨⟨hi₁, hi₂⟩, hic, ⟨hd₁, ho₁⟩, hd₂, ho₂⟩ := hi
  have hUc : IsClosed (U : Set x.bounding.carrier) := by
    rw [show (U : Set x.bounding.carrier) = i₁ ⁻¹' V from Set.ext hU]
    exact hV.preimage hd₁.contMDiff.continuous
  have hUc' : IsClosed (U' : Set y.bounding.carrier) := by
    rw [show (U' : Set y.bounding.carrier) = i₂ ⁻¹' V from Set.ext hU']
    exact hV.preimage hd₂.contMDiff.continuous
  refine z.bounding.isSignature_add (U := ⟨i₁ '' U, hd₁.isOpenMap _ U.2⟩)
    (V := ⟨i₂ '' U', hd₂.isOpenMap _ U'.2⟩)
    (hUc.isCompact.image hd₁.contMDiff.continuous).isClosed
    (hUc'.isCompact.image hd₂.contMDiff.continuous).isClosed
    (hic.disjoint.mono (image_subset_range _ _) (image_subset_range _ _)) (Set.ext fun w => ?_)
    (Bounding.isSignature_image i₁ hi₁ hd₁ ho₁ hUc rfl ha)
    (Bounding.isSignature_image i₂ hi₂ hd₂ ho₂ hUc' rfl hb)
  refine ⟨fun hw => ?_, ?_⟩
  · rcases hic.sup_eq_top.ge (mem_univ w) with ⟨p, rfl⟩ | ⟨p, rfl⟩
    exacts [Or.inl ⟨p, (hU p).2 hw, rfl⟩, Or.inr ⟨p, (hU' p).2 hw, rfl⟩]
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    exacts [(hU p).1 hp, (hU' p).1 hp]

variable {j₁' : x'.bordism.carrier → z'.bordism.carrier}
  {j₂' : y'.bordism.carrier → z'.bordism.carrier}
  {i₁' : x'.bounding.carrier → z'.bounding.carrier}
  {i₂' : y'.bounding.carrier → z'.bounding.carrier}
  {ψ₁ : x.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
    x'.bordism.carrier}
  {ψ₂ : y.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
    y'.bordism.carrier}
  {a : ConnectedComponents x.bordism.carrier →₀ ℤ}
  {b : ConnectedComponents y.bordism.carrier →₀ ℤ}

/-- **Shifts of the summands give a shift of the union.** -/
theorem exists_shiftsBy_union
    (hu : x.IsDisjointUnion y z s₁ s₂ t₁ t₂ k₁ k₂ l₁ l₂ j₁ j₂ i₁ i₂)
    (hu' : x'.IsDisjointUnion y' z' s₁ s₂ t₁ t₂ k₁ k₂ l₁ l₂ j₁' j₂' i₁' i₂')
    (h₁ : ShiftsBy ψ₁ a) (h₂ : ShiftsBy ψ₂ b) :
    ∃ (Φ : z.bordism.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      z'.bordism.carrier) (r : ConnectedComponents z.bordism.carrier →₀ ℤ), ShiftsBy Φ r ∧
      ∀ V : Opens z.bounding.carrier, IsClosed (V : Set z.bounding.carrier) →
        componentSum r (boundingTrace z V) =
          componentSum a (j₁ ⁻¹' boundingTrace z V) + componentSum b (j₂ ⁻¹' boundingTrace z V) :=
              by
  obtain ⟨⟨hψ₁, ε₁, hε₁, hs₁', ht₁', hi₁', ho₁'⟩, hsig₁⟩ := id h₁
  obtain ⟨⟨hψ₂, ε₂, hε₂, hs₂', ht₂', hi₂', ho₂'⟩, hsig₂⟩ := id h₂
  obtain ⟨⟨m₁, m₂, hm, hs, hs'⟩, ⟨n₁, n₂, hn, ht, ht'⟩, hj, hI, hI', hO, hO', hi, hb₁, hb₂, -⟩ :=
    id hu
  obtain ⟨⟨m₁', m₂', hm', es, es'⟩, ⟨n₁', n₂', hn', et, et'⟩, hj', eI, eI', eO, eO', hi', hb₁',
    hb₂', -⟩ := id hu'
  obtain ⟨Φ, hΦ, hΦ₁, hΦ₂⟩ := exists_diffeomorph_of_summands hj hj' ψ₁ ψ₂ hψ₁ hψ₂
  have hc₁ : Continuous j₁ := hj.2.2.1.1.contMDiff.continuous
  have hc₂ : Continuous j₂ := hj.2.2.2.1.contMDiff.continuous
  refine ⟨Φ, pushComponents hc₁ a + pushComponents hc₂ b,
    ⟨⟨hΦ, min ε₁ ε₂, lt_min hε₁ hε₂, ?_, ?_, ?_, ?_⟩, fun V V' hV hV' hVV' n => ?_⟩,
    fun V hV => ?_⟩
  · rintro ⟨u, q⟩ hu₀
    rcases hm.2.1.2.1.sup_eq_top.ge (mem_univ q) with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · rw [hs, hΦ₁, hs₁' (u, p) (lt_min_iff.1 hu₀).1, ← es, (eq_of_homUnion hm hm').1 p]
    · rw [hs', hΦ₂, hs₂' (u, p) (lt_min_iff.1 hu₀).2, ← es', (eq_of_homUnion hm hm').2 p]
  · rintro ⟨u, q⟩ hu₀
    rcases hn.2.1.2.1.sup_eq_top.ge (mem_univ q) with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · rw [ht, hΦ₁, ht₁' (u, p) (lt_min_iff.1 hu₀).1, ← et, (eq_of_homUnion hn hn').1 p]
    · rw [ht', hΦ₂, ht₂' (u, p) (lt_min_iff.1 hu₀).2, ← et', (eq_of_homUnion hn hn').2 p]
  · rintro ⟨v, u, c⟩ hv
    rcases exists_outEnd_eq hm.1.1 c with ⟨p, hp⟩ | ⟨p, hp⟩
    · rw [hI v u p c hp, hΦ₁, eI v u p c hp, hi₁' (v, (u, p)) (lt_min_iff.1 hv).1]
    · rw [hI' v u p c hp, hΦ₂, eI' v u p c hp, hi₂' (v, (u, p)) (lt_min_iff.1 hv).2]
  · rintro ⟨v, u, c⟩ hv
    rcases exists_outEnd_eq hm.1.2 c with ⟨p, hp⟩ | ⟨p, hp⟩
    · rw [hO v u p c hp, hΦ₁, eO v u p c hp, ho₁' (v, (u, p)) (lt_min_iff.1 hv).1]
    · rw [hO' v u p c hp, hΦ₂, eO' v u p c hp, ho₂' (v, (u, p)) (lt_min_iff.1 hv).2]
  · have hd : ∀ {W : Type} [TopologicalSpace W] {Z : Type} [TopologicalSpace Z] {i : W → Z},
        Continuous i → ∀ {O : Opens Z}, IsClosed (O : Set Z) →
          ∃ O' : Opens W, IsClosed (O' : Set W) ∧ ∀ w, w ∈ O' ↔ i w ∈ O :=
      fun hc O hO => ⟨⟨_, O.2.preimage hc⟩, hO.preimage hc, fun _ => Iff.rfl⟩
    obtain ⟨U₁, hU₁, hU₁V⟩ := hd hi.2.2.1.1.contMDiff.continuous hV
    obtain ⟨U₂, hU₂, hU₂V⟩ := hd hi.2.2.2.1.contMDiff.continuous hV
    obtain ⟨U₁', hU₁', hU₁V'⟩ := hd hi'.2.2.1.1.contMDiff.continuous hV'
    obtain ⟨U₂', hU₂', hU₂V'⟩ := hd hi'.2.2.2.1.contMDiff.continuous hV'
    have ht₁ : j₁ ⁻¹' boundingTrace z V = boundingTrace x U₁ := Set.ext fun p => by
      show z.boundaryIncl (z.inclBordism (j₁ p)) ∈ V ↔ x.boundaryIncl (x.inclBordism p) ∈ U₁
      rw [show z.boundaryIncl (z.inclBordism (j₁ p)) = _ from hb₁ _ p]
      exact (hU₁V _).symm
    have ht₂ : j₂ ⁻¹' boundingTrace z V = boundingTrace y U₂ := Set.ext fun p => by
      show z.boundaryIncl (z.inclBordism (j₂ p)) ∈ V ↔ y.boundaryIncl (y.inclBordism p) ∈ U₂
      rw [show z.boundaryIncl (z.inclBordism (j₂ p)) = _ from hb₂ _ p]
      exact (hU₂V _).symm
    obtain ⟨k₁, hk₁⟩ := x.bounding.exists_isSignature_restrictOpens finrank_closedModel U₁ hU₁
    obtain ⟨k₂, hk₂⟩ := y.bounding.exists_isSignature_restrictOpens finrank_closedModel U₂ hU₂
    have e₁ := (hsig₁ U₁ U₁' hU₁ hU₁' (fun p => by
      rw [← ht₁, mem_preimage, hVV', hΦ₁]
      show z'.boundaryIncl (z'.inclBordism (j₁' (ψ₁ p))) ∈ V' ↔ _
      rw [show z'.boundaryIncl (z'.inclBordism (j₁' (ψ₁ p))) = _ from hb₁' _ _]
      exact (hU₁V' _).symm) k₁).1 hk₁
    have e₂ := (hsig₂ U₂ U₂' hU₂ hU₂' (fun p => by
      rw [← ht₂, mem_preimage, hVV', hΦ₂]
      show z'.boundaryIncl (z'.inclBordism (j₂' (ψ₂ p))) ∈ V' ↔ _
      rw [show z'.boundaryIncl (z'.inclBordism (j₂' (ψ₂ p))) = _ from hb₂' _ _]
      exact (hU₂V' _).symm) k₂).1 hk₂
    have eV := isSignature_part_union hu hV hU₁V hU₂V hk₁ hk₂
    have eV' := isSignature_part_union hu' hV' hU₁V' hU₂V' e₁ e₂
    rw [componentSum_add, componentSum_pushComponents hc₁ (isClopen_trace z hV),
      componentSum_pushComponents hc₂ (isClopen_trace z hV), ht₁, ht₂]
    constructor
    · intro hn
      rw [z.bounding.isSignature_restrictOpens_unique V hV hn eV]
      convert eV' using 1
      ring
    · intro hn
      have := z'.bounding.isSignature_restrictOpens_unique V' hV' hn eV'
      obtain rfl : n = k₁ + k₂ := by omega
      exact eV
  · rw [componentSum_add, componentSum_pushComponents hc₁ (isClopen_trace z hV),
      componentSum_pushComponents hc₂ (isClopen_trace z hV)]

end BordismPresentation.Signature

end
