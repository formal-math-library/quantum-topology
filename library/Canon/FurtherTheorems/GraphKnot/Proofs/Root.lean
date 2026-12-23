/-
The piece of a knot complement next to the knot.
-/
import Canon.FurtherTheorems.GraphKnot.Proofs.Refilling
import Canon.FurtherTheorems.GraphKnot.Proofs.TorusCut

/-!
# The piece next to the knot

Tori cut the complement of a knot of the 3-sphere into Seifert fibred pieces.  One of them runs
around the knot.  With the knot it is a domain bounded by some of the tori, and what is left of the
sphere are disjoint closed sets, one behind each of these tori, in which the tori are
incompressible.

## Main definitions

* `FurtherTheorems.GraphKnot.IsRoot L U c V`

## Main results

* `FurtherTheorems.GraphKnot.IsTorusCut.exists_isRoot`
-/

noncomputable section

open Set Topology Metric Function
open Canon
open Manifold3 (SeifertFibration)
open Manifold3.CompressibleTorus
open scoped Function

namespace FurtherTheorems.GraphKnot

variable {ι κ : Type*}

/-- The connected open set `U` of the 3-sphere holds `L`, and its complement is the disjoint union
of the closed sets `V i`, each with a bicollared torus as frontier that is incompressible in it. -/
structure IsRoot (L U : Set SphereThree) (c : κ → Torus × ℝ → SphereThree)
    (V : κ → Set SphereThree) : Prop where
  /-- The domain is open. -/
  isOpen : IsOpen U
  /-- The domain is connected. -/
  isConnected : IsConnected U
  /-- The domain holds `L`. -/
  subset : L ⊆ U
  /-- The tori are bicollared. -/
  isOpenEmbedding : ∀ i, IsOpenEmbedding (c i)
  /-- The bicollars are disjoint. -/
  disjoint : Pairwise (Disjoint on fun i => range (c i))
  /-- The closed domain holds the lower half of each bicollar. -/
  mem_closure_iff : ∀ i p, c i p ∈ closure U ↔ p.2 ≤ 0
  /-- The tori are incompressible outside the domain. -/
  isOuterIncompressible : ∀ i, IsOuterIncompressible (c i)
  /-- The sets behind the tori are closed. -/
  isClosed_side : ∀ i, IsClosed (V i)
  /-- The sets behind the tori are connected. -/
  isConnected_side : ∀ i, IsConnected (V i)
  /-- The sets behind the tori are disjoint. -/
  disjoint_side : Pairwise (Disjoint on V)
  /-- The frontier of the set behind a torus lies on it. -/
  frontier_side_subset : ∀ i, frontier (V i) ⊆ range fun y => c i (y, 0)
  /-- The set behind a torus holds the upper half of its bicollar. -/
  mem_side_iff : ∀ i p, c i p ∈ V i ↔ 0 ≤ p.2
  /-- The sets behind the tori fill the complement of the domain. -/
  compl_iUnion_side : (⋃ i, V i)ᶜ = U

/-- The 3-sphere is connected. -/
theorem preconnectedSpace_sphereThree : PreconnectedSpace SphereThree :=
  isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere (by
    rw [← Module.finrank_eq_rank]; exact_mod_cast by simp) 0 1)

/-- A bicollared torus of the 3-sphere has an upper side. -/
theorem exists_upper_side {c : Torus × ℝ → SphereThree} (hc : IsOpenEmbedding c) :
    ∃ V : Set SphereThree, IsClosed V ∧ frontier V ⊆ range (fun y => c (y, 0)) ∧
      ∀ p, c p ∈ V ↔ 0 ≤ p.2 := by
  have := preconnectedSpace_sphereThree
  obtain ⟨τ, hτ, hτb⟩ := exists_tube_of_bicollar hc
  obtain ⟨-, hcl, hfr, hne, hu⟩ := tube_region hτ
  rcases side_or_side hc hcl (hfr.trans hτb.subset) hne hu with h | h
  · obtain ⟨h1, h2, h3, -⟩ := compl_interior_of_sides hc (hfr.trans hτb.subset) h
    exact ⟨_, h1, h2, h3⟩
  · exact ⟨_, hcl, hfr.trans hτb.subset, h⟩

/-- A closed set of a connected space is connected if it holds a connected set that holds its
frontier. -/
theorem isPreconnected_of_frontier_subset {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {V Q : Set X} (hV : IsClosed V) (hQ : IsConnected Q) (hQV : Q ⊆ V) (hfr : frontier V ⊆ Q) :
    IsPreconnected V := by
  -- a closed part of `V` that misses `Q` is open, hence empty
  have key : ∀ P P' : Set X, IsClosed P → IsClosed P' → V ⊆ P ∪ P' → V ∩ (P ∩ P') = ∅ →
      Q ⊆ P → V ∩ P' = ∅ := by
    intro P P' hP hP' hVP hd hQP
    have hi : V ∩ P' = interior V ∩ Pᶜ := by
      ext x
      constructor
      · rintro ⟨hx, hx'⟩
        have hxP : x ∉ P := fun h => (hd.subset ⟨hx, h, hx'⟩ : x ∈ (∅ : Set X))
        exact ⟨by_contra fun h => hxP (hQP (hfr ⟨subset_closure hx, h⟩)), hxP⟩
      · rintro ⟨hx, hx'⟩
        exact ⟨interior_subset hx, (hVP (interior_subset hx)).resolve_left hx'⟩
    have hclopen : IsClopen (V ∩ P') :=
      ⟨hV.inter hP', hi ▸ isOpen_interior.inter hP.isOpen_compl⟩
    refine (isClopen_iff.1 hclopen).resolve_right fun h => ?_
    obtain ⟨q, hq⟩ := hQ.nonempty
    have : q ∈ V ∩ P' := h ▸ mem_univ q
    exact (hd.subset ⟨this.1, hQP hq, this.2⟩ : q ∈ (∅ : Set X))
  refine isPreconnected_closed_iff.2 fun P P' hP hP' hVP hne hne' => ?_
  by_contra hd
  rw [not_nonempty_iff_eq_empty] at hd
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hQ.isPreconnected P P' hP hP'
    (hQV.trans hVP) (subset_empty_iff.1 ((inter_subset_inter_left _ hQV).trans hd.subset))
    with h | h
  · exact hne'.ne_empty (key P P' hP hP' hVP hd h)
  · exact hne.ne_empty (key P' P hP' hP (union_comm P P' ▸ hVP) (inter_comm P P' ▸ hd) h)

/-- An open solid torus can be made thinner, with the same core, to lie in a given neighbourhood of
the core. -/
theorem exists_tube_subset {X : Type*} [TopologicalSpace X] {f : Circle × ℂ → X}
    (hf : IsOpenEmbedding f) {O : Set X} (hO : IsOpen O) (hfO : ∀ z, f (z, 0) ∈ O) :
    ∃ g : Circle × ℂ → X, IsOpenEmbedding g ∧ (∀ z, g (z, 0) = f (z, 0)) ∧ ∀ p, g p ∈ O := by
  obtain ⟨u, v, -, hv, hu, hv0, huv⟩ := generalized_tube_lemma (isCompact_univ (X := Circle))
    (isCompact_singleton (x := (0 : ℂ))) (hO.preimage hf.continuous) (by
      rintro ⟨z, w⟩ ⟨-, rfl : w = 0⟩
      exact hfO z)
  obtain ⟨δ, hδ, hδv⟩ := Metric.isOpen_iff.1 hv _ (hv0 rfl)
  let r : ℂ → ℂ := fun w => δ * (Homeomorph.unitBall w : ball (0 : ℂ) 1)
  have hr : IsOpenEmbedding r := (Homeomorph.mulLeft₀ (δ : ℂ) (by exact_mod_cast hδ.ne')
    ).isOpenEmbedding.comp (isOpen_ball.isOpenEmbedding_subtypeVal.comp
      Homeomorph.unitBall.isOpenEmbedding)
  refine ⟨fun p => f (p.1, r p.2), hf.comp (IsOpenEmbedding.id.prodMap hr), fun z => by simp [r],
    fun p => huv ⟨hu (mem_univ _), hδv ?_⟩⟩
  rw [mem_ball_zero_iff]
  simp only [r, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
  exact mul_lt_of_lt_one_right hδ (mem_ball_zero_iff.1 (Homeomorph.unitBall p.2).2)

/-- **The piece next to the knot.**  If tori cut the complement of a knot `L` of the 3-sphere into
Seifert fibred pieces, then `L` lies in a domain whose complement is the union of disjoint closed
sets behind some of the tori, and without `L` this domain is one of the pieces. -/
theorem IsTorusCut.exists_isRoot [Finite ι] {L : Set SphereThree}
    {e : ι → Torus × ℝ → SphereThree} (h : IsTorusCut Lᶜ e) {f : Circle × ℂ → SphereThree}
    (hf : IsOpenEmbedding f) (hL : L = range fun z => f (z, 0)) :
    ∃ (R : Set ι) (U : Set SphereThree) (c : R → Torus × ℝ → SphereThree)
      (V : R → Set SphereThree), IsRoot L U c V ∧ IsSeifertPiece Lᶜ (tori e) (U \ L) ∧
        ∀ i y, c i (y, 0) = e i (y, 0) := by
  have := preconnectedSpace_sphereThree
  have hlev : ∀ i, Continuous fun y => e i (y, 0) := fun i =>
    (h.isOpenEmbedding i).continuous.comp (by fun_prop)
  have hT : IsClosed (tori e) :=
    (isCompact_iUnion fun i => isCompact_range (hlev i)).isClosed
  have hTL : ∀ x ∈ tori e, x ∉ L := fun x hx => by
    obtain ⟨i, y, rfl⟩ := mem_iUnion.1 hx
    exact h.mem i _
  -- a solid torus about the knot, off the tori
  obtain ⟨g, hg, hg0, hgT⟩ := exists_tube_subset hf hT.isOpen_compl fun z hz =>
    hTL _ hz (hL ▸ mem_range_self z)
  have hgL : L = range fun z => g (z, 0) := hL.trans (congrArg range (funext fun z => (hg0 z).symm))
  have hgcore : ∀ p, g p ∈ L ↔ p.2 = 0 := fun ⟨z, w⟩ => by
    rw [hgL]
    exact ⟨fun ⟨z', hz'⟩ => (congrArg Prod.snd (hg.injective hz')).symm,
      fun h0 => ⟨z, congrArg (fun w => g (z, w)) (Eq.symm h0)⟩⟩
  obtain ⟨A, hA, hgA⟩ := h.exists_piece (g (1, 1)) (fun hh => one_ne_zero ((hgcore _).1 hh))
    (hgT _)
  have hpunct : g '' (univ ×ˢ {0}ᶜ) ⊆ A := by
    refine hA.subset_of_nonempty ?_ ?_ ⟨_, ⟨(1, 1), ⟨trivial, one_ne_zero⟩, rfl⟩, hgA⟩
    · refine (isPreconnected_univ.prod ?_).image _ hg.continuous.continuousOn
      exact (isConnected_compl_singleton_of_one_lt_rank (by simp) 0).isPreconnected
    · rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
      exact ⟨fun hh => hp ((hgcore p).1 hh), hgT p⟩
  have hAL : ∀ x ∈ A, x ∉ L := fun x hx => (hA.subset hx).1
  set U := A ∪ range g with hU
  have hUL : U \ L = A := by
    refine Subset.antisymm ?_ fun x hx => ⟨Or.inl hx, hAL x hx⟩
    rintro x ⟨hx | ⟨p, rfl⟩, hxL⟩
    · exact hx
    · exact hpunct ⟨p, ⟨trivial, fun h0 => hxL ((hgcore p).2 h0)⟩, rfl⟩
  have hLU : L ⊆ U := fun x hx => by
    obtain ⟨z, rfl⟩ := hgL ▸ hx
    exact Or.inr (mem_range_self _)
  have hUo : IsOpen U := hA.isOpen.union hg.isOpen_range
  have hUc : IsConnected U := ⟨⟨_, Or.inl hgA⟩,
    hA.isPreconnected.union (g (1, 1)) hgA (mem_range_self _) (isPreconnected_range hg.continuous)⟩
  have hUT : ∀ x ∈ U, x ∉ tori e := by
    rintro x (hx | ⟨p, rfl⟩)
    exacts [(hA.subset hx).2, hgT p]
  -- the side of each torus away from the domain
  have hside : ∀ i, ∃ (c : Torus × ℝ → SphereThree) (V : Set SphereThree), IsOpenEmbedding c ∧
      range c = range (e i) ∧ (∀ y, c (y, 0) = e i (y, 0)) ∧ IsClosed V ∧
      frontier V ⊆ range (fun y => c (y, 0)) ∧ (∀ p, c p ∈ V ↔ 0 ≤ p.2) ∧ Disjoint U V := by
    intro i
    obtain ⟨V, hV, hVfr, hVs⟩ := exists_upper_side (h.isOpenEmbedding i)
    rcases hUc.isPreconnected.subset_or_subset isOpen_interior hV.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) (fun x hx => by
        rcases em (x ∈ V) with hxV | hxV
        · exact Or.inl (by_contra fun hi => hUT x hx
            (mem_iUnion.2 ⟨i, hVfr ⟨subset_closure hxV, hi⟩⟩))
        · exact Or.inr hxV) with h1 | h1
    · -- the domain is above: turn the collar
      let n : Torus × ℝ ≃ₜ Torus × ℝ := (Homeomorph.refl _).prodCongr (Homeomorph.neg ℝ)
      have hc : IsOpenEmbedding (e i ∘ n) := (h.isOpenEmbedding i).comp n.isOpenEmbedding
      have hlev' : (fun y => (e i ∘ n) (y, 0)) = fun y => e i (y, 0) := by
        funext y
        simp [n]
      obtain ⟨h2, h3, h4, -⟩ := compl_interior_of_sides (W := V) hc (hlev' ▸ hVfr) fun p => by
        rw [comp_apply, hVs]
        simp [n]
      exact ⟨e i ∘ n, (interior V)ᶜ, hc, n.surjective.range_comp _, fun y => congrFun hlev' y, h2,
        h3, h4, disjoint_compl_right_iff_subset.2 h1⟩
    · exact ⟨e i, V, h.isOpenEmbedding i, rfl, fun y => rfl, hV, hVfr, hVs,
        disjoint_left.2 fun x hx hx' => h1 hx hx'⟩
  choose c V hc hcr hc0 hV hVfr hVs hUV using hside
  have hcT : ∀ i p, c i p ∈ tori e → p.2 = 0 := by
    intro i p hp
    obtain ⟨k, y, hy⟩ := mem_iUnion.1 hp
    have hy' : e k (y, 0) = c i p := hy
    obtain rfl : k = i := by
      by_contra hki
      exact disjoint_left.1 (h.disjoint hki) (mem_range_self (y, (0 : ℝ)))
        (hy'.symm ▸ (hcr i).subset (mem_range_self p))
    exact (congrArg Prod.snd ((hc k).injective ((hc0 k y).trans hy'))).symm
  let R : Set ι := {i | ∃ y, e i (y, 0) ∈ closure U}
  have hlow : ∀ i ∈ R, ∀ p, p.2 < 0 → c i p ∈ U := by
    rintro i ⟨y, hy⟩
    have hsub : c i '' (univ ×ˢ Iio 0) ⊆ A := by
      refine hA.subset_of_nonempty ((isPreconnected_univ.prod isPreconnected_Iio).image _
        (hc i).continuous.continuousOn) ?_ ?_
      · rintro _ ⟨p, ⟨-, hp⟩, rfl⟩
        refine ⟨?_, fun hh => (ne_of_lt hp) (hcT i p hh)⟩
        obtain ⟨q, hq⟩ := (hcr i).subset (mem_range_self p)
        exact hq ▸ h.mem i q
      · obtain ⟨_, ⟨p, rfl⟩, hp⟩ := mem_closure_iff.1 hy _ (hc i).isOpen_range
          (hc0 i y ▸ mem_range_self _)
        have hp0 : p.2 < 0 := not_le.1 fun hh => disjoint_left.1 (hUV i) hp ((hVs i p).2 hh)
        refine ⟨c i p, ⟨p, ⟨trivial, hp0⟩, rfl⟩, hUL ▸ ⟨hp, ?_⟩⟩
        obtain ⟨q, hq⟩ := (hcr i).subset (mem_range_self p)
        exact hq ▸ h.mem i q
    exact fun p hp => Or.inl (hsub ⟨p, ⟨trivial, hp⟩, rfl⟩)
  have hcl : ∀ i ∈ R, ∀ p, c i p ∈ closure U ↔ p.2 ≤ 0 := by
    intro i hi p
    constructor
    · refine fun hp => not_lt.1 fun h0 => ?_
      obtain ⟨_, ⟨q, ⟨-, hq⟩, rfl⟩, hqU⟩ := mem_closure_iff.1 hp _
        ((hc i).isOpenMap _ (isOpen_univ.prod isOpen_Ioi)) ⟨p, ⟨trivial, h0⟩, rfl⟩
      exact disjoint_left.1 (hUV i) hqU ((hVs i q).2 (le_of_lt hq))
    · intro hp
      rcases hp.eq_or_lt with h0 | h0
      · obtain ⟨y, t⟩ := p
        obtain rfl : t = 0 := h0
        refine closure_mono ?_
          (level_mem_closure_half (hc i).continuous (neg_ne_zero.2 one_ne_zero) y)
        rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
        exact hlow i hi q (by simpa using hq)
      · exact subset_closure (hlow i hi p h0)
  have hclU : ∀ x ∈ closure U, x ∉ U → ∃ i ∈ R, x ∈ range fun y => c i (y, 0) := by
    intro x hx hxU
    have hxL : x ∉ L := fun hh => hxU (hLU hh)
    have h1 : x ∈ closure A := by
      have h2 : U ⊆ closure A := by
        rintro z (hz | ⟨⟨a, w⟩, rfl⟩)
        · exact subset_closure hz
        · refine closure_mono hpunct ?_
          refine image_closure_subset_closure_image hg.continuous ⟨(a, w), ?_, rfl⟩
          rw [closure_prod_eq, closure_univ, closure_compl_singleton]
          exact ⟨trivial, trivial⟩
      exact closure_minimal h2 isClosed_closure hx
    rcases hA.closure_inter_subset ⟨h1, hxL⟩ with h2 | h2
    · exact (hxU (Or.inl h2)).elim
    · obtain ⟨i, y, rfl⟩ := mem_iUnion.1 h2
      exact ⟨i, ⟨y, hx⟩, y, hc0 i y⟩
  have hdis : Pairwise fun i k : R =>
      Disjoint (range fun y => c i (y, 0)) (range fun y => c k (y, 0)) := by
    intro i k hik
    simp only [hc0]
    have hs : ∀ i, range (fun y => e i (y, 0)) ⊆ range (e i) := fun i =>
      range_subset_iff.2 fun y => mem_range_self _
    exact Disjoint.mono (hs i) (hs k) (h.disjoint fun hh => hik (Subtype.ext hh))
  have hVd : Pairwise (Disjoint on fun i : R => V i) := fun i k hik =>
    disjoint_of_sides isClosed_closure hUc.isPreconnected.closure (fun i : R => hc i)
      (fun i : R => hcl i i.2) hdis hik (hV i) (hV k) (hVfr i) (hVfr k) (hVs i) (hVs k)
  refine ⟨R, U, fun i => c i, fun i => V i, ⟨hUo, hUc, hLU, fun i => hc i, fun i k hik => ?_,
    fun i => hcl i i.2, ?_, fun i => hV i, fun i => ?_, hVd, fun i => hVfr i, fun i => hVs i, ?_⟩,
    hUL.symm ▸ hA, fun i => hc0 i⟩
  · show Disjoint (range (c i)) (range (c k))
    rw [hcr, hcr]
    exact h.disjoint fun hh => hik (Subtype.ext hh)
  · -- the outer sides miss the knot
    intro i V' hV' hV'fr hV's γ d hd hn
    have hsub : V' ⊆ Lᶜ := fun x hx hxL => disjoint_left.1 (hUV i) (hLU hxL)
      (subset_of_same_sides (hc i) (hV i) hV'fr (hVfr i) hV's (hVs i) hx)
    exact h.nullhomotopic i γ ((⟨inclusion hsub, continuous_inclusion hsub⟩ : C(V', ↥Lᶜ)).comp d)
      (fun z => (hd z).trans (hc0 i _)) (hn.comp_right _)
  · have hr : IsConnected (range fun y => c i (y, 0)) :=
      isConnected_range ((hc i).continuous.comp (by fun_prop))
    have hrV : range (fun y => c i (y, 0)) ⊆ V i := range_subset_iff.2 fun y => (hVs i _).2 le_rfl
    exact ⟨hr.nonempty.mono hrV, isPreconnected_of_frontier_subset (hV i) hr hrV (hVfr i)⟩
  · -- the domain and the outer sides fill the sphere
    refine Subset.antisymm (fun x hx => ?_) fun x hx hx' => ?_
    · set Q := closure U ∪ ⋃ i : R, V i
      have hlevQ : ∀ i : R, ∀ y, c i (y, 0) ∈ interior Q := fun i y =>
        interior_maximal (s := Q) (t := range (c i)) (range_subset_iff.2 fun p =>
          (le_total p.2 0).elim (fun hp => Or.inl ((hcl i i.2 p).2 hp))
            fun hp => Or.inr (mem_iUnion.2 ⟨i, (hVs i p).2 hp⟩))
          (hc i).isOpen_range (mem_range_self _)
      have hQ : Q ⊆ interior Q := by
        rintro y (hy | hy)
        · rcases em (y ∈ U) with hyU | hyU
          · exact interior_maximal (subset_closure.trans subset_union_left) hUo hyU
          · obtain ⟨i, hi, z, rfl⟩ := hclU y hy hyU
            exact hlevQ ⟨i, hi⟩ z
        · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
          rcases em (y ∈ interior (V i)) with hyi | hyi
          · exact interior_mono (subset_union_of_subset_right
              (subset_iUnion (fun i : R => V i) i) _) hyi
          · obtain ⟨z, rfl⟩ := hVfr i ⟨subset_closure hi, hyi⟩
            exact hlevQ i z
      have hQu : Q = univ := IsClopen.eq_univ
        ⟨isClosed_closure.union (isClosed_iUnion_of_finite fun i : R => hV i),
          subset_interior_iff_isOpen.1 hQ⟩
        (hUc.nonempty.mono (subset_closure.trans subset_union_left))
      rcases (hQu ▸ mem_univ x : x ∈ Q) with hxU | hxV
      · by_contra hxU'
        obtain ⟨i, hi, z, rfl⟩ := hclU x hxU hxU'
        exact hx (mem_iUnion.2 ⟨⟨i, hi⟩, (hVs i _).2 le_rfl⟩)
      · exact (hx hxV).elim
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx'
      exact disjoint_left.1 (hUV i) hx hi

end FurtherTheorems.GraphKnot
