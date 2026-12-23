/-
Smoothings that correspond under a homeomorphism of the disc are isotopic.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.LoopIsotopy
import Canon.Lemmas.BarNatan.EmbeddedLocal.SmoothingCollar
import Canon.Lemmas.BarNatan.EmbeddedLocal.SmoothingCurves
import Canon.Lemmas.Jordan.ArcFamilyStraightening
import Canon.Lemmas.Jordan.NestedIsotopy
import Canon.Lemmas.FurtherNotions.AnnularCobordism.RoundCurve

/-!
# Homeomorphic smoothings are isotopic

Let a homeomorphism of the plane keep the points of the circle and carry a smoothing to another one.
Then an isotopy of the disc carries each component of the first smoothing to the same component of
the second one, and its track is an isomorphism in the category `Cob³(B)`.

The smoothings are first made equal near the circle.  The arcs are moved to their places by the
theorem on systems of smooth arcs across the disc.  The homeomorphism then keeps every region
between the arcs, as each of them reaches the circle, and the loops are moved inside the regions.

## Main results

* `RefinedNotions.EmbeddedLocal.exists_isDiscIsotopy`: the isotopy.
* `RefinedNotions.EmbeddedLocal.exists_iso_forget_map_eq`: the isomorphism.
-/

open CategoryTheory Set Metric Function Manifold Topology BarNatan BarNatan.CylinderCobordism
  BarNatan.EmbeddedCob3 BarNatan.Underlying Jordan FurtherNotions FurtherNotions.AnnularCobordism
  Canon.PlaneCurves
open scoped ContDiff

noncomputable section

namespace RefinedNotions.EmbeddedLocal

/-- A homeomorphism of the plane that keeps the points of the circle maps the disc to itself. -/
theorem image_ball_of_sphere {e : ℂ ≃ₜ ℂ} (he : ∀ z, ‖z‖ = 1 → e z = z) :
    e '' ball 0 1 = ball 0 1 := by
  have h1 : e '' sphere 0 1 = sphere 0 1 := by
    rw [image_congr fun z hz => he z (mem_sphere_zero_iff_norm.1 hz), image_id']
  rw [← inside_sphere one_pos, ← inside_image, h1]

/-- **The regions of the disc are kept** by a homeomorphism that keeps the points of the circle and
a set of arcs: every region reaches the circle. -/
theorem mem_connectedComponentIn_of_sphere {A : Set ℂ} (hA : IsClosed A) (hAc : IsPreconnected Aᶜ)
    (hA1 : A ⊆ closedBall 0 1) {e : ℂ ≃ₜ ℂ} (he : ∀ z, ‖z‖ = 1 → e z = z) (heA : e '' A = A) {x : ℂ}
    (hx : x ∈ ball 0 1 \ A) : e x ∈ connectedComponentIn (ball 0 1 \ A) x := by
  have hDo : IsOpen (ball 0 1 \ A) := isOpen_ball.sdiff hA
  have heball := image_ball_of_sphere he
  have heD : e '' (ball 0 1 \ A) = ball 0 1 \ A := by
    rw [image_sdiff e.injective, heball, heA]
  set D := ball 0 1 \ A
  have hR : connectedComponentIn D x ⊆ D := connectedComponentIn_subset _ _
  have heq : ∀ {y z}, y ∈ connectedComponentIn D z → connectedComponentIn D z =
    connectedComponentIn D y := connectedComponentIn_eq
  -- the region reaches the circle
  obtain ⟨c, hc, hcR, hcA⟩ : ∃ c : ℂ, ‖c‖ = 1 ∧ c ∈ closure (connectedComponentIn D x) ∧ c ∉ A := by
    by_contra! hno
    have h1 : Aᶜ ⊆ connectedComponentIn D x := by
      refine hAc.subset_left_of_subset_union hDo.connectedComponentIn isClosed_closure.isOpen_compl
        (disjoint_compl_right.mono_left subset_closure) (fun z hz => ?_)
        ⟨x, hx.2, mem_connectedComponentIn hx⟩
      by_cases hzR : z ∈ closure (connectedComponentIn D x)
      · have h2 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1
          (closure_minimal (fun w hw => ball_subset_closedBall (hR hw).1) isClosed_closedBall hzR)
        have h3 : z ∈ D := ⟨mem_ball_zero_iff.2 (lt_of_le_of_ne h2 fun h => hz (hno z h hzR)), hz⟩
        obtain ⟨w, hw, hwR⟩ := mem_closure_iff_nhds.1 hzR _
          (hDo.connectedComponentIn.mem_nhds (mem_connectedComponentIn h3))
        rw [heq hwR, ← heq hw]
        exact Or.inl (mem_connectedComponentIn h3)
      · exact Or.inr hzR
    have h2 : (2 : ℂ) ∈ Aᶜ := fun h => by
      have := mem_closedBall_zero_iff.1 (hA1 h)
      norm_num at this
    have h3 := mem_ball_zero_iff.1 (hR (h1 h2)).1
    norm_num at h3
  -- near the circle the points move little
  obtain ⟨ε, hε, hεA⟩ := Metric.isOpen_iff.1 hA.isOpen_compl c hcA
  obtain ⟨y, ⟨hy, hy'⟩, hyR⟩ := mem_closure_iff_nhds.1 hcR _ (Filter.inter_mem
    (e.continuous.continuousAt (x := c) (by rw [he c hc]; exact ball_mem_nhds c hε))
    (ball_mem_nhds c hε))
  have hN : ball c ε ∩ ball 0 1 ⊆ connectedComponentIn D y :=
    ((convex_ball c ε).inter (convex_ball 0 1)).isPreconnected.subset_connectedComponentIn
      ⟨hy', (hR hyR).1⟩ fun z hz => ⟨hz.2, hεA hz.1⟩
  have h1 : e y ∈ connectedComponentIn D x := by
    rw [heq hyR]
    exact hN ⟨hy, heball.subset (mem_image_of_mem e (hR hyR).1)⟩
  have h2 := e.image_connectedComponentIn hx ▸ mem_image_of_mem e hyR
  rw [heD] at h2
  rw [heq h1, ← heq h2]
  exact mem_connectedComponentIn (heD ▸ mem_image_of_mem e hx)

/-- Finitely many disjoint compact sets, on which every function has a logarithm, do not separate
the plane. -/
theorem isPreconnected_compl_iUnion {ι : Type*} [Finite ι] {A : ι → Set ℂ}
    (hA : ∀ i, IsLogTrivial (A i)) (hc : ∀ i, IsCompact (A i)) (hd : Pairwise (Disjoint on A)) :
    IsPreconnected (⋃ i, A i)ᶜ := by
  classical
  have := Fintype.ofFinite ι
  have h1 : ∀ s : Finset ι, IsLogTrivial (⋃ i ∈ s, A i) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using isLogTrivial_empty
    | insert i s hi ih =>
      rw [Finset.set_biUnion_insert]
      refine (hA i).union ih (hc i).isClosed (s.isCompact_biUnion fun j _ => hc j).isClosed
        (disjoint_iUnion₂_right.2 fun j hj => hd fun h => hi (h ▸ hj))
  have h2 : ⋃ i, A i = ⋃ i ∈ (Finset.univ : Finset ι), A i := by simp
  rw [h2]
  exact (h1 _).isPreconnected_compl (Finset.univ.isCompact_biUnion fun i _ => hc i)

section Main

variable {B S S' : Set ℂ}

/-- A component of a smoothing that meets the circle is the component of an end point. -/
theorem exists_eq_connectedComponentIn (hS : IsSmoothing B S) {K : Set ℂ} (hK : K ∈ pieces S)
    (hd : ¬ Disjoint K (sphere 0 1)) : ∃ p ∈ B, connectedComponentIn S p = K := by
  obtain ⟨p, hp, hp1⟩ := not_disjoint_iff.1 hd
  obtain ⟨x, -, rfl⟩ := hK
  exact ⟨p, hS.2.2.2.2 ▸ ⟨connectedComponentIn_subset _ _ hp, hp1⟩,
    (connectedComponentIn_eq hp).symm⟩

/-- The arcs of two homeomorphic smoothings that agree near the circle correspond under an isotopy
with support inside the circle. -/
theorem exists_isSupportedFamily_arcs (hS : IsSmoothing B S) (hS' : IsSmoothing B S') {e : ℂ ≃ₜ ℂ}
    (he : ∀ z, ‖z‖ = 1 → e z = z) (heS : e '' S = S') {ρ : ℝ} (hρ : ρ < 1)
    (h : S \ closedBall 0 ρ = S' \ closedBall 0 ρ) :
    ∃ Θ : ℝ → ℂ → ℂ, IsSupportedFamily (ball 0 1) Θ ∧
      ∀ p ∈ B, Θ 1 '' connectedComponentIn S p = e '' connectedComponentIn S p := by
  have hBS : B ⊆ S := hS.2.2.2.2 ▸ inter_subset_left
  have hB1 : ∀ {p}, p ∈ B → ‖p‖ = 1 := fun hp =>
    mem_sphere_zero_iff_norm.1 (hS.2.2.2.2.symm.subset hp).2
  -- one end point for each arc
  have : Finite (connectedComponentIn S '' B) := hS.1.image _
  let E := (Finite.equivFin (connectedComponentIn S '' B)).symm
  choose p hpB hp using fun i => (E i).2
  choose u hu hu0 hui using fun i => exists_isSmoothDiscArc hS (hpB i)
  choose v hv hv0 hvi using fun i => exists_isSmoothDiscArc hS' (hpB i)
  have huv : ∀ i, v i '' Icc 0 1 = e '' (u i '' Icc 0 1) := fun i => by
    rw [hvi, hui, e.image_connectedComponentIn (hBS (hpB i)), heS, he _ (hB1 (hpB i))]
  have hdu : Pairwise (Disjoint on fun i => u i '' Icc 0 1) := fun i j hij => by
    refine disjoint_left.2 fun x hx hx' => hij (E.injective (Subtype.ext ?_))
    rw [← hp i, ← hp j, connectedComponentIn_eq ((hui i).subset hx),
      connectedComponentIn_eq ((hui j).subset hx')]
  have hdv : Pairwise (Disjoint on fun i => v i '' Icc 0 1) := fun i j hij => by
    simp only [onFun, huv]
    exact (disjoint_image_iff e.injective).2 (hdu hij)
  have h1 : ∀ i, v i 1 = u i 1 := fun i => by
    have h2 : u i 1 ∈ v i '' Icc 0 1 := by
      rw [huv, ← he _ (hu i).norm_one]
      exact mem_image_of_mem e ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    obtain ⟨t, ht, hvt⟩ := h2
    rcases ht.1.eq_or_lt with rfl | h0
    · rw [hv0, ← hu0] at hvt
      exact absurd ((hu i).injOn ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ hvt) zero_ne_one
    rcases ht.2.eq_or_lt with rfl | h1
    · exact hvt
    · have h3 := mem_ball_zero_iff.1 ((hv i).mapsTo ⟨h0, h1⟩)
      rw [hvt, (hu i).norm_one] at h3
      exact absurd h3 (lt_irrefl _)
  -- the loops keep away from the circle
  have := locallyConnectedSpace_of_isSmoothing hS
  set X := ⋃₀ (connectedComponentIn S '' B)
  have hXS : X ⊆ S := sUnion_subset fun K hK => subset_of_mem_pieces (image_mono hBS hK)
  have hX := isClosed_sUnion_of_subset_pieces hS.2.1 (image_mono hBS)
  have hR : IsCompact (S \ X) := hS.2.1.of_isClosed_subset hX.2 sdiff_subset
  have hR1 : S \ X ⊆ ball 0 1 := fun z hz => mem_ball_zero_iff.2 (lt_of_le_of_ne
    (mem_closedBall_zero_iff.1 (hS.2.2.1 hz.1)) fun h => hz.2 ⟨_, ⟨z, hS.2.2.2.2 ▸
      ⟨hz.1, mem_sphere_zero_iff_norm.2 h⟩, rfl⟩, mem_connectedComponentIn hz.1⟩)
  obtain ⟨b, -, hb, hRb⟩ := exists_lt_subset_ball (hR.union (hR.image e.continuous)) one_pos
    (union_subset hR1 ((image_mono hR1).trans (image_ball_of_sphere he).subset))
  have hXu : ⋃ i, u i '' Icc 0 1 = X := by
    rw [iUnion_congr fun i => (hui i).trans (hp i), E.surjective.iUnion_comp, ← sUnion_eq_iUnion]
  have hXv : ⋃ i, v i '' Icc 0 1 = e '' X := by
    rw [← hXu, image_iUnion]
    exact iUnion_congr huv
  obtain ⟨T, K, hK, hKb, hT, hTu⟩ := exists_motion_discArcs hu hv hdu hdv
    (fun i => (hv0 i).trans (hu0 i).symm) h1 (max_lt hρ hb) (by
      rw [hXu, hXv]
      ext z
      refine and_congr_left fun hz => ?_
      rw [mem_closedBall_zero_iff, not_le, max_lt_iff] at hz
      have h2 : z ∈ S ↔ z ∈ S' := by
        have h3 := Set.ext_iff.1 h z
        have h4 : z ∉ closedBall (0 : ℂ) ρ := fun h => hz.1.not_ge (mem_closedBall_zero_iff.1 h)
        exact ⟨fun hzS => (h3.1 ⟨hzS, h4⟩).1, fun hzS => (h3.2 ⟨hzS, h4⟩).1⟩
      have h3 : z ∉ (S \ X) ∪ e '' (S \ X) := fun h => hz.2.not_gt (mem_ball_zero_iff.1 (hRb h))
      constructor
      · intro hzX
        obtain ⟨y, hy, rfl⟩ := heS.symm.subset (h2.1 (hXS hzX))
        exact ⟨y, by_contra fun h => h3 (Or.inr ⟨y, ⟨hy, h⟩, rfl⟩), rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact by_contra fun h => h3 (Or.inl ⟨h2.2 (heS ▸ ⟨y, hXS hy, rfl⟩), h⟩))
  refine ⟨T.toFun, isSupportedFamily_motion hK hKb hT, fun q hq => ?_⟩
  have h2 := hTu (E.symm ⟨_, q, hq, rfl⟩)
  rwa [huv, hui, hp, E.apply_symm_apply] at h2

/-- Homeomorphic smoothings that agree near the circle are isotopic. -/
theorem exists_isDiscIsotopy_of_collar (hS : IsSmoothing B S) (hS' : IsSmoothing B S') {e : ℂ ≃ₜ ℂ}
    (he : ∀ z, ‖z‖ = 1 → e z = z) (heS : e '' S = S') {ρ : ℝ} (hρ : ρ < 1)
    (h : S \ closedBall 0 ρ = S' \ closedBall 0 ρ) :
    ∃ Θ, IsDiscIsotopy Θ ∧ ∀ K ∈ pieces S, Θ 1 '' K = e '' K := by
  have hBS : B ⊆ S := hS.2.2.2.2 ▸ inter_subset_left
  have hB1 : ∀ {p}, p ∈ B → ‖p‖ = 1 := fun hp =>
    mem_sphere_zero_iff_norm.1 (hS.2.2.2.2.symm.subset hp).2
  obtain ⟨Θ, hΘ, hΘe⟩ := exists_isSupportedFamily_arcs hS hS' he heS hρ h
  obtain ⟨g, hg, -⟩ := exists_homeomorph hΘ 1
  have hg1 : ∀ z, ‖z‖ = 1 → g z = z := fun z hz => by
    rw [hg]
    exact hΘ.eq_of_notMem 1 fun h => (mem_ball_zero_iff.1 h).ne hz
  -- the arcs
  have := locallyConnectedSpace_of_isSmoothing hS
  have hBp : connectedComponentIn S '' B ⊆ pieces S := image_mono hBS
  set X := ⋃₀ (connectedComponentIn S '' B)
  have hXS : X ⊆ S := sUnion_subset fun K hK => subset_of_mem_pieces (hBp hK)
  have hX : IsClosed X := (isClosed_sUnion_of_subset_pieces hS.2.1 hBp).1
  have hXg : g '' X = e '' X := by
    simp only [X, image_sUnion, image_image]
    refine congrArg sUnion (image_congr fun p hp => ?_)
    rw [hg, hΘe p hp]
  have hXc : IsPreconnected (g '' X)ᶜ := by
    have := (hS.1.image (connectedComponentIn S)).to_subtype
    have h1 : ∀ K : connectedComponentIn S '' B, ∃ u : ℝ → ℂ, ContinuousOn u (Icc 0 1) ∧
        InjOn u (Icc 0 1) ∧ u '' Icc 0 1 = K := by
      rintro ⟨_, p, hp, rfl⟩
      obtain ⟨u, hu, -, hup⟩ := exists_isSmoothDiscArc hS hp
      exact ⟨u, hu.continuousOn, hu.injOn, hup⟩
    rw [show X = ⋃ K : connectedComponentIn S '' B, (K : Set ℂ) from sUnion_eq_iUnion, image_iUnion]
    refine isPreconnected_compl_iUnion (fun K => ?_) (fun K => ?_) fun K L hne => ?_
    · obtain ⟨u, h2, h3, h4⟩ := h1 K
      rw [← h4, ← image_comp]
      exact isLogTrivial_image isCompact_Icc (convex_Icc 0 1) (g.continuous.comp_continuousOn h2)
        (g.injective.comp_injOn h3)
    · exact (hS.2.1.of_isClosed_subset (isClosed_of_mem_pieces hS.2.1.isClosed (hBp K.2))
        (subset_of_mem_pieces (hBp K.2))).image g.continuous
    · exact (disjoint_image_iff g.injective).2 (disjoint_left.2 fun x hx hx' =>
        hne (Subtype.ext (eq_of_mem_pieces (hBp K.2) (hBp L.2) hx hx')))
  have hgb : ∀ z, g z ∈ ball (0 : ℂ) 1 ↔ z ∈ ball (0 : ℂ) 1 := fun z => hg ▸ hΘ.mem_iff 1 z
  have hA1 : g '' X ⊆ closedBall 0 1 :=
    hXg ▸ (image_mono hXS).trans (heS.subset.trans hS'.2.2.1)
  set f : ℂ ≃ₜ ℂ := g.symm.trans e
  have hfg : ∀ K : Set ℂ, f '' (g '' K) = e '' K := fun K => by
    rw [← image_comp]
    exact image_congr fun x _ => congrArg e (g.symm_apply_apply x)
  have hf : ∀ z, ‖z‖ = 1 → f z = z := fun z hz =>
    (congrArg e (g.symm_apply_eq.2 (hg1 z hz).symm)).trans (he z hz)
  have hfX : f '' (g '' X) = g '' X := (hfg X).trans hXg.symm
  -- the loops
  have hfin : {K ∈ pieces S | Disjoint K (sphere 0 1)}.Finite :=
    (finite_pieces hS.2.1).subset (sep_subset _ _)
  have h1 : ∀ K ∈ hfin.toFinset, K ∈ pieces S ∧ Disjoint K (sphere 0 1) := fun K hK =>
    hfin.mem_toFinset.1 hK
  have h2 : ∀ K ∈ hfin.toFinset, IsSmoothLoop (g '' K) := fun K hK => by
    obtain ⟨c, hc, hcK⟩ := exists_isLoop hS (h1 K hK).1 (h1 K hK).2
    rw [hg, ← hcK]
    exact (isSmoothLoop_range hc).image hΘ
  have h3 : ∀ K ∈ hfin.toFinset, IsSmoothLoop (f '' (g '' K)) := fun K hK => by
    obtain ⟨h4, h5⟩ := image_mem_pieces he heS (h1 K hK)
    obtain ⟨c, hc, hcK⟩ := exists_isLoop hS' h4 h5
    rw [hfg, ← hcK]
    exact isSmoothLoop_range hc
  have h4 : (hfin.toFinset : Set (Set ℂ)).PairwiseDisjoint fun K => g '' K := fun K hK L hL hne =>
    (disjoint_image_iff g.injective).2 (disjoint_left.2 fun x hx hx' =>
      hne (eq_of_mem_pieces (h1 K hK).1 (h1 L hL).1 hx hx'))
  have h5 : ∀ K ∈ hfin.toFinset, Disjoint (cell (g '' K)) (ball 0 1 \ g '' X)ᶜ := fun K hK => by
    obtain ⟨hKS, hd⟩ := h1 K hK
    have hKc := hS.2.1.of_isClosed_subset (isClosed_of_mem_pieces hS.2.1.isClosed hKS)
      (subset_of_mem_pieces hKS)
    have hKb : cell K ⊆ ball 0 1 := cell_subset_ball hKc (nonempty_of_mem_pieces hKS) fun z hz =>
      mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1
        (hS.2.2.1 (subset_of_mem_pieces hKS hz))) fun h =>
          disjoint_left.1 hd hz (mem_sphere_zero_iff_norm.2 h))
    rw [disjoint_compl_right_iff_subset, cell_image]
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨(hgb x).2 (hKb hx), fun h => ?_⟩
    obtain ⟨_, ⟨p, hp, rfl⟩, hxp⟩ := g.injective.mem_set_image.1 h
    have h6 : p ∉ cell K := fun h => (mem_ball_zero_iff.1 (hKb h)).ne (hB1 hp)
    have h7 : Disjoint (connectedComponentIn S p) K := disjoint_left.2 fun y hy hy' => h6 (Or.inr
      (eq_of_mem_pieces (hBp ⟨p, hp, rfl⟩) hKS hy hy' ▸ mem_connectedComponentIn (hBS hp)))
    exact h6 (Or.inl (subset_inside_of_isPreconnected isPreconnected_connectedComponentIn h7 hxp
      (hx.resolve_right fun h => disjoint_left.1 h7 hxp h) (mem_connectedComponentIn (hBS hp))))
  obtain ⟨Ψ, hΨ, hΨK⟩ := exists_isSupportedFamily_loops hfin.toFinset (fun K => g '' K) h2 h4
    (isOpen_ball.sdiff (g.isClosed_image.2 hX)).isClosed_compl h5 f h3 fun x hx => by
      rw [compl_compl]
      exact mem_connectedComponentIn_of_sphere (g.isClosed_image.2 hX) hXc hA1 hf hfX (not_not.1 hx)
  rw [compl_compl] at hΨ
  refine ⟨fun t z => Ψ t (Θ t z), ⟨(hΨ.mono (subset_univ _)).comp (hΘ.mono (subset_univ _)),
    fun t z hz => ?_⟩, fun K hK => ?_⟩
  · have hz' : z ∉ ball (0 : ℂ) 1 := fun h => (mem_ball_zero_iff.1 h).ne hz
    show Ψ t (Θ t z) = z
    rw [hΘ.eq_of_notMem t hz', hΨ.eq_of_notMem t fun h => hz' h.1]
  · rw [← image_image (Ψ 1) (Θ 1)]
    by_cases hd : Disjoint K (sphere 0 1)
    · rw [← hg, hΨK K (hfin.mem_toFinset.2 ⟨hK, hd⟩), hfg]
    · obtain ⟨p, hp, rfl⟩ := exists_eq_connectedComponentIn hS hK hd
      rw [hΘe p hp]
      refine (image_congr fun x hx => hΨ.eq_of_notMem 1 fun h => h.2 ?_).trans (image_id' _)
      exact hXg.symm.subset (image_mono (subset_sUnion_of_mem (mem_image_of_mem _ hp)) hx)

/-- **Homeomorphic smoothings are isotopic.**  Let a homeomorphism of the plane keep the points of
the circle and carry a smoothing to a smoothing.  An isotopy of the disc carries every component to
the same component. -/
theorem exists_isDiscIsotopy (hS : IsSmoothing B S) (hS' : IsSmoothing B S') {e : ℂ ≃ₜ ℂ}
    (he : ∀ z, ‖z‖ = 1 → e z = z) (heS : e '' S = S') :
    ∃ Θ, IsDiscIsotopy Θ ∧ ∀ K ∈ pieces S, Θ 1 '' K = e '' K := by
  obtain ⟨Θ, ρ, hΘ, hρ, h⟩ := exists_isDiscIsotopy_collar hS hS'
  obtain ⟨g, hg, -⟩ := exists_homeomorph hΘ.1 1
  have hfg : ∀ K : Set ℂ, g.symm.trans e '' (Θ 1 '' K) = e '' K := fun K => by
    rw [← hg, ← image_comp]
    exact image_congr fun x _ => congrArg e (g.symm_apply_apply x)
  obtain ⟨Ψ, hΨ, hΨK⟩ := exists_isDiscIsotopy_of_collar (isSmoothing_image hΘ hS 1) hS'
    (e := g.symm.trans e) (fun z hz => (congrArg e (g.symm_apply_eq.2 (by
      rw [hg, hΘ.2 1 z hz]))).trans (he z hz)) ((hfg S).trans heS) hρ h
  refine ⟨fun t z => Ψ t (Θ t z), ⟨hΨ.1.comp hΘ.1, fun t z hz => ?_⟩, fun K hK => ?_⟩
  · show Ψ t (Θ t z) = z
    rw [hΘ.2 t z hz, hΨ.2 t z hz]
  · rw [← image_image (Ψ 1) (Θ 1), hΨK _ (by
      rw [← hg, pieces_image]
      exact mem_image_of_mem _ hK), hfg]

/-- **Homeomorphic smoothings are isomorphic** in the category `Cob³(B)`, by the surface of a planar
isotopy, which renames the loops when the embedding is forgotten. -/
theorem exists_iso_forget_map_eq {k : ℕ} {b : Fin k → ℂ} (hb : StrictMono fun i => (b i).arg)
    (hB : range b = B) {T T' : EmbeddedCob3 B} {e : ℂ ≃ₜ ℂ} (he : ∀ z, ‖z‖ = 1 → e z = z)
    (heT : e '' curve T = curve T') :
    ∃ i : T ≅ T', (forget hb hB).map i.hom = Cob3.homMk (Cobordism.ofIso (isoOfHomeomorph hb
      (isSmoothing_of_range_eq hB T) (isSmoothing_of_range_eq hB T') e he heT)) := by
  obtain ⟨Θ, hΘ, hΘK⟩ := exists_isDiscIsotopy T.2 T'.2 he heT
  exact ⟨trackIso hΘ ((image_eq_of_pieces hΘK).trans heT),
    forget_map_trackIso hb hB hΘ _ he heT hΘK⟩

end Main

end RefinedNotions.EmbeddedLocal
