/-
Matched analytic data of two diagrams that agree away from the regions of the basepoints.
-/
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.Stab.TransportedMetric
import Canon.Lemmas.FloerAnalysis.Unblocked.Discs
import Canon.Lemmas.FloerAnalysis.Unblocked.Paths

/-!
# Matched data

Let a biholomorphism of open pieces of two closed surfaces match the unblocked parts of two
diagrams.  A closed neighbourhood `N` of the two tori of the first, of tuples of distinct points in
a compact part of the piece, is carried to such a neighbourhood of the tori of the second.  The
complements are the open sets of analytic data of the two diagrams, and these are matched.

## Main results

* `FloerAnalysis.isAnalytic_compl`: data from a neighbourhood of the tori.
* `FloerAnalysis.IsHolomorphicMatch.exists_isMatched`: matched data exist.
-/

noncomputable section

open Set Filter Topology Function SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff

namespace FloerAnalysis

open Stab

section Single

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d k : ℕ}

/-- The marked points `B`, the open set `V` and the metric `g` are analytic data for two families of
circles and basepoints, as in `FloerAnalysis.AnalyticData`. -/
structure IsAnalytic (α β : Fin d → Circle → S) (w : Fin k → S) (B : Set S)
    (V : Set (SymmetricProductSpace S d))
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p) :
    Prop where
  isData : IsNearlySymmetric.Data SymmetricProductSpace.mk (range ∘ α) (range ∘ β) B V g
  meetsEveryRegion : MeetsEveryRegion (range ∘ α) (range ∘ β) B
  disjoint_closure : Disjoint (closure V) (torus (range ∘ α) ∪ torus (range ∘ β))
  w_mem : ∀ i, w i ∈ B

/-- **The complement of a closed neighbourhood of the tori is the open set of data**, if its tuples
have no repeated and no marked point. -/
theorem isAnalytic_compl {α β : Fin d → Circle → S} {w : Fin k → S} {B : Set S}
    {N : Set (SymmetricProductSpace S d)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    (hN : IsClosed N) (hT : torus (range ∘ α) ∪ torus (range ∘ β) ⊆ interior N)
    (hNB : ∀ x ∈ N, (points x).Nodup ∧ ∀ a ∈ points x, a ∉ B) (hB : B.Finite)
    (hoff : Disjoint B (⋃ j, range (α j) ∪ range (β j)))
    (hmeet : MeetsEveryRegion (range ∘ α) (range ∘ β) B) (hw : ∀ i, w i ∈ B)
    (hg : ∀ (p : S) (v w : ℂ), g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w) :
    IsAnalytic α β w B Nᶜ g where
  isData := by
    refine ⟨hB, hoff, hN.isOpen_compl, ?_, ?_,
      disjoint_compl_left_iff_subset.2 (hT.trans interior_subset), hg⟩
    · rintro _ ⟨p, hp, rfl⟩ h
      exact hp (nodup_points_mk.1 (hNB _ h).1)
    · rintro _ ⟨p, ⟨j, hj⟩, rfl⟩ h
      exact (hNB _ h).2 _ (mem_points_mk.2 ⟨j, rfl⟩) hj
  meetsEveryRegion := hmeet
  disjoint_closure := by
    rw [closure_compl]
    exact disjoint_compl_left_iff_subset.2 hT
  w_mem := hw

end Single

/-- Matched data give corresponding structures: a nearly symmetric path and the carried one. -/
theorem Stab.IsMatched.correspond {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S']
    [RiemannSurface S'] [Nonempty S'] {d : ℕ} {e : OpenPartialHomeomorph S S'}
    {V : Set (SymmetricProductSpace S d)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    {V' : Set (SymmetricProductSpace S' d)}
    {g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S' => TangentSpace 𝓘(ℝ, ℂ) p}
    (h : IsMatched e V g V' g') {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J) :
    Correspond e J (carriedPath e J) := by
  obtain ⟨K, hK, -, hV, hV', -⟩ := h.exists_core
  have hJ' := h.isNearlySymmetricPathFor hJ
  refine ⟨hJ.1, hJ'.1, h.mdifferentiable_mapPoints.1,
    fun p hp => ⟨V, h.isOpen, fun x hx => hV x ⟨p, hx, fun hpK => hp (hK hpK)⟩, hJ.2.1⟩,
    fun p hp => ⟨V', h.isOpen', fun x hx => hV' x ⟨p, hx, ?_⟩, hJ'.2.1⟩,
    fun s x hx v => mfderiv_apply_pushPath h.mdifferentiable_mapPoints.1 s hx v⟩
  rintro ⟨q, hq, rfl⟩
  exact hp (e.map_source (hK hq))

universe u

namespace IsHolomorphicMatch

variable {S S' : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [CompactSpace S] [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [CompactSpace S']
  {d k k' : ℕ} {e : OpenPartialHomeomorph S S'} {α β : Fin d → Circle → S} {w : Fin k → S}
  {α' β' : Fin d → Circle → S'} {w' : Fin k' → S'}

omit [CompactSpace S] in
/-- Points in every region give, with the basepoints, points in every region of the other
diagram. -/
theorem meetsEveryRegion_image (h : IsHolomorphicMatch e α β w α' β' w') {B : Set S}
    (hB : MeetsEveryRegion (range ∘ α) (range ∘ β) B) :
    MeetsEveryRegion (range ∘ α') (range ∘ β') (e '' (B ∩ e.source) ∪ range w') := by
  intro y hy
  by_cases hw : ∃ i, w' i ∈ connectedComponentIn (⋃ j, range (α' j) ∪ range (β' j))ᶜ y
  · obtain ⟨i, hi⟩ := hw
    exact ⟨w' i, Or.inr (mem_range_self i), hi⟩
  push Not at hw
  obtain ⟨hcl, himage, -⟩ := h.symm.image_region hy hw
  have hx := himage.subset (mem_image_of_mem _ (mem_connectedComponentIn hy))
  obtain ⟨z, hz, hzR⟩ := hB _ (connectedComponentIn_subset _ _ hx)
  obtain ⟨y', hy', rfl⟩ := himage.superset hzR
  have ht := hcl (subset_closure hy')
  exact ⟨y', Or.inl ⟨_, ⟨hz, e.map_target ht⟩, e.right_inv ht⟩, hy'⟩

variable [Nonempty S] [Nonempty S']

/-- **Diagrams with matched unblocked parts have matched data.** -/
theorem exists_isMatched (h : IsHolomorphicMatch e α β w α' β' w') :
    ∃ B V g B' V' g', IsAnalytic α β w B V g ∧ IsAnalytic α' β' w' B' V' g' ∧
      IsMatched e V g V' g' := by
  set C := ⋃ j, range (α j) ∪ range (β j)
  have hCs : C ⊆ e.source :=
    iUnion_subset fun j => union_subset (h.lower_subset j) (h.upper_subset j)
  have hlc : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace ℂ S
  obtain ⟨K, hK, hCK, hKs⟩ := exists_compact_between (isCompact_iUnion fun j =>
    (isCompact_range (h.lower.continuous j)).union (isCompact_range (h.upper.continuous j)))
    e.open_source hCs
  have hw : ∀ i, w i ∉ C := fun i => by
    obtain ⟨q, -, hq⟩ := h.exists_notMem i
    exact connectedComponentIn_nonempty_iff.1 ⟨q, hq⟩
  have hw' : ∀ i, w' i ∉ ⋃ j, range (α' j) ∪ range (β' j) := fun i => by
    obtain ⟨q, -, hq⟩ := h.exists_notMem' i
    exact connectedComponentIn_nonempty_iff.1 ⟨q, hq⟩
  obtain ⟨B, hB, hWB, hoff, hmeet⟩ := Diag.exists_finite_meetsEveryRegion h.lower h.upper h.crosses
    (W := range w ∪ e.symm '' (range w' ∩ e.target))
    ((finite_range w).union (((finite_range w').inter_of_left _).image _)) (by
      refine disjoint_union_left.2 ⟨disjoint_left.2 ?_, disjoint_left.2 ?_⟩
      · rintro _ ⟨i, rfl⟩
        exact hw i
      · rintro _ ⟨_, ⟨⟨i, rfl⟩, hi⟩, rfl⟩ hx
        have := (h.mem_circles_iff (e.map_target hi)).1 hx
        rw [e.right_inv hi] at this
        exact hw' i this)
  obtain ⟨g, hg⟩ := Diag.exists_hermitianMetric (S := S)
  obtain ⟨g', hg', hgg'⟩ := exists_hermitianMetric_agreeing e h.contMDiffOn h.contMDiffOn_symm g hg
    hK hKs
  have hT : IsCompact (torus (range ∘ α) ∪ torus (range ∘ β)) := by
    have key : ∀ {γ : Fin d → Circle → S}, CurveFamily.IsCurveFamily γ →
        IsCompact (torus (range ∘ γ)) := fun {γ} hγ => by
      have h1 := (isCompact_univ_pi fun j => isCompact_range (hγ.continuous j)).image
        (SymmetricProductSpace.mk : C(Fin d → S, _)).continuous
      convert h1 using 1
      ext x
      exact ⟨fun ⟨p, hp, hx⟩ => ⟨p, fun j _ => hp j, hx⟩,
        fun ⟨p, hp, hx⟩ => ⟨p, fun j => hp j trivial, hx⟩⟩
    exact (key h.lower).union (key h.upper)
  have hlc' : LocallyCompactSpace (SymmetricProductSpace S d) :=
    ChartedSpace.locallyCompactSpace (Fin d → ℂ) _
  obtain ⟨N, hN, hTN, hNO⟩ := exists_compact_between hT
    (isOpen_setOf_nodup.inter (isOpen_setOf_forall_mem (isOpen_interior.sdiff hB.isClosed)) :
      IsOpen ({x : SymmetricProductSpace S d | (points x).Nodup} ∩
        {x | ∀ a ∈ points x, a ∈ interior K \ B})) (by
      have key : ∀ {γ : Fin d → Circle → S}, CurveFamily.IsCurveFamily γ →
          (∀ j, range (γ j) ⊆ C) → torus (range ∘ γ) ⊆ {x | (points x).Nodup} ∩
            {x | ∀ a ∈ points x, a ∈ interior K \ B} := by
        rintro γ hγ hγC _ ⟨q, hq, rfl⟩
        refine ⟨nodup_points_mk.2 fun i j hij => ?_, fun a ha => ?_⟩
        · by_contra hne
          exact disjoint_left.1 (hγ.disjoint hne) (hq i) (hij ▸ hq j)
        · obtain ⟨j, rfl⟩ := mem_points_mk.1 ha
          exact ⟨hCK (hγC j (hq j)), fun hb => disjoint_left.1 hoff hb (hγC j (hq j))⟩
      have hsub : ∀ j, range (α j) ∪ range (β j) ⊆ C :=
        subset_iUnion fun j => range (α j) ∪ range (β j)
      exact union_subset (key h.lower fun j => subset_union_left.trans (hsub j))
        (key h.upper fun j => subset_union_right.trans (hsub j)))
  have hNs : N ⊆ (mapPoints d e).source := fun x hx a ha =>
    hKs (interior_subset ((hNO hx).2 a ha).1)
  have hN' : IsClosed (mapPoints d e '' N) :=
    (hN.image_of_continuousOn ((mapPoints d e).continuousOn.mono hNs)).isClosed
  refine ⟨B, Nᶜ, g, e '' (B ∩ e.source) ∪ range w', (mapPoints d e '' N)ᶜ, g',
    isAnalytic_compl hN.isClosed hTN (fun x hx => ⟨(hNO hx).1, fun a ha => ((hNO hx).2 a ha).2⟩) hB
      hoff hmeet (fun i => hWB (Or.inl (mem_range_self i))) hg,
    isAnalytic_compl hN' ?_ ?_ (((hB.inter_of_left _).image _).union (finite_range w')) ?_
      (h.meetsEveryRegion_image hmeet) (fun i => Or.inr (mem_range_self i)) hg', ?_⟩
  · have hopen : IsOpen (mapPoints d e '' interior N) :=
      (mapPoints d e).isOpen_image_of_subset_source isOpen_interior (interior_subset.trans hNs)
    refine Subset.trans (fun y hy => ?_) (interior_maximal (image_mono interior_subset) hopen)
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h.symm.mapsTo_torus
    exact ⟨_, hTN (hy.imp (fun h' => h1 h') fun h' => h3 h'),
      (mapPoints d e).right_inv (hy.elim (fun h' => h2 h') fun h' => h4 h')⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hnd, hxB⟩ := hNO hx
    refine ⟨hnd.map_on fun a ha b hb => e.injOn (hNs hx a ha) (hNs hx b hb), fun a' ha' => ?_⟩
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 ha'
    rintro (⟨b, ⟨hb, hbs⟩, hba⟩ | ⟨i, hi⟩)
    · exact (hxB a ha).2 (e.injOn hbs (hNs hx a ha) hba ▸ hb)
    · refine (hxB a ha).2 (hWB (Or.inr ⟨w' i, ⟨mem_range_self i, ?_⟩, ?_⟩)) <;> rw [hi]
      · exact e.map_source (hNs hx a ha)
      · exact e.left_inv (hNs hx a ha)
  · refine disjoint_union_left.2 ⟨disjoint_left.2 ?_, disjoint_left.2 ?_⟩
    · rintro _ ⟨b, ⟨hb, hbs⟩, rfl⟩ hb'
      exact disjoint_left.1 hoff hb ((h.mem_circles_iff hbs).2 hb')
    · rintro _ ⟨i, rfl⟩
      exact hw' i
  · exact
    { contMDiffOn := h.contMDiffOn
      contMDiffOn_symm := h.contMDiffOn_symm
      isOpen := hN.isClosed.isOpen_compl
      isOpen' := hN'.isOpen_compl
      mem_iff := fun x hx => not_congr
        ⟨fun ⟨y, hy, hyx⟩ => (mapPoints d e).injOn (hNs hy) hx hyx ▸ hy, mem_image_of_mem _⟩
      exists_core := by
        refine ⟨K, hKs, hK, fun x ⟨a, ha, haK⟩ hx => haK (interior_subset ((hNO hx).2 a ha).1), ?_,
          hgg'⟩
        rintro _ ⟨a', ha', haK⟩ ⟨x, hx, rfl⟩
        obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 ha'
        exact haK (mem_image_of_mem e (interior_subset ((hNO hx).2 a ha).1)) }

end IsHolomorphicMatch

end FloerAnalysis
