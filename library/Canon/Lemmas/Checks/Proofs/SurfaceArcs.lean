/-
Arcs of a bordered surface up to isotopy through arcs, and disjoint representatives.
-/
import Canon.Lemmas.MarkedSurface.TaggedArc.ArcClass
import Canon.Lemmas.MarkedSurface.TaggedArc.Homeomorph
import Canon.MarkedSurface.TaggedArc.Proofs.PositiveLift

/-!
# Isotopy classes of arcs on a bordered surface

The arcs of a bordered surface with marked points are classes of curves under isotopies of the
whole surface. A motion of one curve through curves of the same kind gives the same classes: in the
universal cover of the complement of the marked points it does not move the two cusps at the ends
of a lift. Pairwise compatible arcs, however many, have representatives which are all disjoint away
from the marked points.

## Main statements

* `Checks.SurfaceArcs.exists_isLiftedArc_of_homotopy`: the lifts of a continuous family of paths
  between marked points run from one cusp to one other.
* `Checks.SurfaceArcs.arcMk_eq_iff_exists_isotopy`: two curves give one arc exactly when one is
  moved to the other through curves that represent arcs.
* `Checks.SurfaceArcs.exists_disjoint_representatives`: pairwise compatible arcs are realised by
  curves that do not meet inside the surface.
-/

open Filter Topology Set
open scoped Manifold unitInterval ContDiff

namespace Checks.SurfaceArcs

open MarkedSurface

section Homotopy

variable {K : Type*} [TopologicalSpace K] [T2Space K] {P : Set K} {E : Type*}
  [TopologicalSpace E] {G C ι : Type*} [Group G] [CircularOrder C] [MulAction G C]
  [MulAction G E] [SimplyConnectedSpace E] {p : E → {x : K // x ∉ P}} {cusp : C → Filter E}

/-- A continuous path in a finite set is constant. -/
theorem eq_of_forall_mem_finite (hP : P.Finite) {f : I → K} (hf : Continuous f)
    (h : ∀ s, f s ∈ P) (s t : I) : f s = f t := by
  by_contra hne
  exact (isPreconnected_range hf).infinite_of_nontrivial
    ⟨f s, mem_range_self s, f t, mem_range_self t, hne⟩
    (hP.subset (range_subset_iff.2 h))

/-- The lifts of a family of paths run at one end into one cusp, if this end stays at a marked
point. -/
theorem exists_forall_tendsto_cusp (T : FareySet.IdealTriangulation G p cusp ι) (hP : P.Finite)
    {F : I × I → K} (hF : Continuous F) {H : I × Ioo (0 : ℝ) 1 → E} (hH : Continuous H)
    (hpH : ∀ q, (p (H q)).1 = F (q.1, FareySet.toUnitInterval q.2)) {e : I}
    (he : ∀ s, F (s, e) ∈ P) {l : Filter (Ioo (0 : ℝ) 1)} [l.NeBot]
    (hl : ∀ s ∈ l, ∃ t ∈ l, t ⊆ s ∧ IsPreconnected t)
    (hle : Tendsto FareySet.toUnitInterval l (𝓝 e)) :
    ∃ c, ∀ s, Tendsto (fun t => H (s, t)) l (cusp c) := by
  have hbasis : ∀ s ∈ (⊤ : Filter I) ×ˢ l,
      ∃ t ∈ (⊤ : Filter I) ×ˢ l, t ⊆ s ∧ IsPreconnected t := by
    intro s hs
    obtain ⟨a, ha, b, hb, hab⟩ := mem_prod_iff.1 hs
    obtain ⟨t, ht, htb, htc⟩ := hl b hb
    rw [mem_top] at ha
    exact ⟨univ ×ˢ t, prod_mem_prod univ_mem ht, (prod_mono ha.ge htb).trans hab,
      isPreconnected_univ.prod htc⟩
  have hlim : Tendsto F ((⊤ : Filter I) ×ˢ 𝓝 e) (𝓝 (F (0, e))) := by
    have h := hF.tendsto_nhdsSet_nhds (s := (univ : Set I) ×ˢ {e}) (b := F (0, e)) (by
      rintro ⟨s, t⟩ ⟨-, rfl⟩
      exact eq_of_forall_mem_finite hP (f := fun s => F (s, t))
        (hF.comp (Continuous.prodMk_left t)) he s 0)
    rwa [isCompact_univ.nhdsSet_prod_eq isCompact_singleton, nhdsSet_univ, nhdsSet_singleton] at h
  obtain ⟨c, hc, -⟩ := T.existsUnique_tendsto_cusp hbasis hH
    (FareySet.tendsto_cocompact_of_tendsto (he 0)
      ((hlim.comp (tendsto_id.prodMap hle)).congr fun q => (hpH q).symm))
  exact ⟨c, fun s => hc.comp (tendsto_top.prodMk tendsto_id)⟩

/-- **A continuous family of paths between marked points keeps its cusps**: lifts of all its
members run from one cusp to one other. -/
theorem exists_isLiftedArc_of_homotopy (T : FareySet.IdealTriangulation G p cusp ι)
    (hP : P.Finite) {F : I × I → K} (hF : Continuous F) (h0 : ∀ s, F (s, 0) ∈ P)
    (h1 : ∀ s, F (s, 1) ∈ P) (hint : ∀ s t, t ≠ 0 → t ≠ 1 → F (s, t) ∉ P) :
    ∃ a b, ∀ s, ∃ u, FareySet.IsLiftedArc p cusp (fun t => F (s, t)) u a b := by
  let t₀ : Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  let f : C(I × Ioo (0 : ℝ) 1, {x : K // x ∉ P}) :=
    ⟨fun q => ⟨F (q.1, FareySet.toUnitInterval q.2),
      hint _ _ (FareySet.toUnitInterval_ne_zero q.2) (FareySet.toUnitInterval_ne_one q.2)⟩,
      (hF.comp (continuous_fst.prodMk
        (FareySet.continuous_toUnitInterval.comp continuous_snd))).subtype_mk _⟩
  obtain ⟨e, he⟩ := T.isQuotientCoveringMap.surjective (f (0, t₀))
  obtain ⟨u, _, _, -, hu⟩ := T.exists_isLiftedArc (γ := fun t => F (0, t))
    (hF.comp (Continuous.prodMk_right 0)) (h0 0) (h1 0) (hint 0) t₀ e (congrArg Subtype.val he)
  have hfu : ∀ t, f (0, t) = p (u t) := fun t => Subtype.ext (hu.proj_eq t).symm
  let H := T.isQuotientCoveringMap.isCoveringMap.liftHomotopy f ⟨u, hu.continuous⟩ hfu
  have hpH : ∀ q, (p (H q)).1 = F (q.1, FareySet.toUnitInterval q.2) := fun q =>
    congrArg Subtype.val (congrFun
      (T.isQuotientCoveringMap.isCoveringMap.liftHomotopy_lifts f ⟨u, hu.continuous⟩ hfu) q)
  have := FareySet.neBot_comap_zero
  have := FareySet.neBot_comap_one
  obtain ⟨a, ha⟩ := exists_forall_tendsto_cusp T hP hF H.continuous hpH h0
    (fun _ => FareySet.exists_isPreconnected_comap_zero) FareySet.tendsto_toUnitInterval_zero
  obtain ⟨b, hb⟩ := exists_forall_tendsto_cusp T hP hF H.continuous hpH h1
    (fun _ => FareySet.exists_isPreconnected_comap_one) FareySet.tendsto_toUnitInterval_one
  exact ⟨a, b, fun s => ⟨fun t => H (s, t), H.continuous.comp (Continuous.prodMk_right s),
    fun t => hpH (s, t), ha s, hb s⟩⟩

end Homotopy

section Isotopy

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The path `γ` runs once through a curve of the kind that represents arcs: its ends are marked, it
takes no value twice except that its ends may coincide, it avoids the marked points and the boundary
in between, and it cuts out no monogon or digon without punctures. -/
structure IsArcPath (M : Finset S) (γ : I → S) : Prop where
  /-- The path is continuous. -/
  continuous : Continuous γ
  /-- It starts at a marked point. -/
  zero_mem : γ 0 ∈ M
  /-- It ends at a marked point. -/
  one_mem : γ 1 ∈ M
  /-- It does not meet itself, except that its ends may coincide. -/
  simple : ∀ s t, γ s = γ t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)
  /-- It avoids the marked points and the boundary between its ends. -/
  notMem : ∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ M ∧ γ t ∉ (𝓡∂ 2).boundary S
  /-- It cuts out no monogon or digon without punctures. -/
  not_cutsOut : ¬ CutsOutUnpuncturedPolygon (𝓡∂ 2) M (range γ)

variable {M : Finset S}

/-- The curves that represent arcs are the images of such paths. -/
theorem isSimpleArcCurve_iff_exists_isArcPath {X : Set S} :
    IsSimpleArcCurve (𝓡∂ 2) M X ↔ ∃ γ, IsArcPath M γ ∧ range γ = X := by
  constructor
  · rintro ⟨⟨γ, hγ, rfl, h0, h1, hs, hm⟩, hc⟩
    exact ⟨γ, ⟨hγ, h0, h1, hs, hm, hc⟩, rfl⟩
  · rintro ⟨γ, h, rfl⟩
    exact ⟨⟨γ, h.continuous, rfl, h.zero_mem, h.one_mem, h.simple, h.notMem⟩, h.not_cutsOut⟩

/-- A homeomorphism that fixes the marked points carries arc paths to arc paths. -/
theorem IsArcPath.comp [IsManifold (𝓡∂ 2) 1 S] {γ : I → S} (h : IsArcPath M γ) (g : S ≃ₜ S)
    (hg : ∀ x ∈ M, g x = x) : IsArcPath M (g ∘ γ) := by
  have hM : g '' (M : Set S) = M := (image_congr hg).trans (image_id' _)
  refine ⟨g.continuous.comp h.continuous, (mem_marked_homeomorph_iff hM _).2 h.zero_mem,
    (mem_marked_homeomorph_iff hM _).2 h.one_mem, fun s t e => h.simple s t (g.injective e),
    fun t h0 h1 => ⟨fun hm => (h.notMem t h0 h1).1 ((mem_marked_homeomorph_iff hM _).1 hm),
      fun hb => (h.notMem t h0 h1).2 ((mem_boundary_homeomorph_iff g _).1 hb)⟩, fun hc => ?_⟩
  rw [range_comp] at hc
  refine h.not_cutsOut ?_
  have := hc.image (symm_image_marked hM)
  rwa [image_image, image_congr fun x _ => g.symm_apply_apply x, image_id'] at this

variable [T2Space S] [CompactSpace S]

/-- **Curves that move through arcs give one arc**, on a surface with a triangulated universal
cover. -/
theorem arcMk_eq_of_isotopy {G C E ι : Type*} [Group G] [CircularOrder C] [MulAction G C]
    [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
    {p : E → {x : S // x ∉ (↑M : Set S)}} {cusp : C → Filter E}
    (T : FareySet.IdealTriangulation G p cusp ι) {F : I × I → S} (hF : Continuous F)
    (h : ∀ s, IsArcPath M fun t => F (s, t))
    (h0 : IsSimpleArcCurve (𝓡∂ 2) M (range fun t => F (0, t)))
    (h1 : IsSimpleArcCurve (𝓡∂ 2) M (range fun t => F (1, t))) :
    Arc.mk _ h0 = Arc.mk _ h1 := by
  obtain ⟨a, b, hab⟩ := exists_isLiftedArc_of_homotopy T M.finite_toSet hF
    (fun s => (h s).zero_mem) (fun s => (h s).one_mem) fun s t n0 n1 => ((h s).notMem t n0 n1).1
  have key : ∀ s, HasCuspPair p cusp (range fun t => F (s, t)) s(a, b) := fun s => by
    obtain ⟨u, hu⟩ := hab s
    exact ⟨_, (h s).continuous, rfl, (h s).zero_mem, (h s).one_mem, (h s).simple, (h s).notMem,
      u, a, b, hu, rfl⟩
  obtain ⟨hi, hs, e⟩ := arcOrbit_eq_mk T ⟨h0, rfl⟩ (key 0)
  obtain ⟨hi', hs', e'⟩ := arcOrbit_eq_mk T ⟨h1, rfl⟩ (key 1)
  exact arcOrbit_injective T (e.trans e'.symm)

end Isotopy

section Bordered

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S}

/-- **Arcs are classes under isotopy inside the class of such curves.** On a bordered surface two
curves give one arc exactly when a continuous family of curves, each of the kind that represents
arcs, leads from one to the other. -/
theorem arcMk_eq_iff_exists_isotopy (hS : IsBordered o M) {X Y : Set S}
    (hX : IsSimpleArcCurve (𝓡∂ 2) M X) (hY : IsSimpleArcCurve (𝓡∂ 2) M Y) :
    Arc.mk X hX = Arc.mk Y hY ↔ ∃ F : I × I → S, Continuous F ∧
      (range fun t => F (0, t)) = X ∧ (range fun t => F (1, t)) = Y ∧
        ∀ s, IsArcPath M fun t => F (s, t) := by
  have : IsManifold (𝓡∂ 2) 1 S := IsManifold.of_le (n := ∞) (by simp)
  constructor
  · intro h
    obtain ⟨f, hf, hf0, hfix, rfl⟩ := Arc.mk_eq_mk_iff.1 h
    obtain ⟨γ, hγ, rfl⟩ := isSimpleArcCurve_iff_exists_isArcPath.1 hX
    refine ⟨fun q => f q.1 (γ q.2),
      hf.comp (continuous_fst.prodMk (hγ.continuous.comp continuous_snd)), ?_, ?_,
      fun s => hγ.comp (f s) (hfix s)⟩
    · simp [hf0]
    · exact range_comp (f 1) γ
  · rintro ⟨F, hF, rfl, rfl, h⟩
    obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, ι, T, -⟩ := hS.exists_isPositiveLift
    exact arcMk_eq_of_isotopy T hF h hX hY

/-- **Pairwise compatible arcs are realised at once**: any collection of pairwise compatible arcs of
a bordered surface has representatives, no two of which meet away from the marked points. -/
theorem exists_disjoint_representatives (hS : IsBordered o M) {A : Set (Arc (𝓡∂ 2) M)}
    (hA : A.Pairwise Arc.Compatible) : ∃ R : Arc (𝓡∂ 2) M → Set S,
      (∀ a ∈ A, a.IsRepresentative (R a)) ∧ A.Pairwise fun a b => R a ∩ R b ⊆ ↑M := by
  have : IsManifold (𝓡∂ 2) 1 S := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, ι, T, -⟩ := hS.exists_isPositiveLift
  have := T.isFareyAction
  -- a triangulation whose edges contain all the arcs
  obtain ⟨U, -, hU⟩ := T.exists_subset_arcs (X := arcOrbit T '' A) (by
    rw [(arcOrbit_injective T).injOn.pairwise_image]
    exact hA.mono' fun a b h => (compatible_arcOrbit_iff T a b).2 h)
  obtain ⟨n, T₀, π, hπ, hL⟩ := exists_surface_hasFaceLifts U
  have hedge : ∀ a ∈ A, ∃ i, a.IsRepresentative (closure (Subtype.val '' T₀.edgeSet i)) := by
    intro a ha
    obtain ⟨s, hi, hs, e⟩ := (arcOrbit T a).exists_mk
    obtain ⟨i, hli⟩ := U.isEdge_iff_exists.mp
      ((U.mk_mem_arcs_iff (hi := hi) (hs := hs)).mp (by rw [e]; exact hU ⟨a, ha, rfl⟩))
    exact ⟨i, isRepresentative_closure_edgeSet_of_arcOrbit T U hπ hL e.symm hli⟩
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · exact ⟨fun _ => ∅, fun a ha => absurd ha (notMem_empty a), pairwise_empty _⟩
  have : Nonempty ι := ⟨(hedge a₀ ha₀).choose⟩
  choose! i hi using hedge
  refine ⟨fun a => closure (Subtype.val '' T₀.edgeSet (i a)), hi, fun a ha b hb hab x hx => ?_⟩
  by_contra hxM
  have hij : i a ≠ i b := fun e => hab (by
    obtain ⟨h₁, e₁⟩ := hi a ha
    obtain ⟨h₂, e₂⟩ := hi b hb
    rw [← e₁, ← e₂]
    congr 1
    rw [e])
  have key : ∀ k, x ∈ closure (Subtype.val '' T₀.edgeSet k) →
      (⟨x, hxM⟩ : {x : S // x ∉ (↑M : Set S)}) ∈ T₀.edgeSet k := fun k hk => by
    obtain ⟨f, l, rfl⟩ := T₀.side_surjective k
    rw [← FareySet.range_edgeArc] at hk ⊢
    rw [← (FareySet.isClosedEmbedding_edgeArc T₀ f l).isClosed_range.closure_eq]
    exact closure_subtype.2 hk
  exact Set.disjoint_left.1 (T₀.edgeSet_disjoint hij) (key _ hx.1) (key _ hx.2)

end Bordered

end Checks.SurfaceArcs
