/-
Stabilisations in regions with basepoints keep diagrams nice.
-/
import Canon.Lemmas.FloerAnalysis.INV.PointsJoined
import Canon.Lemmas.FloerAnalysis.Stab.StabilisationAt
import Canon.Lemmas.FloerAnalysis.SURG.Punctured
import Canon.Lemmas.Manifold3.CrossingChart

/-!
# Nice stabilisations

A polygon whose closure lies in an open subspace is a polygon with as many corners there.  So a
stabilisation at a point of a region with a basepoint keeps a diagram nice: the other regions
only move.

## Main results

* `FloerAnalysis.INV.isPolygonRegion_preimage_iff`: polygons in an open subspace.
* `FloerAnalysis.INV.isNiceDiagram_of_isStabilisationAt`: the nice stabilisation.
-/

open Set Function Metric Topology Filter Manifold3 HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.INV

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {g : Z → X} {A B R : Set X}

/-- A crossing chart of an open subspace is one of the space, with the same quarters. -/
theorem exists_crossingChart_push (hg : IsOpenEmbedding g) {p : Z}
    {c : OpenPartialHomeomorph (univ : Set Z) ℂ}
    (hc : IsCrossingChart univ (g ⁻¹' A) (g ⁻¹' B) p c) :
    ∃ c' : OpenPartialHomeomorph (univ : Set X) ℂ, IsCrossingChart univ A B (g p) c' ∧
      ∀ j, cornerSet c' j = g '' cornerSet c j := by
  have : Nonempty Z := ⟨p⟩
  refine ⟨(Homeomorph.Set.univ X).toOpenPartialHomeomorph.trans
    (hg.toOpenPartialHomeomorph.symm.trans
      ((Homeomorph.Set.univ Z).symm.toOpenPartialHomeomorph.trans c)),
    ⟨?_, ?_, fun z hz => hc.2.2 z hz⟩, fun j => ?_⟩
  · rw [← hc.1]
    ext z
    simp
  · rw [← hc.2.1]
    rfl
  · unfold cornerSet
    rw [image_image]
    rfl

/-- A crossing with a quarter in a set lies in its closure. -/
theorem mem_closure_of_cornerSet_subset {p : X} {c : OpenPartialHomeomorph (univ : Set X) ℂ}
    (hc : IsCrossingChart univ A B p c) {j : ZMod 4} (hd : cornerSet c j ⊆ R) : p ∈ closure R := by
  refine mem_closure_iff_nhds.2 fun N hN => ?_
  have h0 : (0 : ℂ) ∈ c.target := hc.1 ▸ mem_ball_self one_pos
  obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1
    ((continuous_subtype_val.continuousAt.comp (c.continuousAt_symm h0)).preimage_mem_nhds
      (show N ∈ 𝓝 ((c.symm 0 : (univ : Set X)) : X) by rwa [hc.2.1]))
  obtain ⟨z, hz, hzr⟩ := exists_mem_sector_inter_ball j hr
  exact ⟨_, hrN hzr, hd ⟨z, hz, rfl⟩⟩

/-- A component off two sets that lies in an open subspace is one there. -/
theorem preimage_component (hg : IsOpenEmbedding g) {x : Z}
    (hR : R = connectedComponentIn (univ \ (A ∪ B)) (g x)) (hx : g x ∈ R) (hsub : R ⊆ range g) :
    g ⁻¹' R = connectedComponentIn (univ \ (g ⁻¹' A ∪ g ⁻¹' B)) x := by
  have hmem : x ∈ univ \ (g ⁻¹' A ∪ g ⁻¹' B) := by
    have := connectedComponentIn_subset _ _ (hR ▸ hx)
    exact ⟨mem_univ _, this.2⟩
  refine subset_antisymm ?_ ?_
  · refine IsPreconnected.subset_connectedComponentIn ?_ hx fun y hy => ⟨mem_univ _, ?_⟩
    · exact (hR ▸ isPreconnected_connectedComponentIn : IsPreconnected R).preimage_of_isOpenMap
        hg.injective hg.isOpenMap hsub
    · exact (connectedComponentIn_subset _ _ (hR ▸ hy : g y ∈ _)).2
  · rw [← image_subset_iff, hR]
    refine (isPreconnected_connectedComponentIn.image g
      hg.continuous.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem g (mem_connectedComponentIn hmem)) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨mem_univ _, (connectedComponentIn_subset _ _ hy).2⟩

/-- **Polygons in an open subspace.**  A region whose closure lies in an open subspace is a
polygon with `n` corners exactly when it is one there. -/
theorem isPolygonRegion_preimage_iff (hg : IsOpenEmbedding g) {x : Z}
    (hR : R = connectedComponentIn (univ \ (A ∪ B)) (g x)) (hx : g x ∈ R)
    (hcl : closure R ⊆ range g) (hchart : ∀ p ∈ A ∩ B, ∃ c, IsCrossingChart univ A B p c) {n : ℕ} :
    IsPolygonRegion univ A B n R ↔ IsPolygonRegion univ (g ⁻¹' A) (g ⁻¹' B) n (g ⁻¹' R) := by
  classical
  have hsub : R ⊆ range g := subset_closure.trans hcl
  have hchartZ : ∀ q ∈ g ⁻¹' A ∩ g ⁻¹' B,
      ∃ c, IsCrossingChart univ (g ⁻¹' A) (g ⁻¹' B) q c := fun q hq => by
    obtain ⟨c, hc⟩ := hchart (g q) hq
    exact Surgery.exists_crossingChart_restrict hg hc
  choose cZ hcZ using fun q : (g ⁻¹' A ∩ g ⁻¹' B : Set Z) => hchartZ q q.2
  choose cP hcP hcorner using fun q => exists_crossingChart_push hg (hcZ q)
  choose c₀ hc₀ using fun p : (A ∩ B : Set X) => hchart p p.2
  let ι : (g ⁻¹' A ∩ g ⁻¹' B : Set Z) → (A ∩ B : Set X) := fun q => ⟨g q, q.2⟩
  have hι : Injective ι := fun a b h => Subtype.ext (hg.injective (congrArg Subtype.val h))
  let cX : (A ∩ B : Set X) → OpenPartialHomeomorph (univ : Set X) ℂ :=
    fun p => if h : ∃ q, ι q = p then cP h.choose else c₀ p
  have hcX : ∀ p : (A ∩ B : Set X), IsCrossingChart univ A B p (cX p) := fun p => by
    by_cases h : ∃ q, ι q = p
    · have := hcP h.choose
      simp only [cX, dif_pos h]
      rwa [show (g h.choose : X) = p from congrArg Subtype.val h.choose_spec] at this
    · simp only [cX, dif_neg h]
      exact hc₀ p
  have hcXι : ∀ q, cX (ι q) = cP q := fun q => by
    have h : ∃ q', ι q' = ι q := ⟨q, rfl⟩
    simp only [cX, dif_pos h, hι h.choose_spec]
  have hcount : {d : (A ∩ B : Set X) × ZMod 4 | cornerSet (cX d.1) d.2 ⊆ R} =
      Prod.map ι id '' {d : (g ⁻¹' A ∩ g ⁻¹' B : Set Z) × ZMod 4 |
        cornerSet (cZ d.1) d.2 ⊆ g ⁻¹' R} := by
    ext ⟨p, j⟩
    constructor
    · intro hd
      obtain ⟨q, hq⟩ := hcl (mem_closure_of_cornerSet_subset (hcX p) hd)
      have hq' : q ∈ g ⁻¹' A ∩ g ⁻¹' B := by
        refine ⟨?_, ?_⟩ <;> simp only [mem_preimage, hq]
        exacts [p.2.1, p.2.2]
      have hp' : ι ⟨q, hq'⟩ = p := Subtype.ext hq
      refine ⟨(⟨q, hq'⟩, j), ?_, Prod.ext hp' rfl⟩
      subst hp'
      simp only [mem_ofPred_eq, hcXι, hcorner] at hd
      exact image_subset_iff.1 hd
    · rintro ⟨⟨q, j'⟩, hd, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
      show cornerSet (cX (ι q)) j' ⊆ R
      rw [hcXι, hcorner]
      exact image_subset_iff.2 hd
  have hhom : Nonempty (R ≃ₜ ball (0 : ℂ) 1) ↔ Nonempty ((g ⁻¹' R) ≃ₜ ball (0 : ℂ) 1) := by
    let e : (g ⁻¹' R) ≃ₜ R := (hg.isEmbedding.homeomorphImage _).trans
      (Homeomorph.setCongr (image_preimage_eq_of_subset hsub))
    exact ⟨fun ⟨f⟩ => ⟨e.trans f⟩, fun ⟨f⟩ => ⟨e.symm.trans f⟩⟩
  have hcomp := preimage_component hg hR hx hsub
  have hxoff : g x ∈ univ \ (A ∪ B) := connectedComponentIn_subset _ _ (hR ▸ hx)
  rw [isPolygonRegion_iff_forall, isPolygonRegion_iff_forall, hhom]
  constructor
  · rintro ⟨-, hh, -, hn⟩
    refine ⟨⟨x, hxoff, hcomp⟩, hh, hchartZ, fun c hc => ?_⟩
    rw [encard_corner_eq ⟨x, hcomp⟩ hc hcZ, ← (hι.prodMap injective_id).encard_image, ← hcount]
    exact hn cX hcX
  · rintro ⟨-, hh, -, hn⟩
    refine ⟨⟨g x, hxoff, hR⟩, hh, hchart, fun c hc => ?_⟩
    rw [encard_corner_eq ⟨g x, hR⟩ hc hcX, hcount, (hι.prodMap injective_id).encard_image]
    exact hn cZ hcZ

variable {D D' : PointedDiagram}

/-- **A stabilisation in a region with a basepoint keeps a diagram nice.** -/
theorem isNiceDiagram_of_isStabilisationAt {p : D.Surface}
    (h : PointedDiagram.IsStabilisationAt D ∅ D' ∅ p) {m : Fin D.k}
    (hm : D.w m ∈ connectedComponentIn (univ \ (circleSet D.lower ∪ circleSet D.upper)) p)
    (hnice : IsNiceDiagram univ D.lower D.upper (range D.w)) :
    IsNiceDiagram univ D'.lower D'.upper (range D'.w) := by
  obtain ⟨a, b, c, f, hp, -, hsrc, htgt, -, -, -, hlow, hup, hw, -⟩ := h
  have key : ∀ (γ : Fin D.d → Circle → D.Surface) (γ' : Fin D'.d → Circle → D'.Surface)
      (a : Fin D'.d), Disjoint f.target (range (γ' a)) → (p ∉ circleSet γ) →
      range (range ∘ γ') = insert (range (γ' a)) (range fun i => range (f ∘ γ i)) →
      ∀ x ∈ f.source, f x ∈ circleSet γ' ↔ x ∈ circleSet γ := by
    intro γ γ' a hdis hpγ heq x hx
    have hset : circleSet γ' = range (γ' a) ∪ f '' circleSet γ := by
      rw [circleSet, circleSet, ← sUnion_range, show (fun i => range (γ' i)) = range ∘ γ' from rfl,
        heq, sUnion_insert, sUnion_range, image_iUnion]
      simp only [range_comp]
    rw [hset]
    refine ⟨?_, fun h => Or.inr (mem_image_of_mem f h)⟩
    rintro (h | ⟨y, hy, he⟩)
    · exact absurd h (Set.disjoint_left.1 hdis (f.map_source hx))
    · exact f.injOn (hsrc ▸ fun h => hpγ (h ▸ hy)) hx he ▸ hy
  simp only [mem_union, not_or] at hp
  have hA := key D.lower D'.lower a (Set.disjoint_left.2 fun x hx hxa => by
    rw [htgt] at hx; exact hx (Or.inl hxa)) hp.1.1.1 hlow
  have hB := key D.upper D'.upper b (Set.disjoint_left.2 fun x hx hxb => by
    rw [htgt] at hx; exact hx (Or.inr hxb)) hp.1.1.2 hup
  intro y hy hd
  have hyt : y ∈ f.target := by
    rw [htgt]
    exact fun h => hy.2 (h.imp (mem_iUnion_of_mem a) (mem_iUnion_of_mem b))
  obtain ⟨x, hxs, rfl⟩ : y ∈ f '' f.source := by rwa [f.image_source_eq_target]
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D.Surface :=
    HeegaardFloer.SmoothEmbedding.isManifold_real D.Surface
  set U : Set D.Surface := univ \ (circleSet D.lower ∪ circleSet D.upper) with hUdef
  have hxU : x ∈ U := ⟨mem_univ _, fun h => hy.2 (h.imp (hA x hxs).2 (hB x hxs).2)⟩
  have hUo : IsOpen U := isOpen_univ.sdiff ((isClosed_iUnion_of_finite fun i =>
    (D.isClosed_circles i).1).union (isClosed_iUnion_of_finite fun i => (D.isClosed_circles i).2))
  set R : Set D.Surface := connectedComponentIn U x with hRdef
  have himage : ∀ T ⊆ U, IsPreconnected T → x ∈ T → T ⊆ f.source →
      f '' T ⊆ connectedComponentIn (univ \ (circleSet D'.lower ∪ circleSet D'.upper)) (f x) := by
    intro T hTU hT hxT hTs
    refine (hT.image f (f.continuousOn.mono hTs)).subset_connectedComponentIn
      (mem_image_of_mem f hxT) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨mem_univ _, fun h => (hTU hz).2 (h.imp (hA z (hTs hz)).1 (hB z (hTs hz)).1)⟩
  have hpR : p ∉ R := fun hpR => by
    have hne : ∀ z, z ∈ f.source ↔ z ≠ p := fun z => by rw [hsrc]; rfl
    have hconn : IsPreconnected (R \ {p}) := Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ))
      (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) hUo.connectedComponentIn
      isPreconnected_connectedComponentIn (fun _ _ => BoundarylessManifold.isInteriorPoint)
      (finite_singleton p)
    have hsub := himage (R \ {p}) (sdiff_subset.trans (connectedComponentIn_subset _ _)) hconn
      ⟨mem_connectedComponentIn hxU, (hne x).1 hxs⟩ fun z hz => (hne z).2 hz.2
    have hwm : D.w m ∈ R \ {p} :=
      ⟨by rw [hRdef, connectedComponentIn_eq hpR]; exact hm,
        fun h => hp.1.2 (h ▸ mem_range_self m)⟩
    exact Set.disjoint_left.1 hd (hsub (mem_image_of_mem f hwm))
      (hw ▸ mem_image_of_mem f (mem_range_self m))
  have hcl : closure R ⊆ f.source := by
    rw [hsrc]
    intro z hz hzp
    rw [mem_singleton_iff] at hzp
    subst hzp
    have hpU : z ∈ U := ⟨mem_univ _, fun h => h.elim hp.1.1.1 hp.1.1.2⟩
    obtain ⟨v, hv, hvR⟩ := mem_closure_iff.1 hz _ (hUo.connectedComponentIn)
      (mem_connectedComponentIn hpU)
    exact hpR (by rw [hRdef, connectedComponentIn_eq hvR, ← connectedComponentIn_eq hv]
                  exact mem_connectedComponentIn hpU)
  have hRs : R ⊆ f.source := subset_closure.trans hcl
  have hmap : f '' R =
      connectedComponentIn (univ \ (circleSet D'.lower ∪ circleSet D'.upper)) (f x) := by
    refine subset_antisymm (himage R (connectedComponentIn_subset _ _)
      isPreconnected_connectedComponentIn (mem_connectedComponentIn hxU) hRs) fun z hz => ?_
    have hzt : ∀ z ∈ connectedComponentIn (univ \ (circleSet D'.lower ∪ circleSet D'.upper)) (f x),
        z ∈ f.target := fun z hz => by
      rw [htgt]
      exact fun h => (connectedComponentIn_subset _ _ hz).2
        (h.imp (mem_iUnion_of_mem a) (mem_iUnion_of_mem b))
    refine ⟨f.symm z, ?_, f.right_inv (hzt z hz)⟩
    refine (isPreconnected_connectedComponentIn.image f.symm
      (f.continuousOn_symm.mono hzt)).subset_connectedComponentIn
        (show x ∈ _ from ⟨f x, mem_connectedComponentIn hy, f.left_inv hxs⟩) ?_
        (mem_image_of_mem _ hz)
    rintro _ ⟨v, hv, rfl⟩
    have hvs := f.map_target (hzt v hv)
    refine ⟨mem_univ _, fun h => (connectedComponentIn_subset _ _ hv).2 ?_⟩
    rw [← f.right_inv (hzt v hv)]
    exact h.imp (hA _ hvs).2 (hB _ hvs).2
  have hdD : Disjoint R (range D.w) := Set.disjoint_left.2 fun z hz hzw =>
    Set.disjoint_left.1 hd (hmap ▸ mem_image_of_mem f hz) (hw ▸ mem_image_of_mem f hzw)
  rw [← hmap]
  set ι : f.source → D.Surface := Subtype.val
  set κ : f.source → D'.Surface := f ∘ Subtype.val
  have hι : IsOpenEmbedding ι := f.open_source.isOpenEmbedding_subtypeVal
  have hκ : IsOpenEmbedding κ := f.isOpenEmbedding_restrict
  have hκrange : range κ = f.target := by
    rw [range_comp, Subtype.range_coe, f.image_source_eq_target]
  have hclκ : closure (f '' R) ⊆ range κ := by
    rw [hκrange]
    refine (closure_minimal (image_mono subset_closure)
      (isClosed_closure.isCompact.image_of_continuousOn
        (f.continuousOn.mono hcl)).isClosed).trans ?_
    rintro _ ⟨v, hv, rfl⟩
    exact f.map_source (hcl hv)
  have hpre : κ ⁻¹' circleSet D'.lower = ι ⁻¹' circleSet D.lower ∧
      κ ⁻¹' circleSet D'.upper = ι ⁻¹' circleSet D.upper ∧ κ ⁻¹' (f '' R) = ι ⁻¹' R := by
    refine ⟨ext fun z => hA z z.2, ext fun z => hB z z.2, ext fun z => ⟨?_, fun h => ⟨z, h, rfl⟩⟩⟩
    rintro ⟨v, hv, he⟩
    show (z : D.Surface) ∈ R
    exact f.injOn (hRs hv) z.2 he ▸ hv
  have hD : ∀ n, IsPolygonRegion univ (circleSet D.lower) (circleSet D.upper) n R ↔
      IsPolygonRegion univ (circleSet D'.lower) (circleSet D'.upper) n (f '' R) := fun n => by
    rw [isPolygonRegion_preimage_iff hι (x := ⟨x, hxs⟩) (hRdef.trans rfl)
        (mem_connectedComponentIn hxU) (by rwa [Subtype.range_coe])
        (fun _ => D.exists_isCrossingChart),
      isPolygonRegion_preimage_iff hκ (x := ⟨x, hxs⟩) hmap
        (mem_image_of_mem f (mem_connectedComponentIn hxU)) hclκ
        (fun _ => D'.exists_isCrossingChart), hpre.1, hpre.2.1, hpre.2.2]
  exact (hnice x hxU hdD).imp (hD 2).1 (hD 4).1

end FloerAnalysis.INV

end
