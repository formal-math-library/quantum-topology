/-
An inner torus with a geometrically atoroidal side away from the boundary.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.Family
import Canon.Manifold3.TorusDecomposition.Proofs.FamilyPieces

/-!
# An innermost torus

When every inner torus of a toral manifold with connected boundary separates, a finite family of
tori with geometrically atoroidal pieces has a member with no other member on its side away from
the boundary. The piece of the family there is bounded by a parallel copy of that torus alone.

## Main results

* `SmithConjecture.exists_isGeomAtoroidal_side`
-/

open Set Function Topology NormalSurfaces NormalSurfaces.TorusUniqueness
open scoped Manifold ContDiff

noncomputable section

namespace SmithConjecture

/-- Under a collar of a connected set that separates a connected space, each component of the
complement holds the half on one side, so there are two, and the set is in the closure of both. -/
theorem exists_collared_sides {X Y : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    [LocallyConnectedSpace X] [TopologicalSpace Y] [ConnectedSpace Y] {T : Set X}
    {e : Y × ℝ → X} (he : IsOpenEmbedding e) (hT : range (fun y => e (y, 0)) = T)
    (hTc : IsClosed T) (hsep : ¬ IsPreconnected Tᶜ) {b : X} (hb : b ∉ T) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ IsPreconnected (Tᶜ \ connectedComponentIn Tᶜ b) ∧
      IsPreconnected (connectedComponentIn Tᶜ b ∪ T) ∧
      (∀ y t, 0 < σ * t → e (y, t) ∈ Tᶜ \ connectedComponentIn Tᶜ b) ∧
      ∀ y t, σ * t < 0 → e (y, t) ∈ connectedComponentIn Tᶜ b := by
  let H : ℝ → Set X := fun σ => e '' {p | 0 < σ * p.2}
  have hH : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → IsPreconnected (H σ) ∧ H σ ⊆ Tᶜ := fun σ hσ => by
    refine ⟨?_, ?_⟩
    · have h : {p : Y × ℝ | 0 < σ * p.2} = univ ×ˢ {t : ℝ | 0 < σ * t} := by ext; simp
      have hc : IsPreconnected {t : ℝ | 0 < σ * t} := by
        rcases hσ with rfl | rfl <;> simp only [one_mul, neg_mul, Left.neg_pos_iff]
        exacts [isPreconnected_Ioi, isPreconnected_Iio]
      simpa only [H, h] using (isPreconnected_univ.prod hc).image e he.continuous.continuousOn
    · rintro _ ⟨⟨y, t⟩, ht, rfl⟩ hyT
      rw [← hT] at hyT
      obtain ⟨y', hy'⟩ := hyT
      have h0 := congrArg Prod.snd (he.injective hy')
      simp only at h0
      simp [← h0] at ht
  -- every component holds a half
  have key : ∀ z ∈ Tᶜ, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ H σ ⊆ connectedComponentIn Tᶜ z := by
    intro z hz
    have hO : IsOpen (connectedComponentIn Tᶜ z) := hTc.isOpen_compl.connectedComponentIn
    obtain ⟨w, hw, hwT⟩ : ∃ w ∈ closure (connectedComponentIn Tᶜ z), w ∈ T := by
      by_contra! hno
      have hcl : closure (connectedComponentIn Tᶜ z) = connectedComponentIn Tᶜ z :=
        Subset.antisymm (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
          (subset_closure (mem_connectedComponentIn hz)) hno) subset_closure
      rcases isClopen_iff.1 ⟨closure_eq_iff_isClosed.1 hcl, hO⟩ with h | h
      · exact (h ▸ mem_connectedComponentIn hz : z ∈ (∅ : Set X))
      · refine hsep ?_
        rw [show T = ∅ from eq_empty_iff_forall_notMem.2 fun x hx =>
          connectedComponentIn_subset _ _ (h.symm ▸ mem_univ x : x ∈ connectedComponentIn Tᶜ z) hx,
          compl_empty]
        exact isPreconnected_univ
    have hne : ((range e) ∩ connectedComponentIn Tᶜ z).Nonempty :=
      mem_closure_iff.1 hw _ he.isOpen_range (by
        rw [← hT] at hwT
        obtain ⟨y, rfl⟩ := hwT
        exact mem_range_self _)
    obtain ⟨_, ⟨⟨y, t⟩, rfl⟩, hy⟩ := hne
    have ht : t ≠ 0 := fun h => connectedComponentIn_subset _ _ hy (by rw [← hT, h]; exact ⟨y, rfl⟩)
    obtain ⟨σ, hσ, hpos⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * t := by
      rcases lt_or_gt_of_ne ht with h | h
      · exact ⟨-1, .inr rfl, by linarith⟩
      · exact ⟨1, .inl rfl, by linarith⟩
    refine ⟨σ, hσ, ?_⟩
    rw [connectedComponentIn_eq hy]
    exact (hH σ hσ).1.subset_connectedComponentIn ⟨(y, t), hpos, rfl⟩ (hH σ hσ).2
  obtain ⟨z, hz, hzA⟩ : ∃ z ∈ Tᶜ, z ∉ connectedComponentIn Tᶜ b := by
    by_contra! h
    exact hsep (Subset.antisymm h (connectedComponentIn_subset _ _) ▸
      isPreconnected_connectedComponentIn)
  obtain ⟨τ, hτ, hτA⟩ := key b hb
  obtain ⟨σ, hσ, hσD⟩ := key z hz
  obtain ⟨y₀⟩ := (inferInstance : Nonempty Y)
  have hmem : ∀ ν : ℝ, ν = 1 ∨ ν = -1 → e (y₀, ν) ∈ H ν := fun ν hν =>
    ⟨(y₀, ν), by rcases hν with rfl | rfl <;> norm_num, rfl⟩
  have hdisj : ∀ x ∈ connectedComponentIn Tᶜ z, x ∉ connectedComponentIn Tᶜ b := fun x hx hx' =>
    hzA (by rw [connectedComponentIn_eq hx', ← connectedComponentIn_eq hx]
            exact mem_connectedComponentIn hz)
  have hne : σ ≠ τ := fun h => hdisj _ (hσD (hmem σ hσ)) (hτA (h ▸ hmem σ hσ))
  have hτσ : τ = -σ := by
    rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;> simp_all
  refine ⟨σ, hσ, ?_, ?_, fun y t ht => ⟨(hH σ hσ).2 ⟨(y, t), ht, rfl⟩,
    hdisj _ (hσD ⟨(y, t), ht, rfl⟩)⟩, fun y t ht => hτA ⟨(y, t), ?_, rfl⟩⟩
  rotate_left 2
  · show 0 < τ * t
    rw [hτσ]
    linarith
  · suffices h : Tᶜ \ connectedComponentIn Tᶜ b = connectedComponentIn Tᶜ z from
      h ▸ isPreconnected_connectedComponentIn
    refine Subset.antisymm (fun w hw => ?_) fun w hw =>
      ⟨connectedComponentIn_subset _ _ hw, hdisj w hw⟩
    obtain ⟨ν, hν, hνw⟩ := key w hw.1
    have : ν = σ ∨ ν = τ := by
      rw [hτσ]
      rcases hν with rfl | rfl <;> rcases hσ with rfl | rfl <;> norm_num
    rcases this with rfl | rfl
    · rw [connectedComponentIn_eq (hσD (hmem _ hν)), ← connectedComponentIn_eq (hνw (hmem _ hν))]
      exact mem_connectedComponentIn hw.1
    · refine absurd ?_ hw.2
      rw [connectedComponentIn_eq (hτA (hmem _ hν)), ← connectedComponentIn_eq (hνw (hmem _ hν))]
      exact mem_connectedComponentIn hw.1
  · refine isPreconnected_connectedComponentIn.subset_closure subset_union_left
      (union_subset subset_closure ?_)
    intro w hw
    rw [← hT] at hw
    obtain ⟨y, rfl⟩ := hw
    have hy0 : (y, (0 : ℝ)) ∈ closure {p : Y × ℝ | 0 < τ * p.2} :=
      mem_closure_iff_frequently.2 ?_
    · exact closure_mono hτA (image_closure_subset_closure_image he.continuous ⟨_, hy0, rfl⟩)
    have hlim : Filter.Tendsto (fun δ : ℝ => (y, τ * δ)) (𝓝[>] 0) (𝓝 (y, 0)) :=
      (((continuous_const.prodMk (continuous_const.mul continuous_id)) : Continuous fun δ : ℝ =>
        (y, τ * δ)).tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
    refine hlim.frequently (Filter.Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    rcases hτ with rfl | rfl <;> simpa using (show (0 : ℝ) < δ from hδ)

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M]

omit [SecondCountableTopology M] in
/-- A level of the collar of a member of a finite family of incompressible tori is an inner
torus. -/
theorem exists_collar_level {𝒯 : Set (Set M)} (hfin : 𝒯.Finite) (hd : 𝒯.PairwiseDisjoint id)
    (hinc : ∀ F ∈ 𝒯, Manifold3.IsIncompressibleTorus (𝓡∂ 3) F) {c : ↥(⋃₀ 𝒯) × ℝ → M}
    (hc : IsOpenEmbedding c) (h0 : ∀ x, c (x, 0) = x) (hint : range c ⊆ (𝓡∂ 3).interior M)
    {T : Set M} (hT : T ∈ 𝒯) :
    ∃ j : C(Circle × Circle, ↥(⋃₀ 𝒯)), range (fun k => (j k : M)) = T ∧
      IsOpenEmbedding (fun p : (Circle × Circle) × ℝ => c (j p.1, p.2)) ∧
      ∀ σ : ℝ, IsInnerTorus (range fun k => c (j k, σ)) := by
  obtain ⟨i, hie, hir, hii⟩ := exists_map_of_isIncompressibleTorus (hinc T hT)
  let j : C(Circle × Circle, ↥(⋃₀ 𝒯)) :=
    ⟨fun p => ⟨i p, T, hT, hir ▸ mem_range_self p⟩, i.continuous.subtype_mk _⟩
  have hje : IsEmbedding j := .of_comp j.continuous continuous_subtype_val (hie : IsEmbedding i)
  have hjo : IsOpenEmbedding j := ⟨hje, by
    convert TorusFamily.isOpen_preimage_of_mem hfin hd hinc hT using 1
    ext u
    rw [mem_preimage, ← hir]
    exact ⟨fun ⟨p, hp⟩ => ⟨p, congrArg Subtype.val hp⟩, fun ⟨p, hp⟩ => ⟨p, Subtype.ext hp⟩⟩⟩
  refine ⟨j, hir, hc.comp (hjo.prodMap IsOpenEmbedding.id), fun σ => ⟨⟨fun p => c (j p.1, σ + p.2),
    hc.comp (hjo.prodMap (Homeomorph.addLeft σ).isOpenEmbedding), ?_, by simp⟩, fun x => ?_⟩⟩
  · rw [TopManifold.other_manifoldInterior_eq_modelInterior]
    exact range_subset_iff.2 fun p => hint (mem_range_self _)
  · let g : C(Circle × Circle, M) :=
      ⟨fun k => c (j k, σ), hc.continuous.comp (j.continuous.prodMk continuous_const)⟩
    have hge : IsEmbedding g := hc.isEmbedding.comp ((isEmbedding_prodMkLeft σ).comp hje)
    have hg : ∀ p, Injective (FundamentalGroup.map g p) := fun p =>
      Canon.fundamentalGroup_map_injective_of_homotopic ⟨{
        toFun := fun q => c (j q.2, σ * q.1)
        continuous_toFun := hc.continuous.comp (by fun_prop)
        map_zero_left := fun q => by simp [h0, j]
        map_one_left := fun q => by simp [g] }⟩ (hii p)
    let f : Circle × Circle ≃ₜ range g := hge.toHomeomorph
    obtain ⟨p, rfl⟩ := f.surjective x
    intro u v huv
    obtain ⟨u, rfl⟩ := (FundamentalGroup.map_homeomorph_bijective f p).2 u
    obtain ⟨v, rfl⟩ := (FundamentalGroup.map_homeomorph_bijective f p).2 v
    refine congrArg _ (hg p ?_)
    have e := FundamentalGroup.map_comp_apply
      (⟨Subtype.val, continuous_subtype_val⟩ : C(range g, M))
      (f : C(_, _)) p
    exact (e u).trans (huv.trans (e v).symm)

variable [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [ConnectedSpace M]

/-- **An innermost torus.** Let `M` be compact, orientable, irreducible, bounded by one torus, such
that every inner torus separates. Unless `M` is geometrically atoroidal, some inner torus is the
frontier, and the boundary, of a geometrically atoroidal toral piece away from the boundary. -/
theorem exists_isGeomAtoroidal_side
    (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : Manifold3.IsIrreducible M)
    (htorus : Nonempty (Canon.manifoldBoundary 3 M ≃ₜ Canon.Torus))
    (hsep : ∀ F : Set M, IsInnerTorus F → ¬ IsPreconnected Fᶜ) :
    IsGeomAtoroidal M ∨ ∃ F C : Set M, IsInnerTorus F ∧ IsClosed C ∧ IsConnected C ∧
      frontier C = F ∧ Disjoint C (Canon.manifoldBoundary 3 M) ∧
      Canon.manifoldBoundary 3 C = Subtype.val ⁻¹' F ∧ IsToralPiece C ∧ IsGeomAtoroidal C := by
  obtain ⟨Φ⟩ := htorus
  have hb' : IsConnected ((𝓡∂ 3).boundary M) := by
    rw [← Canon.manifoldBoundary_eq_boundary]
    exact isConnected_iff_connectedSpace.2 (Φ.symm.surjective.connectedSpace Φ.symm.continuous)
  have hbd : ∀ x ∈ (𝓡∂ 3).boundary M,
      Nonempty (↥(connectedComponentIn ((𝓡∂ 3).boundary M) x) ≃ₜ Circle × Circle) := fun x hx => by
    rw [hb'.isPreconnected.connectedComponentIn hx]
    exact ⟨(Homeomorph.setCongr Canon.manifoldBoundary_eq_boundary.symm).trans Φ⟩
  obtain ⟨𝒯, c, hfin, hd, hinc, hc, h0, hint, hgeo⟩ :=
    exists_family_isGeomAtoroidal hM hirr hbd
  obtain ⟨b, hb⟩ := hb'.nonempty
  rcases 𝒯.eq_empty_or_nonempty with rfl | hne
  · left
    have hu : cutSet c = univ := eq_univ_of_forall fun y => by
      rintro ⟨p, -, -⟩
      obtain ⟨_, hS, -⟩ := p.1.2
      exact hS
    refine (hgeo b (hu ▸ mem_univ b)).of_homeomorph ?_
    refine (Homeomorph.setCongr ?_).trans (Homeomorph.Set.univ M)
    rw [hu, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
  right
  have hS : IsCompact (⋃₀ 𝒯) := hfin.isCompact_sUnion fun T hT => TorusFamily.isCompact (hinc T hT)
  have := (Canon.isTopologicalManifoldWithBoundary_of_chartedSpace (n := 3)
    (M := M)).locallyPathConnectedSpace
  choose j hjr hje hjinner using fun T hT => exists_collar_level hfin hd hinc hc h0 hint
    (T := T) hT
  have hjT : ∀ T (hT : T ∈ 𝒯), range (fun k => c (j T hT k, 0)) = T := fun T hT => by
    simp_rw [h0]
    exact hjr T hT
  have hcb : ∀ q, c q ∉ (𝓡∂ 3).boundary M := notMem_boundary_band hint
  have hbT : ∀ T ∈ 𝒯, Disjoint ((𝓡∂ 3).boundary M) T := fun T hT =>
    disjoint_left.2 fun y hy hyT => hcb (⟨y, T, hT, hyT⟩, 0) (by rwa [h0])
  have hsides := fun T (hT : T ∈ 𝒯) => exists_collared_sides (hje T hT) (hjT T hT)
    (TorusFamily.isCompact (hinc T hT)).isClosed (hsep T (hjT T hT ▸ hjinner T hT 0))
    (disjoint_left.1 (hbT T hT) hb)
  let D : Set M → Set M := fun T => Tᶜ \ connectedComponentIn Tᶜ b
  obtain ⟨T, hT, hmin⟩ := hfin.exists_minimalFor D 𝒯 hne
  obtain ⟨σ, hσ, -, hApre, hhalf, hhalf'⟩ := hsides T hT
  -- the other members and their bands lie on the side of the boundary
  have hother : ∀ (u : ↥(⋃₀ 𝒯)) (t : ℝ), (u : M) ∉ T → c (u, t) ∉ D T := by
    rintro ⟨u, U, hU, huU⟩ t huT hct
    have hne' : U ≠ T := fun h => huT (h ▸ huU)
    let B : Set M := range fun p : (Circle × Circle) × ℝ => c (j U hU p.1, p.2)
    have hBp : IsPreconnected B := isPreconnected_range (hje U hU).continuous
    have hBT : B ⊆ Tᶜ := by
      rintro _ ⟨⟨k, t⟩, rfl⟩ hmem
      have h := hc.injective (h0 ⟨_, T, hT, hmem⟩)
      have e : c (j U hU k, t) = (j U hU k : M) :=
        congrArg (fun p : ↥(⋃₀ 𝒯) × ℝ => (p.1 : M)) h
      simp only [e] at hmem
      exact disjoint_left.1 (hd hU hT hne') ((hjr U hU).subset ⟨k, rfl⟩) hmem
    obtain ⟨k, hk⟩ : u ∈ range (fun k => (j U hU k : M)) := (hjr U hU).symm ▸ huU
    have hutB : c (⟨u, U, hU, huU⟩, t) ∈ B := ⟨(k, t), by simp only [← hk]⟩
    have hBD : B ⊆ D T := fun y hy => ⟨hBT hy, fun hyA => hct.2 (by
      rw [connectedComponentIn_eq hyA]
      exact hBp.subset_connectedComponentIn hy hBT hutB)⟩
    have hUD : U ⊆ D T := fun y hy => hBD (by
      rw [← hjT U hU] at hy
      obtain ⟨k, rfl⟩ := hy
      exact ⟨(k, 0), rfl⟩)
    have hsub : connectedComponentIn Tᶜ b ∪ T ⊆ connectedComponentIn Uᶜ b :=
      hApre.subset_connectedComponentIn
        (.inl (mem_connectedComponentIn (disjoint_left.1 (hbT T hT) hb))) fun y hy hyU => by
          rcases hy with hy | hy
          · exact (hUD hyU).2 hy
          · exact (hUD hyU).1 hy
    have hle : D U ⊆ D T := fun y hy =>
      ⟨fun h => hy.2 (hsub (.inr h)), fun h => hy.2 (hsub (.inl h))⟩
    exact (hmin hU hle (hUD huU)).1 huU
  -- the end of the band on that side and its piece
  let z : M := c (j T hT 1, σ)
  have hzE : z ∈ cutSet c := by
    rintro ⟨p, hp, hpz⟩
    obtain rfl := hc.injective hpz
    rcases hσ with rfl | rfl <;> simp at hp
  set C := connectedComponentIn (cutSet c) z with hCdef
  have hC : ∀ y ∈ C, y ∈ D T := fun y hy => by
    have hsub : C ⊆ Tᶜ := fun w hw hwT => connectedComponentIn_subset _ _ hw
      ⟨(⟨w, T, hT, hwT⟩, 0), by norm_num, h0 _⟩
    refine ⟨hsub hy, fun hyA => (hhalf 1 σ (by rcases hσ with rfl | rfl <;> norm_num)).2 ?_⟩
    rw [connectedComponentIn_eq hyA]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hy hsub
      (mem_connectedComponentIn hzE)
  have hend : ∀ (u : ↥(⋃₀ 𝒯)) (t : ℝ), t = 1 ∨ t = -1 → c (u, t) ∈ C → (u : M) ∈ T ∧ t = σ := by
    intro u t ht hy
    have huT : (u : M) ∈ T := by_contra fun h => hother u t h (hC _ hy)
    refine ⟨huT, by_contra fun hne => ?_⟩
    obtain ⟨k, hk⟩ : (u : M) ∈ range (fun k => (j T hT k : M)) := (hjr T hT).symm ▸ huT
    obtain rfl : j T hT k = u := Subtype.ext hk
    refine (hC _ hy).2 (hhalf' k t ?_)
    rcases ht with rfl | rfl <;> rcases hσ with rfl | rfl <;> norm_num at hne <;> norm_num
  set F : Set M := range fun k => c (j T hT k, σ)
  have hFE : F ⊆ c '' {p | p.2 = 1 ∨ p.2 = -1} :=
    range_subset_iff.2 fun k => ⟨(j T hT k, σ), hσ, rfl⟩
  have hFC : F ⊆ C := by
    have hFp : IsPreconnected F :=
      isPreconnected_range ((hje T hT).continuous.comp (continuous_id.prodMk continuous_const))
    refine hFp.subset_connectedComponentIn
      ⟨1, rfl⟩ ?_
    rintro _ ⟨k, rfl⟩ ⟨p, hp, hpz⟩
    obtain rfl := hc.injective hpz
    rcases hσ with rfl | rfl <;> simp at hp
  have hCF : ∀ y ∈ C, y ∈ c '' {p | p.2 = 1 ∨ p.2 = -1} → y ∈ F := by
    rintro _ hy ⟨⟨u, t⟩, ht, rfl⟩
    obtain ⟨huT, rfl⟩ := hend u t ht hy
    obtain ⟨k, hk⟩ : (u : M) ∈ range (fun k => (j T hT k : M)) := (hjr T hT).symm ▸ huT
    exact ⟨k, congrArg (fun a => c (a, t)) (Subtype.ext hk)⟩
  have hCb : Disjoint C ((𝓡∂ 3).boundary M) := disjoint_left.2 fun y hy hyb => (hC y hy).2
    (hb'.isPreconnected.subset_connectedComponentIn hb
      (fun w hw => disjoint_left.1 (hbT T hT) hw) hyb)
  have hCclosed : IsClosed C := isClosed_piece hc hzE
  refine ⟨F, C, hjinner T hT σ, hCclosed, isConnected_connectedComponentIn_iff.2 hzE, ?_,
    by rwa [Canon.manifoldBoundary_eq_boundary], ?_,
    isToralPiece_piece hfin hd hinc hc h0 hint hM hirr hbd hne hzE, hgeo z hzE⟩
  · refine Subset.antisymm (fun y hy => ?_) fun y hy => ?_
    · have hyC : y ∈ C := hCclosed.frontier_subset hy
      refine hCF y hyC (by_contra fun hye => hy.2 ?_)
      exact mem_interior_iff_mem_nhds.2 (mem_nhds_piece hS hc hzE hyC hye)
    · refine ⟨subset_closure (hFC hy), fun hint' => ?_⟩
      obtain ⟨k, rfl⟩ := hy
      have hlim : Filter.Tendsto (fun δ : ℝ => c (j T hT k, σ * (1 - δ))) (𝓝[>] 0)
          (𝓝 (c (j T hT k, σ))) :=
        ((hc.continuous.comp
          (by fun_prop : Continuous fun δ : ℝ => (j T hT k, σ * (1 - δ)))).tendsto' 0
          _ (by simp)).mono_left nhdsWithin_le_nhds
      obtain ⟨δ, hδC, hδ⟩ := ((hlim.eventually (mem_interior_iff_mem_nhds.1 hint')).and
        (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))).exists
      refine connectedComponentIn_subset _ _ hδC ⟨(j T hT k, σ * (1 - δ)), ?_, rfl⟩
      rcases hσ with rfl | rfl <;> constructor <;> simp only <;> nlinarith [hδ.1, hδ.2]
  · rw [manifoldBoundary_piece hS hc hzE]
    ext ⟨y, hy⟩
    exact ⟨fun h => h.elim (hCF y hy) fun h => absurd h (disjoint_left.1 hCb hy),
      fun h => .inl (hFE h)⟩

end SmithConjecture

end
