/-
Polyhedra with matched skeletons and discs as cores are matched.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SingularBlocks
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The map of polyhedra from their skeletons

The space of a triangulated simple polyhedron is the neighbourhood of the singular set made of
the blocks together with the cores of the regions, which meet the neighbourhood in their rims and
each other nowhere.  When the cores are discs, the rims are circles, so a bijection of the
neighbourhoods carries rims onto rims and extends over the cores.

## Main results

* `Canon.GluingSpines.exists_skeletonMap`: matched skeletons give a piecewise affine bijection.
-/

noncomputable section

open Set Geometry Topology
open Canon.Ends

namespace Canon.GluingSpines

/-- A connected set covered by finitely many disjoint closed sets lies in one of them. -/
theorem exists_subset_of_preconnected {X ι : Type*} [TopologicalSpace X] [Finite ι] {S : Set X}
    {T : ι → Set X} (hS : IsPreconnected S) (hT : ∀ i, IsClosed (T i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (T i) (T j)) (hne : S.Nonempty) (hcov : S ⊆ ⋃ i, T i) :
    ∃ i, S ⊆ T i := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hx)
  refine ⟨i, fun y hy ↦ by_contra fun hyi ↦ ?_⟩
  set V := ⋃ j ∈ {j | j ≠ i}, T j
  have hV : IsClosed V := (toFinite _).isClosed_biUnion fun j _ ↦ hT j
  have hsub : S ⊆ T i ∪ V := fun z hz ↦ by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov hz)
    by_cases hji : j = i
    · exact .inl (hji ▸ hj)
    · exact .inr (mem_biUnion (show j ∈ {j | j ≠ i} from hji) hj)
  have hempty : S ∩ (T i ∩ V) = ∅ := by
    refine eq_empty_of_forall_notMem fun z ⟨_, hzi, hzV⟩ ↦ ?_
    obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 hzV
    exact Set.disjoint_left.1 (hdisj j i hj) hzj hzi
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hS _ _ (hT i) hV hsub hempty with h | h
  · exact hyi (h hy)
  · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 (h hx)
    exact Set.disjoint_left.1 (hdisj j i hj) hxj hi

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {L : SimplicialComplex ℝ E} {c : Finset E → E} {A : Set E} {x : E}

/-- The neighbourhood of the subcomplex made of the blocks and outer parts. -/
def blockSpace (L : SimplicialComplex ℝ E) (c : Finset E → E) (A : Set E) : Set E :=
  ⋃ i : BlockIndex L A, chainSet L c i.1

/-- The classes of faces outside the subcomplex. -/
abbrev RegionIndex (L : SimplicialComplex ℝ E) (A : Set E) : Type _ :=
  {R : Set (Finset E) // ∃ σ, IsOuterAt L A ∅ σ ∧ R = outerClass L A ∅ σ}

omit [DecidableEq E] in
/-- Faces of a region are outside the subcomplex. -/
theorem isOuterAt_of_mem_region (i : RegionIndex L A) {σ : Finset E} (h : σ ∈ i.1) :
    IsOuterAt L A ∅ σ := by
  obtain ⟨ρ, hρ, hi⟩ := i.2
  exact isOuterAt_of_mem hρ (hi ▸ h)

omit [DecidableEq E] in
/-- There are finitely many regions. -/
theorem finite_regionIndex (hL : L.faces.Finite) : Finite (RegionIndex L A) :=
  (hL.finite_subsets.subset fun R hR _ hσ ↦
    (isOuterAt_of_mem_region ⟨R, hR⟩ hσ).1).to_subtype

omit [DecidableEq E] in
/-- Members of blocks and outer parts have a vertex in the subcomplex. -/
theorem exists_mem_of_mem_index (i : BlockIndex L A) {σ : Finset E} (h : σ ∈ i.1) :
    ∃ v ∈ σ, v ∈ A := by
  obtain ⟨s, hs, hsA, hi⟩ | ⟨s, ρ, hs, hsA, hρ, hi⟩ := i.2
  · obtain ⟨v, hv⟩ := L.nonempty_of_mem_faces hs
    exact ⟨v, (hi ▸ h : σ ∈ blockFaces L s).2 hv, hsA hv⟩
  · obtain ⟨v, hv⟩ := L.nonempty_of_mem_faces hs
    exact ⟨v, (isOuterAt_of_mem hρ (hi ▸ h)).2.1 hv, hsA hv⟩

/-- The cores of different regions are disjoint. -/
theorem region_eq_of_mem (hc : IsCentreMap L c) {i j : RegionIndex L A}
    (hi : x ∈ chainSet L c i.1) (hj : x ∈ chainSet L c j.1) : i = j := by
  obtain ⟨C, hC, hne, hx⟩ := exists_chain_openFace hc (chainSet_subset_space hc hi)
  obtain ⟨σ, hσ⟩ := hne
  have h1 := (mem_chainSet_iff hc hC ⟨σ, hσ⟩ hx).1 hi hσ
  have h2 := (mem_chainSet_iff hc hC ⟨σ, hσ⟩ hx).1 hj hσ
  obtain ⟨a, -, ha⟩ := i.2
  obtain ⟨b, -, hb⟩ := j.2
  rw [ha] at h1
  rw [hb] at h2
  exact Subtype.ext (by rw [ha, hb, ← outerClass_eq h1, ← outerClass_eq h2])

/-- A rim is covered by the outer parts. -/
theorem rim_subset_outer (i : RegionIndex L A) :
    regionRim L c A i.1 ⊆ ⋃ j ∈ {j : BlockIndex L A | IsOuter L A j.1}, chainSet L c j.1 := by
  classical
  intro x hx
  obtain ⟨C, ⟨hC, hCR⟩, hxC⟩ := mem_iUnion₂.1 hx
  obtain ⟨m, hm, hmin⟩ := C.exists_min_image Finset.card
    (Finset.nonempty_iff_ne_empty.2 fun h ↦ by simp [h] at hxC)
  have hle : ∀ σ ∈ C, m ⊆ σ := fun σ hσ ↦ (hC.2 m hm σ hσ).elim id fun h ↦
    (Finset.eq_of_subset_of_card_le h (hmin σ hσ)).ge
  obtain ⟨hmR, v, hv, hvA⟩ := hCR hm
  have hout := isOuterAt_of_mem_region i hmR
  set s := m.filter (· ∈ A)
  have hs : s ∈ L.faces := L.down_closed hout.1 (Finset.filter_subset _ _)
    ⟨v, Finset.mem_filter.2 ⟨hv, hvA⟩⟩
  have hsA : ↑s ⊆ A := fun w hw ↦ (Finset.mem_filter.1 hw).2
  have hms : IsOuterAt L A s m := ⟨hout.1, Finset.filter_subset _ _, hout.2.2⟩
  refine mem_iUnion₂.2 ⟨⟨outerClass L A s m, .inr ⟨s, m, hs, hsA, hms, rfl⟩⟩,
    ⟨s, m, hs, hsA, hms, rfl⟩, mem_iUnion₂.2 ⟨C, ⟨hC, fun σ hσ ↦ ?_⟩, hxC⟩⟩
  exact .single ⟨hms, ⟨hC.1 σ hσ, hms.2.1.trans (hle σ hσ),
    (isOuterAt_of_mem_region i (hCR hσ).1).2.2⟩, .inl (hle σ hσ)⟩

/-- The outer parts lie in the rims. -/
theorem outer_subset_rims {j : BlockIndex L A} (hj : IsOuter L A j.1) :
    chainSet L c j.1 ⊆ ⋃ i : RegionIndex L A, regionRim L c A i.1 := by
  intro x hx
  obtain ⟨C, ⟨hC, hCj⟩, hxC⟩ := mem_iUnion₂.1 hx
  obtain ⟨s, σ, hs, hsA, hσ, hj'⟩ := hj
  refine mem_iUnion.2 ⟨⟨outerClass L A ∅ σ, σ, hσ.mono (Finset.empty_subset _), rfl⟩,
    mem_iUnion₂.2 ⟨C, ⟨hC, fun τ hτ ↦ ⟨?_, exists_mem_of_mem_index j (hCj hτ)⟩⟩, hxC⟩⟩
  exact outerClass_subset (Finset.empty_subset s) (hj' ▸ hCj hτ : τ ∈ outerClass L A s σ)

/-- A core meets the neighbourhood in its rim. -/
theorem mem_rim_of_mem_blockSpace (hc : IsCentreMap L c) (i : RegionIndex L A)
    (hi : x ∈ chainSet L c i.1) (hN : x ∈ blockSpace L c A) : x ∈ regionRim L c A i.1 := by
  obtain ⟨C, hC, hne, hx⟩ := exists_chain_openFace hc (chainSet_subset_space hc hi)
  obtain ⟨j, hj⟩ := mem_iUnion.1 hN
  exact (mem_chainSet_iff hc hC hne hx).2 fun σ hσ ↦ ⟨(mem_chainSet_iff hc hC hne hx).1 hi hσ,
    exists_mem_of_mem_index j ((mem_chainSet_iff hc hC hne hx).1 hj hσ)⟩

/-- The space is the neighbourhood with the cores. -/
theorem space_eq_blockSpace_union (hc : IsCentreMap L c) :
    L.space = blockSpace L c A ∪ ⋃ i : RegionIndex L A, chainSet L c i.1 := by
  classical
  refine Subset.antisymm (fun x hx ↦ ?_) (union_subset
    (iUnion_subset fun j ↦ chainSet_subset_space hc)
    (iUnion_subset fun i ↦ chainSet_subset_space hc))
  obtain ⟨C, hC, hne, hxC⟩ := exists_chain_openFace hc hx
  obtain ⟨m, hm, hmin⟩ := C.exists_min_image Finset.card hne
  have hle : ∀ σ ∈ C, m ⊆ σ := fun σ hσ ↦ (hC.2 m hm σ hσ).elim id fun h ↦
    (Finset.eq_of_subset_of_card_le h (hmin σ hσ)).ge
  by_cases hmA : ↑m ⊆ A
  · exact .inl (mem_iUnion.2 ⟨⟨blockFaces L m, .inl ⟨m, hC.1 m hm, hmA, rfl⟩⟩,
      (mem_chainSet_iff hc hC hne hxC).2 fun σ hσ ↦ ⟨hC.1 σ hσ, hle σ hσ⟩⟩)
  · have hout : IsOuterAt L A ∅ m := ⟨hC.1 m hm, Finset.empty_subset _, hmA⟩
    refine .inr (mem_iUnion.2 ⟨⟨_, m, hout, rfl⟩, (mem_chainSet_iff hc hC hne hxC).2 fun σ hσ ↦
      .single ⟨hout, ⟨hC.1 σ hσ, Finset.empty_subset _, fun h ↦ hmA ?_⟩, .inl (hle σ hσ)⟩⟩)
    exact (Finset.coe_subset.2 (hle σ hσ)).trans h

omit [DecidableEq E] in
/-- A disc as core has a connected rim and a point off it. -/
theorem rim_facts {B R : Set E} (h : IsPLCell 1 B R) :
    IsPreconnected R ∧ R.Nonempty ∧ (B \ R).Nonempty := by
  obtain ⟨j, hj, rfl⟩ := h
  have hS : IsConnected (plSphere 1) := by
    rw [plSphere_eq_sphere]
    exact isConnected_sphere (by simp) _ zero_le_one
  refine ⟨hS.isPreconnected.image j
    (hj.isPiecewiseAffineOn.1.mono (plSphere_subset_plBall 1)), hS.nonempty.image j, j 0,
    hj.bijOn.mapsTo (zero_mem_plBall_sdiff 1).1, fun ⟨w, hw, he⟩ ↦ ?_⟩
  exact (zero_mem_plBall_sdiff 1).2
    (hj.bijOn.injOn (plSphere_subset_plBall 1 hw) (zero_mem_plBall_sdiff 1).1 he ▸ hw)

variable [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [DecidableEq F] [FiniteDimensional ℝ F] {L' : SimplicialComplex ℝ F} {c' : Finset F → F}
  {η : E → F} {ω : Finset E → Finset F}

/-- **Matched skeletons give a map of polyhedra.** Triangulated simple polyhedra with full
singular sets, discs as cores of regions and matched skeletons have spaces matched by a piecewise
affine bijection which carries one singular set to the other, a singular vertex to its partner and
the centre of a wing to that of its partner. -/
theorem exists_skeletonMap (hL : IsSpineComplex L) (hL' : IsSpineComplex L')
    (hfull : IsFullSingular hL.finite) (hfull' : IsFullSingular hL'.finite)
    (hc : IsCentreMap L c) (hc' : IsCentreMap L' c')
    (h : IsSkeletonMatching hL.finite hL'.finite η ω)
    (hdisc : ∀ σ, IsOuterAt L (singularSet hL.finite) ∅ σ →
      IsPLCell 1 (chainSet L c (outerClass L (singularSet hL.finite) ∅ σ))
        (regionRim L c (singularSet hL.finite) (outerClass L (singularSet hL.finite) ∅ σ)))
    (hdisc' : ∀ σ, IsOuterAt L' (singularSet hL'.finite) ∅ σ →
      IsPLCell 1 (chainSet L' c' (outerClass L' (singularSet hL'.finite) ∅ σ))
        (regionRim L' c' (singularSet hL'.finite) (outerClass L' (singularSet hL'.finite) ∅ σ))) :
    ∃ φ, IsPiecewiseAffineBijOn φ L.space L'.space ∧
      φ '' singularSet hL.finite = singularSet hL'.finite ∧
      (∀ q ∈ singularVertices hL.finite, φ q = η q) ∧
      ∀ t ∈ wings hL.finite, φ (c t) = c' (ω t) := by
  classical
  set A := singularSet hL.finite
  set A' := singularSet hL'.finite
  obtain ⟨g, hg, hgA, hgU, hgη, hgω⟩ := exists_singularBijection hL hL' hfull hfull' hc hc' h
  set N := blockSpace L c A
  set N' := blockSpace L' c' A'
  change IsPiecewiseAffineBijOn g N N' at hg
  have hfin := finite_regionIndex (A := A) hL.finite
  have hfin' := finite_regionIndex (A := A') hL'.finite
  have := finite_blockIndex (A := A) hL.finite
  have hcell : ∀ i : RegionIndex L A, IsPLCell 1 (chainSet L c i.1) (regionRim L c A i.1) := by
    rintro ⟨_, σ, hσ, rfl⟩
    exact hdisc σ hσ
  have hcell' : ∀ i : RegionIndex L' A',
      IsPLCell 1 (chainSet L' c' i.1) (regionRim L' c' A' i.1) := by
    rintro ⟨_, σ, hσ, rfl⟩
    exact hdisc' σ hσ
  set rim : RegionIndex L A → Set E := fun i ↦ regionRim L c A i.1
  set rim' : RegionIndex L' A' → Set F := fun i ↦ regionRim L' c' A' i.1
  have hrimN : ∀ i, rim i ⊆ N := fun i ↦ (rim_subset_outer i).trans
    (iUnion₂_subset fun j _ ↦ subset_iUnion (fun j : BlockIndex L A ↦ chainSet L c j.1) j)
  have hrim_eq : ∀ {i j x}, x ∈ rim i → x ∈ rim j → i = j := fun {i j x} hi hj ↦
    region_eq_of_mem hc ((hcell i).subset hi) ((hcell j).subset hj)
  have hrim_eq' : ∀ {i j x}, x ∈ rim' i → x ∈ rim' j → i = j := fun {i j x} hi hj ↦
    region_eq_of_mem hc' ((hcell' i).subset hi) ((hcell' j).subset hj)
  -- rims go onto rims
  have hU : g '' ⋃ i, rim i = ⋃ i, rim' i := by
    have h1 : ⋃ i, rim i = ⋃ j ∈ {j : BlockIndex L A | IsOuter L A j.1}, chainSet L c j.1 :=
      Subset.antisymm (iUnion_subset rim_subset_outer) (iUnion₂_subset fun j hj ↦
        outer_subset_rims hj)
    have h2 : ⋃ i, rim' i = ⋃ j ∈ {j : BlockIndex L' A' | IsOuter L' A' j.1}, chainSet L' c' j.1 :=
      Subset.antisymm (iUnion_subset rim_subset_outer) (iUnion₂_subset fun j hj ↦
        outer_subset_rims hj)
    rw [h1, h2, hgU]
  have hcont : ∀ i, IsPreconnected (g '' rim i) := fun i ↦
    (rim_facts (hcell i)).1.image g (hg.isPiecewiseAffineOn.1.mono (hrimN i))
  have hinto : ∀ i, ∃ k, g '' rim i ⊆ rim' k := fun i ↦
    exists_subset_of_preconnected (hcont i) (fun k ↦ (hcell' k).isCompact_boundary.isClosed)
      (fun a b hab ↦ Set.disjoint_left.2 fun x ha hb ↦ hab (hrim_eq' ha hb))
      ((rim_facts (hcell i)).2.1.image g)
      ((image_mono (subset_iUnion rim i)).trans hU.subset)
  choose ρ hρ using hinto
  have honto : ∀ k, ∃ i, rim' k ⊆ g '' rim i := fun k ↦
    exists_subset_of_preconnected (T := fun i ↦ g '' rim i) (rim_facts (hcell' k)).1
      (fun i ↦ ((hcell i).isCompact_boundary.image_of_continuousOn
        (hg.isPiecewiseAffineOn.1.mono (hrimN i))).isClosed)
      (fun a b hab ↦ Set.disjoint_left.2 fun x ⟨y, hy, hyx⟩ ⟨z, hz, hzx⟩ ↦ hab (hrim_eq hy
        (hg.bijOn.injOn (hrimN a hy) (hrimN b hz) (hyx.trans hzx.symm) ▸ hz)))
      (rim_facts (hcell' k)).2.1
      (by rw [← image_iUnion, hU]; exact subset_iUnion rim' k)
  have hρeq : ∀ i, g '' rim i = rim' (ρ i) := fun i ↦ by
    refine (hρ i).antisymm ?_
    obtain ⟨j, hj⟩ := honto (ρ i)
    obtain ⟨x, hx⟩ := (rim_facts (hcell i)).2.1
    obtain ⟨y, hy, hyx⟩ := hj (hρ i (mem_image_of_mem g hx))
    have hji : j = i := hrim_eq hy (hg.bijOn.injOn (hrimN j hy) (hrimN i hx) hyx ▸ hx)
    rwa [hji] at hj
  have hρinj : Function.Injective ρ := fun i j hij ↦ by
    obtain ⟨x, hx⟩ := (rim_facts (hcell i)).2.1
    obtain ⟨y, hy, hyx⟩ := ((hρeq i).trans ((congrArg rim' hij).trans (hρeq j).symm)).subset
      (mem_image_of_mem g hx)
    exact (hrim_eq hy (hg.bijOn.injOn (hrimN j hy) (hrimN i hx) hyx ▸ hx)).symm
  have hρsurj : Function.Surjective ρ := fun k ↦ by
    obtain ⟨i, hi⟩ := honto k
    obtain ⟨x, hx⟩ := (rim_facts (hcell' k)).2.1
    exact ⟨i, hrim_eq' ((hρeq i).subset (hi hx)) hx⟩
  -- extend over each core
  have hext : ∀ i, ∃ f, IsPiecewiseAffineBijOn f (chainSet L c i.1) (chainSet L' c' (ρ i).1) ∧
      EqOn f g (rim i) := fun i ↦ by
    obtain ⟨x₀, hx₀, hx₀'⟩ := (rim_facts (hcell i)).2.2
    obtain ⟨y₀, hy₀, hy₀'⟩ := (rim_facts (hcell' (ρ i))).2.2
    obtain ⟨f, hf, hfg, -⟩ := (hcell i).exists_extend (hcell' (ρ i)) (φ := g)
      ⟨hg.isPiecewiseAffineOn.mono (hrimN i), by
        show BijOn g (rim i) (rim' (ρ i))
        rw [← hρeq i]
        exact (hg.bijOn.injOn.mono (hrimN i)).bijOn_image⟩ hx₀ hx₀' hy₀ hy₀'
    exact ⟨f, hf, hfg⟩
  choose f hf hfg using hext
  let φ : E → F := fun x ↦ if x ∈ N then g x else
    if hx : ∃ i : RegionIndex L A, x ∈ chainSet L c i.1 then f hx.choose x else 0
  have hφN : EqOn φ g N := fun x hx ↦ if_pos hx
  have hφi : ∀ i, EqOn φ (f i) (chainSet L c i.1) := fun i x hx ↦ by
    by_cases hxN : x ∈ N
    · rw [hφN hxN]
      exact (hfg i (mem_rim_of_mem_blockSpace hc i hx hxN)).symm
    · have hex : ∃ j : RegionIndex L A, x ∈ chainSet L c j.1 := ⟨i, hx⟩
      simp only [φ, if_neg hxN, dif_pos hex]
      rw [region_eq_of_mem hc hex.choose_spec hx]
  have hAN : A ⊆ N := by
    conv_lhs => rw [show A = fullSet L A from (fullSet_singularSet hL hfull).symm]
    exact fullSet_subset_blocks hc
  refine ⟨φ, ⟨?_, ?_, ?_, ?_⟩, ?_, fun q hq ↦ ?_, fun t ht ↦ ?_⟩
  · rw [space_eq_blockSpace_union (A := A) hc]
    exact IsPiecewiseAffineOn.union (isCompact_iUnion fun j ↦ isCompact_chainSet hL.finite).isClosed
      (isCompact_iUnion fun i ↦ (hcell i).isCompact).isClosed
      (hg.isPiecewiseAffineOn.congr hφN)
      (isPiecewiseAffineOn_of_finite_cover (s := fun i : RegionIndex L A ↦ chainSet L c i.1)
        (fun i ↦ (hcell i).isCompact.isClosed) subset_rfl fun i ↦
          ((hf i).isPiecewiseAffineOn.congr (hφi i)).mono inter_subset_right)
  · rw [space_eq_blockSpace_union (A := A) hc, space_eq_blockSpace_union (A := A') hc']
    rintro x (hx | hx)
    · exact .inl (hφN hx ▸ hg.bijOn.mapsTo hx)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact .inr (mem_iUnion.2 ⟨ρ i, hφi i hi ▸ (hf i).bijOn.mapsTo hi⟩)
  · have hrimf : ∀ i, f i '' rim i = rim' (ρ i) := fun i ↦ (hfg i).image_eq.trans (hρeq i)
    have hmix : ∀ {x y} {i : RegionIndex L A},
        x ∈ N → y ∈ chainSet L c i.1 → φ x = φ y → y ∈ N := by
      intro x y i hx hy he
      rw [hφN hx, hφi i hy] at he
      have hmem := mem_rim_of_mem_blockSpace hc' (ρ i) ((hf i).bijOn.mapsTo hy)
        (he ▸ hg.bijOn.mapsTo hx)
      obtain ⟨z, hz, hzy⟩ := (hrimf i).superset hmem
      exact hrimN i ((hf i).bijOn.injOn ((hcell i).subset hz) hy hzy ▸ hz)
    rw [space_eq_blockSpace_union (A := A) hc]
    intro x hx y hy he
    by_cases hxN : x ∈ N
    · have hyN : y ∈ N := hy.elim id fun hy ↦ by
        obtain ⟨i, hi⟩ := mem_iUnion.1 hy
        exact hmix hxN hi he
      rw [hφN hxN, hφN hyN] at he
      exact hg.bijOn.injOn hxN hyN he
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hx.resolve_left hxN)
      have hyN : y ∉ N := fun hyN ↦ hxN (hmix hyN hi he.symm)
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hy.resolve_left hyN)
      rw [hφi i hi, hφi j hj] at he
      obtain rfl := hρinj (region_eq_of_mem hc' ((hf i).bijOn.mapsTo hi)
        (he ▸ (hf j).bijOn.mapsTo hj))
      exact (hf i).bijOn.injOn hi hj he
  · rw [space_eq_blockSpace_union (A := A) hc, space_eq_blockSpace_union (A := A') hc']
    rintro y (hy | hy)
    · obtain ⟨x, hx, rfl⟩ := hg.bijOn.surjOn hy
      exact ⟨x, .inl hx, hφN hx⟩
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hy
      obtain ⟨i, rfl⟩ := hρsurj k
      obtain ⟨x, hx, rfl⟩ := (hf i).bijOn.surjOn hk
      exact ⟨x, .inr (mem_iUnion.2 ⟨i, hx⟩), hφi i hx⟩
  · rw [(hφN.mono hAN).image_eq, hgA]
  · rw [hφN (hAN hq.2), hgη q hq]
  · rw [hφN, hgω t ht]
    refine mem_iUnion.2 ⟨⟨{t}, .inr (isOuter_wing hL hfull ht)⟩, ?_⟩
    simp [chainSet_singleton (mem_faces_of_mem_wings hL ht).1]

end Canon.GluingSpines
