/-
The inner edge of a covering by discs of the frontier of a face.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.Local

/-!
# The collar of a face

Let finitely many discs cover a net `T`, each a star of `T`, and let `F` be a face of `T` which a
chart maps onto a round disc.  The union `U` of the open discs then meets `F` in a connected
collar, and the part of `F` on the frontier of `U` lies on one connected piece, inside `F`, of the
circles (`DefectTQFT.Net.exists_preconnected_edge`).  The arcs of two sectors which intersect meet
unless one sector contains the other, so the arcs of the maximal sectors form that piece.
-/

open Set Metric Topology Filter
open scoped Manifold ContDiff

namespace DefectTQFT.Net

noncomputable section


/-- Two intersecting open connected sets `S`, `S'` inside a connected set `F`, not covering it and
neither containing the other, have meeting frontier arcs. -/
theorem inter_nonempty_of_sectors {α : Type*} [TopologicalSpace α] {F S S' k k' : Set α}
    (hF : IsPreconnected F) (hcov : ¬ F ⊆ S ∪ S') (hSo : IsOpen S) (hSo' : IsOpen S')
    (hSc : IsPreconnected S) (hSc' : IsPreconnected S') (hS : S ⊆ F) (hS' : S' ⊆ F)
    (hkc : IsPreconnected k) (hkc' : IsPreconnected k') (hk : k ⊆ F) (hk' : k' ⊆ F)
    (hcl : closure S ∩ F ⊆ S ∪ k) (hcl' : closure S' ∩ F ⊆ S' ∪ k')
    (hne : (S ∩ S').Nonempty) (hSS' : ¬ S ⊆ S') (hS'S : ¬ S' ⊆ S) :
    (k ∩ k').Nonempty := by
  by_contra hdis
  rw [not_nonempty_iff_eq_empty] at hdis
  -- one arc avoids the other and so lies inside the other sector or outside its closure
  have key : ∀ {S S' k k' : Set α}, IsOpen S → IsPreconnected k' → k' ⊆ F →
      closure S ∩ F ⊆ S ∪ k → k ∩ k' = ∅ → (k' ⊆ S ∨ k' ⊆ (closure S)ᶜ) := by
    intro S S' k k' hSo hkc' hk' hcl hd
    have hsub : k' ⊆ S ∪ (closure S)ᶜ := fun z hz => by
      by_cases hzc : z ∈ closure S
      · rcases hcl ⟨hzc, hk' hz⟩ with h | h
        · exact Or.inl h
        · exact absurd ⟨h, hz⟩ (eq_empty_iff_forall_notMem.1 hd z)
      · exact Or.inr hzc
    have hdisj : Disjoint S (closure S)ᶜ :=
      disjoint_compl_right_iff_subset.2 subset_closure
    rcases k'.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
    · exact Or.inl (empty_subset _)
    · rcases hsub hz with h | h
      · exact Or.inl (hkc'.subset_left_of_subset_union hSo isClosed_closure.isOpen_compl hdisj
          hsub ⟨z, hz, h⟩)
      · exact Or.inr (hkc'.subset_right_of_subset_union hSo isClosed_closure.isOpen_compl hdisj
          hsub ⟨z, hz, h⟩)
  -- an arc outside the closure of the other sector leaves that sector inside its own
  have side : ∀ {S S' k' : Set α}, IsOpen S' → IsPreconnected S → S ⊆ F →
      closure S' ∩ F ⊆ S' ∪ k' → k' ⊆ (closure S)ᶜ → (S ∩ S').Nonempty → S ⊆ S' := by
    intro S S' k' hSo' hSc hS hcl' hout hne
    refine hSc.subset_left_of_subset_union hSo' isClosed_closure.isOpen_compl
      (disjoint_compl_right_iff_subset.2 subset_closure) (fun z hz => ?_) hne
    by_cases hzc : z ∈ closure S'
    · exact Or.inl ((hcl' ⟨hzc, hS hz⟩).resolve_right fun h => hout h (subset_closure hz))
    · exact Or.inr hzc
  rcases key (S' := S') hSo hkc' hk' hcl hdis with h1 | h1
  · rcases key (S' := S) hSo' hkc hk hcl' (inter_comm k k' ▸ hdis) with h2 | h2
    · -- the two sectors are clopen in `F`
      refine hcov (hF.subset_left_of_subset_union (hSo.union hSo')
        (isClosed_closure (s := S ∪ S')).isOpen_compl
        (disjoint_compl_right_iff_subset.2 subset_closure) (fun z hz => ?_)
        (let ⟨z, hz⟩ := hne; ⟨z, hS hz.1, Or.inl hz.1⟩))
      by_cases hzc : z ∈ closure (S ∪ S')
      · rw [closure_union] at hzc
        rcases hzc with hc | hc
        · exact Or.inl ((hcl ⟨hc, hz⟩).elim Or.inl fun h => Or.inr (h2 h))
        · exact Or.inl ((hcl' ⟨hc, hz⟩).elim Or.inr fun h => Or.inl (h1 h))
      · exact Or.inr hzc
    · exact hS'S (side hSo hSc' hS' hcl h2 (inter_comm S S' ▸ hne))
  · exact hSS' (side hSo' hSc hS hcl' h1 hne)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- In a chart onto a round disc, the part outside a concentric disc is connected. -/
theorem isConnected_annulus {φ : OpenPartialHomeomorph X (EuclideanHalfSpace 2)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ X) {c : Plane} (hc : 1 < c 0)
    (himg : (φ.extend (𝓡∂ 2)).target = ball c 1) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    IsConnected (φ.source \ (faceDisc hφ hc himg r hr).openPart) := by
  set D := faceDisc hφ hc himg r hr
  have heq : φ.source \ D.openPart = (φ.extend (𝓡∂ 2)).symm ''
      ((fun q : ℝ × ℝ => polar c q.1 q.2) '' Ico r 1 ×ˢ univ) := by
    refine Subset.antisymm (fun x hx => ?_) ?_
    · have hxs : x ∈ (φ.extend (𝓡∂ 2)).source := by rw [φ.extend_source]; exact hx.1
      have hxt := (φ.extend (𝓡∂ 2)).map_source hxs
      rw [himg] at hxt
      obtain ⟨t, ht⟩ := exists_polar_eq c (φ.extend (𝓡∂ 2) x)
      refine ⟨_, ⟨(dist (φ.extend (𝓡∂ 2) x) c, t), ⟨⟨?_, hxt⟩, mem_univ _⟩, ht⟩,
        (φ.extend (𝓡∂ 2)).left_inv hxs⟩
      exact not_lt.1 fun hlt => hx.2 ⟨hx.1, hlt⟩
    · rintro _ ⟨_, ⟨⟨ρ, t⟩, ⟨hρ, -⟩, rfl⟩, rfl⟩
      have ht : polar c ρ t ∈ (φ.extend (𝓡∂ 2)).target := by
        rw [himg, mem_ball, dist_polar, abs_of_nonneg (hr.1.le.trans hρ.1)]
        exact hρ.2
      refine ⟨φ.extend_source (I := 𝓡∂ 2) ▸ (φ.extend (𝓡∂ 2)).map_target ht, fun hm => ?_⟩
      have h2 : dist ((φ.extend (𝓡∂ 2)) ((φ.extend (𝓡∂ 2)).symm (polar c ρ t))) c < r :=
        mem_ball.1 hm.2
      rw [(φ.extend (𝓡∂ 2)).right_inv ht, dist_polar, abs_of_nonneg (hr.1.le.trans hρ.1)] at h2
      linarith [hρ.1]
  rw [heq]
  refine ((isConnected_Ico hr.2).prod isConnected_univ).image _
    (continuous_polar c continuous_fst continuous_snd).continuousOn |>.image _ ?_
  refine φ.continuousOn_extend_symm.mono ?_
  rintro _ ⟨⟨ρ, t⟩, ⟨hρ, -⟩, rfl⟩
  rw [himg, mem_ball, dist_polar, abs_of_nonneg (hr.1.le.trans hρ.1)]
  exact hρ.2

/-- **The edge of the collar.** The part of a face on the frontier of the covering discs lies on
one connected piece of their circles inside the face. -/
theorem exists_preconnected_edge [T2Space X] [CompactSpace X] {T : Set X} (hT : IsNet T)
    {ι : Type*} [Finite ι] (B : ι → Disc X)
    (hstar : ∀ i, ∃ (n : ℕ) (θ : Fin n → ℝ → ℝ), IsStar T (B i) θ)
    {φ : OpenPartialHomeomorph X (EuclideanHalfSpace 2)}
    (hcover : T ∩ closure φ.source ⊆ ⋃ i, (B i).openPart)
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ X) {c : Plane} (hc : 1 < c 0)
    (himg : (φ.extend (𝓡∂ 2)).target = ball c 1) (hFT : Disjoint φ.source T)
    (hFcl : closure φ.source ⊆ φ.source ∪ T) :
    ∃ Z, IsPreconnected Z ∧ Z ⊆ (⋃ i, (B i).rim) ∩ φ.source ∧
      (closure (⋃ i, (B i).openPart) ∩ φ.source) \ (⋃ i, (B i).openPart) ⊆ Z := by
  classical
  set F := φ.source with hFdef
  set U := ⋃ i, (B i).openPart with hUdef
  have hUo : IsOpen U := isOpen_iUnion fun i => (B i).isOpen_openPart
  by_cases hFU : F ⊆ U
  · exact ⟨∅, isPreconnected_empty, empty_subset _, fun x hx => (hx.2 (hFU hx.1.2)).elim⟩
  have hFc : IsPreconnected F := by
    have := (convex_ball c 1).isPreconnected.image (φ.extend (𝓡∂ 2)).symm
      (φ.continuousOn_extend_symm.mono himg.ge)
    rwa [← himg, (φ.extend (𝓡∂ 2)).symm_image_target_eq_source, φ.extend_source] at this
  -- the collar contains the outside of a large disc
  have hK : IsCompact (F \ U) := by
    have h : F \ U = closure F \ U := Subset.antisymm (fun x hx => ⟨subset_closure hx.1, hx.2⟩)
      fun x hx => ⟨(hFcl hx.1).resolve_right fun h => hx.2 (hcover ⟨h, hx.1⟩), hx.2⟩
    rw [h]
    exact (isClosed_closure.sdiff hUo).isCompact
  obtain ⟨r₀, hr₀, hr₀0, hKsub⟩ := exists_subset_faceDisc hφ hc himg hK sdiff_subset
  obtain ⟨r, hr0, hr1⟩ := exists_between hr₀
  have hr : r ∈ Ioo (0 : ℝ) 1 := ⟨hr₀0.trans hr0, hr1⟩
  set D := faceDisc hφ hc himg r hr
  set A := F \ D.openPart with hA
  have hAU : A ⊆ U := fun x hx => by_contra fun h => hx.2 (hKsub r hr hr0 ⟨hx.1, h⟩)
  have hAc : IsConnected A := isConnected_annulus hφ hc himg hr
  -- the sectors in the face
  set Sec : Set (Set X) := ⋃ i, connectedComponentIn ((B i).openPart \ T) ''
    (((B i).openPart \ T) ∩ F) with hSec
  have hSecfin : Sec.Finite := finite_iUnion fun i => by
    obtain ⟨n, θ, hs⟩ := hstar i
    exact (hs.finite_sectors hT.boundary_subset).subset (image_mono inter_subset_left)
  have hF_open : IsOpen F := φ.open_source
  have hcompF : ∀ {S : Set X}, IsPreconnected S → S ⊆ Tᶜ → (S ∩ F).Nonempty → S ⊆ F := by
    intro S hS hST hne
    refine hS.subset_left_of_subset_union hF_open isClosed_closure.isOpen_compl
      (disjoint_compl_right_iff_subset.2 subset_closure) (fun z hz => ?_) hne
    by_cases hzc : z ∈ closure F
    · exact Or.inl ((hFcl hzc).resolve_right (hST hz))
    · exact Or.inr hzc
  have hdata : ∀ S ∈ Sec, IsOpen S ∧ IsPreconnected S ∧ S ⊆ F ∧ S ⊆ U ∧ (S ∩ A).Nonempty ∧
      ∃ k, IsConnected k ∧ k ⊆ (⋃ i, (B i).rim) ∩ F ∧ k ⊆ closure S ∧
        closure S ∩ F ⊆ S ∪ k := by
    intro S hS
    obtain ⟨i, y, ⟨hy, hyF⟩, rfl⟩ := mem_iUnion.1 hS
    obtain ⟨n, θ, hs⟩ := hstar i
    obtain ⟨ho, hcen, k, hkc, hk, hkcl, hcl⟩ := hs.exists_sector hT.boundary_subset hy
    have hSF : connectedComponentIn ((B i).openPart \ T) y ⊆ F :=
      hcompF isPreconnected_connectedComponentIn
        ((connectedComponentIn_subset _ _).trans fun z hz => hz.2)
        ⟨y, mem_connectedComponentIn hy, hyF⟩
    refine ⟨ho, isPreconnected_connectedComponentIn, hSF,
      (connectedComponentIn_subset _ _).trans (sdiff_subset.trans
        (subset_iUnion (fun i => (B i).openPart) i)), ?_, k, hkc, ?_, hkcl, ?_⟩
    · have hcT : (B i).centrePt ∉ D.carrier := fun hcd =>
        hFT.notMem_of_mem_left hcd.1 hs.centrePt_mem
      obtain ⟨z, hz, hzS⟩ := mem_closure_iff.1 hcen _ D.isClosed_carrier.isOpen_compl hcT
      exact ⟨z, hzS, hSF hzS, fun h => hz (D.openPart_subset_carrier h)⟩
    · exact fun z hz => ⟨mem_iUnion.2 ⟨i, (hk hz).1⟩,
        (hFcl (closure_mono hSF (hkcl hz))).resolve_right (hk hz).2⟩
    · rintro z ⟨hz, hzF⟩
      rcases hcl hz with (h | h) | h
      exacts [Or.inl h, absurd h (hFT.notMem_of_mem_left hzF), Or.inr h]
  choose! hSo hSc hSF hSU hSA k hkc hk hkcl hcl using hdata
  set Max : Set (Set X) := {S | Maximal (· ∈ Sec) S} with hMax
  have hUF : U ∩ F ⊆ ⋃ S ∈ Max, S := by
    rintro z ⟨hzU, hzF⟩
    obtain ⟨i, hzi⟩ := mem_iUnion.1 hzU
    have hzT : z ∉ T := hFT.notMem_of_mem_left hzF
    obtain ⟨S, hle, hS⟩ := hSecfin.exists_le_maximal
      (mem_iUnion.2 ⟨i, mem_image_of_mem _ ⟨⟨hzi, hzT⟩, hzF⟩⟩)
    exact mem_biUnion hS (hle (mem_connectedComponentIn ⟨hzi, hzT⟩))
  have hMaxsub : ∀ S ∈ Max, S ⊆ U ∩ F := fun S hS =>
    subset_inter (hSU S hS.prop) (hSF S hS.prop)
  have hUFc : IsPreconnected (U ∩ F) := by
    obtain ⟨a, ha⟩ := hAc.nonempty
    refine isPreconnected_of_forall a fun y hy => ?_
    obtain ⟨S, hS, hyS⟩ := mem_iUnion₂.1 (hUF hy)
    obtain ⟨z, hzS, hzA⟩ := hSA S hS.prop
    exact ⟨S ∪ A, union_subset (hMaxsub S hS) fun w hw => ⟨hAU hw, hw.1⟩, Or.inr ha, Or.inl hyS,
      (hSc S hS.prop).union z hzS hzA hAc.isPreconnected⟩
  -- intersecting maximal sectors have meeting arcs
  have hmeet : ∀ S ∈ Max, ∀ S' ∈ Max, (S ∩ S').Nonempty → (k S ∩ k S').Nonempty := by
    intro S hS S' hS' hne
    by_cases heq : S = S'
    · subst heq
      rw [inter_self]
      exact (hkc S hS.prop).nonempty
    exact inter_nonempty_of_sectors hFc
      (fun hsub => hFU (hsub.trans (union_subset (hSU S hS.prop) (hSU S' hS'.prop))))
      (hSo S hS.prop) (hSo S' hS'.prop) (hSc S hS.prop) (hSc S' hS'.prop) (hSF S hS.prop)
      (hSF S' hS'.prop) (hkc S hS.prop).isPreconnected (hkc S' hS'.prop).isPreconnected
      (fun z hz => (hk S hS.prop hz).2) (fun z hz => (hk S' hS'.prop hz).2)
      (hcl S hS.prop) (hcl S' hS'.prop) hne
      (fun h => heq (hS.eq_of_subset hS'.prop h))
      (fun h => heq (hS'.eq_of_subset hS.prop h).symm)
  refine ⟨⋃ S ∈ Max, k S, ?_, iUnion₂_subset fun S hS => hk S hS.prop, ?_⟩
  · refine IsPreconnected.biUnion_of_reflTransGen
      (fun S hS => (hkc S hS.prop).isPreconnected) fun S hS S' hS' => ?_
    set R := fun i j : Set X => (k i ∩ k j).Nonempty ∧ i ∈ Max with hR
    by_contra hnot
    set O := ⋃ i ∈ {i | i ∈ Max ∧ Relation.ReflTransGen R S i}, i
    set O' := ⋃ i ∈ {i | i ∈ Max ∧ ¬ Relation.ReflTransGen R S i}, i
    obtain ⟨a, ha⟩ := hSA S hS.prop
    obtain ⟨b, hb⟩ := hSA S' hS'.prop
    obtain ⟨w, -, hwO, hwO'⟩ := hUFc O O' (isOpen_biUnion fun i hi => hSo i hi.1.prop)
      (isOpen_biUnion fun i hi => hSo i hi.1.prop)
      (fun w hw => by
        obtain ⟨i, hi, hwi⟩ := mem_iUnion₂.1 (hUF hw)
        by_cases h : Relation.ReflTransGen R S i
        exacts [Or.inl (mem_biUnion ⟨hi, h⟩ hwi), Or.inr (mem_biUnion ⟨hi, h⟩ hwi)])
      ⟨a, hMaxsub S hS ha.1, mem_biUnion ⟨hS, Relation.ReflTransGen.refl⟩ ha.1⟩
      ⟨b, hMaxsub S' hS' hb.1, mem_biUnion ⟨hS', hnot⟩ hb.1⟩
    obtain ⟨i, hi, hwi⟩ := mem_iUnion₂.1 hwO
    obtain ⟨j, hj, hwj⟩ := mem_iUnion₂.1 hwO'
    exact hj.2 (hi.2.tail ⟨hmeet i hi.1 j hj.1 ⟨w, hwi, hwj⟩, hi.1⟩)
  · rintro z ⟨⟨hzc, hzF⟩, hzU⟩
    have hz' : z ∈ closure (U ∩ F) := inter_comm U F ▸ hF_open.inter_closure ⟨hzF, hzc⟩
    have hMaxfin : Max.Finite := hSecfin.subset fun S hS => hS.prop
    have hz'' := closure_mono hUF hz'
    rw [hMaxfin.closure_biUnion] at hz''
    obtain ⟨S, hS, hzS⟩ := mem_iUnion₂.1 hz''
    exact mem_biUnion hS
      ((hcl S hS.prop ⟨hzS, hzF⟩).resolve_left fun h => hzU (hSU S hS.prop h))

end

end DefectTQFT.Net
