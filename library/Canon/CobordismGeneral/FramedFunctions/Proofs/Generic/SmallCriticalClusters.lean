import Canon.CobordismGeneral.FramedFunctions.Proofs.Generic.TrackedThinning
import Canon.CobordismGeneral.FramedFunctions.Proofs.Tracking
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.FixedDeformation
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.CriticalCompact
import Mathlib.Topology.Separation.Profinite

/-!
# Small clusters of critical points of the last time

A thin member has a totally disconnected set of critical points of the last time: on a connected
set of them each time is constant, from the last one downwards, so the set lies in one fibre.
A compact totally disconnected set splits into finitely many pieces inside any given open cover,
and this splitting is open in the parameter.  So families deform, relative to the boundary, to
families whose critical points lie in clusters as small as wished.

## Main definitions

* `CobordismGeneral.FramedFunctions.criticalSlice`: the critical points of one member.
* `CobordismGeneral.FramedFunctions.HasClustersIn`: the clusters in a cover.

## Main results

* `CobordismGeneral.FramedFunctions.isTotallyDisconnected_criticalSlice`.
* `CobordismGeneral.FramedFunctions.exists_deformation_hasClustersIn`.
-/

open CategoryTheory Simplicial Set Filter Canon Canon.Bordism
open CobordismLow.DimensionOne (pullField pullFamily fibre_total_pullFamily)
open CobordismLow.DimensionTwo (criticalPoints isCompact_criticalPoints)
open CobordismLow.Generic (atParam IsThinOver memberOver)
open scoped Topology

noncomputable section

namespace CobordismGeneral.FramedFunctions

variable {n m : ℕ} {k : Fin n → ℕ} {b : SimplexCategory} {D : FieldType n} {i₀ : Fin n}

/-- The critical points of one member for a time. -/
def criticalSlice (σ : BordismFamily n m k b.len) (i₀ : Fin n) (t : TopologicalSimplex b.len) :
    Set (Canon.Bordism.Ambient n) :=
  fibre (criticalPoints σ i₀) t

/-- The critical points of a member lie in finitely many disjoint open sets, each inside a member
of the cover. -/
def HasClustersIn (𝒰 : Set (Set (Canon.Bordism.Ambient n))) (σ : BordismFamily n m k b.len)
    (i₀ : Fin n) (t : TopologicalSimplex b.len) : Prop :=
  ∃ S : Set (Set (Canon.Bordism.Ambient n)), S.Finite ∧
    (∀ U ∈ S, IsOpen U ∧ ∃ V ∈ 𝒰, U ⊆ V) ∧ S.PairwiseDisjoint id ∧
    criticalSlice σ i₀ t ⊆ ⋃₀ S

/-- The critical points of a member at a parameter of a pullback are those at the image. -/
theorem criticalSlice_atParam (x : StructuredFamily (fieldStructure D) m k b) (i₀ : Fin n)
    (s : TopologicalSimplex b.len) (t : TopologicalSimplex 0) :
    criticalSlice (atParam x s).family i₀ t = criticalSlice x.family i₀ s := by
  have h : fibre (atParam x s).family.total t = fibre x.family.total s :=
    fibre_total_pullFamily _ x.family t
  ext e
  change (e, t) ∈ criticalPoints _ i₀ ↔ (e, s) ∈ criticalPoints _ i₀
  simp only [criticalPoints, verticalTangent, mem_ofPred_eq, h]
  exact and_congr_left' (Set.ext_iff.1 h e)

/-- Clusters of a member of a pullback are clusters of the member. -/
theorem hasClustersIn_atParam (𝒰 : Set (Set (Canon.Bordism.Ambient n)))
    (x : StructuredFamily (fieldStructure D) m k b) (i₀ : Fin n) (s : TopologicalSimplex b.len)
    (t : TopologicalSimplex 0) :
    HasClustersIn 𝒰 (atParam x s).family i₀ t ↔ HasClustersIn 𝒰 x.family i₀ s := by
  unfold HasClustersIn
  rw [criticalSlice_atParam]

/-- The parameters at which the critical points lie in an open set form an open set. -/
theorem isOpen_setOf_criticalSlice_subset (σ : BordismFamily n m k b.len) (hi₀ : ∀ i, i ≤ i₀)
    {O : Set (Canon.Bordism.Ambient n)} (hO : IsOpen O) :
    IsOpen {t | criticalSlice σ i₀ t ⊆ O} := by
  have he : {t | criticalSlice σ i₀ t ⊆ O} =
      (Prod.snd '' (criticalPoints σ i₀ \ Prod.fst ⁻¹' O))ᶜ := by
    ext t
    simp [criticalSlice, fibre, subset_def]
  rw [he]
  exact (((isCompact_criticalPoints σ hi₀).diff (hO.preimage continuous_fst)).image
    continuous_snd).isClosed.isOpen_compl

/-- Having clusters in a cover is open in the parameter. -/
theorem isOpen_setOf_hasClustersIn (𝒰 : Set (Set (Canon.Bordism.Ambient n)))
    (σ : BordismFamily n m k b.len) (hi₀ : ∀ i, i ≤ i₀) :
    IsOpen {t | HasClustersIn 𝒰 σ i₀ t} := by
  refine isOpen_iff_forall_mem_open.2 fun t ⟨S, hS, hSU, hSd, hsub⟩ ↦
    ⟨_, fun u hu ↦ ⟨S, hS, hSU, hSd, hu⟩,
      isOpen_setOf_criticalSlice_subset σ hi₀ (isOpen_sUnion fun U hU ↦ (hSU U hU).1), hsub⟩

/-- A connected set of points over a window at which the times from each direction on fail to be
submersive is one point, in a thin member. -/
theorem subsingleton_of_isPreconnected {σ : BordismFamily n m k b.len}
    {t : TopologicalSimplex b.len} {lo hi : Fin n → ℝ} (hthin : IsThinOver σ t lo hi)
    {A : Set (Canon.Bordism.Ambient n)} (hA : _root_.IsPreconnected A)
    (hsub : ∀ e ∈ A, e ∈ memberOver σ t lo hi ∧
      ∀ i, ¬ SurjectsOntoTimesFrom (verticalTangent σ.total (e, t)) i) :
    A.Subsingleton := by
  intro a ha a' ha'
  have htime : ∀ d, ∀ j : Fin n, n ≤ (j : ℕ) + d → ∀ e ∈ A, e.2 j = a.2 j := by
    intro d
    induction d with
    | zero => exact fun j hj ↦ absurd j.2 (by omega)
    | succ d ih =>
      intro j hj e he
      have hlater : ∀ e ∈ A, ∀ i, j < i → e.2 i = a.2 i := fun e he i hi ↦
        ih i (by have : (j : ℕ) < i := hi; omega) e he
      have hI := (hA.image (fun e : Canon.Bordism.Ambient n ↦ e.2 j) (by fun_prop)).ordConnected
      by_contra hne
      refine (nonempty_Ioo.2 (min_lt_max.2 hne)).ne_empty (subset_empty_iff.1 ?_)
      rw [← hthin.interior_critical j a.2]
      refine interior_maximal ((Ioo_subset_Icc_self.trans
        (hI.uIcc_subset (mem_image_of_mem _ he) (mem_image_of_mem _ ha))).trans ?_) isOpen_Ioo
      exact image_mono fun e he ↦ ⟨(hsub e he).1, hlater e he, (hsub e he).2 j⟩
  exact hthin.isTotallyDisconnected a.2 A
    (fun e he ↦ ⟨(hsub e he).1, funext fun j ↦ htime n j (by omega) e he⟩) hA ha ha'

/-- The critical points of the last time of a thin member are totally disconnected. -/
theorem isTotallyDisconnected_criticalSlice {σ : BordismFamily n m k b.len}
    {t : TopologicalSimplex b.len} {lo hi : Fin n → ℝ} (hi₀ : ∀ i, i ≤ i₀)
    (hlo : ∀ i, lo i ≤ (σ.intervals i).hi 0 t) (hhi : ∀ i, (σ.intervals i).lo (Fin.last _) t ≤ hi i)
    (hthin : IsThinOver σ t lo hi) : IsTotallyDisconnected (criticalSlice σ i₀ t) := by
  intro A hAsub hA
  refine subsingleton_of_isPreconnected hthin hA fun e he ↦ ?_
  obtain ⟨hmem, hcrit⟩ := hAsub he
  have hb := fun i ↦ CobordismLow.Sites.isBetween_of_not_surjects hmem (hi₀ i) hcrit
  have hbox := σ.isBordismFamily_total.mem_box _ hmem
  refine ⟨⟨hmem, fun i ↦ ?_, fun i ↦ ?_⟩, fun i h ↦ hcrit fun w ↦ ?_⟩
  · exact (hlo i).trans (not_le.1 fun h ↦ hb i 0 ⟨(hbox i).1.le, h⟩).le
  · exact (not_le.1 fun h ↦ hb i _ ⟨h, (hbox i).2.le⟩).le.trans (hhi i)
  · obtain ⟨v, hv, hvw⟩ := h w
    exact ⟨v, hv, fun j hj ↦ hvw j ((hi₀ i).trans hj)⟩

/-- A totally disconnected set of critical points has clusters in every open cover. -/
theorem hasClustersIn_of_isTotallyDisconnected {𝒰 : Set (Set (Canon.Bordism.Ambient n))}
    (h𝒰 : ∀ V ∈ 𝒰, IsOpen V) (hcov : ⋃₀ 𝒰 = univ) {σ : BordismFamily n m k b.len}
    {t : TopologicalSimplex b.len} (hi₀ : ∀ i, i ≤ i₀)
    (htd : IsTotallyDisconnected (criticalSlice σ i₀ t)) : HasClustersIn 𝒰 σ i₀ t := by
  have hK : IsCompact (criticalSlice σ i₀ t) := by
    have he : criticalSlice σ i₀ t = Prod.fst '' (criticalPoints σ i₀ ∩ Prod.snd ⁻¹' {t}) := by
      ext e
      simp [criticalSlice, fibre]
    rw [he]
    exact ((isCompact_criticalPoints σ hi₀).inter_right
      (isClosed_singleton.preimage continuous_snd)).image continuous_fst
  set K := criticalSlice σ i₀ t
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have : TotallyDisconnectedSpace K := totallyDisconnectedSpace_subtype_iff.2 htd
  -- clopen pieces, each inside one member of the cover
  have hp : ∀ e : K, ∃ Z : Set K, IsClopen Z ∧ e ∈ Z ∧ ∃ V ∈ 𝒰, Z ⊆ Subtype.val ⁻¹' V := fun e ↦ by
    obtain ⟨V, hV, heV⟩ := mem_sUnion.1 (hcov.symm.subset (mem_univ (e : Canon.Bordism.Ambient n)))
    obtain ⟨Z, ⟨heZ, hZ⟩, hZV⟩ := (nhds_basis_clopen e).mem_iff.1
      (((h𝒰 V hV).preimage continuous_subtype_val).mem_nhds heV)
    exact ⟨Z, hZ, heZ, V, hV, hZV⟩
  choose Z hZ heZ V hV hZV using hp
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover Z (fun e ↦ (hZ e).isOpen)
    fun e _ ↦ mem_iUnion.2 ⟨e, heZ e⟩
  let L := F.toList
  let piece : Fin L.length → Set K := disjointed fun i ↦ Z L[i]
  have hclopen : ∀ i, IsClopen (piece i) := fun i ↦
    disjointedRec (p := IsClopen) (fun _ _ h ↦ h.diff (hZ _)) (hZ _)
  have hclosed : ∀ i, IsCompact (Subtype.val '' piece i) := fun i ↦
    (hclopen i).isClosed.isCompact.image continuous_subtype_val
  have hdisj : ∀ i j, i ≠ j → Disjoint (Subtype.val '' piece i) (Subtype.val '' piece j) :=
    fun i j hij ↦ disjoint_image_of_injective Subtype.val_injective
      (disjoint_disjointed _ hij)
  choose A B hA hB hiA hjB hAB using fun i j (hij : i ≠ j) ↦
    SeparatedNhds.of_isCompact_isCompact (hclosed i) (hclosed j) (hdisj i j hij)
  let U : Fin L.length → Set (Canon.Bordism.Ambient n) := fun i ↦
    V L[i] ∩ ⋂ j, ⋂ h : i ≠ j, A i j h ∩ B j i h.symm
  refine ⟨range U, finite_range U, ?_, ?_, fun e he ↦ ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨(h𝒰 _ (hV _)).inter (isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun h ↦
      (hA i j h).inter (hB j i h.symm)), _, hV _, inter_subset_left⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    have hij : i ≠ j := fun h ↦ hne (h ▸ rfl)
    exact (hAB i j hij).mono (fun x hx ↦ (mem_iInter₂.1 hx.2 j hij).1)
      fun x hx ↦ (mem_iInter₂.1 hx.2 i hij.symm).2
  · obtain ⟨c, hcF, hec⟩ := mem_iUnion₂.1 (hF (mem_univ (⟨e, he⟩ : K)))
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (Finset.mem_toList.2 hcF)
    obtain ⟨j, hj⟩ := mem_iUnion.1 ((iUnion_disjointed (f := fun i : Fin L.length ↦ Z L[i])).symm ▸
      mem_iUnion.2 ⟨⟨i, hi⟩, hec⟩ : (⟨e, he⟩ : K) ∈ ⋃ j, piece j)
    refine mem_sUnion.2 ⟨U j, mem_range_self j, hZV _ (disjointed_subset _ j hj), ?_⟩
    exact mem_iInter₂.2 fun l hl ↦
      ⟨hiA j l hl ⟨_, hj, rfl⟩, hjB l j hl.symm ⟨_, hj, rfl⟩⟩

/-- **Deformation to small clusters.** A family with an open property at every parameter and
clusters in an open cover over the boundary deforms, fixing the boundary and keeping the property,
to one with such clusters at every parameter; the deformation is tracked in given coordinates
sufficient for the family, inside a given open set around it. -/
theorem exists_deformation_hasClustersIn (x : StructuredFamily (fieldStructure D) m k b)
    {N : ℕ} (hN : CobordismLow.Generic.IsChartBound x.family N)
    {U : Set (((Fin N → ℝ) × (Fin n → ℝ)) × TopologicalSimplex b.len)} (hU : IsOpen U)
    (hxU : ∀ q, inclPoint N q ∈ x.family.total → q ∈ U) (hi₀ : ∀ i, i ≤ i₀)
    {𝒰 : Set (Set (Canon.Bordism.Ambient n))}
    (h𝒰 : ∀ V ∈ 𝒰, IsOpen V) (hcov : ⋃₀ 𝒰 = univ)
    (P : StructuredFamily (fieldStructure D) m k ⦋0⦌ → Prop)
    (hPopen : ∀ {a : SimplexCategory} (y : StructuredFamily (fieldStructure D) m k a),
      IsOpen {t | P (atParam y t)})
    (hP : ∀ s, P (atParam x s))
    (hbd : ∀ s : TopologicalSimplex b.len, (∃ i, s i = 0) → HasClustersIn 𝒰 x.family i₀ s) :
    ∃ (y : StructuredFamily (fieldStructure D) m k b) (G : CobordismLow.Tower.Deformation x y),
      G.FixesOver {s | ∃ i, s i = 0} ∧ G.KeepsOver P univ ∧
      (∀ s, HasClustersIn 𝒰 y.family i₀ s) ∧
      IsTracked G N U := by
  let lo : C(TopologicalSimplex b.len, Fin n → ℝ) :=
    ⟨fun s i ↦ ((x.family.intervals i).lo 0 s + (x.family.intervals i).hi 0 s) / 2,
      continuous_pi fun i ↦ (((x.family.intervals i).continuous_lo 0).add
        ((x.family.intervals i).continuous_hi 0)).div_const 2⟩
  let hi : C(TopologicalSimplex b.len, Fin n → ℝ) :=
    ⟨fun s i ↦ ((x.family.intervals i).lo (Fin.last _) s +
        (x.family.intervals i).hi (Fin.last _) s) / 2,
      continuous_pi fun i ↦ (((x.family.intervals i).continuous_lo _).add
        ((x.family.intervals i).continuous_hi _)).div_const 2⟩
  obtain ⟨G, Φ, hnat, hfix, hkeep, hgood, hΦ0, hΦ, hΦU⟩ :=
    exists_thinning_tracked x hN hU hxU lo hi
    (fun s i ↦ by
      simp only [lo, ContinuousMap.coe_mk]
      linarith [(x.family.intervals i).lo_lt_hi 0 s])
    (fun s i ↦ by
      simp only [hi, ContinuousMap.coe_mk]
      linarith [(x.family.intervals i).lo_lt_hi (Fin.last _) s])
    P (fun y ↦ ∀ t, HasClustersIn 𝒰 y.family i₀ t) (fun y ↦ hPopen y) hP
    (fun {a} y ↦ by
      refine (congrArg IsOpen (Set.ext fun t ↦ ?_)).mpr (isOpen_setOf_hasClustersIn 𝒰 y.family hi₀)
      exact ⟨fun h ↦ (hasClustersIn_atParam 𝒰 y i₀ t _).1 (h (stdSimplex.vertex 0)),
        fun h u ↦ (hasClustersIn_atParam 𝒰 y i₀ t u).2 h⟩)
    (fun s y hy _ hthin _ t ↦ hasClustersIn_of_isTotallyDisconnected h𝒰 hcov hi₀
      (isTotallyDisconnected_criticalSlice hi₀ (fun i ↦ by
        simp only [lo, ContinuousMap.coe_mk]
        rw [show y.family.intervals = (atParam x s).family.intervals from hy]
        change _ ≤ (x.family.intervals i).hi 0 s
        linarith [(x.family.intervals i).lo_lt_hi 0 s]) (fun i ↦ by
        simp only [hi, ContinuousMap.coe_mk]
        rw [show y.family.intervals = (atParam x s).family.intervals from hy]
        change (x.family.intervals i).lo (Fin.last _) s ≤ _
        linarith [(x.family.intervals i).lo_lt_hi (Fin.last _) s]) (hthin t)))
    (fun s hs t ↦ (hasClustersIn_atParam 𝒰 x i₀ s t).2 (hbd s hs))
  let y := G b (ContinuousMap.id _) (ContinuousMap.const _ 1)
  let H : CobordismLow.Tower.Deformation x y :=
    ⟨G, fun u r v ↦ hnat u r v, fun u r hr ↦ hfix u r fun t ↦ .inl (hr t), fun {a} u r hr ↦ by
      obtain rfl : r = ContinuousMap.const _ 1 := ContinuousMap.ext hr
      exact (hnat (ContinuousMap.id _) (ContinuousMap.const _ 1) u).symm⟩
  refine ⟨y, H, fun s hs Q hQ t ht r ↦ ?_, fun s _ r ↦ ?_, fun s ↦ ?_,
    IsTracked.of_move Φ hΦ0 (fun u r ↦ hΦ u r) hΦU hN⟩
  · obtain rfl : t = s := ht
    have he : H.member t r = atParam x t :=
      hfix (a := ⦋0⦌) (ContinuousMap.const _ t) (ContinuousMap.const _ r) fun _ ↦ .inr hs
    exact he ▸ hQ
  · have h := hkeep (a := ⦋0⦌) (ContinuousMap.const _ s) (ContinuousMap.const _ r)
      (stdSimplex.vertex 0)
    unfold atParam at h
    rw [hnat] at h
    exact h
  · exact (hasClustersIn_atParam 𝒰 y i₀ s (stdSimplex.vertex 0)).1
      (hgood (ContinuousMap.id _) (ContinuousMap.const _ 1) (fun _ ↦ rfl) s _)

end CobordismGeneral.FramedFunctions
