/-
An open piece and a trivial Y-graph surgery in any cobordism.
-/
import Canon.FiniteTypeFoundations.Cobordism.Basic
import Canon.Lemmas.FiniteTypeFoundations.Topology.OpenSolidTori
import Canon.FiniteTypeFoundations.FiniteType.Surgery
import Canon.Clasper.YSurgery
import Canon.Manifold.OrientedManifold
import Canon.Manifold3.FiniteType
import Canon.Lemmas.Clasper.ExtendOne
import Canon.Lemmas.Clasper.FlatYSurgery
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.Homological

/-!
# A box and a trivial Y-graph in a cobordism

Every cobordism has an oriented open box in its interior, under a patch of its top.  In an open
piece of any space there is a Y-graph with unknotted, unlinked leaves, and surgery along it rel
anything outside the piece gives the space back.  Both are stated in terms of the maps alone.
-/

open AlgebraicTopology Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

variable {g f : ℕ}

/-- The open box under a patch of the top face. -/
def openBox : TopologicalSpace.Opens Space :=
  ⟨{q | q 0 ∈ Ioo (-1) 1 ∧ q 1 ∈ Ioo (1 / 2) 1 ∧ q 2 ∈ Ioo 0 1},
    ((isOpen_Ioo.preimage (by fun_prop)).inter ((isOpen_Ioo.preimage (by fun_prop)).inter
      (isOpen_Ioo.preimage (by fun_prop))))⟩

/-- The open box lies in the half-open one. -/
theorem openBox_subset_patchBox : (openBox : Set Space) ⊆ patchBox :=
  fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.le⟩

/-- The open box is not empty. -/
instance : Nonempty openBox :=
  ⟨⟨!₂[0, 3 / 4, 1 / 2], by refine ⟨?_, ?_, ?_⟩ <;> simp <;> norm_num⟩⟩

/-- The standard orientation of three-space as a manifold. -/
def boxOrientation : Manifold.Orientation (𝓡 3) openBox :=
  (Manifold.Orientation.ofModel (𝓡 3)
    (Orientation.reindex ℝ Space (finCongr finrank_euclideanSpace_fin.symm)
      spaceOrientation)).restrictOpens openBox

/-- Renumbering a frame there and back does nothing. -/
theorem reindex_reindex_finCongr {n m : ℕ} (h : n = m) (o : Orientation ℝ Space (Fin m)) :
    Orientation.reindex ℝ Space (finCongr h)
      (Orientation.reindex ℝ Space (finCongr h.symm) o) = o := by
  subst h
  simp [finCongr_refl, Orientation.reindex_refl]

/-- An open embedding of the half-open box which carries the standard orientation to that of the
cobordism restricts to such an embedding of the open box, read in the charts of the box. -/
theorem Cobordism.box_of_patch (M : Cobordism g f) {ψ : Space → M.carrier}
    {hψ : ContinuousOn ψ patchBox} (hemb : IsOpenEmbedding (patchBox.domRestrict ψ))
    (hor : ∀ q ∈ patchBox, q 2 < 1 → ∃ h : ψ q ∈ TopManifold.manifoldInterior 3 M.carrier,
      HasSimplexClass hψ (ψ q) spaceOrientation
        ((homologyAlong.map ℤ (Subtype.val : TopManifold.manifoldInterior 3 M.carrier → M.carrier)
          continuous_subtype_val Subtype.val_injective ⟨ψ q, h⟩ 3).hom
            (M.orientation.toFun ⟨ψ q, h⟩).val)) :
    IsOpenEmbedding (fun w : openBox => ψ (w : Space)) ∧ ∀ w : openBox,
      ∃ (hg : ContinuousOn ((fun w : openBox => ψ (w : Space)) ∘ (extChartAt (𝓡 3) w).symm)
          (extChartAt (𝓡 3) w).target)
        (h : ψ (w : Space) ∈ TopManifold.manifoldInterior 3 M.carrier),
        HasSimplexClass hg (ψ (w : Space))
          (Orientation.reindex ℝ Space (finCongr finrank_euclideanSpace_fin)
            (boxOrientation.toFun w))
          ((homologyAlong.map ℤ
            (Subtype.val : TopManifold.manifoldInterior 3 M.carrier → M.carrier)
            continuous_subtype_val Subtype.val_injective ⟨ψ (w : Space), h⟩ 3).hom
              (M.orientation.toFun ⟨ψ (w : Space), h⟩).val) := by
  have : T2Space M.carrier := M.isTopologicalManifold.2.1
  let j : openBox → M.carrier := fun w => ψ (w : Space)
  have hj : IsOpenEmbedding j := by
    have hincl : IsOpenEmbedding (fun w : openBox =>
        (⟨(w : Space), openBox_subset_patchBox w.2⟩ : patchBox)) :=
      ⟨IsEmbedding.inclusion openBox_subset_patchBox, by
        rw [show range (fun w : openBox => (⟨(w : Space), openBox_subset_patchBox w.2⟩ : patchBox))
            = Subtype.val ⁻¹' (openBox : Set Space) from range_inclusion openBox_subset_patchBox]
        exact openBox.2.preimage continuous_subtype_val⟩
    exact hemb.comp hincl
  refine ⟨hj, fun w => ?_⟩
  obtain ⟨hint, hκ⟩ := hor _ (openBox_subset_patchBox w.2) w.2.2.2.2
  set T := (extChartAt (𝓡 3) w).target
  have hval : ∀ q ∈ T, (((extChartAt (𝓡 3) w).symm q : openBox) : Space) = q := fun q hq => by
    have h1 := (extChartAt (𝓡 3) w).right_inv hq
    rw [Manifold.extChartAt_opens_apply] at h1
    simpa [chartAt_self_eq] using h1
  have hsub : T ⊆ patchBox := fun q hq =>
    hval q hq ▸ openBox_subset_patchBox ((extChartAt (𝓡 3) w).symm q).2
  have heq : EqOn (j ∘ (extChartAt (𝓡 3) w).symm) ψ T := fun q hq => congrArg ψ (hval q hq)
  have hg : ContinuousOn (j ∘ (extChartAt (𝓡 3) w).symm) T :=
    hj.continuous.comp_continuousOn (continuousOn_extChartAt_symm w)
  refine ⟨hg, hint, ?_⟩
  have hinj : InjOn ψ patchBox := fun a ha b hb h =>
    congrArg Subtype.val (hemb.injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) h)
  have hopenT : IsOpen T := isOpen_extChartAt_target w
  have hwT : (w : Space) ∈ T := by
    have h1 := mem_extChartAt_target (I := 𝓡 3) w
    rw [Manifold.extChartAt_opens_apply] at h1
    simpa [T, chartAt_self_eq] using h1
  have hop : ∀ V ⊆ T, IsOpen V → IsOpen ((j ∘ (extChartAt (𝓡 3) w).symm) '' V) := by
    intro V hVT hV
    rw [(heq.mono hVT).image_eq]
    have : ψ '' V = patchBox.domRestrict ψ '' (Subtype.val ⁻¹' V) := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨⟨q, hsub (hVT hq)⟩, hq, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        exact ⟨q, hq, rfl⟩
    rw [this]
    exact hemb.isOpenMap _ (hV.preimage continuous_subtype_val)
  obtain ⟨κ', -, hκ'⟩ := exists_hasSimplexClass (hg := hg) finrank_euclideanSpace_fin
    (n := 3) (by norm_num) hopenT ((hinj.mono hsub).congr heq.symm) hop hwT spaceOrientation
  have hω : Orientation.reindex ℝ Space (finCongr finrank_euclideanSpace_fin)
      (boxOrientation.toFun w) = spaceOrientation := by
    show Orientation.reindex ℝ Space (finCongr finrank_euclideanSpace_fin)
      (Orientation.reindex ℝ Space (finCongr finrank_euclideanSpace_fin.symm) spaceOrientation) = _
    exact reindex_reindex_finCongr _ _
  rw [hω]
  have hx : (j ∘ (extChartAt (𝓡 3) w).symm) (w : Space) = j w := heq hwT
  revert hκ' κ'
  rw [hx]
  intro κ' hκ'
  obtain ⟨a', ha', t', b', ht', h', hb', hω', hc'⟩ := hκ'
  obtain ⟨a, ha, t, b, ht, h, hb, hωb, hc⟩ := hκ
  refine ⟨a', ha', t', b', ht', h', hb', hω', ?_⟩
  have hp' : SingularSimplex.affine a' t' = (w : Space) :=
    hinj (hsub (ha' t')) (hsub hwT) ((heq (ha' t')).symm.trans h')
  have hp : SingularSimplex.affine a t = (w : Space) := hinj (ha t) (hsub hwT) h
  have hsame : affineSimplexOn hg a' ha' = affineSimplexOn hψ a' (fun s => hsub (ha' s)) := by
    unfold affineSimplexOn
    congr 1
    exact ContinuousMap.ext fun s => heq (ha' s)
  rw [hsame, ← hc]
  have key := (homologousRel_affineSimplexOn hψ (Filter.mem_of_superset (hopenT.mem_nhds hwT) hsub)
    (fun q hq hqx => hinj hq (hsub hwT) hqx) a a' ha (fun s => hsub (ha' s)) t t' ht ht' hp hp'
    b b' hb hb').1 (hωb.trans hω'.symm)
  refine (relChainClass_eq_of_homologousRel ?_ key).symm
  refine singularChainBoundary_single_affineSimplexOn_mem_compl hinj a ha b hb 1 ?_
  rw [singleton_subset_iff]
  exact ⟨_, affine_mem_openSimplex a ht, h⟩

/-- Every cobordism has the open box in its interior, embedded by a chart which carries the
standard orientation to that of the cobordism. -/
theorem Cobordism.exists_box (M : Cobordism g f) :
    ∃ j : openBox → M.carrier, IsOpenEmbedding j ∧ ∀ w : openBox,
      ∃ (hg : ContinuousOn (j ∘ (extChartAt (𝓡 3) w).symm) (extChartAt (𝓡 3) w).target)
        (h : j w ∈ TopManifold.manifoldInterior 3 M.carrier),
        HasSimplexClass hg (j w)
          (Orientation.reindex ℝ Space (finCongr finrank_euclideanSpace_fin)
            (boxOrientation.toFun w))
          ((homologyAlong.map ℤ
            (Subtype.val : TopManifold.manifoldInterior 3 M.carrier → M.carrier)
            continuous_subtype_val Subtype.val_injective ⟨j w, h⟩ 3).hom
              (M.orientation.toFun ⟨j w, h⟩).val) := by
  obtain ⟨ψ, hψ, hemb, -, hor⟩ := M.preservesBoundaryOrientation
  exact ⟨_, M.box_of_patch hemb hor⟩

/-- Transport: a regluing of the model space which is the identity outside a compact set gives
a surgery of every space in which the model lies as an open piece off the parametrised part,
with that space as the result. -/
theorem isSurgeryRelBoundary_self_of_exchange {X M : Type} [TopologicalSpace M] [T2Space M]
    {ι : Type} {κ ν : ι → ℝ × ℂ → ℝ × ℂ} {F : ℝ × ℂ → ℝ × ℂ}
    (hF : Clasper.IsTubeExchange (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex) κ ν F)
    (hc : IsCompact (Clasper.GraphClasper.tubeCores κ)) {K : Set (ℝ × ℂ)} (hK : IsCompact K)
    (hFK : ∀ q, q ∉ K → F q = q) {J : ℝ × ℂ → M} (hJ : IsOpenEmbedding J)
    (hJF : IsOpenEmbedding ((Clasper.GraphClasper.tubeCores κ)ᶜ.domRestrict (J ∘ F)))
    (hκ : IsOpenSolidTori fun i => J ∘ κ i) (hν : IsOpenSolidTori fun i => J ∘ ν i)
    (m : X → M) (hm : ∀ x, m x ∉ range J) :
    IsSurgeryRelBoundary (fun i => J ∘ κ i) m m := by
  obtain ⟨-, hinjF, -, -, -, -, hcore, hcov, hglue⟩ := hF
  set C := Clasper.GraphClasper.tubeCores κ
  have hcores : Clasper.GraphClasper.tubeCores (fun i => J ∘ κ i) = J '' C :=
    Clasper.GraphClasper.tubeCores_comp κ J
  set φ : M → M := Function.extend J (J ∘ F) id
  have hφJ : ∀ q, φ (J q) = J (F q) := hJ.injective.extend_apply _ _
  have hφout : ∀ y, y ∉ range J → φ y = y := fun y hy => Function.extend_apply' _ _ _ hy
  have hφid : ∀ y, y ∉ J '' K → φ y = y := by
    intro y hy
    by_cases hyr : y ∈ range J
    · obtain ⟨q, rfl⟩ := hyr
      rw [hφJ, hFK q fun h => hy ⟨q, h, rfl⟩]
    · exact hφout y hyr
  have hcl : IsClosed (J '' K) := (hK.image hJ.continuous).isClosed
  have hclC : IsClosed (J '' C) := (hc.image hJ.continuous).isClosed
  have hmemC : ∀ q, J q ∈ (J '' C)ᶜ → q ∈ Cᶜ := fun q h hq => h ⟨q, hq, rfl⟩
  have hJFcont : ContinuousOn (J ∘ F) Cᶜ :=
    continuousOn_iff_continuous_domRestrict.2 hJF.continuous
  refine ⟨hκ, fun x => hcores ▸ fun h => hm x (image_subset_range _ _ h), φ, fun i => J ∘ ν i, ⟨?_, hν, ?_, ?_,
    fun i t θ r hr => (hφJ _).trans (congrArg J (hglue i t θ r hr))⟩, fun x => hφout _ (hm x)⟩
  · rw [hcores]
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
    · refine continuousOn_iff_continuous_domRestrict.1 fun y hy => ?_
      by_cases hyr : y ∈ range J
      · obtain ⟨q, rfl⟩ := hyr
        have h1 : ContinuousAt (φ ∘ J) q :=
          (hJFcont.continuousAt (hc.isClosed.isOpen_compl.mem_nhds (hmemC q hy))).congr
            (Filter.Eventually.of_forall fun z => (hφJ z).symm)
        have h2 : ContinuousAt φ (J q) := by
          rw [ContinuousAt, ← hJ.map_nhds_eq, Filter.tendsto_map'_iff]
          exact h1
        exact h2.continuousWithinAt
      · refine (continuousAt_id.congr ?_).continuousWithinAt
        filter_upwards [hcl.isOpen_compl.mem_nhds fun ⟨q, _, hq⟩ => hyr ⟨q, hq⟩] with z hz
        exact (hφid z hz).symm
    · rintro ⟨y, hy⟩ ⟨y', hy'⟩ h
      change φ y = φ y' at h
      apply Subtype.ext
      by_cases hyr : y ∈ range J
      · obtain ⟨q, rfl⟩ := hyr
        by_cases hyr' : y' ∈ range J
        · obtain ⟨q', rfl⟩ := hyr'
          rw [hφJ, hφJ] at h
          exact congrArg J (hinjF (hmemC q hy) (hmemC q' hy') (hJ.injective h))
        · rw [hφJ, hφout y' hyr'] at h
          exact absurd ⟨_, h⟩ hyr'
      · by_cases hyr' : y' ∈ range J
        · obtain ⟨q', rfl⟩ := hyr'
          rw [hφJ, hφout y hyr] at h
          exact absurd ⟨_, h.symm⟩ hyr
        · rwa [hφout y hyr, hφout y' hyr'] at h
    · intro V hV
      obtain ⟨V', hV', rfl⟩ := isOpen_induced_iff.1 hV
      rw [isOpen_iff_mem_nhds]
      rintro _ ⟨⟨y, hy⟩, hyV, rfl⟩
      refine (show _ ∈ 𝓝 (φ y) from ?_)
      by_cases hyr : y ∈ range J
      · obtain ⟨q, rfl⟩ := hyr
        have ho := hJF.isOpenMap _ ((hV'.preimage hJ.continuous).preimage continuous_subtype_val)
        refine Filter.mem_of_superset (ho.mem_nhds ⟨⟨q, hmemC q hy⟩, hyV, (hφJ q).symm⟩) ?_
        rintro _ ⟨⟨q', hq'⟩, hq'V, rfl⟩
        exact ⟨⟨J q', fun ⟨z, hz, e⟩ => hq' (hJ.injective e ▸ hz)⟩, hq'V, hφJ q'⟩
      · have hyK : y ∉ J '' K := fun ⟨q, _, hq⟩ => hyr ⟨q, hq⟩
        have hyW : φ y ∈ (V' ∩ (J '' C)ᶜ) ∩ (J '' K)ᶜ := by
          rw [hφid y hyK]
          exact ⟨⟨hyV, hy⟩, hyK⟩
        refine Filter.mem_of_superset
          (((hV'.inter hclC.isOpen_compl).inter hcl.isOpen_compl).mem_nhds hyW) ?_
        rintro z ⟨⟨hzV, hzC⟩, hzK⟩
        exact ⟨⟨z, hzC⟩, hzV, hφid z hzK⟩
  · rw [hcores]
    rintro i t ⟨y, hy, h⟩
    by_cases hyr : y ∈ range J
    · obtain ⟨q, rfl⟩ := hyr
      rw [hφJ] at h
      exact hcore i t ⟨q, hmemC q hy, hJ.injective h⟩
    · rw [hφout y hyr] at h
      exact hyr ⟨_, h.symm⟩
  · rw [hcores]
    refine eq_univ_of_forall fun y => ?_
    by_cases hyr : y ∈ range J
    · obtain ⟨q, rfl⟩ := hyr
      rcases hcov.ge (mem_univ q) with ⟨q', hq', rfl⟩ | hq
      · exact Or.inl ⟨J q', fun ⟨z, hz, e⟩ => hq' (hJ.injective e ▸ hz), hφJ q'⟩
      · obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hq
        exact Or.inr (mem_iUnion.2 ⟨i, z, hz, rfl⟩)
    · exact Or.inl ⟨y, fun ⟨q, _, hq⟩ => hyr ⟨q, hq⟩, hφout y hyr⟩

/-- In a non-empty open piece of a space there is a Y-graph with unknotted, unlinked leaves,
and surgery along it, rel anything outside the piece, gives the space back. -/
theorem exists_trivial_yGraph_of_isOpenEmbedding {W : Manifold.OrientedManifold.{0} (𝓡 3)}
    {X M : Type} [TopologicalSpace M] [T2Space M] {ι : W.carrier → M} (hι : IsOpenEmbedding ι)
    (m : X → M) (hm : ∀ x, m x ∉ range ι) (w : W.carrier) :
    ∃ (G : Clasper.GraphClasper W.orientation (∅ : Set W.carrier))
      (U : Set W.carrier) (κ : Fin G.numEdges × Bool → ℝ × ℂ → W.carrier),
      G.IsYGraph ∧ G.IsSurgeryTube U κ ∧ IsSurgeryRelBoundary (fun i => ι ∘ κ i) m m := by
  obtain ⟨j, hj, hinj, hor, -⟩ := Clasper.exists_modelEmbedding W.orientation w
  have hint : ∀ x, j x ∈ (𝓡 3).interior W.carrier := fun x => by
    rw [ModelWithCorners.interior_eq_univ]
    exact Set.mem_univ _
  have hT := (Clasper.isSurgeryTube_flatY_slotTube (γ := ∅) (hl := fun _ _ _ => id)
    (hn := fun _ _ => id)).map (o' := W.orientation) hj hinj hor hint
      (γ' := (∅ : Set W.carrier)) (fun _ => Iff.rfl)
  obtain ⟨F, K, hK, hFK, hF⟩ := Clasper.exists_isTubeExchange_slotTube
  have hcon : IsConnected ((Clasper.flatY ∅ (fun _ _ _ => id) (fun _ _ => id)).map
      W.orientation (∅ : Set W.carrier) j hj hinj hor hint
        (fun _ => Iff.rfl)).carrier := by
    rw [Clasper.GraphClasper.carrier_map]
    exact Clasper.isConnected_flatY_carrier.image _ hj.continuous.continuousOn
  refine ⟨_, _, _, ⟨rfl, rfl, rfl, hcon⟩, hT, ?_⟩
  · have hjo : IsOpenEmbedding j := by
      have h := Clasper.isOpenEmbedding_domRestrict_of_injOn isOpen_univ
        hj.continuous.continuousOn hinj.injOn
      exact h.comp (Homeomorph.Set.univ (ℝ × ℂ)).symm.isOpenEmbedding
    have hc := (Clasper.isSurgeryTube_flatY_slotTube (γ := ∅) (hl := fun _ _ _ => id)
      (hn := fun _ _ => id)).isCompact_tubeCores
    have hjF := Clasper.isOpenEmbedding_domRestrict_of_injOn (χ := j ∘ F) hc.isClosed.isOpen_compl
      (hj.continuous.comp_continuousOn hF.1.continuousOn)
      (hinj.injOn.comp hF.2.1 (mapsTo_univ _ _))
    have : IsManifold (𝓡 3) 1 W.carrier := IsManifold.of_le (n := ∞) (by simp)
    exact isSurgeryRelBoundary_self_of_exchange hF hc hK hFK
      (hι.comp hjo) (hι.comp hjF) (isOpenSolidTori_comp_of_isFramedTubes hT.isFramedTubes hι)
      (isOpenSolidTori_comp_of_isTubeExchange hF hj.continuous hinj hι) m
      fun x hx => hm x (range_comp_subset_range _ _ hx)

/-- Surgery along no solid torus gives the space back. -/
theorem isSurgeryRelBoundary_self_of_isEmpty {ι X M : Type*} [TopologicalSpace M] [IsEmpty ι]
    (κ : ι → ℝ × ℂ → M) (m : X → M) : IsSurgeryRelBoundary κ m m := by
  have hc : Clasper.GraphClasper.tubeCores κ = ∅ := iUnion_of_empty _
  refine ⟨⟨isEmptyElim, isEmptyElim⟩, fun x => hc ▸ notMem_empty _, id, fun i => isEmptyElim i,
    ⟨?_, ⟨isEmptyElim, isEmptyElim⟩, isEmptyElim, ?_, isEmptyElim⟩, fun _ => rfl⟩
  · rw [hc, compl_empty]
    exact (Homeomorph.Set.univ M).isOpenEmbedding
  · rw [hc, compl_empty, iUnion_of_empty, union_empty, image_id]

/-- Surgery does not depend on how the solid tori are numbered. -/
theorem IsSurgeryRelBoundary.reindex {ι ι' X M M' : Type*} [TopologicalSpace M]
    [TopologicalSpace M'] {κ : ι → ℝ × ℂ → M} {m : X → M} {m' : X → M'} (e : ι' ≃ ι)
    (h : IsSurgeryRelBoundary κ m m') : IsSurgeryRelBoundary (fun i => κ (e i)) m m' := by
  obtain ⟨hκ, hoff, φ, ν, ⟨hemb, hν, hcore, hcov, hglue⟩, hm⟩ := h
  have hcores : Clasper.GraphClasper.tubeCores (fun i => κ (e i)) =
      Clasper.GraphClasper.tubeCores κ :=
    e.surjective.iUnion_comp fun x => range fun t : ℝ => κ x (t, 0)
  refine ⟨hκ.reindex e.injective, hcores.symm ▸ hoff, φ, fun i => ν (e i), ⟨?_, hν.reindex e.injective, ?_, ?_,
    fun i => hglue (e i)⟩, hm⟩
  · rwa [hcores]
  · intro i s
    rw [hcores]
    exact hcore _ s
  · rw [hcores, e.surjective.iUnion_comp fun x => ν x '' (univ ×ˢ Metric.ball (0 : ℂ) 1)]
    exact hcov

/-- The one member of a family indexed by the whole of `Fin 1` stands for the family. -/
def finOneSigmaEquiv (β : Fin 1 → Type) :
    (Σ i : (Finset.univ : Finset (Fin 1)), β i) ≃ β 0 where
  toFun x := (Subsingleton.elim (x.1 : Fin 1) 0) ▸ x.2
  invFun b := ⟨⟨0, Finset.mem_univ _⟩, b⟩
  left_inv := fun ⟨⟨i, hi⟩, b⟩ => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl
  right_inv _ := rfl

/-- Surgery along one member is surgery along the family which consists of it. -/
theorem IsSurgeryRelBoundary.finOne {X W M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
    {β : Fin 1 → Type} {κ : ∀ i, β i → ℝ × ℂ → W} {j : W → M} {m : X → M} {m' : X → M'}
    (h : IsSurgeryRelBoundary (fun b => j ∘ κ 0 b) m m') :
    IsSurgeryRelBoundary (fun x : (Σ i : (Finset.univ : Finset (Fin 1)), β i) => j ∘ κ x.1 x.2)
      m m' := by
  have e : (fun x : (Σ i : (Finset.univ : Finset (Fin 1)), β i) => j ∘ κ x.1 x.2) =
      fun x => j ∘ κ 0 (finOneSigmaEquiv β x) := by
    funext ⟨⟨i, hi⟩, b⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl
  rw [e]
  exact h.reindex (finOneSigmaEquiv β)

end FiniteTypeFoundations

end
