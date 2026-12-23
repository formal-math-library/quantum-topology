/-
A move on one factor of a composite of string links is a move on the composite.
-/
import Canon.Clasper.AEquivalence
import Canon.Lemmas.Clasper.GraphAtlas
import Canon.Lemmas.Clasper.GraphTransport
import Canon.Lemmas.Clasper.HalfSqueeze
import Canon.Lemmas.Clasper.SurgeryLink
import Canon.Lemmas.Clasper.SurgeryStage
import Canon.Lemmas.Surface.DiscBoundaryArcs

/-!
# Composition of string links and moves

A surgery on a graph clasper for one of two string links, squeezed into its half of the thickened
surface and extended by the identity, is a surgery on their composite along a graph clasper of
the same `A`-degree.

## Main results

* `Clasper.GraphClasper.exists_isSurgeryMap_image`: transport of a surgery along an embedding
  that carries interior points to interior points.
* `Clasper.IsComposition.exists_isSurgery_lower`, `Clasper.IsComposition.exists_isSurgery_upper`,
  and `Clasper.IsComposition.exists_isSurgery_lower_isSimple`,
  `Clasper.IsComposition.exists_isSurgery_upper_isSimple` for claspers whose disk-leaves meet the
  link once.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Clasper

section Transport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [T2Space M']
  [ChartedSpace H' M'] [IsManifold I' 1 M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'} {γ : Set M} {γ' : Set M'}

/-- An embedding carries components of a set onto components of its image, so that the image
clasper has the same count of disk-leaves and nodes at the image of each point. -/
theorem componentADegree_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {j : X → Y} (hj : Topology.IsEmbedding j) {s : Set X} {nd nn : ℕ} (D : Fin nd → Set X)
    (V : Fin nn → Set X) {x : X} (hx : x ∈ s) :
    componentADegree (j '' s) (fun d => j '' D d) (fun v => j '' V v) (j x) =
      componentADegree s D V x := by
  unfold componentADegree
  simp only [← Surface.DiscBoundary.image_connectedComponentIn_of_isEmbedding hj hx,
    image_subset_image_iff hj.injective]

namespace GraphClasper

omit [TopologicalSpace M'] [T2Space M'] in
/-- The image under an embedding of a disk-leaf keeps its meeting points with the link, where
the embedding pulls one link back to the other on the interior. -/
theorem image_diskLeaf_inter {j : M → M'} (G : GraphClasper o γ)
    (hγ : ∀ q ∈ I.interior M, (j q ∈ γ' ↔ q ∈ γ)) (d : Fin G.numDiskLeaves) :
    j '' G.diskLeaf d ∩ γ' = j '' (G.diskLeaf d ∩ γ) := by
  obtain ⟨ends, twist, χ, -, hint, -, hd, -⟩ := G.exists_atlas'
  have hD : G.diskLeaf d ⊆ I.interior M := by
    rw [hd d]
    rintro _ ⟨p, hp, rfl⟩
    exact (hint (Sum.inr (Sum.inl d)) p (stdDisc_subset_diskLeafDomain hp)).1
  ext y
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, hy⟩
    exact ⟨q, ⟨hq, (hγ q (hD hq)).1 hy⟩, rfl⟩
  · rintro ⟨q, ⟨hq, hqγ⟩, rfl⟩
    exact ⟨⟨q, hq, rfl⟩, (hγ q (hD hq)).2 hqγ⟩

/-- **Transport of a surgery.**  Let `j` be a smooth embedding which on the interior preserves
orientation, has interior values and a smooth local inverse, and pulls `γ'` back to `γ` there.
The image of a surgery map of a graph clasper for `γ`, extended by the identity, realises surgery
on a graph clasper for `γ'` with the same `A`-degree, admissible if the first one is, and a tree,
strict or simple, with as many nodes, if the first one is. -/
theorem exists_isSurgeryMap_image {G : GraphClasper o γ} {f : M → M} (hf : G.IsSurgeryMap f)
    {j : M → M'} {k : M' → M} (hj : ContMDiff I I' ∞ j) (hemb : Topology.IsEmbedding j)
    (hor : ∀ q ∈ I.interior M, o.PreservesAt o' j q)
    (hint : ∀ q ∈ I.interior M, j q ∈ I'.interior M')
    (hk : ∀ q ∈ I.interior M, ContMDiffAt I' I ∞ k (j q) ∧ k (j q) = q ∧
      ∀ᶠ z in 𝓝 (j q), j (k z) = z)
    (hγ : ∀ q ∈ I.interior M, (j q ∈ γ' ↔ q ∈ γ)) :
    ∃ G' : GraphClasper o' γ', G'.IsSurgeryMap (extend j (j ∘ f) id) ∧
      (G.IsAdmissible → G'.IsAdmissible) ∧ G'.aDegree = G.aDegree ∧
      ((G.IsTree → G'.IsTree) ∧ (G.IsStrict → G'.IsStrict) ∧ (G.IsSimple → G'.IsSimple)) ∧
      G'.numNodes = G.numNodes := by
  have hfix : ∀ p ∈ I.boundary M, f p = p := fun p hp => hf.apply_of_mem_boundary hp
  obtain ⟨N, κ, ν, hκ, ⟨K, hK, hKN, hid⟩, hreg⟩ := isSurgeryMap_iff_exists_isTubeExchange.1 hf
  obtain ⟨hsm, hfinj, hfor, hνs, hνo, hνinj, hcore, hcov, hglue⟩ := hreg
  have hNint : N ⊆ I.interior M := by
    obtain ⟨ends, twist, χ, ⟨-, hi, -⟩, hN, -⟩ := hκ
    rw [hN]
    rintro p hp
    obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hp
    exact (hi c q hq).1
  have hcoreint : tubeCores κ ⊆ I.interior M := hκ.tubeCores_subset_interior
  have hbdcore : ∀ p ∈ I.boundary M, p ∉ tubeCores κ := fun p hp hc => by
    have h1 := hcoreint hc
    rw [← ModelWithCorners.compl_boundary] at h1
    exact h1 hp
  -- interior points keep interior values
  have hfint : ∀ q ∈ I.interior M, q ∉ tubeCores κ → f q ∈ I.interior M := by
    intro q hq hqc
    rw [← ModelWithCorners.compl_boundary] at hq ⊢
    intro hb
    exact hq (hfinj (hbdcore _ hb) hqc (hfix _ hb) ▸ hb)
  have hνint : ∀ x, ∀ p ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1, ν x p ∈ I.interior M := by
    rintro x ⟨s, v⟩ ⟨-, hv⟩
    rw [Metric.mem_ball, dist_zero_right] at hv
    by_cases h0 : v = 0
    · subst h0
      rw [← ModelWithCorners.compl_boundary]
      exact fun hb => hcore x s ⟨_, hbdcore _ hb, hfix _ hb⟩
    · have hr : ‖v‖ ∈ Ioo (0 : ℝ) 1 := ⟨norm_pos_iff.2 h0, hv⟩
      have e := hglue x (Complex.arg v) (-s) ‖v‖ hr
      rw [neg_neg, Complex.norm_mul_exp_arg_mul_I] at e
      rw [← e]
      have hw : ‖(‖v‖ : ℂ) * Complex.exp (((-s : ℝ) : ℂ) * Complex.I)‖ = ‖v‖ := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_norm]
      refine hfint _ ?_ ?_
      · obtain ⟨ends, twist, χ, ⟨-, hi, -⟩, -, hκ'⟩ := hκ
        obtain ⟨y, rfl⟩ := ends.surjective x
        rw [hκ' y _ _ (hw.le.trans hv.le)]
        exact (hi _ _ (slotRot_stdTube_mem_chartDomain_of_norm_le_two y _
          (hw.le.trans (by linarith)))).1
      · intro hc
        obtain ⟨x', t', he⟩ := mem_iUnion.1 hc
        have h2 := hκ.isFramedTubes
        exact h0 (norm_eq_zero.1 (hw ▸ norm_eq_zero.2
          ((h2.2.2.2 x x' _
            ⟨mem_univ _, by rw [Metric.mem_closedBall, dist_zero_right, hw]; linarith⟩ _
            ⟨mem_univ _, Metric.mem_closedBall_self zero_le_one⟩).1 he.symm).2.1))
  set f' : M' → M' := extend j (j ∘ f) id
  have hf'j : ∀ q, f' (j q) = j (f q) := fun q => hemb.injective.extend_apply _ _ q
  have hf'out : ∀ y, y ∉ range j → f' y = y := fun y hy => extend_apply' _ _ _ hy
  have hf'K : ∀ y, y ∉ j '' K → f' y = y := by
    intro y hy
    by_cases hr : y ∈ range j
    · obtain ⟨q, rfl⟩ := hr
      rw [hf'j, hid q fun hq => hy ⟨q, hq, rfl⟩]
    · exact hf'out y hr
  have hnear : ∀ y, y ∉ j '' K → f' =ᶠ[𝓝 y] id := fun y hy => by
    filter_upwards [(hK.image hj.continuous).isClosed.isOpen_compl.mem_nhds hy] with z hz
      using hf'K z hz
  have hcores : tubeCores (fun x => j ∘ κ x) = j '' tubeCores κ := tubeCores_comp κ j
  have hmemc : ∀ q, j q ∉ j '' tubeCores κ ↔ q ∉ tubeCores κ := fun q => by
    rw [hemb.injective.mem_set_image]
  have hopen : IsOpen (tubeCores κ)ᶜ := by
    have : ∀ p ∈ (tubeCores κ)ᶜ, (tubeCores κ)ᶜ ∈ 𝓝 p := fun p hp => by
      have hcl : IsClosed (j '' tubeCores κ) :=
        (hκ.isCompact_tubeCores.image hj.continuous).isClosed
      filter_upwards [hj.continuous.continuousAt (hcl.isOpen_compl.mem_nhds ((hmemc p).2 hp))]
        with z hz using (hmemc z).1 hz
    exact isOpen_iff_mem_nhds.2 this
  have hball : IsOpen ((univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1) :=
    isOpen_univ.prod Metric.isOpen_ball
  have hfAt : ∀ q ∈ (tubeCores κ)ᶜ, ContMDiffAt I I ∞ f q := fun q hq =>
    hsm.contMDiffAt (hopen.mem_nhds hq)
  have hf'At : ∀ y ∉ j '' tubeCores κ, ContMDiffAt I' I' ∞ f' y := by
    intro y hy
    by_cases hyK : y ∈ j '' K
    · obtain ⟨q, hqK, rfl⟩ := hyK
      obtain ⟨hks, hkq, hkr⟩ := hk q (hNint (hKN hqK))
      have h1 : ContMDiffAt I' I' ∞ (fun z => j (f (k z))) (j q) := by
        refine (hj (f (k (j q)))).comp (j q) (ContMDiffAt.comp (j q) ?_ hks)
        rw [hkq]
        exact hfAt q ((hmemc q).1 hy)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hkr] with z hz
      conv_lhs => rw [← hz]
      exact hf'j _
    · exact contMDiffAt_id.congr_of_eventuallyEq (hnear y hyK)
  let G' : GraphClasper o' γ' := G.mapOn o' γ' j (I.interior M) ⟨N, κ, hκ, hNint⟩
    (fun q _ => hj q) hemb.injective.injOn hor hint hγ
  have hG'c : G'.carrier = j '' G.carrier := G.carrier_mapOn _ _ _ _ _ _
  have hadm : G.IsAdmissible → G'.IsAdmissible := fun hadm y hy => by
    rw [hG'c] at hy ⊢
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨d, hd⟩ := hadm x hx
    refine ⟨d, ?_⟩
    rw [← Surface.DiscBoundary.image_connectedComponentIn_of_isEmbedding hemb hx]
    exact image_mono hd
  refine ⟨G', isSurgeryMap_iff_exists_isTubeExchange.2 ⟨j '' N, fun x => j ∘ κ x,
    fun x => j ∘ ν x, hκ.mapOn _ _ _ _ _ hNint,
    ⟨j '' K, hK.image hj.continuous, image_mono hKN, hf'K⟩, ?_⟩, hadm, ?_,
    ⟨fun ⟨hconn, hsc⟩ => ?_, fun h => ⟨hadm h.1, h.2⟩, fun hsimp d => ?_⟩, rfl⟩
  · show IsTubeExchange o' (fun x : Fin G.numEdges × Bool => j ∘ κ x)
      (fun x : Fin G.numEdges × Bool => j ∘ ν x) f'
    unfold IsTubeExchange IsTubeRegluing
    rw [hcores]
    refine ⟨fun y hy => (hf'At y hy).contMDiffWithinAt, ?_, ?_,
      fun x => hj.comp_contMDiffOn (hνs x), ?_, ?_, ?_, ?_, ?_⟩
    · intro y hy y' hy' e
      by_cases hr : y ∈ range j
      · obtain ⟨q, rfl⟩ := hr
        by_cases hr' : y' ∈ range j
        · obtain ⟨q', rfl⟩ := hr'
          rw [hf'j, hf'j] at e
          rw [hfinj ((hmemc q).1 hy) ((hmemc q').1 hy') (hemb.injective e)]
        · rw [hf'j, hf'out y' hr'] at e
          exact absurd ⟨_, e⟩ hr'
      · by_cases hr' : y' ∈ range j
        · obtain ⟨q', rfl⟩ := hr'
          rw [hf'j, hf'out y hr] at e
          exact absurd ⟨_, e.symm⟩ hr
        · rwa [hf'out y hr, hf'out y' hr'] at e
    · intro y hy
      by_cases hyK : y ∈ j '' K
      · obtain ⟨q, hqK, rfl⟩ := hyK
        have hq := (hmemc q).1 hy
        have hqi := hNint (hKN hqK)
        have d1 : MDifferentiableAt I I f q := (hfAt q hq).mdifferentiableAt (by simp)
        have p1 : o.PreservesAt o' (j ∘ f) q :=
          Manifold.Orientation.PreservesAt.comp (hor (f q) (hfint q hqi hq)) (hfor q hq)
            (hj.mdifferentiableAt (by simp)) d1
        exact Manifold.Orientation.PreservesAt.of_comp_right (hor q hqi)
          (p1.congr_of_eventuallyEq (Eventually.of_forall fun z => (hf'j z).symm))
          ((hf'At _ hy).mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp))
      · exact (Manifold.Orientation.preservesAt_id o' y).congr_of_eventuallyEq
          (hnear y hyK).symm
    · intro x q hq
      exact Manifold.Orientation.PreservesAt.comp (hor _ (hνint x q hq)) (hνo x q hq)
        (hj.mdifferentiableAt (by simp))
        (((hνs x).contMDiffAt (hball.mem_nhds hq)).mdifferentiableAt (by simp))
    · intro x x' q hq q' hq'
      exact hemb.injective.eq_iff.trans (hνinj x x' q hq q' hq')
    · rintro x s ⟨y, hy, hys⟩
      by_cases hr : y ∈ range j
      · obtain ⟨q, rfl⟩ := hr
        rw [hf'j] at hys
        exact hcore x s ⟨q, (hmemc q).1 hy, hemb.injective hys⟩
      · rw [hf'out y hr] at hys
        exact hr ⟨_, hys.symm⟩
    · refine eq_univ_of_forall fun y => ?_
      by_cases hr : y ∈ range j
      · obtain ⟨q, rfl⟩ := hr
        rcases (hcov ▸ mem_univ q : q ∈ f '' (tubeCores κ)ᶜ ∪ _) with ⟨q', hq', rfl⟩ | hq
        · exact Or.inl ⟨j q', (hmemc q').2 hq', hf'j q'⟩
        · obtain ⟨x, p, hp, rfl⟩ := mem_iUnion.1 hq
          exact Or.inr (mem_iUnion.2 ⟨x, p, hp, rfl⟩)
      · exact Or.inl ⟨y, fun ⟨q, _, hq⟩ => hr ⟨q, hq⟩, hf'out y hr⟩
    · intro x t φ r hr
      show f' (j (κ x _)) = j (ν x _)
      rw [hf'j, hglue x t φ r hr]
  · unfold GraphClasper.aDegree minComponentADegree
    rw [hG'c, image_image]
    exact congrArg sInf (image_congr fun x hx => componentADegree_image hemb _ _ hx)
  · refine ⟨hG'c ▸ hconn.image _ hj.continuous.continuousOn, ?_⟩
    have e : ((⋃ v, G'.node v) ∪ ⋃ e, G'.edge e) = j '' ((⋃ v, G.node v) ∪ ⋃ e, G.edge e) := by
      rw [image_union, image_iUnion, image_iUnion]
      rfl
    rw [e]
    exact (hemb.homeomorphImage ((⋃ v, G.node v) ∪ ⋃ e, G.edge e)).symm.toHomotopyEquiv
      |>.simplyConnectedSpace
  · obtain ⟨x, hx⟩ := hsimp d
    refine ⟨j x, ?_⟩
    show j '' G.diskLeaf d ∩ γ' = {j x}
    rw [image_diskLeaf_inter G hγ d, hx, image_singleton]

end GraphClasper

end Transport

/-! ### Composites of string links -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [T2Space S] [ChartedSpace H S] [IsManifold I 1 S] {o : Manifold.Orientation I S} {n : ℕ}
  {x : Fin n → S} {γ γ' δ γ₁ : StringLink I x}

/-- A surgery map of the thickened surface squeezed into one half and extended by the identity
realises surgery on a clasper of the same `A`-degree for every set which pulls back there. -/
theorem exists_isSurgeryMap_halfMap {A B : Set (S × unitInterval)}
    {G : GraphClasper (o.prod (Manifold.Orientation.icc 0 1)) A}
    {f : S × unitInterval → S × unitInterval}
    (hf : G.IsSurgeryMap f) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) (1 / 2))
    (hAB : ∀ q ∈ (I.prod (𝓡∂ 1)).interior (S × unitInterval), (halfMap a q ∈ B ↔ q ∈ A)) :
    ∃ G' : GraphClasper (o.prod (Manifold.Orientation.icc 0 1)) B,
      G'.IsSurgeryMap (extend (halfMap a) (halfMap a ∘ f) id) ∧
      (G.IsAdmissible → G'.IsAdmissible) ∧ G'.aDegree = G.aDegree ∧
      ((G.IsTree → G'.IsTree) ∧ (G.IsStrict → G'.IsStrict) ∧ (G.IsSimple → G'.IsSimple)) ∧
      G'.numNodes = G.numNodes := by
  refine GraphClasper.exists_isSurgeryMap_image hf (contMDiff_halfMap ha) (isEmbedding_halfMap ha)
    (fun q hq => preservesAt_halfMap o ha hq) (fun q hq => halfMap_mem_interior ha hq)
    (k := fun z => (z.1, projIcc (0 : ℝ) 1 zero_le_one (2 * ((z.2 : ℝ) - a)))) (fun q hq => ?_) hAB
  have hq2 := snd_mem_Ioo_of_mem_interior hq
  have hval : (2 * (((halfMap a q).2 : ℝ) - a)) = (q.2 : ℝ) := by
    rw [coe_snd_halfMap ha]; ring
  refine ⟨?_, Prod.ext rfl (by rw [hval, projIcc_val]), ?_⟩
  · refine contMDiffAt_fst.prodMk ?_
    have h1 : ContMDiffAt (I.prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
        (fun z : S × unitInterval => 2 * ((z.2 : ℝ) - a)) (halfMap a q) :=
      ((contDiff_const.mul (contDiff_id.sub contDiff_const)).contMDiff
        (f := fun t : ℝ => 2 * (t - a))).contMDiffAt.comp _
        ((contMDiff_subtypeVal_Icc.comp contMDiff_snd).contMDiffAt)
    refine ContMDiffAt.comp (halfMap a q) (g := projIcc (0 : ℝ) 1 zero_le_one) ?_ h1
    rw [hval]
    exact ((contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := ∞)) _ q.2.2).contMDiffAt
      (Icc_mem_nhds hq2.1 hq2.2)
  · have hc : ContinuousAt (fun z : S × unitInterval => 2 * ((z.2 : ℝ) - a)) (halfMap a q) := by
      fun_prop
    have hm : Ioo (0 : ℝ) 1 ∈ 𝓝 (2 * (((halfMap a q).2 : ℝ) - a)) :=
      hval.symm ▸ Ioo_mem_nhds hq2.1 hq2.2
    filter_upwards [hc hm] with z hz
    refine Prod.ext rfl (Subtype.ext ?_)
    rw [coe_snd_halfMap ha]
    simp only
    rw [projIcc_of_mem _ ⟨hz.1.le, hz.2.le⟩]
    ring

/-- **A surgery on the first factor is a surgery on the composite**, along a clasper of the same
`A`-degree, admissible or simple if the first one is, and its result is a composite of the result
and the second factor. -/
theorem IsComposition.exists_isSurgery_lower_isSimple (hc : IsComposition γ γ' δ)
    {G : GraphClasper (o.prod (Manifold.Orientation.icc 0 1)) γ.carrier}
    (hs : γ.IsSurgery G γ₁) :
    ∃ (G' : GraphClasper (o.prod (Manifold.Orientation.icc 0 1)) δ.carrier) (δ₁ : StringLink I x),
      (G.IsAdmissible → G'.IsAdmissible) ∧ G'.aDegree = G.aDegree ∧ δ.IsSurgery G' δ₁ ∧
        IsComposition γ₁ γ' δ₁ ∧ (G.IsSimple → G'.IsSimple) := by
  obtain ⟨f, hf, harc, -⟩ := hs
  obtain ⟨G', hf', hadm, hdeg, ⟨-, -, hs⟩, -⟩ := exists_isSurgeryMap_halfMap hf zero_mem_Icc_half
    (B := δ.carrier) fun q hq => by
      rw [← lowerHalf_eq_halfMap]
      exact lowerHalf_mem_carrier_iff hc (snd_mem_Ioo_of_mem_interior hq).2
  obtain ⟨δ₁, hδ, hδarc, -⟩ := Link.exists_isSurgery_of_isSurgeryMap hf'
  refine ⟨G', δ₁, hadm, hdeg, hδ, fun i => ?_, hs⟩
  rw [show δ₁.arc i = extend (halfMap 0) (halfMap 0 ∘ f) id ∘ δ.arc i from funext (hδarc i),
    range_comp, hc i, image_union,
    show γ₁.arc i = f ∘ γ.arc i from funext (harc i), range_comp, image_image, image_image,
    image_image, lowerHalf_eq_halfMap]
  congr 1
  · exact image_congr fun q _ => (injective_halfMap zero_mem_Icc_half).extend_apply _ _ q
  · refine image_congr fun q _ => ?_
    by_cases hr : upperHalf q ∈ range (halfMap 0)
    · obtain ⟨p, hp⟩ := hr
      have h1 := congrArg (fun z : S × unitInterval => (z.2 : ℝ)) hp
      simp only [coe_snd_halfMap zero_mem_Icc_half, upperHalf] at h1
      have hp1 : (p.2 : ℝ) = 1 := by linarith [q.2.2.1, p.2.2.2]
      have hb : p ∈ (I.prod (𝓡∂ 1)).boundary (S × unitInterval) := by
        rw [← ModelWithCorners.compl_interior]
        exact fun hi => (snd_mem_Ioo_of_mem_interior hi).2.ne hp1
      rw [← hp, (injective_halfMap zero_mem_Icc_half).extend_apply, comp_apply,
        hf.apply_of_mem_boundary hb]
    · exact extend_apply' _ _ _ hr

/-- A surgery on the first factor is a surgery on the composite, along a clasper of the same
`A`-degree, and its result is a composite of the result and the second factor. -/
theorem IsComposition.exists_isSurgery_lower (hc : IsComposition γ γ' δ)
    {G : GraphClasper (o.prod (Manifold.Orientation.icc 0 1)) γ.carrier}
    (hs : γ.IsSurgery G γ₁) :
    ∃ (G' : GraphClasper (o.prod (Manifold.Orientation.icc 0 1)) δ.carrier) (δ₁ : StringLink I x),
      (G.IsAdmissible → G'.IsAdmissible) ∧ G'.aDegree = G.aDegree ∧ δ.IsSurgery G' δ₁ ∧
        IsComposition γ₁ γ' δ₁ :=
  let ⟨G', δ₁, h₁, h₂, h₃, h₄, _⟩ := hc.exists_isSurgery_lower_isSimple hs
  ⟨G', δ₁, h₁, h₂, h₃, h₄⟩

/-- **A surgery on the second factor is a surgery on the composite**, along a clasper of the
same `A`-degree, admissible or simple if the first one is, and its result is a composite of the
first factor and the result. -/
theorem IsComposition.exists_isSurgery_upper_isSimple (hc : IsComposition γ γ' δ)
    {G : GraphClasper (o.prod (Manifold.Orientation.icc 0 1)) γ'.carrier}
    (hs : γ'.IsSurgery G γ₁) :
    ∃ (G' : GraphClasper (o.prod (Manifold.Orientation.icc 0 1)) δ.carrier) (δ₁ : StringLink I x),
      (G.IsAdmissible → G'.IsAdmissible) ∧ G'.aDegree = G.aDegree ∧ δ.IsSurgery G' δ₁ ∧
        IsComposition γ γ₁ δ₁ ∧ (G.IsSimple → G'.IsSimple) := by
  obtain ⟨f, hf, harc, -⟩ := hs
  obtain ⟨G', hf', hadm, hdeg, ⟨-, -, hs⟩, -⟩ := exists_isSurgeryMap_halfMap hf half_mem_Icc_half
    (B := δ.carrier) fun q hq => by
      rw [← upperHalf_eq_halfMap]
      exact upperHalf_mem_carrier_iff hc (snd_mem_Ioo_of_mem_interior hq).1
  obtain ⟨δ₁, hδ, hδarc, -⟩ := Link.exists_isSurgery_of_isSurgeryMap hf'
  refine ⟨G', δ₁, hadm, hdeg, hδ, fun i => ?_, hs⟩
  rw [show δ₁.arc i = extend (halfMap (1 / 2)) (halfMap (1 / 2) ∘ f) id ∘ δ.arc i from
      funext (hδarc i),
    range_comp, hc i, image_union,
    show γ₁.arc i = f ∘ γ'.arc i from funext (harc i), range_comp, image_image, image_image,
    image_image, upperHalf_eq_halfMap]
  congr 1
  · refine image_congr fun q _ => ?_
    by_cases hr : lowerHalf q ∈ range (halfMap (1 / 2))
    · obtain ⟨p, hp⟩ := hr
      have h1 := congrArg (fun z : S × unitInterval => (z.2 : ℝ)) hp
      simp only [coe_snd_halfMap half_mem_Icc_half, lowerHalf] at h1
      have hp0 : (p.2 : ℝ) = 0 := by linarith [q.2.2.2, p.2.2.1]
      have hb : p ∈ (I.prod (𝓡∂ 1)).boundary (S × unitInterval) := by
        rw [← ModelWithCorners.compl_interior]
        exact fun hi => (snd_mem_Ioo_of_mem_interior hi).1.ne' hp0
      rw [← hp, (injective_halfMap half_mem_Icc_half).extend_apply, comp_apply,
        hf.apply_of_mem_boundary hb]
    · exact extend_apply' _ _ _ hr
  · exact image_congr fun q _ => (injective_halfMap half_mem_Icc_half).extend_apply _ _ q

/-- A surgery on the second factor is a surgery on the composite, along a clasper of the same
`A`-degree, and its result is a composite of the first factor and the result. -/
theorem IsComposition.exists_isSurgery_upper (hc : IsComposition γ γ' δ)
    {G : GraphClasper (o.prod (Manifold.Orientation.icc 0 1)) γ'.carrier}
    (hs : γ'.IsSurgery G γ₁) :
    ∃ (G' : GraphClasper (o.prod (Manifold.Orientation.icc 0 1)) δ.carrier) (δ₁ : StringLink I x),
      (G.IsAdmissible → G'.IsAdmissible) ∧ G'.aDegree = G.aDegree ∧ δ.IsSurgery G' δ₁ ∧
        IsComposition γ γ₁ δ₁ :=
  let ⟨G', δ₁, h₁, h₂, h₃, h₄, _⟩ := hc.exists_isSurgery_upper_isSimple hs
  ⟨G', δ₁, h₁, h₂, h₃, h₄⟩

end Clasper
