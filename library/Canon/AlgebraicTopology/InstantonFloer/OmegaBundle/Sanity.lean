/-
Tests for the bundle determined by a surface dual to its second Stiefel–Whitney class.
-/
import Canon.AlgebraicTopology.InstantonFloer.Functor.Sanity
import Canon.AlgebraicTopology.InstantonFloer.OmegaBundle
import Canon.InstantonFloer.OmegaOne.Sanity
import Canon.Lemmas.InstantonFloer.DoubledSheet
import Canon.Lemmas.InstantonFloer.FourTorusTube
import Canon.Lemmas.InstantonFloer.ProductTube

/-!
# Tests for `InstantonFloer.IsOmegaBundle`

The example is the four-torus with two parallel coordinate two-tori, one of them as the surface `Σ`
and the other one as the closed surface `ω`: there is a bundle on the Hausdorff doubled space
determined by `ω`.  It exists whenever both surfaces have trivial tubular neighbourhoods that are
disjoint.

A point of the complex `ω₁^h` lies over `ω`, or it is the centre of one of the two copies of a
normal disc of `Σ`, the copy labelled `-1`.  So over a point of `Σ` whose normal disc misses `ω` the
two-sphere made of the two copies meets the complex once, and the bundle has no section over it.
In particular the bundle is odd on all fibre spheres when `ω` misses the tubular neighbourhood, and
a bundle with a section, such as a product bundle, is not determined by `ω`.
-/

namespace InstantonFloer.OmegaBundleSanity

open Set Topology Metric SingularInstanton SingularInstanton.OmegaOneSanity
open scoped Manifold ContDiff

noncomputable section

section Properties

variable {X F W : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
  [IsManifold (𝓡 4) ∞ X] [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 2) W]
  [IsManifold (𝓡∂ 2) ∞ W] [CompactSpace W] {j : F → X} {f : W → X}
  {hω : MeetsAlongBoundary j f} {N : TubularNbhd (range j)}

/-- A point of a normal disc off the surface lies on the complex exactly when it lies over `ω`. -/
theorem mem_omegaOneH_iff_of_notMem (hK : IsClosed (range j))
    (n : DiskPullback N (coverProj j f)) (hn : (n.1.2 : X) ∉ range j) :
    Quot.mk _ (.inl n) ∈ omegaOneH hω N ↔ (n.1.2 : X) ∈ range f := by
  have h : HausdorffDouble.collapse N (coverProj j f) (Quot.mk _ (.inl n)) =
      ofCompl (coverProj j f) n.1.2 hn := dif_neg hn
  refine ⟨fun hq => by_contra fun hf => ofCompl_notMem_omegaOne hω hK hn hf (h ▸ hq), fun hf => ?_⟩
  exact Or.inl (show NonHausdorffDouble.proj _ ∈ range f by rw [h]; exact hf)

/-- The centre of the normal disc at a point labelled `-1` lies on the complex. -/
theorem mem_omegaOneH_of_sheet (n : DiskPullback N (coverProj j f)) (hn : (n.1.2 : X) ∈ range j)
    (hC : coverProj j f n.1.1 ∉ boundaryCircles j f) (hs : coverSheet j f ⟨n.1.1, hC⟩ = -1) :
    Quot.mk _ (.inl n) ∈ omegaOneH hω N := by
  have h : HausdorffDouble.collapse N (coverProj j f) (Quot.mk _ (.inl n)) =
      ofCover (coverProj j f) n.1.1 := dif_pos hn
  exact (congrArg (· ∈ omegaOne hω) h).mpr (ofCover_mem_omegaOne_of_sheet hω ⟨n.1.1, hC⟩ hs)

/-- The centre of the normal disc at a point labelled `1` does not lie on the complex, unless it
lies over `ω`. -/
theorem notMem_omegaOneH_of_sheet [T2Space X] (hK : IsClosed (range j))
    (n : DiskPullback N (RegluedCover.proj (boundaryCircles j f))) (hn : (n.1.2 : X) ∈ range j)
    (hf : (n.1.2 : X) ∉ range f)
    (hC : RegluedCover.proj (boundaryCircles j f) n.1.1 ∉ boundaryCircles j f)
    (hs : RegluedCover.sheet (boundaryCircles j f) ⟨n.1.1, hC⟩ = 1) :
    Quot.mk _ (.inl n) ∉ omegaOneH hω N := by
  have h : HausdorffDouble.collapse N (coverProj j f) (Quot.mk _ (.inl n)) =
      ofCover (coverProj j f) n.1.1 := dif_pos hn
  have hf' : (coverProj j f n.1.1 : X) ∉ range f := by
    rwa [n.2, N.retract_coe ⟨n.1.2, hn⟩]
  exact fun hq => ofCover_notMem_omegaOne hω hK ⟨n.1.1, hC⟩ hs hf' (h ▸ hq)

/-- **Odd spheres.**  Over a point of the surface whose normal disc misses `ω` the two copies of
this disc form a two-sphere, and the bundle has no section over it: the complex meets it once. -/
theorem not_exists_section_fibreSphere [T2Space X] [CompactSpace X]
    {P : SO3Bundle (HausdorffDouble N (coverProj j f))} (hP : IsOmegaBundle hω N P) (x : range j)
    (hx : ∀ y, N.retract y = x → (y : X) ∉ range f) :
    ¬ ∃ s : HausdorffDouble.fibreSphere (N := N) (p := coverProj j f) x → P.E,
      Continuous s ∧ ∀ y, P.proj (s y) = y.1 := by
  rintro ⟨s, hs, hsp⟩
  obtain ⟨σ, hσ⟩ := hP
  have hK := N.isClosed
  have hR := isRegluedDoubleCover_coverProj hω
  have hfc : IsClosed (range f) := (isCompact_range hω.embedding.isEmbedding.continuous).isClosed
  have hxf : (x : X) ∉ range f := hx _ (N.retract_coe x)
  have hxC : x ∉ boundaryCircles j f := fun h => hxf (image_subset_range _ _ h)
  obtain ⟨t, ⟨ht, htl⟩, -⟩ :=
    RegluedDoubleCoverSanity.existsUnique_sheet_eq_of_isRegluedDoubleCover hR hxC (-1)
  obtain ⟨u, ⟨hu, hul⟩, -⟩ :=
    RegluedDoubleCoverSanity.existsUnique_sheet_eq_of_isRegluedDoubleCover hR hxC 1
  obtain ⟨e, hxe, he⟩ := N.isDiscBundle x
  obtain ⟨ρ, hρ, hρ1, -⟩ := exists_retraction_closedBall
  have hmem : ∀ (v : RegluedCover (boundaryCircles j f)) (hv : coverProj j f v = x) (z : ℂ),
      ‖z‖ ≤ 1 → (HausdorffDouble.normalDisc hxe hv (ρ z)).1 ∈ omegaOneH hω N → z = 0 := by
    intro v hv z hz hL
    by_contra h0
    have h1 : (e.toOpenPartialHomeomorph.symm (x, ρ z) : X) ∉ range j := fun h => h0 (by
      rw [← hρ1 z hz]
      exact (coe_symm_mem_iff hxe he _).1.1 h)
    exact hx _ (e.proj_symm_apply' hxe) ((mem_omegaOneH_iff_of_notMem hK _ h1).1 hL)
  have hc : ∀ {v : RegluedCover (boundaryCircles j f)} (hv : coverProj j f v = x),
      Continuous fun z => HausdorffDouble.normalDisc hxe hv (ρ z) := fun hv =>
    (HausdorffDouble.continuous_normalDisc hxe hv).comp hρ
  have hab : ∀ z : ℂ, ‖z‖ = 1 →
      HausdorffDouble.normalDisc hxe ht (ρ z) = HausdorffDouble.normalDisc hxe hu (ρ z) :=
    fun z hz => Subtype.ext (HausdorffDouble.mk_inl_eq_mk_inl rfl fun h => by
      have h1 := (coe_symm_mem_iff hxe he _).2.1 h
      rw [hρ1 z hz.le, hz] at h1
      exact lt_irrefl _ h1)
  refine W2DualSanity.not_exists_section_of_twoDiscs hσ
    (a := fun z => (HausdorffDouble.normalDisc hxe ht (ρ z)).1)
    (b := fun z => (HausdorffDouble.normalDisc hxe hu (ρ z)).1)
    (continuous_subtype_val.comp (hc ht)).continuousOn
    (continuous_subtype_val.comp (hc hu)).continuousOn (hmem _ ht) (fun z hz hL => ?_)
    (fun z hz => congrArg Subtype.val (hab z hz)) (r := 1 / 2) (by norm_num) (by norm_num) ?_
    ⟨fun z => s (HausdorffDouble.normalDisc hxe ht (ρ z)),
      fun z => s (HausdorffDouble.normalDisc hxe hu (ρ z)), (hs.comp (hc ht)).continuousOn,
      (hs.comp (hc hu)).continuousOn, fun z _ => hsp _, fun z _ => hsp _,
      fun z hz => congrArg s (hab z hz)⟩
  · -- the centre of the disc labelled `1` is not on the complex
    obtain rfl := hmem _ hu z hz hL
    exact notMem_omegaOneH_of_sheet hK ⟨(u.1, _), hu.trans (e.proj_symm_apply' hxe).symm⟩
      ((coe_symm_mem_iff hxe he _).1.2 (hρ1 0 (by simp))) (hx _ (e.proj_symm_apply' hxe)) u.2 hul hL
  · -- near the disc labelled `-1` the doubled space is a product, and the complex its zero slice
    have hV : IsOpen (Subtype.val '' (coverSheet j f ⁻¹' {-1}) : Set (RegluedCover _)) :=
      ((isClosed_boundaryCircles hω).isOpen_compl.preimage
        (coverProj j f).continuous).isOpenEmbedding_subtypeVal.isOpenMap _
          (hR.2.2.1.isOpen_fiber (-1))
    have hb := HausdorffDouble.isOpenEmbedding_sheetDisc (coverProj j f).continuous he
    have hts : t.1 ∈ coverProj j f ⁻¹' e.baseSet := (congrArg (· ∈ e.baseSet) ht).mpr hxe
    refine W2DualSanity.isNormalDisc_of_ball hb (r := 1 / 2)
      ((hV.preimage (continuous_subtype_val.comp continuous_fst)).inter
        (hfc.isOpen_compl.preimage (HausdorffDouble.continuous_proj.comp hb.continuous)))
      ?_ ⟨t.1, hts⟩ (by norm_num) fun z hz => ?_
    · rintro ⟨⟨v, hv⟩, z⟩ ⟨⟨v', hv', hvv⟩, hf⟩
      obtain rfl : v'.1 = v := hvv
      have h1 := (coe_symm_mem_iff hv he ⟨z, ball_subset_closedBall z.2⟩).1
      refine ⟨fun hL => by_contra fun h0 => ?_, fun h0 => ?_⟩
      · exact hf ((mem_omegaOneH_iff_of_notMem hK _ fun h => h0 (h1.1 h)).1 hL)
      · exact mem_omegaOneH_of_sheet _ (h1.2 h0) v'.2 hv'
    · have h1 : (1 / 2 : ℝ) • z ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_smul]
        norm_num
        linarith
      have h2 : HausdorffDouble.sheetDisc e (⟨t.1, hts⟩, ⟨(1 / 2 : ℝ) • z, h1⟩) =
          (HausdorffDouble.normalDisc hxe ht (ρ ((1 / 2 : ℝ) • z))).1 :=
        congrArg (fun q => Quot.mk _ (Sum.inl q)) (Subtype.ext (Prod.ext rfl
          (congrArg e.toOpenPartialHomeomorph.symm (Prod.ext ht (Subtype.ext
            (hρ1 _ (mem_ball_zero_iff.1 h1).le).symm)))))
      exact ⟨h1, ⟨⟨t, htl, rfl⟩, hx _ ((e.proj_symm_apply' hts).trans ht)⟩, h2⟩

/-- A point off the open tube lies on the complex exactly when it lies over `ω`. -/
theorem mem_omegaOneH_iff_of_compl (hK : IsClosed (range j)) (x : ↥(interior N.carrier)ᶜ) :
    Quot.mk _ (.inr x) ∈ omegaOneH hω N ↔ (x : X) ∈ range f :=
  ⟨fun hq => by_contra fun hf =>
    ofCompl_notMem_omegaOne hω hK (fun h => x.2 (N.subset_interior h)) hf hq, fun hf => Or.inl hf⟩

/-- The complex is closed. -/
theorem isClosed_omegaOneH [T2Space X] : IsClosed (omegaOneH hω N) := by
  have hR := isRegluedDoubleCover_coverProj hω
  have hp : Function.Surjective (coverProj j f) := fun s =>
    (Set.nonempty_of_ncard_ne_zero (hR.2.1 s ▸ two_ne_zero)).imp fun _ h => h
  have hπ : Continuous (NonHausdorffDouble.proj : NonHausdorffDouble _ (coverProj j f) → X) := by
    refine continuous_def.2 fun U hU => ?_
    convert isOpen_setOf_elim (coverProj j f) hU
      ((hU.preimage continuous_subtype_val).preimage (coverProj j f).continuous)
        (image_preimage_eq _ hp) using 1
    ext ⟨t | t, -⟩ <;> rfl
  exact (((isCompact_range hω.embedding.isEmbedding.continuous).isClosed.preimage hπ).union
    isClosed_closure).preimage HausdorffDouble.continuous_collapse

/-- **Existence.**  For a surface with a trivial tubular neighbourhood and a closed surface `ω` that
has a trivial tubular neighbourhood away from it there is a bundle determined by `ω`. -/
theorem exists_isOmegaBundle [T2Space X] [CompactSpace X]
    (e : Bundle.Trivialization (closedBall (0 : ℂ) 1) N.retract) (heb : e.baseSet = univ)
    (he : ∀ y ∈ e.source, ((y : X) ∈ range j ↔ ((e y).2 : ℂ) = 0) ∧
      ((y : X) ∈ interior N.carrier ↔ ‖((e y).2 : ℂ)‖ < 1))
    {V : Type} [TopologicalSpace V] {Ψ : V × ℂ → X} (hΨ : IsOpenEmbedding Ψ)
    (h0 : ∀ q, Ψ q ∈ range f ↔ q.2 = 0) (hf : range f ⊆ range Ψ) (hd : ∀ q, Ψ q ∉ N.carrier) :
    ∃ P, IsOmegaBundle hω N P := by
  have hK := N.isClosed
  have hR := isRegluedDoubleCover_coverProj hω
  have hfN : ∀ y ∈ N.carrier, y ∉ range f := fun y hy h => by
    obtain ⟨q, rfl⟩ := hf h
    exact hd q hy
  have hC : ∀ s, s ∉ boundaryCircles j f := fun s hs =>
    hfN _ (interior_subset (N.subset_interior s.2)) (image_subset_range _ _ hs)
  have hev : ∀ x, x ∈ e.baseSet := fun x => by simp [heb]
  have hz : ∀ z : ℂ, (Homeomorph.unitBall z : ℂ) = 0 ↔ z = 0 := fun z => by
    have h := Homeomorph.coe_unitBall_apply_zero (E := ℂ)
    exact ⟨fun h1 => Homeomorph.unitBall.injective (Subtype.ext (h1.trans h.symm)), by
      rintro rfl
      exact h⟩
  -- the part of the cover labelled `-1`, and the products about it and about `ω`
  let S : Set (coverProj j f ⁻¹' e.baseSet) := {v | coverSheet j f ⟨v, hC _⟩ = -1}
  have hS : IsOpen S := (hR.2.2.1.isOpen_fiber (-1)).preimage
    (continuous_subtype_val.subtype_mk fun _ => hC _)
  let b₁ : S × ℂ → HausdorffDouble N (coverProj j f) := fun q =>
    HausdorffDouble.sheetDisc e (q.1, Homeomorph.unitBall q.2)
  have hb₁ : IsOpenEmbedding b₁ :=
    (HausdorffDouble.isOpenEmbedding_sheetDisc (coverProj j f).continuous he).comp
      (hS.isOpenEmbedding_subtypeVal.prodMap Homeomorph.unitBall.isOpenEmbedding)
  let b₂ : V × ℂ → HausdorffDouble N (coverProj j f) := fun q =>
    Quot.mk _ (.inr ⟨Ψ q, fun h => hd q (interior_subset h)⟩)
  have hb₂ : IsOpenEmbedding b₂ := HausdorffDouble.isOpenEmbedding_mk_inr.comp
    (.of_comp _ N.isClosed_carrier.isOpen_compl.isOpenEmbedding_subtypeVal hΨ : IsOpenEmbedding
      fun q => (⟨Ψ q, hd q⟩ : {x // x ∉ N.carrier}))
  have hb : IsOpenEmbedding (Sum.elim b₁ b₂ ∘ Homeomorph.sumProdDistrib) := by
    refine (hb₁.sumElim hb₂ (hb₁.injective.sumElim hb₂.injective fun p q h => ?_)).comp
      Homeomorph.sumProdDistrib.isOpenEmbedding
    have h1 : _ = Ψ q := congrArg HausdorffDouble.proj h
    exact hd q (h1 ▸ Subtype.coe_prop _)
  refine W2DualSanity.exists_isW2Dual (L := omegaOneH hω N) hb ?_ ?_ isClosed_omegaOneH
  · rintro ⟨v | v, z⟩
    · have h1 := (coe_symm_mem_iff v.1.2 he
        ⟨Homeomorph.unitBall z, ball_subset_closedBall (Homeomorph.unitBall z).2⟩).1.trans (hz z)
      refine ⟨fun hL => by_contra fun h2 => ?_, fun h2 => ?_⟩
      · exact hfN _ (Subtype.coe_prop _)
          ((mem_omegaOneH_iff_of_notMem hK _ fun h => h2 (h1.1 h)).1 hL)
      · exact mem_omegaOneH_of_sheet _ (h1.2 h2) (hC _) v.2
    · exact (mem_omegaOneH_iff_of_compl hK _).trans (h0 _)
  · intro q hq
    obtain ⟨n | x, rfl⟩ := Quot.exists_rep q
    · have hn : (n.1.2 : X) ∈ range j := by_contra fun h =>
        hfN _ n.1.2.2 ((mem_omegaOneH_iff_of_notMem hK n h).1 hq)
      have h2 : coverSheet j f ⟨n.1.1, hC _⟩ = -1 := (Int.units_eq_one_or _).resolve_left fun h =>
        notMem_omegaOneH_of_sheet hK n hn (hfN _ n.1.2.2) (hC _) h hq
      refine ⟨(.inl ⟨⟨n.1.1, hev _⟩, h2⟩, 0),
        congrArg (Quot.mk _) (congrArg Sum.inl (Subtype.ext (Prod.ext rfl (Subtype.ext ?_))))⟩
      refine (coe_symm_zero (hev _) he ((hz 0).2 rfl)).trans ?_
      exact congrArg Subtype.val (n.2.trans (N.retract_coe ⟨_, hn⟩))
    · obtain ⟨⟨v, z⟩, hv⟩ := hf ((mem_omegaOneH_iff_of_compl hK x).1 hq)
      exact ⟨(.inr v, z), congrArg (Quot.mk _) (congrArg Sum.inr (Subtype.ext hv))⟩

/-- When `ω` misses the tubular neighbourhood, the bundle is odd on all fibre spheres. -/
theorem isOddOnFibreSpheres_of_isOmegaBundle [T2Space X] [CompactSpace X]
    {P : SO3Bundle (HausdorffDouble N (coverProj j f))} (hP : IsOmegaBundle hω N P)
    (h : ∀ y ∈ N.carrier, y ∉ range f) : HausdorffDouble.IsOddOnFibreSpheres P := by
  have hR := isRegluedDoubleCover_coverProj hω
  exact ⟨⟨hR.1, fun x => (Nat.card_coe_set_eq _).trans (hR.2.1 x)⟩, fun x =>
    not_exists_section_fibreSphere hP x fun y _ => h y y.2⟩

/-- A bundle with a section is not determined by `ω`, unless `ω` meets all the normal discs of the
surface. -/
theorem not_isOmegaBundle_of_section [T2Space X] [CompactSpace X]
    {P : SO3Bundle (HausdorffDouble N (RegluedCover.proj (boundaryCircles j f)))}
    (hP : ∃ s, Continuous s ∧ ∀ y, P.proj (s y) = y) (x : range j)
    (hx : ∀ y, N.retract y = x → (y : X) ∉ range f) : ¬ IsOmegaBundle hω N P := fun h => by
  obtain ⟨s, hs, hp⟩ := hP
  exact not_exists_section_fibreSphere h x hx ⟨fun y => s y, hs.comp continuous_subtype_val,
    fun y => hp y⟩

end Properties

section Torus

open Manifold (FlatTorus)
open FourTorus

/-- The point `(1/2, 1/2)` of the two-torus. -/
def half : FlatTorus 2 :=
  FlatTorus.proj !₂[1 / 2, 1 / 2]

/-- The parallel tori at `(0, 0)` and `(1/2, 1/2)` are disjoint. -/
theorem halfSpaceSurface_notMem (t : Manifold.OverHalfSpace 2 (FlatTorus 2)) :
    halfSpaceSurface half t ∉ range (surface 0) := fun h => by
  obtain ⟨p, hp⟩ := range_surface_subset 0 h
  obtain ⟨q, hq⟩ := range_surface_subset half ⟨_, rfl⟩
  exact tube_ne_tube p q (hp.trans hq.symm)

/-- Two parallel tori of the four-torus are in the position required: the second one is a closed
surface that misses the first. -/
theorem meetsAlongBoundary : MeetsAlongBoundary (surface 0) (halfSpaceSurface half) where
  surface := isSmoothEmbedding_surface 0
  embedding := isSmoothEmbedding_halfSpaceSurface half
  boundary_subset := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty, image_empty]
    exact empty_subset _
  finite_crossings := by
    convert finite_empty
    exact eq_empty_of_forall_notMem fun t ht => halfSpaceSurface_notMem t ht.1
  normal t _ h := absurd ⟨_, h.symm⟩ (halfSpaceSurface_notMem t)
  transverse t _ h := absurd ⟨_, h.symm⟩ (halfSpaceSurface_notMem t)

/-- The closed tube around the first torus. -/
def torusTube : TubularNbhd (range (surface 0)) :=
  .ofProduct (isOpenEmbedding_tube 0) (tube_mem_range_surface 0) (range_surface_subset 0)
    ((isCompact_univ.prod (isCompact_closedBall 0 1)).image
      (isOpenEmbedding_tube 0).continuous).isClosed

/-- **The four-torus.**  There is a bundle determined by a two-torus of the four-torus and a
parallel two-torus `ω`, and it is odd on the fibre spheres over the first torus. -/
theorem exists_isOmegaBundle_torus :
    ∃ P, IsOmegaBundle meetsAlongBoundary torusTube P ∧ HausdorffDouble.IsOddOnFibreSpheres P := by
  have hr : range (halfSpaceSurface half) = range (surface half) :=
    (Manifold.OverHalfSpace.diffeomorph 2 (FlatTorus 2) ∞).symm.surjective.range_comp _
  have hd : ∀ q, tube half q ∉ torusTube.carrier := by
    rintro q ⟨p, -, hp⟩
    exact tube_ne_tube p q hp
  obtain ⟨e, heb, he⟩ := TubularNbhd.exists_trivialization_ofProduct (isOpenEmbedding_tube 0)
    (tube_mem_range_surface 0) (range_surface_subset 0)
      ((isCompact_univ.prod (isCompact_closedBall 0 1)).image
        (isOpenEmbedding_tube 0).continuous).isClosed
  obtain ⟨P, hP⟩ := exists_isOmegaBundle (hω := meetsAlongBoundary) (N := torusTube)
    e heb he (isOpenEmbedding_tube half) (fun q => hr ▸ tube_mem_range_surface half q)
      (hr ▸ range_surface_subset half) hd
  refine ⟨P, hP, isOddOnFibreSpheres_of_isOmegaBundle hP fun y hy h => ?_⟩
  obtain ⟨q, rfl⟩ := range_surface_subset half (hr ▸ h)
  exact hd q hy

end Torus

end

end InstantonFloer.OmegaBundleSanity
