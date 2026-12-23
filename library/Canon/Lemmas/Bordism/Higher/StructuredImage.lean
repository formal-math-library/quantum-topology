import Canon.Bordism.Higher.Structured
import Canon.Lemmas.Bordism.Higher.EmbeddingImage
import Canon.Lemmas.Bordism.Higher.FramedFamily
import Canon.Lemmas.Tangle.Higher.Colimit.Family

/-!
# Images of parts of structured simplices under embeddings

A relatively open part `P` of a structured simplex goes, under a smooth map `Ψ` of the ambient
spaces which keeps the coordinates of the simplex and is on `P` injective with injective
derivative, to a structured simplex with new intervals, provided that the image lies in the new
boxes, boundedly and properly, and that wherever it lies over a new interval the new projection
following the derivative of `Ψ` is submersive on the old family.  The number of box directions
may change.  The vectors go along the derivative and keep their values in the bundle.

## Main definitions

* `CobordismSingularities.Looping.imagePoint Ψ x`, `imageVec Ψ x`: the maps of points and of
  vertical vectors.

## Main results

* `CobordismSingularities.Looping.exists_pBordSimplex_image`: the image as a family of bordisms.
* `CobordismSingularities.Looping.exists_strSimplex_image`: the image as a structured simplex.
-/

open Bundle Filter Function HigherBord Topology
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Looping

variable {r R n d d' l : ℕ} {k : Fin d → ℕ} {k' : Fin d' → ℕ}

/-- The map of total spaces given by a map of ambient spaces that keeps the simplex. -/
def imagePoint (Ψ : Ambient r d l → Ambient R d' l) (x : Total r d l) : Total R d' l :=
  ((Ψ x.toAmbient).1, (Ψ x.toAmbient).2.1, x.2.2)

/-- The map of vertical vectors at a point given by the derivative of such a map. -/
def imageVec (Ψ : Ambient r d l → Ambient R d' l) (x : Total r d l) :
    ((Fin r → ℝ) × (Fin d → ℝ)) →L[ℝ] (Fin R → ℝ) × (Fin d' → ℝ) :=
  ((ContinuousLinearMap.fst ℝ (Fin R → ℝ) ((Fin d' → ℝ) × (Fin (l + 1) → ℝ))).prod
    ((ContinuousLinearMap.fst ℝ (Fin d' → ℝ) (Fin (l + 1) → ℝ)).comp
      (ContinuousLinearMap.snd ℝ (Fin R → ℝ) ((Fin d' → ℝ) × (Fin (l + 1) → ℝ))))).comp
    ((fderiv ℝ Ψ x.toAmbient).comp ((ContinuousLinearMap.fst ℝ (Fin r → ℝ) (Fin d → ℝ)).prod
      ((ContinuousLinearMap.snd ℝ (Fin r → ℝ) (Fin d → ℝ)).prod 0)))

variable {Ψ : Ambient r d l → Ambient R d' l}

/-- The map of vectors in coordinates. -/
theorem imageVec_apply (x : Total r d l) (u : (Fin r → ℝ) × (Fin d → ℝ)) :
    imageVec Ψ x u = ((fderiv ℝ Ψ x.toAmbient (u.1, u.2, 0)).1,
      (fderiv ℝ Ψ x.toAmbient (u.1, u.2, 0)).2.1) := rfl

/-- The map of points, read in the ambient spaces, is the map itself. -/
theorem toAmbient_imagePoint (hs : ∀ e, (Ψ e).2.2 = e.2.2) (x : Total r d l) :
    (imagePoint Ψ x).toAmbient = Ψ x.toAmbient :=
  Prod.ext rfl (Prod.ext rfl (hs x.toAmbient).symm)

/-- The derivative of a map keeping the simplex keeps it. -/
theorem fderiv_simplexCoord (hΨ : ContDiff ℝ ∞ Ψ) (hs : ∀ e, (Ψ e).2.2 = e.2.2)
    (x e : Ambient r d l) : (fderiv ℝ Ψ x e).2.2 = e.2.2 := by
  have h1 := (hΨ.differentiable (by simp) x).hasFDerivAt.snd.snd
  have h2 : HasFDerivAt (fun y : Ambient r d l => (Ψ y).2.2)
      ((ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin (l + 1) → ℝ)).comp
        (ContinuousLinearMap.snd ℝ (Fin r → ℝ) ((Fin d → ℝ) × (Fin (l + 1) → ℝ)))) x := by
    simp only [hs]
    exact hasFDerivAt_snd.snd
  exact congrArg (fun L => L e) (h1.unique h2)

/-- The map of points is continuous. -/
theorem continuous_imagePoint (hΨ : ContDiff ℝ ∞ Ψ) : Continuous (imagePoint Ψ) :=
  ((hΨ.continuous.comp Total.continuous_toAmbient).fst).prodMk
    ((hΨ.continuous.comp Total.continuous_toAmbient).snd.fst.prodMk
      (continuous_snd.comp continuous_snd))

/-- The map of vectors is injective where the derivative is. -/
theorem imageVec_injective (hΨ : ContDiff ℝ ∞ Ψ) (hs : ∀ e, (Ψ e).2.2 = e.2.2) {x : Total r d l}
    (hd : Injective (fderiv ℝ Ψ x.toAmbient)) : Injective (imageVec Ψ x) := by
  intro u v h
  have h' : fderiv ℝ Ψ x.toAmbient (u.1, u.2, 0) = fderiv ℝ Ψ x.toAmbient (v.1, v.2, 0) :=
    Prod.ext (congrArg (fun z => z.1) h) (Prod.ext (congrArg (fun z => z.2) h)
      (by rw [fderiv_simplexCoord hΨ hs, fderiv_simplexCoord hΨ hs]))
  have h'' := hd h'
  exact Prod.ext (congrArg (fun z => z.1) h'') (congrArg (fun z => z.2.1) h'')

variable {P : Set (Total r d l)} {I' : ∀ i, IntSimplex (k' i) l}

/-- Near the image of a point of `P` the image of `P` consists of images of points near it, when
`P` is compact over the compact subsets of the new boxes and the map is injective on it. -/
theorem eventually_mem_imagePoint (hinj : Set.InjOn (imagePoint Ψ) P) (hΨ : ContDiff ℝ ∞ Ψ)
    (hbox : ∀ x ∈ P, (imagePoint Ψ x).2 ∈ boxFamily I')
    (hproper : ∀ K, K ⊆ boxFamily I' → IsCompact K →
      IsCompact (P ∩ imagePoint Ψ ⁻¹' (Prod.snd ⁻¹' K)))
    {x : Total r d l} (hx : x ∈ P) {W : Set (Total r d l)} (hW : W ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 (imagePoint Ψ x), y ∈ imagePoint Ψ '' P → y ∈ imagePoint Ψ '' (P ∩ W) := by
  have : LocallyCompactSpace (ExtSimplex l) := ExtSimplex.isLocallyCompactSpace l
  obtain ⟨K, hK, hxK, hKI⟩ := exists_compact_subset (isOpen_boxes I') (hbox x hx)
  have hC : IsCompact ((P ∩ imagePoint Ψ ⁻¹' (Prod.snd ⁻¹' K)) \ interior W) :=
    (hproper K hKI hK).diff isOpen_interior
  have hnot : imagePoint Ψ x ∉
      imagePoint Ψ '' ((P ∩ imagePoint Ψ ⁻¹' (Prod.snd ⁻¹' K)) \ interior W) := by
    rintro ⟨z, ⟨⟨hzP, -⟩, hzW⟩, hz⟩
    exact hzW (hinj hzP hx hz ▸ mem_interior_iff_mem_nhds.2 hW)
  filter_upwards [(hC.image (continuous_imagePoint hΨ)).isClosed.isOpen_compl.mem_nhds hnot,
    (isOpen_interior.preimage continuous_snd).mem_nhds hxK] with y hy hyK
  rintro ⟨z, hz, rfl⟩
  refine ⟨z, ⟨hz, ?_⟩, rfl⟩
  by_contra hzW
  exact hy ⟨z, ⟨⟨hz, (interior_subset hyK : (imagePoint Ψ z).2 ∈ K)⟩,
    fun h => hzW (interior_subset h)⟩, rfl⟩

/-- The two nearness conditions of the image lemmas, for the part `P` of a family. -/
theorem exists_image_conditions {M : Set (Total r d l)} {U : Set (Total r d l)} (hU : IsOpen U)
    (hP : P = M ∩ U) (hΨ : ContDiff ℝ ∞ Ψ) (hs : ∀ e, (Ψ e).2.2 = e.2.2)
    (hinj : Set.InjOn (imagePoint Ψ) P)
    (hbox : ∀ x ∈ P, (imagePoint Ψ x).2 ∈ boxFamily I')
    (hproper : ∀ K, K ⊆ boxFamily I' → IsCompact K →
      IsCompact (P ∩ imagePoint Ψ ⁻¹' (Prod.snd ⁻¹' K)))
    {x : Total r d l} (hx : x ∈ P) :
    (∀ᶠ z in 𝓝 x.toAmbient, z ∈ Total.toAmbient '' M →
      Ψ z ∈ Total.toAmbient '' (imagePoint Ψ '' P)) ∧
    ∀ W ∈ 𝓝 x.toAmbient, ∀ᶠ y in 𝓝 (Ψ x.toAmbient),
      y ∈ Total.toAmbient '' (imagePoint Ψ '' P) → y ∈ Ψ '' (Total.toAmbient '' M ∩ W) := by
  constructor
  · obtain ⟨V, hV, hVU⟩ := Total.isInducing_toAmbient.isOpen_iff.1 hU
    have hxV : x.toAmbient ∈ V := by
      have hxU : x ∈ U := (hP ▸ hx : x ∈ M ∩ U).2
      rwa [← hVU] at hxU
    filter_upwards [hV.mem_nhds hxV] with z hz
    rintro ⟨y, hy, rfl⟩
    refine ⟨imagePoint Ψ y, ⟨y, hP ▸ ⟨hy, ?_⟩, rfl⟩, toAmbient_imagePoint hs y⟩
    rw [← hVU]
    exact hz
  · intro W hW
    have h := eventually_mem_imagePoint hinj hΨ hbox hproper hx
      (Total.continuous_toAmbient.continuousAt.preimage_mem_nhds hW)
    rw [Total.isInducing_toAmbient.nhds_eq_comap, eventually_comap] at h
    rw [← toAmbient_imagePoint hs x]
    filter_upwards [h] with y hy
    rintro ⟨y', hy', rfl⟩
    obtain ⟨z, ⟨hzP, hzW⟩, rfl⟩ := hy y' rfl hy'
    exact ⟨z.toAmbient, ⟨⟨z, (hP ▸ hzP : z ∈ M ∩ U).1, rfl⟩, hzW⟩,
      (toAmbient_imagePoint hs z).symm⟩

/-- The image of a relatively open part of a family of bordisms under an embedding, with new
intervals and box directions. -/
theorem exists_pBordSimplex_image (σ : PBordSimplex r n d k l) {U : Set (Total r d l)}
    (hU : IsOpen U) (hP : P = σ.M ∩ U) (hΨ : ContDiff ℝ ∞ Ψ) (hs : ∀ e, (Ψ e).2.2 = e.2.2)
    (hinj : Set.InjOn (imagePoint Ψ) P) (hd : ∀ x ∈ P, Injective (fderiv ℝ Ψ x.toAmbient))
    (I' : ∀ i, IntSimplex (k' i) l) (hbox : ∀ x ∈ P, (imagePoint Ψ x).2 ∈ boxFamily I')
    (hbdd : Bornology.IsBounded (Prod.fst '' (imagePoint Ψ '' P)))
    (hproper : ∀ K, K ⊆ boxFamily I' → IsCompact K →
      IsCompact (P ∩ imagePoint Ψ ⁻¹' (Prod.snd ⁻¹' K)))
    (hcut : ∀ i j, ∀ x ∈ P, (I' i).a j x.2.2 ≤ (imagePoint Ψ x).2.1 i →
      (imagePoint Ψ x).2.1 i ≤ (I' i).b j x.2.2 →
      IsSubmersiveOnAt (n + l) (Total.toAmbient '' σ.M)
        ((cutProj R d' l i).comp (fderiv ℝ Ψ x.toAmbient).toLinearMap)
        (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient) :
    ∃ τ : PBordSimplex R n d' k' l, τ.I = I' ∧ τ.M = imagePoint Ψ '' P ∧
      ∀ x ∈ P, ∀ v, v ∈ verticalSpace τ.M (imagePoint Ψ x) ↔
        ∃ u ∈ verticalSpace σ.M x, imageVec Ψ x u = v := by
  have hcompact : ∀ K, K ⊆ boxFamily I' → IsCompact K →
      IsCompact (imagePoint Ψ '' P ∩ Prod.snd ⁻¹' K) := fun K hK hKc => by
    rw [← Set.image_inter_preimage]
    exact (hproper K hK hKc).image (continuous_imagePoint hΨ)
  have hcond := fun x (hx : x ∈ P) =>
    exists_image_conditions hU hP hΨ hs hinj hbox hproper hx
  have hsub : ∀ {G : Type} [AddCommGroup G] [Module ℝ G] (p' : Ambient R d' l →ₗ[ℝ] G)
      (T : Submodule ℝ G) (x : Total r d l), x ∈ P →
      IsSubmersiveOnAt (n + l) (Total.toAmbient '' σ.M)
        (p'.comp (fderiv ℝ Ψ x.toAmbient).toLinearMap) T x.toAmbient →
      IsSubmersiveOnAt (n + l) (Total.toAmbient '' (imagePoint Ψ '' P)) p' T
        (imagePoint Ψ x).toAmbient := fun p' T x hx h => by
    rw [toAmbient_imagePoint hs]
    exact h.image hΨ (hd x hx) (hcond x hx).1 (hcond x hx).2 fun _ => rfl
  let τ : PBordSimplex R n d' k' l :=
    { I := I'
      M := imagePoint Ψ '' P
      subset_box := by
        rintro _ ⟨x, hx, rfl⟩
        exact hbox x hx
      isBounded := hbdd
      isClosed := fun x hx hb =>
        have : LocallyCompactSpace (ExtSimplex l) := ExtSimplex.isLocallyCompactSpace l
        mem_of_mem_closure_of_isCompact_inter_preimage (isOpen_boxes I') hcompact hx hb
      proper := hcompact
      submersion := by
        rintro _ ⟨x, hx, rfl⟩
        refine hsub _ _ x hx ?_
        have he : (simplexProj R d' l).comp (fderiv ℝ Ψ x.toAmbient).toLinearMap =
            simplexProj r d l :=
          LinearMap.ext fun e => fderiv_simplexCoord hΨ hs x.toAmbient e
        rw [he]
        exact σ.submersion x (hP ▸ hx : x ∈ σ.M ∩ U).1
      cut_submersive := by
        rintro i j _ ⟨x, hx, rfl⟩ h1 h2
        exact hsub _ _ x hx (hcut i j x hx h1 h2) }
  refine ⟨τ, rfl, rfl, fun x hx v => ?_⟩
  have hxM : x ∈ σ.M := (hP ▸ hx : x ∈ σ.M ∩ U).1
  obtain ⟨-, c, G, -, hG, -⟩ := σ.submersion x hxM
  have hT := tangentSpace_image hG ⟨x, hxM, rfl⟩ hΨ (hd x hx) (hcond x hx).1 (hcond x hx).2
  unfold verticalSpace
  rw [Submodule.mem_comap, toAmbient_imagePoint hs, show τ.M = imagePoint Ψ '' P from rfl, hT,
    Submodule.mem_map]
  constructor
  · rintro ⟨e, he, hev⟩
    have h0 : e.2.2 = 0 := (fderiv_simplexCoord hΨ hs x.toAmbient e).symm.trans
      (congrArg (fun z => z.2.2) hev)
    have heq : e = (e.1, e.2.1, 0) := Prod.ext rfl (Prod.ext rfl h0)
    refine ⟨(e.1, e.2.1), Submodule.mem_comap.2 ?_, ?_⟩
    · show ((e.1, e.2.1, 0) : Ambient r d l) ∈ _
      rw [← heq]
      exact he
    · rw [imageVec_apply, ← heq]
      exact Prod.ext (congrArg (fun z => z.1) hev) (congrArg (fun z => z.2.1) hev)
  · rintro ⟨u, hu, rfl⟩
    exact ⟨(u.1, u.2, 0), Submodule.mem_comap.1 hu,
      Prod.ext rfl (Prod.ext rfl (fderiv_simplexCoord hΨ hs _ _))⟩

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- The image of a relatively open part of a structured simplex under an embedding: on graphs it is
the image of the part under any map of graph spaces that moves the points by the embedding and the
vectors by its derivative and keeps the values. -/
theorem exists_strSimplex_image (σ : StrSimplex F E r n d k l) {U : Set (Total r d l)}
    (hU : IsOpen U) (hP : P = σ.M ∩ U) (hΨ : ContDiff ℝ ∞ Ψ) (hs : ∀ e, (Ψ e).2.2 = e.2.2)
    (hinj : Set.InjOn (imagePoint Ψ) P) (hd : ∀ x ∈ P, Injective (fderiv ℝ Ψ x.toAmbient))
    (I' : ∀ i, IntSimplex (k' i) l) (hbox : ∀ x ∈ P, (imagePoint Ψ x).2 ∈ boxFamily I')
    (hbdd : Bornology.IsBounded (Prod.fst '' (imagePoint Ψ '' P)))
    (hproper : ∀ K, K ⊆ boxFamily I' → IsCompact K →
      IsCompact (P ∩ imagePoint Ψ ⁻¹' (Prod.snd ⁻¹' K)))
    (hcut : ∀ i j, ∀ x ∈ P, (I' i).a j x.2.2 ≤ (imagePoint Ψ x).2.1 i →
      (imagePoint Ψ x).2.1 i ≤ (I' i).b j x.2.2 →
      IsSubmersiveOnAt (n + l) (Total.toAmbient '' σ.M)
        ((cutProj R d' l i).comp (fderiv ℝ Ψ x.toAmbient).toLinearMap)
        (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient)
    (Φ : GraphInf F E d l → GraphInf F E d' l)
    (hΦ : ∀ x ∈ P, ∀ u ∈ verticalSpace σ.M x, ∀ v : TotalSpace F E,
      Φ ((x.toInf, (extendZero r u.1, u.2)), v) =
        (((imagePoint Ψ x).toInf,
          (extendZero R (imageVec Ψ x u).1, (imageVec Ψ x u).2)), v)) :
    ∃ τ : StrSimplex F E R n d' k' l, τ.I = I' ∧ τ.M = imagePoint Ψ '' P ∧
      τ.graphInf = Φ '' (σ.graphInf ∩ {z | z.1.1 ∈ Total.toInf '' P}) := by
  obtain ⟨τ₀, hI, hM, hV⟩ := exists_pBordSimplex_image σ.toPBordSimplex hU hP hΨ hs hinj hd I'
    hbox hbdd hproper hcut
  have hPM : P ⊆ σ.M := fun x hx => (hP ▸ hx : x ∈ σ.M ∩ U).1
  -- the inverse on points
  have hex : ∀ y : τ₀.M, ∃ x, x ∈ P ∧ imagePoint Ψ x = y.1 := fun y => by
    have hy := y.2
    simp only [hM] at hy
    exact hy
  choose inv hinvP hinv using hex
  have hcinv : Continuous inv := by
    refine continuous_iff_continuousAt.2 fun y W hW => ?_
    have h := eventually_mem_imagePoint hinj hΨ hbox hproper (hinvP y) hW
    rw [hinv y] at h
    refine Filter.mem_map.2 (mem_of_superset
      (continuous_subtype_val.continuousAt.preimage_mem_nhds h) fun y' hy' => ?_)
    obtain ⟨z, ⟨hzP, hzW⟩, hz⟩ := hy' ⟨inv y', hinvP y', hinv y'⟩
    show inv y' ∈ W
    rwa [← hinj hzP (hinvP y') (hz.trans (hinv y').symm)]
  -- the inverse on vertical vectors
  have hbij : ∀ y : τ₀.M, ∃ e : verticalSpace σ.M (inv y) ≃ₗ[ℝ] verticalSpace τ₀.M y.1,
      ∀ u, (e u).1 = imageVec Ψ (inv y) u.1 := by
    intro y
    have hVy : ∀ v, v ∈ verticalSpace τ₀.M y.1 ↔
        ∃ u ∈ verticalSpace σ.M (inv y), imageVec Ψ (inv y) u = v := fun v => by
      have := hV (inv y) (hinvP y) v
      rwa [hinv y] at this
    refine ⟨LinearEquiv.ofBijective ((imageVec Ψ (inv y)).toLinearMap.restrict
      fun u hu => (hVy _).2 ⟨u, hu, rfl⟩) ⟨fun u v h => ?_, fun v => ?_⟩, fun u => rfl⟩
    · exact Subtype.ext (imageVec_injective hΨ hs (hd _ (hinvP y)) (congrArg Subtype.val h))
    · obtain ⟨u, hu, huv⟩ := (hVy v.1).1 v.2
      exact ⟨⟨u, hu⟩, Subtype.ext huv⟩
  choose e he using hbij
  let χ : verticalBundle τ₀.M → verticalBundle σ.M := fun p =>
    ⟨(inv ⟨p.1.1, p.2.1⟩, ((e ⟨p.1.1, p.2.1⟩).symm ⟨p.1.2, p.2.2⟩).1),
      hPM (hinvP _), ((e ⟨p.1.1, p.2.1⟩).symm ⟨p.1.2, p.2.2⟩).2⟩
  have hχ : Continuous χ := by
    have hy : Continuous fun p : verticalBundle τ₀.M => inv ⟨p.1.1, p.2.1⟩ :=
      hcinv.comp (Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _)
    refine Continuous.subtype_mk (hy.prodMk ?_) _
    refine EmbeddedFamily.continuous_of_injective_apply
      (A := fun p : verticalBundle τ₀.M => imageVec Ψ (inv ⟨p.1.1, p.2.1⟩))
      (u := fun p => p.1.2) ?_ (continuous_snd.comp continuous_subtype_val)
      (fun p => imageVec_injective hΨ hs (hd _ (hinvP _))) fun p => ?_
    · have hA : Continuous fun x : Total r d l => imageVec Ψ x :=
        continuous_const.clm_comp (((hΨ.continuous_fderiv (by simp)).comp
          Total.continuous_toAmbient).clm_comp continuous_const)
      exact hA.comp hy
    · rw [← he, LinearEquiv.apply_symm_apply]
  let τ : StrSimplex F E R n d' k' l := StrSimplex.ofContinuous τ₀
    (fun y => σ.base ⟨inv y, hPM (hinvP y)⟩)
    (σ.continuous_base.comp (hcinv.subtype_mk _))
    (fun y => (e y).symm.trans (σ.triv ⟨inv y, hPM (hinvP y)⟩))
    (σ.continuous_triv.comp hχ)
  refine ⟨τ, hI, hM, Set.ext fun z => ⟨?_, ?_⟩⟩
  · rintro ⟨p, rfl⟩
    refine ⟨_, ⟨⟨χ p, rfl⟩, ⟨(χ p).1.1, hinvP _, rfl⟩⟩, ?_⟩
    rw [hΦ _ (hinvP _) _ (χ p).2.2]
    have h1 : imagePoint Ψ (χ p).1.1 = p.1.1 := hinv _
    have h2 : imageVec Ψ (χ p).1.1 (χ p).1.2 = p.1.2 :=
      ((he ⟨p.1.1, p.2.1⟩ _).symm.trans
        (congrArg Subtype.val ((e ⟨p.1.1, p.2.1⟩).apply_symm_apply _)))
    exact Prod.ext (congrArg₂ (fun (y : Total R d' l) (v : (Fin R → ℝ) × (Fin d' → ℝ)) =>
      (y.toInf, (extendZero R v.1, v.2))) h1 h2) rfl
  · rintro ⟨_, ⟨⟨q, rfl⟩, ⟨x, hx, hxq⟩⟩, rfl⟩
    have hxq' : x = q.1.1 := Total.toInf_injective hxq
    subst hxq'
    rw [hΦ _ hx _ q.2.2]
    have hy : imagePoint Ψ q.1.1 ∈ τ.M := by
      show _ ∈ τ₀.M
      rw [hM]
      exact Set.mem_image_of_mem _ hx
    have hu : imageVec Ψ q.1.1 q.1.2 ∈ verticalSpace τ.M (imagePoint Ψ q.1.1) :=
      (hV _ hx _).2 ⟨_, q.2.2, rfl⟩
    refine ⟨⟨(imagePoint Ψ q.1.1, imageVec Ψ q.1.1 q.1.2), hy, hu⟩, Prod.ext rfl ?_⟩
    show σ.total (χ ⟨(imagePoint Ψ q.1.1, imageVec Ψ q.1.1 q.1.2), hy, hu⟩) = σ.total q
    have h1 : inv ⟨imagePoint Ψ q.1.1, hy⟩ = q.1.1 := hinj (hinvP _) hx (hinv _)
    have h2 : ((e ⟨imagePoint Ψ q.1.1, hy⟩).symm ⟨imageVec Ψ q.1.1 q.1.2, hu⟩).1 = q.1.2 := by
      refine imageVec_injective hΨ hs (hd _ (hinvP ⟨imagePoint Ψ q.1.1, hy⟩)) ?_
      rw [← he, LinearEquiv.apply_symm_apply]
      simp only [h1]
    exact σ.total_congr (Prod.ext h1 h2)

end CobordismSingularities.Looping
