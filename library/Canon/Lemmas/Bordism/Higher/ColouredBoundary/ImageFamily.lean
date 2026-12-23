/-
Images of structured families under embeddings.
-/
import Canon.CobordismProgram.StructuredFamily
import Canon.Lemmas.Bordism.Higher.StructuredImage

/-!
# Images of structured families under embeddings

A smooth map `Ψ` of the ambient spaces that keeps the coordinates of the simplex, and is on a family
of manifolds injective with injective derivative, carries the family and a structure on it to such a
family with a structure.

## Main result

* `HigherBord.exists_isBundleMap_image`: the image.
-/

open Bundle Set Filter Function Topology CobordismProgram
open CobordismSingularities.Looping (imagePoint imageVec imageVec_apply toAmbient_imagePoint
  continuous_imagePoint fderiv_simplexCoord imageVec_injective)
open scoped ContDiff

noncomputable section

namespace HigherBord

variable {r R n d l : ℕ} {M : Set (Total r d l)} {Ω : Set ((Fin d → ℝ) × ExtSimplex l)}
  {Ψ : Ambient r d l → Ambient R d l}

/-- Near the image of a point of `M` the image of `M` consists of images of points near it, when
`M` is proper over the open set `Ω` and the map is injective on it. -/
theorem eventually_mem_image_of_isCompact (hΩ : IsOpen Ω) (hΨ : ContDiff ℝ ∞ Ψ)
    (hinj : InjOn (imagePoint Ψ) M) (hMΩ : ∀ x ∈ M, (imagePoint Ψ x).2 ∈ Ω)
    (hproper : ∀ K ⊆ Ω, IsCompact K → IsCompact (M ∩ imagePoint Ψ ⁻¹' (Prod.snd ⁻¹' K)))
    {x : Total r d l} (hx : x ∈ M) {W : Set (Total r d l)} (hW : W ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 (imagePoint Ψ x), y ∈ imagePoint Ψ '' M → y ∈ imagePoint Ψ '' (M ∩ W) := by
  have : LocallyCompactSpace (ExtSimplex l) := ExtSimplex.isLocallyCompactSpace l
  obtain ⟨K, hK, hxK, hKΩ⟩ := exists_compact_subset hΩ (hMΩ x hx)
  have hC := (hproper K hKΩ hK).diff (isOpen_interior (s := W))
  have hnot : imagePoint Ψ x ∉
      imagePoint Ψ '' ((M ∩ imagePoint Ψ ⁻¹' (Prod.snd ⁻¹' K)) \ interior W) := by
    rintro ⟨z, ⟨⟨hzM, -⟩, hzW⟩, hz⟩
    exact hzW (hinj hzM hx hz ▸ mem_interior_iff_mem_nhds.2 hW)
  filter_upwards [(hC.image (continuous_imagePoint hΨ)).isClosed.isOpen_compl.mem_nhds hnot,
    (isOpen_interior.preimage continuous_snd).mem_nhds hxK] with y hy hyK
  rintro ⟨z, hz, rfl⟩
  refine ⟨z, ⟨hz, ?_⟩, rfl⟩
  by_contra hzW
  exact hy ⟨z, ⟨⟨hz, (interior_subset hyK : (imagePoint Ψ z).2 ∈ K)⟩,
    fun h => hzW (interior_subset h)⟩, rfl⟩

variable {X F : Type} {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)]

/-- **The image of a structured family under an embedding**, with the values of the structure
carried along by the derivative. -/
theorem exists_isBundleMap_image (hΩ : IsOpen Ω)
    (hM : ∀ x ∈ M, IsSubmersiveOnAt (n + l) (Total.toAmbient '' M)
      (simplexProj r d l) (simplexDirection l) x.toAmbient)
    (hΨ : ContDiff ℝ ∞ Ψ) (hs : ∀ e, (Ψ e).2.2 = e.2.2)
    (hinj : InjOn (imagePoint Ψ) M) (hd : ∀ x ∈ M, Injective (fderiv ℝ Ψ x.toAmbient))
    (hMΩ : ∀ x ∈ M, (imagePoint Ψ x).2 ∈ Ω)
    (hproper : ∀ K ⊆ Ω, IsCompact K → IsCompact (M ∩ imagePoint Ψ ⁻¹' (Prod.snd ⁻¹' K)))
    {f : verticalBundle M → TotalSpace F E} (hf : IsBundleMap F M f) :
    CobordismProgram.IsFamily n Ω (imagePoint Ψ '' M) ∧
      ∃ f' : verticalBundle (imagePoint Ψ '' M) → TotalSpace F E, IsBundleMap F _ f' ∧
        bundleGraph f' = range fun q : verticalBundle M => (((imagePoint Ψ q.1.1).toInf,
          (extendZero R (imageVec Ψ q.1.1 q.1.2).1, (imageVec Ψ q.1.1 q.1.2).2)), f q) := by
  have hnear {x : Total r d l} (hx : x ∈ M) {W : Set (Total r d l)} (hW : W ∈ 𝓝 x) :=
    eventually_mem_image_of_isCompact hΩ hΨ hinj hMΩ hproper hx hW
  have h1 (x : Total r d l) : ∀ᶠ z in 𝓝 x.toAmbient, z ∈ Total.toAmbient '' M →
      Ψ z ∈ Total.toAmbient '' (imagePoint Ψ '' M) := by
    refine .of_forall fun z => ?_
    rintro ⟨y, hy, rfl⟩
    exact ⟨_, mem_image_of_mem _ hy, toAmbient_imagePoint hs y⟩
  have h2 {x : Total r d l} (hx : x ∈ M) : ∀ W ∈ 𝓝 x.toAmbient, ∀ᶠ y in 𝓝 (Ψ x.toAmbient),
      y ∈ Total.toAmbient '' (imagePoint Ψ '' M) → y ∈ Ψ '' (Total.toAmbient '' M ∩ W) := by
    intro W hW
    have h := hnear hx (Total.continuous_toAmbient.continuousAt.preimage_mem_nhds hW)
    rw [Total.isInducing_toAmbient.nhds_eq_comap, eventually_comap] at h
    rw [← toAmbient_imagePoint hs x]
    filter_upwards [h] with y hy
    rintro ⟨y', hy', rfl⟩
    obtain ⟨z, ⟨hzM, hzW⟩, rfl⟩ := hy y' rfl hy'
    exact ⟨z.toAmbient, ⟨⟨z, hzM, rfl⟩, hzW⟩, (toAmbient_imagePoint hs z).symm⟩
  have hV (x : Total r d l) (hx : x ∈ M) (v) : v ∈ verticalSpace (imagePoint Ψ '' M)
      (imagePoint Ψ x) ↔ ∃ u ∈ verticalSpace M x, imageVec Ψ x u = v := by
    obtain ⟨-, c, G, -, hG, -⟩ := hM x hx
    have hT := tangentSpace_image hG ⟨x, hx, rfl⟩ hΨ (hd x hx) (h1 x) (h2 hx)
    unfold verticalSpace
    rw [Submodule.mem_comap, toAmbient_imagePoint hs, hT, Submodule.mem_map]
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
  refine ⟨⟨?_, fun K hK hKc => ?_, ?_⟩, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hMΩ x hx
  · rw [← image_inter_preimage]
    exact (hproper K hK hKc).image (continuous_imagePoint hΨ)
  · rintro _ ⟨x, hx, rfl⟩
    rw [toAmbient_imagePoint hs]
    exact (hM x hx).image hΨ (hd x hx) (h1 x) (h2 hx) (fderiv_simplexCoord hΨ hs x.toAmbient)
  -- the inverse on points
  choose inv hinvM hinv using fun y : imagePoint Ψ '' M => y.2
  have hcinv : Continuous inv := by
    refine continuous_iff_continuousAt.2 fun y W hW => ?_
    have h := hnear (hinvM y) hW
    rw [hinv y] at h
    refine mem_map.2 (mem_of_superset
      (continuous_subtype_val.continuousAt.preimage_mem_nhds h) fun y' hy' => ?_)
    obtain ⟨z, ⟨hzM, hzW⟩, hz⟩ := hy' y'.2
    show inv y' ∈ W
    rwa [← hinj hzM (hinvM y') (hz.trans (hinv y').symm)]
  -- the inverse on vertical vectors
  have hbij (y : imagePoint Ψ '' M) : ∃ e : verticalSpace M (inv y) ≃ₗ[ℝ]
      verticalSpace (imagePoint Ψ '' M) y.1, ∀ u, (e u).1 = imageVec Ψ (inv y) u.1 := by
    have hVy (v) : v ∈ verticalSpace (imagePoint Ψ '' M) y.1 ↔
        ∃ u ∈ verticalSpace M (inv y), imageVec Ψ (inv y) u = v := by
      have := hV (inv y) (hinvM y) v
      rwa [hinv y] at this
    refine ⟨LinearEquiv.ofBijective ((imageVec Ψ (inv y)).toLinearMap.restrict
      fun u hu => (hVy _).2 ⟨u, hu, rfl⟩) ⟨fun u v h => ?_, fun v => ?_⟩, fun u => rfl⟩
    · exact Subtype.ext (imageVec_injective hΨ hs (hd _ (hinvM y)) (congrArg Subtype.val h))
    · obtain ⟨u, hu, huv⟩ := (hVy v.1).1 v.2
      exact ⟨⟨u, hu⟩, Subtype.ext huv⟩
  choose e he using hbij
  let χ : verticalBundle (imagePoint Ψ '' M) → verticalBundle M := fun p =>
    ⟨(inv ⟨p.1.1, p.2.1⟩, ((e ⟨p.1.1, p.2.1⟩).symm ⟨p.1.2, p.2.2⟩).1),
      hinvM _, ((e ⟨p.1.1, p.2.1⟩).symm ⟨p.1.2, p.2.2⟩).2⟩
  have hχ : Continuous χ := by
    have hy : Continuous fun p : verticalBundle (imagePoint Ψ '' M) => inv ⟨p.1.1, p.2.1⟩ :=
      hcinv.comp (Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _)
    refine Continuous.subtype_mk (hy.prodMk ?_) _
    refine EmbeddedFamily.continuous_of_injective_apply
      (A := fun p : verticalBundle (imagePoint Ψ '' M) => imageVec Ψ (inv ⟨p.1.1, p.2.1⟩))
      (u := fun p => p.1.2) ?_ (continuous_snd.comp continuous_subtype_val)
      (fun p => imageVec_injective hΨ hs (hd _ (hinvM _))) fun p => ?_
    · have hA : Continuous fun x : Total r d l => imageVec Ψ x :=
        continuous_const.clm_comp (((hΨ.continuous_fderiv (by simp)).comp
          Total.continuous_toAmbient).clm_comp continuous_const)
      exact hA.comp hy
    · rw [← he, LinearEquiv.apply_symm_apply]
  refine ⟨f ∘ χ, ⟨hf.1.comp hχ, fun y => ?_⟩, Set.ext fun z => ⟨?_, ?_⟩⟩
  · obtain ⟨b, L, hL⟩ := hf.2 ⟨inv y, hinvM y⟩
    exact ⟨b, (e y).symm.trans L, fun v => hL _⟩
  · rintro ⟨p, rfl⟩
    have h3 : imagePoint Ψ (χ p).1.1 = p.1.1 := hinv _
    have h4 : imageVec Ψ (χ p).1.1 (χ p).1.2 = p.1.2 :=
      ((he ⟨p.1.1, p.2.1⟩ _).symm.trans
        (congrArg Subtype.val ((e ⟨p.1.1, p.2.1⟩).apply_symm_apply _)))
    refine ⟨χ p, ?_⟩
    simp only [h3, h4]
    rfl
  · rintro ⟨q, rfl⟩
    have hy : imagePoint Ψ q.1.1 ∈ imagePoint Ψ '' M := mem_image_of_mem _ q.2.1
    have hu : imageVec Ψ q.1.1 q.1.2 ∈ verticalSpace (imagePoint Ψ '' M) (imagePoint Ψ q.1.1) :=
      (hV _ q.2.1 _).2 ⟨_, q.2.2, rfl⟩
    refine ⟨⟨(imagePoint Ψ q.1.1, imageVec Ψ q.1.1 q.1.2), hy, hu⟩, Prod.ext rfl ?_⟩
    have h3 : inv ⟨imagePoint Ψ q.1.1, hy⟩ = q.1.1 := hinj (hinvM _) q.2.1 (hinv _)
    have h4 : ((e ⟨imagePoint Ψ q.1.1, hy⟩).symm ⟨imageVec Ψ q.1.1 q.1.2, hu⟩).1 = q.1.2 := by
      refine imageVec_injective hΨ hs (hd _ (hinvM ⟨imagePoint Ψ q.1.1, hy⟩)) ?_
      rw [← he, LinearEquiv.apply_symm_apply]
      simp only [h3]
    exact congrArg f (Subtype.ext (Prod.ext h3 h4))

end HigherBord

end
