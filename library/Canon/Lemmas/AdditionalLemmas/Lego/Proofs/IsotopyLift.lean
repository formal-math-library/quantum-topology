/-
Isotopies inside a piece come from its models.
-/
import Canon.Lemmas.BordismPresentation.Markings.IsotopySteps
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.Nested

/-!
# Isotopies of a model

An isotopy of a surface which is constant outside a piece comes from an isotopy of each model of the
piece which is constant on the boundary.

## Main results

* `AdditionalLemmas.Lego.exists_isotopic_lift`: the isotopy of the model.
* `AdditionalLemmas.Lego.exists_toClass_eq`: isotopic markings of the model.
-/

open scoped Manifold ContDiff Topology
open Set Surface BordismPresentation BordismPresentation.Markings

noncomputable section

namespace AdditionalLemmas.Lego

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M : Marking X} {U : Set S}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y] [IsManifold (𝓡∂ 2) ∞ Y]
  {Z : ESurface (𝓡∂ 2) Y} {π : Y → S}

/-- **Lifts of isotopies.** -/
theorem exists_isotopic_lift (hπ : IsInnerModel Z M U π) {f : S ≃ₜ S}
    (hf : Homeomorph.IsotopicThrough (Homeomorph.fixing Uᶜ) f 1) :
    ∃ g : Y ≃ₜ Y, Homeomorph.IsotopicThrough (Homeomorph.fixing ((𝓡∂ 2).boundary Y)) g 1 ∧
      ∀ y, π (g y) = f (π y) := by
  have := X.t2Space
  have := Z.t2Space
  have := Z.compactSpace
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 hf
  have hdense : Dense ((𝓡∂ 2).boundary Y)ᶜ := by
    rw [ModelWithCorners.compl_boundary]
    exact ModelWithCorners.dense_interior (I := 𝓡∂ 2) (M := Y)
  have hFU : ∀ t x, F (t, x) ∈ U ↔ x ∈ U := fun t x => by
    obtain ⟨k, hk, hkF⟩ := hF t
    rw [← hkF]
    refine ⟨fun h => by_contra fun hx => ?_, fun hx => by_contra fun h => ?_⟩
    · exact hx (hk x hx ▸ h)
    · exact h ((k.injective (hk _ h)).symm ▸ hx)
  obtain ⟨G, hG, hπG⟩ := exists_lift_of_dense hπ (T := unitInterval × Y)
    (ψ := fun p => F (p.1, π p.2))
    (F.continuous.comp (continuous_fst.prodMk (hπ.model.continuous.comp continuous_snd)))
    (T₀ := univ ×ˢ ((𝓡∂ 2).boundary Y)ᶜ) (dense_univ.prod hdense) (fun p O hO => by
      obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 hO
      obtain ⟨a, b, -, hab, habA⟩ := exists_Icc_mem_subset_of_mem_nhds hA
      obtain ⟨C, hC, hpC, hCB, hpre⟩ :=
        Manifold.HalfSpace.exists_isOpen_isPreconnected_inter_interior (n := 2) p.2 hB
      refine ⟨Icc a b ×ˢ C, prod_mem_nhds hab (hC.mem_nhds hpC), (prod_mono habA hCB).trans hAB, ?_⟩
      rw [prod_inter_prod, inter_univ, ModelWithCorners.compl_boundary]
      exact isPreconnected_Icc.prod hpre)
    fun p hp => (hFU _ _).2 (hπ.mapsTo_interior hp.2)
  -- the isotopy ends at the identity and is constant on the boundary
  have hG1 : ∀ y, G (1, y) = y := fun y => by
    refine congrFun (Continuous.ext_on hdense (hG.comp (Continuous.prodMk_right _)) continuous_id
      fun y hy => ?_) y
    exact (hπ.eq_of_apply_eq hy (((hπG _).trans (h1 _)).symm)).symm
  have hGb : ∀ y ∈ (𝓡∂ 2).boundary Y, ∀ t, G (t, y) = y := fun y hy t => by
    have hsub : range (fun t => G (t, y)) ⊆ π ⁻¹' {π y} := by
      rintro _ ⟨t, rfl⟩
      obtain ⟨k, hk, hkF⟩ := hF t
      exact (hπG _).trans ((hkF _).symm.trans (hk _ fun h => hπ.preimage_eq.subset h hy))
    have hpre : IsPreconnected (range fun t => G (t, y)) :=
      isPreconnected_range (hG.comp (Continuous.prodMk_left _))
    have hs : (range fun t => G (t, y)).Subsingleton := by
      by_contra h
      exact (hpre.infinite_of_nontrivial (not_subsingleton_iff.1 h))
        ((hπ.model.finite_fibre _).subset hsub)
    exact (hs ⟨t, rfl⟩ ⟨1, rfl⟩).trans (hG1 y)
  have hint : ∀ t y, G (t, y) ∈ (𝓡∂ 2).boundary Y ↔ y ∈ (𝓡∂ 2).boundary Y := fun t y => by
    have e : ∀ z, z ∈ (𝓡∂ 2).boundary Y ↔ π z ∉ U := fun z => by
      have := Set.ext_iff.1 hπ.preimage_eq z
      simp only [mem_preimage, mem_compl_iff] at this
      tauto
    rw [e, e, hπG, hFU]
  have hbij : ∀ t, Function.Bijective fun y => G (t, y) := fun t => by
    obtain ⟨k, hk, hkF⟩ := hF t
    refine ⟨fun y y' h => ?_, fun z => ?_⟩
    · by_cases hy : y ∈ (𝓡∂ 2).boundary Y
      · have hy' : y' ∈ (𝓡∂ 2).boundary Y :=
          (hint t y').1 ((show G (t, y) = G (t, y') from h) ▸ (hint t y).2 hy)
        rw [← hGb y hy t, ← hGb y' hy' t]
        exact h
      · refine hπ.eq_of_apply_eq hy (k.injective ?_)
        rw [hkF, hkF, ← hπG (t, y), ← hπG (t, y')]
        exact congrArg π h
    · by_cases hz : z ∈ (𝓡∂ 2).boundary Y
      · exact ⟨z, hGb z hz t⟩
      · have hzU := hπ.mapsTo_interior hz
        have hkz : k.symm (π z) ∈ U := by
          rw [← hFU t, ← hkF, k.apply_symm_apply]
          exact hzU
        obtain ⟨y, hy, e⟩ := hπ.image_eq.symm.subset hkz
        refine ⟨y, (hπ.eq_of_apply_eq hz ?_).symm⟩
        rw [hπG]
        show _ = F (t, π y)
        rw [← hkF, e, k.apply_symm_apply]
  let g : unitInterval → Y ≃ₜ Y := fun t => Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (hbij t)) (hG.comp (Continuous.prodMk_right t))
  refine ⟨g 0, Homeomorph.isotopicThrough_iff.2 ⟨⟨G, hG⟩, fun _ => rfl, hG1, fun t =>
    ⟨g t, fun y hy => hGb y hy t, fun _ => rfl⟩⟩, fun y => (hπG _).trans (h0 _)⟩

/-- **Isotopic markings.**  The image of a carried marking under an isotopy inside the piece is
carried from an isotopic marking of the model. -/
theorem exists_toClass_eq [FiniteDimensional ℝ E] (hπ : IsInnerModel Z M U π) {f : S ≃ₜ S}
    (hf : Homeomorph.IsotopicThrough (Homeomorph.fixing Uᶜ) f 1) {R : Marking Z} {N : Marking X}
    (hN : Marking.IsImage f (hπ.push R) N) :
    ∃ R' : Marking Z, R'.toClass = R.toClass ∧ hπ.push R' = N ∧ (R.IsStandard → R'.IsStandard) := by
  obtain ⟨g, hg, e⟩ := exists_isotopic_lift hπ hf
  let g' : homeoGroup Z.orientation (∅ : Set Y) := ⟨g, mem_homeoGroup_of_isotopic hg⟩
  have hfix : ∀ A : Set S, Disjoint A U → f '' A = A := fun A hA =>
    (image_congr fun x hx => hf.mem_left x (disjoint_left.1 hA hx)).trans (image_id _)
  have hA : ∀ A : Set Y, π '' (g '' A) = f '' (π '' A) := fun A => by
    rw [image_image, image_image]
    exact image_congr fun y _ => e y
  refine ⟨imageMarking g' R, toClass_imageMarking (h := g') hg R, Marking.ext ?_ ?_ ?_,
    fun h => isStandard_imageMarking g' h⟩
  · rw [hN.1]
    show outer M U ∪ (fun c => π '' c) '' ((fun c => g '' c) '' R.curves) =
      (fun c => f '' c) '' (outer M U ∪ (fun c => π '' c) '' R.curves)
    rw [image_union, image_image, image_image]
    refine congrArg₂ _ ?_ (image_congr fun c _ => hA c)
    refine ((image_congr fun c hc => ?_).trans (image_id _)).symm
    exact hfix c ((curve_subset_or_disjoint hπ.isAdapted hc.1).resolve_left hc.2)
  · rw [hN.2.1]
    show M.points \ U ∪ π '' (g '' R.points) = f '' (M.points \ U ∪ π '' R.points)
    rw [image_union, hA]
    refine congrArg₂ _ (hfix _ disjoint_sdiff_left).symm rfl
  · rw [hN.2.2]
    show (M.seams \ seamsIn M.seams U) ∪ (fun A => π '' A) '' ((fun A => g '' A) '' R.seams) =
      (fun A => f '' A) '' ((M.seams \ seamsIn M.seams U) ∪ (fun A => π '' A) '' R.seams)
    rw [image_union, image_image, image_image]
    refine congrArg₂ _ ?_ (image_congr fun A _ => hA A)
    refine ((image_congr fun A hA => ?_).trans (image_id _)).symm
    exact hfix A (disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 fun h => hA.2 ⟨hA.1, h⟩))

end AdditionalLemmas.Lego
