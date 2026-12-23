/-
A fusion of markings by straight triangles can be undone by a fusion.
-/
import Canon.BordismPresentation.GenusZero.Witnesses.FusionBack
import Canon.Lemmas.FurtherTheory.GraphMarking.SeamMoves
import Canon.Lemmas.FurtherNotions.SeamMoves
import Canon.FurtherNotions.SeamMoves.Witnesses.Image
import Canon.FurtherNotions.SeamMoves.Witnesses.LowerSeams

/-!
# Fusions there and back

After a fusion, a second one leads back to the isotopy class of the first marking.

## Main result

* `FurtherNotions.SeamMoves.exists_isAssociativityMove_back`
-/

open scoped Manifold ContDiff
open Metric Set Surface Surface.Planar FurtherTheory BordismPresentation

noncomputable section

namespace FurtherNotions.SeamMoves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}

/-- A symmetry of the sphere with four holes may be put before a chart. -/
theorem isPieceChart_comp_symmetry {D : Set (Set S)} {V : Set S} {φ : ℂ → S} {r : ℂ → ℂ}
    (hφ : IsPieceChart X D V 4 fourHoles φ) (hc : ContinuousOn r (holedDisc 4 fourHoles))
    (hK : BijOn r (holedDisc 4 fourHoles) (holedDisc 4 fourHoles))
    (hO : BijOn r (openHoledDisc 4 fourHoles) (openHoledDisc 4 fourHoles))
    (ho : ∀ z ∈ openHoledDisc 4 fourHoles, IsOrientationPreservingAt r z)
    (hC : ∀ C ∈ circles 4 fourHoles, r '' C ∈ circles 4 fourHoles)
    (hV : MapsTo r (vertices 4 fourHoles) (vertices 4 fourHoles)) :
    IsPieceChart X D V 4 fourHoles (φ ∘ r) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hφ
  refine ⟨h1.comp hc hK.mapsTo, h2.comp hO.injOn hO.mapsTo, ?_,
    fun z hz => (h4 _ (hO.mapsTo hz)).comp_right (ho z hz), fun C h => ?_, h6.comp hV⟩
  · rwa [image_comp, hO.image_eq]
  · obtain ⟨hi, hD⟩ := h5 _ (hC C h)
    exact ⟨hi.comp (hK.injOn.mono fun w hw => (Markings.mem_rim_of_mem_circle h hw).1)
      (mapsTo_image r C), image_comp φ r C ▸ hD⟩

/-- **A second fusion leads back.** -/
theorem exists_isAssociativityMove_back [FiniteDimensional ℝ E]
    {M M' : FurtherTheory.Marking X IsStraightTriangle} (h : IsAssociativityMove M M') :
    ∃ N : FurtherTheory.Marking X IsStraightTriangle, IsAssociativityMove M' N ∧ M ≈ N := by
  have := X.t2Space
  obtain ⟨φ, hφ, hφ', ho⟩ := h
  obtain ⟨r, g, hrc, hrK, hrO, hror, hrC, hrV, hrcur, hrp, hrs, hg, hgcur, hgp, hgs⟩ :=
    GenusZero.exists_fusionTurn
  obtain ⟨χ, χ', h₁, h₂, hup, hs⟩ := exists_pieces_fusion
  obtain ⟨η, η', h₃, h₄, hup', hs'⟩ := exists_pieces_mirror
  have hmc : mirror '' fusionCurve = sphere 1 2 := by
    rw [fusionCurve, FusionWitness.mirror_image_sphere]
    simp [mirror]
  have hmp : mirror fusionPoint = 1 - 2 * Complex.I := by
    apply Complex.ext <;> simp [mirror, fusionPoint]
  -- both markings have straight seams after isotopies
  obtain ⟨M₁, hM₁, hc₁, hp₁, he₁⟩ := exists_straight_pieces FusionWitness.isCut_fusion h₁ h₂ hup
    hφ.1 hφ.2.1 hφ.2.2.1 hφ.2.2.2.1
  obtain ⟨M₂, hM₂, hc₂, hp₂, he₂⟩ := exists_straight_pieces (M := M') (φ := φ)
    FusionWitness.isCut_mirror h₃ h₄ hup' (hmc.symm ▸ hφ'.1) (hmc.symm ▸ hφ'.2.1)
      (hmp.symm ▸ hφ'.2.2.1) hφ'.2.2.2.1
  rw [hs] at he₁
  rw [hs'] at he₂
  set U := φ '' openHoledDisc 4 fourHoles with hU
  have hUo : IsOpen U := (isCutSystem M).isOpen_piece sdiff_subset hφ.1.2.2.1
  have hrU : (φ ∘ r) '' openHoledDisc 4 fourHoles = U := by rw [image_comp, hrO.image_eq]
  have hrc1 : (φ ∘ r) '' sphere (-1) 2 = φ '' sphere 1 2 := by
    rw [image_comp, show sphere (-1 : ℂ) 2 = fusionCurve from rfl, hrcur, hmc]
  -- the turn carries arcs below the holes to arcs off the image of the upper half
  have hlow : ∀ t ⊆ holedDisc 4 fourHoles ∩ {z | z.im ≤ 0},
      Disjoint (φ '' (r '' t)) ((φ ∘ r) '' (openHoledDisc 4 {-2, 0, 2} ∩ {z | 0 < z.im})) := by
    refine fun t ht => disjoint_left.2 ?_
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ ⟨w, ⟨hwO, hwi⟩, e⟩
    have hrw : r w ∈ openHoledDisc 4 fourHoles := hrO.mapsTo hwO
    have hrz : r z ∈ openHoledDisc 4 fourHoles := Markings.mem_open_of_apply_mem hφ.1
      (hrK.mapsTo (ht hz).1) (e ▸ mem_image_of_mem φ hrw)
    obtain rfl := hrK.injOn (openHoledDisc_subset _ _ hwO) (ht hz).1 (hφ.1.2.1 hrw hrz e)
    exact lt_irrefl (0 : ℝ) (lt_of_lt_of_le hwi (ht hz).2)
  -- the image of the first marking under the isotopy of the turn
  obtain ⟨f, hf, hf0, hf1⟩ := Markings.exists_pushHomeo_of_isOpen hUo hφ.1 hg
  obtain ⟨N₁, hN₁⟩ := FurtherTheory.Marking.exists_isImage f M₁
  have hfix : ∀ {A : Set S}, Disjoint A U → (f : S ≃ₜ S) '' A = A := fun {A} hA => by
    conv_rhs => rw [← image_id A]
    exact image_congr fun x hx => hf0 x (disjoint_left.1 hA hx)
  have hfim : ∀ {s : Set ℂ}, s ⊆ holedDisc 4 fourHoles →
      (f : S ≃ₜ S) '' (φ '' s) = φ '' (g '' s) := fun {s} hs => by
    rw [image_image, image_image]
    exact image_congr fun z hz => hf1 z (hs hz)
  obtain ⟨ec, eu, ep⟩ := hφ.curves_points (.inl rfl)
  obtain ⟨ec', eu', ep'⟩ := hφ'.curves_points (.inr rfl)
  have hoff : ∀ c ∈ M.curves \ {φ '' sphere (-1) 2}, Disjoint c U := fun c hc =>
    disjoint_left.2 fun x hx hxU => (Markings.mem_region.1
      (Markings.subset_region hφ.1.2.2.1 hxU)).2 c hc hx
  have hNc : N₁.curves = insert ((φ ∘ r) '' sphere 1 2) (M.curves \ {φ '' sphere (-1) 2}) := by
    rw [hN₁.1, hc₁]
    conv_lhs => rw [← insert_eq_of_mem hφ.2.1, ← insert_sdiff_singleton, image_insert_eq,
      hfim ((sphere_subset_openHoledDisc (.inl rfl)).trans (openHoledDisc_subset _ _)),
      image_congr fun c hc => hfix (hoff c hc), image_id']
    rw [show sphere (-1 : ℂ) 2 = fusionCurve from rfl, hgcur, hmc, image_comp]
  have hNp : N₁.points = insert ((φ ∘ r) (1 - 2 * Complex.I)) (M.points \ φ '' sphere (-1) 2) := by
    rw [hN₁.2.1, hp₁]
    conv_lhs => rw [ep, image_insert_eq]
    rw [show (-1 - 2 * Complex.I : ℂ) = fusionPoint from rfl, hf1 _ (openHoledDisc_subset _ _
      (sphere_subset_openHoledDisc (.inl rfl) FusionWitness.fusionPoint_mem)), hgp, hmp, ← eu]
    exact congrArg _ (hfix (disjoint_left.2 fun x hx => hx.2))
  have hrS : (φ ∘ r) '' sphere 1 2 ⊆ U :=
    hrU ▸ image_mono (sphere_subset_openHoledDisc (.inr rfl))
  have hp1 : (1 - 2 * Complex.I : ℂ) ∈ sphere (1 : ℂ) 2 := by simp [mem_sphere_iff_norm]
  have hNc' : N₁.curves \ {(φ ∘ r) '' sphere 1 2} = M.curves \ {φ '' sphere (-1) 2} := by
    rw [hNc]
    refine insert_sdiff_self_of_notMem fun h =>
      disjoint_left.1 (hoff _ h) (mem_image_of_mem _ hp1) ?_
    exact hrS (mem_image_of_mem _ hp1)
  have hne : ∀ (K : FurtherTheory.Marking X IsStraightTriangle) {A : Set S}, A ∉ K.distinguished :=
    fun K => eq_empty_iff_forall_notMem.1 (K.distinguished_eq_empty fun _ _ _ _ h => h.2.2.1) _
  have hcut₁ : HasCutAt M₂ (φ ∘ r) (-1) := by
    refine ⟨?_, ?_, ?_, ?_, fun A hA => (hne M₂ hA.1).elim⟩
    · rw [hrc1, hc₂, hp₂]
      exact isPieceChart_comp_symmetry hφ'.1 hrc hrK hrO hror hrC hrV
    · rw [hrc1, hc₂]
      exact hφ'.2.1
    · rw [hp₂, Function.comp_apply, show (-1 - 2 * Complex.I : ℂ) = fusionPoint from rfl, hrp, hmp]
      exact hφ'.2.2.1
    · intro A hA
      rcases he₂.subset hA with ⟨s, hs, rfl⟩ | hA
      · obtain ⟨t, ht, rfl⟩ := hrs.superset hs
        exact hlow t (Marking.fusionSeam_spec ht).1
      · refine disjoint_left.2 fun x hx hxr => hA.2 ⟨hA.1, x, hx, hrU.subset ?_⟩
        exact image_mono inter_subset_left hxr
  have hcut₂ : HasCutAt N₁ (φ ∘ r) 1 := by
    refine ⟨?_, hNc ▸ mem_insert _ _, hNp ▸ mem_insert _ _, ?_, fun A hA => (hne N₁ hA.1).elim⟩
    · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hφ.isPieceChart (.inl rfl)
      refine isPieceChart_comp_symmetry ?_ hrc hrK hrO hror hrC hrV
      exact ⟨a1, a2, hNc' ▸ a3, a4, hNc' ▸ a5, fun v hv => (a6 hv).imp_left fun h => hNp ▸ .inr h⟩
    · rw [hN₁.2.2.1]
      rintro _ ⟨A, hA, rfl⟩
      rcases he₁.subset hA with ⟨s, hs, rfl⟩ | hA
      · obtain ⟨t, ht, e⟩ := hgs.subset (mem_image_of_mem _ hs)
        change r '' (mirror '' t) = g '' s at e
        beta_reduce
        rw [hfim ((Marking.fusionSeam_spec hs).1.trans inter_subset_left), ← e]
        refine hlow _ ?_
        rintro _ ⟨z, hz, rfl⟩
        exact Marking.mirror_spec.1 z ((Marking.fusionSeam_spec ht).1 hz)
      · have hAU : Disjoint A U := disjoint_left.2 fun x hx hxU => hA.2 ⟨hA.1, x, hx, hxU⟩
        beta_reduce
        rw [hfix hAU]
        exact hAU.mono_right (hrU ▸ image_mono inter_subset_left)
  -- outside the sphere with four holes nothing changes
  have hgO : ∀ z ∈ openHoledDisc 4 fourHoles, g z ∈ openHoledDisc 4 fourHoles := fun z hz => by
    by_contra h
    exact h ((g.injective (hg.mem_left (g z) h)).symm ▸ hz)
  have hout₂ := (Marking.seamsIn_exchange (he₂.trans (union_comm _ _)) (by
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    obtain ⟨z, hz, hzO⟩ := (Marking.fusionSeam_spec hs).2
    exact ⟨φ (mirror z), mem_image_of_mem _ (mem_image_of_mem _ hz),
      mem_image_of_mem _ (Marking.mirror_spec.2.1 z hzO)⟩)).2
  have heN : N₁.edges = M.edges \ seamsIn M.edges U ∪
      (fun A => (f : S ≃ₜ S) '' A) '' ((fun s => φ '' s) '' fusionSeams) := by
    rw [hN₁.2.2.1, he₁, image_union, union_comm]
    exact congrArg (· ∪ _) ((image_congr fun A hA => hfix (disjoint_left.2 fun x hx hxU =>
      hA.2 ⟨hA.1, x, hx, hxU⟩)).trans (image_id' _))
  have hout₁ := (Marking.seamsIn_exchange heN (by
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    obtain ⟨z, hz, hzO⟩ := (Marking.fusionSeam_spec hs).2
    exact ⟨_, mem_image_of_mem _ (mem_image_of_mem _ hz),
      hf1 z (openHoledDisc_subset _ _ hzO) ▸ mem_image_of_mem _ (hgO z hzO)⟩)).2
  have hmove : IsAssociativityMove M₂ N₁ := by
    refine ⟨φ ∘ r, hcut₁, hcut₂, ⟨_, sdiff_subset, hcut₁.1.2.2.1⟩,
      ⟨_, sdiff_subset, hcut₂.1.2.2.1⟩, ?_, ?_, ?_, ?_⟩
    · rw [(hcut₁.curves_points (.inl rfl)).1, (hcut₂.curves_points (.inr rfl)).1, hrc1, hc₂, hNc',
        ← ec, ← ec', ho.2.2.1]
    · rw [show (φ ∘ r) '' openHoledDisc 4 {-2, 0, 2} = U from hrU, hp₂, hNp,
        insert_sdiff_of_mem _ (hrS (mem_image_of_mem _ hp1)), ← eu]
      exact ho.2.2.2.1.symm.trans (sdiff_idem ..).symm
    · rw [show (φ ∘ r) '' openHoledDisc 4 {-2, 0, 2} = U from hrU, hout₁, hout₂]
      exact ho.2.2.2.2.1.symm
    · rw [M₂.distinguished_eq_empty fun _ _ _ _ h => h.2.2.1,
        N₁.distinguished_eq_empty fun _ _ _ _ h => h.2.2.1]
  -- carry the second fusion to the given marking
  obtain ⟨k, hk, hkM⟩ := Setoid.symm hM₂
  have hk' := Homeomorph.mem_isotopicToOne.1 hk
  let k' : homeoGroup X.orientation (∅ : Set S) := ⟨k, Markings.mem_homeoGroup_of_isotopic hk'⟩
  obtain ⟨N, hN⟩ := FurtherTheory.Marking.exists_isImage k' N₁
  refine ⟨N, isAssociativityMove_image (g := k') hkM hN hmove,
    Setoid.trans hM₁ (Setoid.trans ?_ ⟨k, hk, hN⟩)⟩
  exact ⟨⟨f, homeoGroup_le_fixing f.2⟩, Homeomorph.mem_isotopicToOne.2 hf, hN₁⟩

end FurtherNotions.SeamMoves
