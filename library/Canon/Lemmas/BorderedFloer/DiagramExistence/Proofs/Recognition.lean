/-
Bodies cut into balls by slabs are handlebodies.
-/
import Canon.Bridge.Proofs.Manifold3.HeegaardSplitting
import Canon.Bridge.Proofs.Surface.CutSystem.CurvesTransitive
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.HandlebodySlabs
import Canon.Lemmas.Manifold3.HandlebodySurface
import Canon.Lemmas.Surface.DiscType
import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.OfSlabs

/-!
# Recognition of handlebodies

A body with a closed surface of genus `g` as boundary, cut into balls by `g` slabs whose middle
rims leave that surface connected, is the standard handlebody of genus `g`, surface to frontier:
both have cutting maps along their rims, cut curves of one genus correspond, and the
homeomorphism of the surfaces extends over the balls.

## Main result

* `Canon.SlabsInBody.exists_homeomorph_handlebody`.
-/

noncomputable section

open Set Metric Function Topology

namespace Canon

variable {X : Type*} [TopologicalSpace X] {g : ℕ} {U F : Set X}
  {e : Fin g → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (-1 : ℝ) 1 → X}

/-- The middle rims of slabs. -/
def middleRim (e : Fin g → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (-1 : ℝ) 1 → X)
    (i : Fin g) : Set X :=
  e i '' {w | ‖(w.1 : EuclideanSpace ℝ (Fin 2))‖ = 1 ∧ (w.2 : ℝ) = 0}

/-- The middle rims lie in the surface. -/
theorem SlabsInBody.middleRim_subset (h : SlabsInBody e U F) (i : Fin g) : middleRim e i ⊆ F := by
  rintro _ ⟨w, hw, rfl⟩
  exact (h.mem_iff i w).2 hw.1

/-- The middle rims are disjoint simple closed curves of the surface. -/
theorem SlabsInBody.isSimpleClosedCurve_middleRim (h : SlabsInBody e U F) :
    (∀ i, Surface.IsSimpleClosedCurve (Subtype.val ⁻¹' middleRim e i : Set F)) ∧
      Pairwise (Disjoint on fun i => (Subtype.val ⁻¹' middleRim e i : Set F)) := by
  refine ⟨fun i => ?_, fun i j hij => Disjoint.preimage _ ((h.disjoint hij).mono
    (image_subset_range _ _) (image_subset_range _ _))⟩
  let L := Complex.orthonormalBasisOneI.repr
  have hL : ∀ u : Circle, ‖L (u : ℂ)‖ = 1 := fun u => by rw [L.norm_map, Circle.norm_coe]
  let w : Circle → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (-1 : ℝ) 1 := fun u =>
    (⟨L (u : ℂ), mem_closedBall_zero_iff.2 (hL u).le⟩, ⟨0, by norm_num⟩)
  have hw : IsEmbedding w := by
    have hc : Continuous w :=
      ((L.continuous.comp continuous_subtype_val).subtype_mk _).prodMk continuous_const
    refine (hc.isClosedEmbedding fun u v huv => ?_).isEmbedding
    exact Subtype.ext (L.injective (congrArg Subtype.val (Prod.ext_iff.1 huv).1))
  refine ⟨fun u => ⟨e i (w u), (h.mem_iff i _).2 (hL u)⟩, ?_, ?_⟩
  · exact (IsEmbedding.subtypeVal.of_comp_iff).1 ((h.isEmbedding i).comp hw)
  · ext ⟨x, hx⟩
    simp only [mem_range, middleRim, mem_preimage, mem_image, Subtype.ext_iff]
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨w u, ⟨hL u, rfl⟩, rfl⟩
    · rintro ⟨⟨z, s⟩, ⟨hz, hs⟩, rfl⟩
      have hn : ‖L.symm (z : EuclideanSpace ℝ (Fin 2))‖ = 1 := by rw [L.symm.norm_map]; exact hz
      exact ⟨⟨L.symm z, mem_sphere_zero_iff_norm.2 hn⟩, congrArg (e i)
        (Prod.ext (Subtype.ext (L.apply_symm_apply _)) (Subtype.ext hs.symm))⟩

/-- A connected surface off its rims is connected in the surface's own topology. -/
theorem isConnected_compl_middleRim (hconn : IsConnected (F \ ⋃ i, middleRim e i)) :
    IsConnected (⋃ i, (Subtype.val ⁻¹' middleRim e i : Set F))ᶜ := by
  have himage : Subtype.val '' (⋃ i, (Subtype.val ⁻¹' middleRim e i : Set F))ᶜ =
      F \ ⋃ i, middleRim e i := by
    rw [← preimage_iUnion, ← preimage_compl, Subtype.image_preimage_coe, sdiff_eq]
  refine ⟨?_, IsEmbedding.subtypeVal.isInducing.isPreconnected_image.1
    (himage ▸ hconn.isPreconnected)⟩
  exact (image_nonempty (f := Subtype.val)).1 (himage ▸ hconn.nonempty)

/-- **A body cut into balls by slabs is a handlebody.** -/
theorem SlabsInBody.exists_homeomorph_handlebody [T2Space X] (h : SlabsInBody e U F)
    (hball : ∀ z ∈ slabComplement e U,
      Nonempty (connectedComponentIn (slabComplement e U) z ≃ₜ
        closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hconn : IsConnected (F \ ⋃ i, middleRim e i)) (hF : Surface.IsOfType F g 0 0) :
    ∃ Φ : U ≃ₜ Manifold3.handlebody g,
      ∀ x : U, (x : X) ∈ F ↔ (Φ x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g) := by
  classical
  obtain ⟨e', h', hball', hconn'⟩ := HandlebodyModel.exists_slabsInBody g
  have hne : U.Nonempty := hconn.nonempty.mono (sdiff_subset.trans h.subset)
  have hne' : (standardHandlebody g).Nonempty :=
    hconn'.nonempty.mono (sdiff_subset.trans h'.subset)
  obtain ⟨P⟩ := h.nonempty_cuttingMap hne hball hconn.isPreconnected (fun _ => rfl)
    (c := middleRim e)
  obtain ⟨P'⟩ := h'.nonempty_cuttingMap hne' hball' hconn'.isPreconnected (fun _ => rfl)
    (c := middleRim e')
  -- the two standard handlebodies
  obtain ⟨R, hR⟩ := Bridge.exists_planeHomeomorph_discWithHoles g
  set Q : ℂ × ℝ ≃ₜ ℂ × ℝ := R.prodCongr (Homeomorph.refl ℝ)
  have hQ : Q ⁻¹' standardHandlebody g = Manifold3.handlebody g := by
    ext p
    simp [Q, Manifold3.handlebody, standardHandlebody, hR]
  have hQf : Q ⁻¹' frontier (standardHandlebody g) = frontier (Manifold3.handlebody g) := by
    rw [Q.preimage_frontier, hQ]
  have hF' : Surface.IsOfType (frontier (standardHandlebody g)) g 0 0 :=
    (Manifold3.isOfType_frontier_handlebody g).of_homeomorph (Q.sets hQf.symm)
  -- the surfaces, with curves to curves
  obtain ⟨ha, had⟩ := h'.isSimpleClosedCurve_middleRim
  obtain ⟨hb, hbd⟩ := h.isSimpleClosedCurve_middleRim
  obtain ⟨φ, hφ⟩ := hF'.exists_homeomorph_image_eq_of_cutCurves hF ha had
    (isConnected_compl_middleRim hconn') hb hbd (isConnected_compl_middleRim hconn)
  obtain ⟨x₀, -⟩ := hne
  let f : ℂ × ℝ → X := fun y =>
    if hy : y ∈ frontier (standardHandlebody g) then (φ ⟨y, hy⟩ : X) else x₀
  have hf : ∀ y (hy : y ∈ frontier (standardHandlebody g)), f y = φ ⟨y, hy⟩ := fun y hy =>
    dif_pos hy
  have hbij : BijOn f (frontier (standardHandlebody g)) F := by
    refine ⟨fun y hy => hf y hy ▸ (φ _).2, fun y hy y' hy' hyy => ?_, fun x hx => ?_⟩
    · rw [hf y hy, hf y' hy'] at hyy
      exact congrArg Subtype.val (φ.injective (Subtype.ext hyy))
    · exact ⟨φ.symm ⟨x, hx⟩, (φ.symm ⟨x, hx⟩).2, by rw [hf _ (φ.symm ⟨x, hx⟩).2]; simp⟩
  have hfc : ContinuousOn f (frontier (standardHandlebody g)) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp φ.continuous).congr fun y => (hf y y.2).symm
  have himage : ∀ i, f '' middleRim e' i = middleRim e i := fun i => by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hf y (h'.middleRim_subset i hy)]
      exact (hφ i).le (mem_image_of_mem _ hy)
    · intro hx
      obtain ⟨⟨y, hy⟩, hyr, hyx⟩ := (hφ i).ge (show (⟨x, h.middleRim_subset i hx⟩ : F) ∈ _ from hx)
      exact ⟨y, hyr, by rw [hf y hy, hyx]⟩
  obtain ⟨Ψ, hΨc, hΨb, hΨf⟩ :=
    P.exists_extend P' h.isClosed_surface h'.isClosed_surface hfc hbij himage
  have : CompactSpace (standardHandlebody g) := isCompact_iff_compactSpace.1 h'.isCompact
  let Ψ' : standardHandlebody g ≃ₜ U :=
    Continuous.homeoOfEquivCompactToT2 (f := hΨb.equiv)
      ((hΨc.comp_continuous continuous_subtype_val fun y => y.2).subtype_mk _)
  refine ⟨Ψ'.symm.trans (Q.sets hQ.symm).symm, fun x => ?_⟩
  have hx : Ψ (Ψ'.symm x : ℂ × ℝ) = x := congrArg Subtype.val (Ψ'.apply_symm_apply x)
  rw [← hQf, mem_preimage]
  show (x : X) ∈ F ↔ Q (Q.symm (Ψ'.symm x : ℂ × ℝ)) ∈ _
  rw [Q.apply_symm_apply, ← hx]
  constructor
  · intro hxF
    obtain ⟨y, hy, hyx⟩ := hbij.surjOn hxF
    rw [← hΨf hy] at hyx
    exact hΨb.injOn (h'.subset hy) (Ψ'.symm x).2 hyx ▸ hy
  · intro hy
    rw [hΨf hy]
    exact hbij.mapsTo hy

end Canon
