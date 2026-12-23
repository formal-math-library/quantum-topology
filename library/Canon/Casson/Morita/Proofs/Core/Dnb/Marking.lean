/-
A capping with a frame at a point of the boundary.
-/
import Canon.Bridge.Proofs.Surface.CappingModel
import Canon.Casson.Morita.Proofs.Core.Dnb.Capping
import Canon.Lemmas.FiniteTypeFoundations.MoritaCore.BasePointTrack
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.DiscFilling
import Canon.Lemmas.Surface.OneBoundaryType
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.Surface.TypeCompact

/-!
# A capped frame

A surface of genus `g` with one boundary circle and a point on the circle is capped by a disc
whose circle begins at the point.  The fundamental group of the surface is free with the circle
as the surface word, and that of the capped surface is its quotient by the normal closure of the
word.

## Main results

* `FiniteTypeFoundations.MoritaCore.exists_frame_of_capping`: the frame;
* `FiniteTypeFoundations.MoritaCore.exists_cappedFrame`: with a given point of the boundary.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval
open FundamentalGroup
open Surface (circlePlane)

noncomputable section

namespace FiniteTypeFoundations.MoritaCore

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {g : ℕ}

/-- A capping of a surface with one boundary circle, by a disc in the model of the closed
surface whose circle begins at a given point of the boundary. -/
theorem exists_capping_at (hS : Surface.IsOfType S g 1 0) {x₀ : S}
    (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) :
    ∃ κ : QuantumRep.Capping S (Canon.HandlebodyProfile.Surface g) 1,
      o.Preserves (QuantumRep.closedModelOrientation g) κ.map ∧ κ.map x₀ = planeDisc κ 1 := by
  obtain ⟨y⟩ : Nonempty (Canon.HandlebodyProfile.Surface g) := inferInstance
  obtain ⟨ι, e, hι, hιi, hιd, hιo, he, hpair, hrange, hbd⟩ :=
    QuantumRep.exists_capping_closedModel o hS (fun _ : Fin 1 => y)
      (Function.injective_of_subsingleton _) (fun _ => univ) fun _ => ⟨isOpen_univ, mem_univ y⟩
  let κ₀ : QuantumRep.Capping S (Canon.HandlebodyProfile.Surface g) 1 :=
    ⟨ι, e, hι, hιi, hιd, fun i => (he i).1, fun i => (he i).2.1, fun i => (he i).2.2.1, hpair,
      hrange, hbd⟩
  obtain ⟨z₀, hz₀, hz₀x⟩ : ι x₀ ∈ planeDisc κ₀ '' sphere (0 : ℂ) 1 :=
    image_boundary_eq κ₀ ▸ mem_image_of_mem ι hx₀
  let R : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (Complex.orthonormalBasisOneI.repr.symm.trans
      (rotation ⟨z₀, mem_sphere_zero_iff_norm.2 (by simpa using hz₀)⟩)).trans
      Complex.orthonormalBasisOneI.repr
  have hRs : ContMDiff (𝓡 2) (𝓡 2) ∞ R := R.toContinuousLinearEquiv.contDiff.contMDiff
  have hd : ∀ z, HasMFDerivAt (𝓡 2) (𝓡 2) R z
      (R.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    fun z => R.toContinuousLinearEquiv.hasFDerivAt.hasMFDerivAt
  have himage : ∀ (i : Fin 1) (A : Set (EuclideanSpace ℝ (Fin 2))),
      (e i ∘ R) '' A = e i '' (R '' A) := fun i A => image_comp _ _ _
  refine ⟨{ κ₀ with
      disc := fun i => e i ∘ R
      contMDiff_disc := fun i => (he i).1.comp hRs
      injective_disc := fun i => (he i).2.1.comp R.injective
      bijective_mfderiv_disc := fun i z => by
        rw [mfderiv_comp z ((he i).1.mdifferentiableAt (by simp)) (hd z).mdifferentiableAt,
          (hd z).mfderiv]
        exact ((he i).2.2.1 _).comp R.toContinuousLinearEquiv.bijective
      disjoint := fun i j h => absurd (Subsingleton.elim i j) h
      range_map := hrange.trans (congrArg compl (iUnion_congr fun i => by
        rw [himage, LinearIsometryEquiv.image_ball, map_zero]))
      image_boundary := hbd.trans (iUnion_congr fun i => by
        rw [himage, LinearIsometryEquiv.image_sphere, map_zero]) }, hιo, ?_⟩
  refine hz₀x.symm.trans ?_
  simp only [planeDisc, comp_apply, R, κ₀, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_apply_apply]
  exact congrArg (fun v => e 0 (Complex.orthonormalBasisOneI.repr v)) (mul_one z₀).symm

/-- **The frame of a capping.**  In any surface capped by one disc the circle of the disc is the
surface word of a free basis, and the capped surface has the quotient by it as fundamental
group. -/
theorem exists_frame_of_capping {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
    (κ : QuantumRep.Capping S X 1) (hS : Surface.IsOfType S g 1 0) :
    ∃ (c : C(Circle, S)) (E : FundamentalGroup S (c 1) ≃* FreeGroup (Fin g ⊕ Fin g)),
      Injective c ∧ range c = (𝓡∂ 2).boundary S ∧
      (∀ z : Circle, κ.map (c z) = planeDisc κ (z : ℂ)) ∧
      E (fromPath (Path.Homotopic.Quotient.mk (circleLoop c))) = Surface.surfaceRelator g ∧
      Surjective ((FundamentalGroup.map (⟨κ.map, κ.contMDiff_map.continuous⟩ :
        C(S, X)) (c 1)).comp E.symm.toMonoidHom) ∧
      ((FundamentalGroup.map (⟨κ.map, κ.contMDiff_map.continuous⟩ :
        C(S, X)) (c 1)).comp E.symm.toMonoidHom).ker =
        Subgroup.normalClosure {Surface.surfaceRelator g} := by
  have := hS.compactSpace
  have := hS.pathConnectedSpace
  have hcirc : ∀ z : Circle, ∃ b ∈ (𝓡∂ 2).boundary S, κ.map b = planeDisc κ (z : ℂ) := fun z => by
    have h : planeDisc κ (z : ℂ) ∈ κ.map '' (𝓡∂ 2).boundary S := by
      rw [image_boundary_eq]
      exact mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 z.norm_coe)
    exact h
  choose b hb hιb using hcirc
  have hbc : Continuous b := by
    rw [κ.isClosedEmbedding_map.isInducing.continuous_iff, show κ.map ∘ b = _ from funext hιb]
    exact (contMDiff_planeDisc κ).continuous.comp continuous_subtype_val
  set c : C(Circle, S) := ⟨b, hbc⟩
  have hci : Injective c := fun u v huv => Subtype.ext (injective_planeDisc κ
    ((hιb u).symm.trans ((congrArg κ.map huv).trans (hιb v))))
  obtain ⟨E, hE⟩ := hS.exists_mulEquiv_circleClass c hci fun z => by
    have h := hb z
    rwa [Surface.boundary_eq_setOf_not_isPlanarAt (𝓡∂ 2) finrank_euclideanSpace_fin] at h
  have hcb : range c = (𝓡∂ 2).boundary S := by
    refine Subset.antisymm (range_subset_iff.2 hb) fun y hy => ?_
    obtain ⟨z, hz, hzy⟩ : κ.map y ∈ planeDisc κ '' sphere (0 : ℂ) 1 :=
      image_boundary_eq κ ▸ mem_image_of_mem κ.map hy
    exact ⟨⟨z, hz⟩, κ.injective_map ((hιb ⟨z, hz⟩).trans hzy)⟩
  refine ⟨c, E, hci, hcb, hιb, hE, ?_⟩
  set ι : C(S, X) := ⟨κ.map, κ.contMDiff_map.continuous⟩
  set q := (FundamentalGroup.map ι (c 1)).comp E.symm.toMonoidHom with hq
  have hrange : range ι = (κ.disc 0 '' ball 0 1)ᶜ := by
    refine κ.range_map.trans ?_
    rw [iUnion_eq_const fun i => by rw [Subsingleton.elim i 0]]
  obtain ⟨hkill, hfill⟩ := Surface.existsUnique_monoidHom_of_compl_disc (κ.disc 0)
    (.of_continuous_injective_isOpenMap (κ.contMDiff_disc 0).continuous (κ.injective_disc 0)
      (Manifold.isOpenMap_of_bijective_mfderiv ((κ.contMDiff_disc 0).of_le (by simp))
        (κ.bijective_mfderiv_disc 0)))
    ι κ.isClosedEmbedding_map.isEmbedding hrange c
    (fun z => (hιb z).trans (congrArg (κ.disc 0) (circlePlane_eq_repr z).symm))
    (circleLoop c) fun _ => rfl
  have hqζ : q (Surface.surfaceRelator g) = 1 := by
    rw [← hE]
    change FundamentalGroup.map _ _ (E.symm (E _)) = 1
    rw [MulEquiv.symm_apply_apply]
    exact hkill
  let N := Subgroup.normalClosure {Surface.surfaceRelator g}
  obtain ⟨Ψ, hΨ, -⟩ := hfill ((QuotientGroup.mk' N).comp E.toMonoidHom)
    ((QuotientGroup.eq_one_iff _).2 (by
      change E (circleClass c) ∈ _
      rw [hE]
      exact Subgroup.subset_normalClosure rfl))
  refine ⟨fun a => ?_, le_antisymm (fun w hw => ?_)
    (Subgroup.normalClosure_le_normal (by simpa using hqζ))⟩
  · obtain ⟨Φ, -, huniq⟩ := hfill (FundamentalGroup.map ι (c 1)) hkill
    let q' : FreeGroup (Fin g ⊕ Fin g) ⧸ N →* FundamentalGroup _ (ι (c 1)) :=
      QuotientGroup.lift _ q (Subgroup.normalClosure_le_normal (by simpa using hqζ))
    have h1 := huniq (q'.comp Ψ) (by
      refine MonoidHom.ext fun z => ?_
      have h := DFunLike.congr_fun hΨ z
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at h ⊢
      rw [h]
      simp [q', q, N])
    have h2 := huniq (MonoidHom.id _) (MonoidHom.id_comp _)
    obtain ⟨w, hw⟩ := QuotientGroup.mk_surjective (Ψ a)
    refine ⟨w, Eq.trans ?_ (DFunLike.congr_fun (h1.trans h2.symm) a)⟩
    change q w = q' (Ψ a)
    rw [← hw]
    rfl
  · refine (QuotientGroup.eq_one_iff w).1 ?_
    have h := DFunLike.congr_fun hΨ (E.symm w)
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] at h
    refine h.symm.trans ?_
    rw [show FundamentalGroup.map ι (c 1) (E.symm w) = 1 from MonoidHom.mem_ker.1 hw, map_one]


/-- **The capped frame.** -/
theorem exists_cappedFrame (hS : Surface.IsOfType S g 1 0) {x₀ : S}
    (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) :
    ∃ (κ : QuantumRep.Capping S (Canon.HandlebodyProfile.Surface g) 1) (c : C(Circle, S))
      (hc : c 1 = x₀) (E : FundamentalGroup S x₀ ≃* FreeGroup (Fin g ⊕ Fin g)),
      o.Preserves (QuantumRep.closedModelOrientation g) κ.map ∧ Injective c ∧
      range c = (𝓡∂ 2).boundary S ∧ (∀ z : Circle, κ.map (c z) = planeDisc κ (z : ℂ)) ∧
      E (fromPath (Path.Homotopic.Quotient.mk ((circleLoop c).cast hc.symm hc.symm))) =
        Surface.surfaceRelator g ∧
      Surjective ((FundamentalGroup.map (⟨κ.map, κ.contMDiff_map.continuous⟩ :
        C(S, Canon.HandlebodyProfile.Surface g)) x₀).comp E.symm.toMonoidHom) ∧
      ((FundamentalGroup.map (⟨κ.map, κ.contMDiff_map.continuous⟩ :
        C(S, Canon.HandlebodyProfile.Surface g)) x₀).comp E.symm.toMonoidHom).ker =
        Subgroup.normalClosure {Surface.surfaceRelator g} := by
  obtain ⟨κ, hκ, hx⟩ := exists_capping_at (o := o) hS hx₀
  obtain ⟨c, E, hci, hcb, hιb, hE, hsurj, hker⟩ := exists_frame_of_capping κ hS
  have hc : c 1 = x₀ := κ.injective_map ((hιb 1).trans (by simpa using hx.symm))
  subst hc
  exact ⟨κ, c, rfl, E, hκ, hci, hcb, hιb, hE, hsurj, hker⟩

end FiniteTypeFoundations.MoritaCore
