/-
The annulus of flat discs between two rims of fibre class.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.AnnulusEnds
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.BandStages
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.LineWinding
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.RimAnnulus
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.LevelCut
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.RelabelledSides
import Canon.Manifold3.Hierarchy.Proofs.StageSound

/-!
# The flat annulus of a band class

In a level triangulated with the class of a band, let numbers with sides have flat discs into which
discs retreat and which meet the frontier in the two rims.  The components at the rims form one
annulus with the rims as ends.

## Main results

* `LowDimensionalTopology.Tower.exists_annulus_flat`: the annulus, with both ends as parametrised.

This file contains auxiliary lemmas only.
-/

open Set Function Topology Real NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3
open NormalSurfaces.Haken NormalSurfaces.Haken.Hierarchy Diagram
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (fromPath)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- **The flat annulus.** -/
theorem exists_annulus_flat {t B : ℕ} {X : Set (EuclideanSpace ℝ (Fin 3))}
    {h : ∀ x : X, FundamentalGroup X x} {d P z ρ}
    (hX : IsSeifertLevel t X h) (hT : IsBandTriangulation B X d P)
    (hz : IsBandClass B X h d P z ρ)
    {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
    {y : Fin (tetraList d).length × Fin 10 → ℕ} {ν : Fin (tetraList d).length × Fin 7 × ℕ → Bool}
    (hV : ∀ t, ∃ σ : Equiv.Perm (Fin 4), ∀ a,
      (V t a : ℕ) = cornerLabel (tetraList d) (t : Fin (tetraList d).length) (σ a))
    (hy : IsLabelledNumbers V y) (hν : IsEdgeSideChoice V y ν)
    (hret : Canon.Chartwise.DiscsRetreat univ
      (Subtype.val ⁻¹' placedBand V y {0} : Set (tetrahedraSpace d)))
    (hrim : P '' placedBand V y {0} ∩ frontier X = range (ρ 0) ∪ range (ρ 1)) :
    ∃ (A₀ : Set (EuclideanSpace ℝ (Fin 3))) (e : Circle × unitInterval ≃ₜ A₀),
      A₀ ⊆ P '' placedBand V y {0} ∧ IsClosed A₀ ∧ IsClosed (P '' placedBand V y {0} \ A₀) ∧
      (∀ w, (e (w, 0) : EuclideanSpace ℝ (Fin 3)) = ρ 0 w) ∧
      (∀ w, (e (w, 1) : EuclideanSpace ℝ (Fin 3)) = ρ 1 w) ∧
      ∀ p, (e p : EuclideanSpace ℝ (Fin 3)) ∈ frontier X ↔ p.2 = 0 ∨ p.2 = 1 := by
  classical
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : tetrahedraSpace d ≃ₜ X, ∀ u, (Φ u : EuclideanSpace ℝ (Fin 3)) = P u := by
    have := compactSpace_tetrahedraSpace (d := d)
    have hb : BijOn P (tetrahedraSpace d) X := hT.image_eq ▸ hT.injOn.bijOn_image
    exact ⟨Continuous.homeoOfEquivCompactToT2 (f := hb.equiv P)
      ((P.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _), fun _ => rfl⟩
  have hXne : (interior X).Nonempty :=
    interior_nonempty_of_isTopologicalManifold hX.isManifold hX.isConnected.nonempty
  have hor : Canon.IsOrientableManifold 3 (tetrahedraSpace d) :=
    (isOrientableManifold_of_space hX.isManifold hXne).of_homeomorph Φ.symm
  have hman : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d) :=
    hX.isManifold.of_homeomorph Φ.symm
  -- the corners named in the order of the list
  obtain ⟨V₁, hV₁, -, -, -, -, hspace⟩ := exists_cornerLabels hT.isList
  choose τ hτ using hV
  have hVτ : ∀ t a, V t a = V₁ t (τ t a) := fun t a => Fin.ext ((hτ t a).trans (hV₁ t (τ t a)))
  obtain ⟨y₁, ν₁, hy₁, hν₁, -, -, hband, -⟩ := exists_relabelledSides (V' := V₁)
    (ρ := fun t => (τ t).symm) hy (fun t a => by rw [hVτ, Equiv.apply_symm_apply]) hν
  obtain ⟨-, -, hproper, -, -, C, hC, -⟩ := exists_flatStage hT.isList hor hV₁ hy₁ hν₁
  have hsub : placedBand V y {0} ⊆ tetrahedraSpace d := by
    intro u hu
    obtain ⟨t, v, -, rfl⟩ := mem_iUnion.1 hu
    refine hspace.symm.subset (mem_iUnion.2 ⟨t, ⟨fun b => v.1 ((τ t).symm b), ?_⟩, mem_univ _, ?_⟩)
    · exact ⟨fun b => v.2.1 _, (Equiv.sum_comp (τ t).symm fun b => v.1 b).trans v.2.2⟩
    · simp only [placeMap, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smulRight_apply,
        LinearMap.proj_apply]
      refine ((Equiv.sum_comp (τ t) _).symm).trans (Finset.sum_congr rfl fun b _ => ?_)
      simp only [hVτ]
      exact congrArg (· • (Pi.single (V₁ t (τ t b)) 1 : Fin (d.1 + 1) → ℝ))
        (congrArg v.1 ((τ t).symm_apply_apply b))
  -- the flat surface in the piece
  have hCy : C.surface = Subtype.val ⁻¹' placedBand V y {0} := by
    rw [hC, flatSet_eq_preimage_placedBand, hband _ fun r hr => by simp_all]
  set S : Set X := Φ '' C.surface with hSdef
  let ψ : C.surface ≃ₜ S := Φ.image _
  let c : S × ℝ → X := fun p => Φ (C.collar (ψ.symm p.1, p.2))
  have hc : IsOpenEmbedding c := Φ.isOpenEmbedding.comp
    (C.isOpenEmbedding.comp (ψ.symm.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding)
  have hc0 : ∀ x : S, c (x, 0) = x := fun x => by
    show Φ (C.collar (ψ.symm x, 0)) = x
    rw [C.collar_zero]
    exact congrArg Subtype.val (ψ.apply_symm_apply x)
  have hSc : IsCompact S := C.isCompact.image Φ.continuous
  have hS : TopManifold.IsTopologicalManifold 2 S :=
    ((hC ▸ hproper).isTopologicalManifold hman).of_homeomorph ψ
  have hSA : P '' placedBand V y {0} = Subtype.val '' S := by
    rw [hSdef, hCy, image_image]
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨u, hsub hu⟩, hu, hΦ _⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u.1, hu, (hΦ u).symm⟩
  -- the two rims
  have hρS : ∀ i w, ∃ x : S, ((x : X) : EuclideanSpace ℝ (Fin 3)) = ρ i w := fun i w => by
    have hmem : ρ i w ∈ P '' placedBand V y {0} ∩ frontier X := by
      rw [hrim]
      match i with
      | 0 => exact Or.inl (mem_range_self w)
      | 1 => exact Or.inr (mem_range_self w)
    obtain ⟨x, hx, hxw⟩ := hSA.subset hmem.1
    exact ⟨⟨x, hx⟩, hxw⟩
  choose γ hγ using hρS
  have hγc : ∀ i, Continuous (γ i) := fun i => by
    refine IsInducing.subtypeVal.continuous_iff.2 (IsInducing.subtypeVal.continuous_iff.2 ?_)
    exact (hz.continuous i).congr fun w => (hγ i w).symm
  have hγi : ∀ i, Injective (γ i) := fun i a b hab =>
    hz.injective i (by rw [← hγ i a, ← hγ i b, hab])
  have hrimS : ∀ x : S, ((x : X) : EuclideanSpace ℝ (Fin 3)) ∈ frontier X →
      x ∈ range (γ 0) ∪ range (γ 1) := fun x hx => by
    rcases hrim.subset ⟨hSA.superset ⟨x, x.2, rfl⟩, hx⟩ with ⟨w, hw⟩ | ⟨w, hw⟩
    · exact Or.inl ⟨w, Subtype.ext (Subtype.ext ((hγ 0 w).trans hw))⟩
    · exact Or.inr ⟨w, Subtype.ext (Subtype.ext ((hγ 1 w).trans hw))⟩
  have hfr : ∀ i w, ρ i w ∈ frontier X := fun i w => by
    refine (hrim.superset ?_).2
    match i with
    | 0 => exact Or.inl (mem_range_self w)
    | 1 => exact Or.inr (mem_range_self w)
  -- the components at the rims
  have := hS.toOther.locallyPathConnectedSpace
  set Q : Set S := connectedComponent (γ 0 1) ∪ connectedComponent (γ 1 1) with hQdef
  have hQ : IsClopen Q := isClopen_connectedComponent.union isClopen_connectedComponent
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have hγQ : ∀ i w, γ i w ∈ connectedComponent (γ i 1) := fun i w =>
    (isPreconnected_range (hγc i)).subset_connectedComponent (mem_range_self 1) (mem_range_self w)
  have hγQ' : ∀ i w, γ i w ∈ Q := fun i w => by
    match i with
    | 0 => exact Or.inl (hγQ 0 w)
    | 1 => exact Or.inr (hγQ 1 w)
  set S₁ : Set X := Subtype.val '' Q with hS₁def
  have hS₁S : S₁ ⊆ S := fun _ ⟨x, _, hx⟩ => hx ▸ x.2
  let j : S₁ → S := inclusion hS₁S
  have hjQ : ∀ u, j u ∈ Q := fun u => by
    obtain ⟨x, hx, hxu⟩ := u.2
    rwa [show j u = x from Subtype.ext hxu.symm]
  have hj : IsOpenEmbedding j := ⟨IsEmbedding.inclusion hS₁S, by
    rw [show range j = Q from subset_antisymm (range_subset_iff.2 hjQ)
      fun x hx => ⟨⟨x, x, hx, rfl⟩, rfl⟩]
    exact hQ.isOpen⟩
  have : CompactSpace S := isCompact_iff_compactSpace.1 hSc
  have hinj : ∀ x : S₁,
      Injective (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S₁, X)) x) := by
    intro x
    by_contra hn
    obtain ⟨δ, -, hne, hnull⟩ := Canon.exists_circleMap_of_not_injective _ hn
    -- null in the surface, so in the part of it, by a retraction
    let jc : C(S₁, S) := ⟨j, hj.continuous⟩
    let toY : C(S, C.surface) := ψ.symm
    have hret' : Canon.Chartwise.DiscsRetreat univ C.surface := hCy ▸ hret
    have hnull' : (((⟨Subtype.val, continuous_subtype_val⟩ : C(C.surface, tetrahedraSpace d)).comp
        (toY.comp (jc.comp δ)))).Nullhomotopic := by
      convert hnull.comp_right (Φ.symm : C(X, tetrahedraSpace d)) using 1
      ext w
      show ((ψ.symm (j (δ w))) : tetrahedraSpace d).1 _ = (Φ.symm (δ w : X)).1 _
      rw [show (ψ.symm (j (δ w)) : tetrahedraSpace d) = Φ.symm (δ w : X) from
        Φ.injective (by
          rw [Φ.apply_symm_apply]
          exact congrArg Subtype.val (ψ.apply_symm_apply (j (δ w))))]
    have hsurf : (toY.comp (jc.comp δ)).Nullhomotopic := hret'.nullhomotopic _
      ⟨fun w => ⟨toY (jc (δ w)), mem_univ _⟩, by fun_prop⟩ (fun w => rfl)
      (hnull'.comp_right (⟨fun u => ⟨u, mem_univ u⟩, by fun_prop⟩ :
        C(tetrahedraSpace d, (univ : Set (tetrahedraSpace d)))))
    let r : C(C.surface, S₁) :=
      ⟨fun u => if hu : ψ u ∈ Q then ⟨ψ u, ψ u, hu, rfl⟩ else x, by
        have hQ' := hQ.preimage ψ.continuous
        refine IsInducing.subtypeVal.continuous_iff.2 (continuous_iff_continuousAt.2 fun u => ?_)
        by_cases hu : ψ u ∈ Q
        · refine (continuous_subtype_val.comp ψ.continuous).continuousAt.congr ?_
          exact Filter.eventually_of_mem (hQ'.isOpen.mem_nhds hu) fun v hv => by
            simp [dif_pos (show ψ v ∈ Q from hv)]
        · refine (continuousAt_const (y := (x : X))).congr ?_
          exact Filter.eventually_of_mem (hQ'.compl.isOpen.mem_nhds hu) fun v hv => by
            simp [dif_neg (show ψ v ∉ Q from hv)]⟩
    refine hne ?_
    convert hsurf.comp_right r using 1
    ext w
    have hw : ψ (toY (jc (δ w))) = j (δ w) := ψ.apply_symm_apply _
    simp only [ContinuousMap.comp_apply, r, ContinuousMap.coe_mk, dif_pos (hw.symm ▸ hjQ (δ w))]
    rw [hw]
  obtain ⟨l, hl, hlc⟩ := hz.core 0 (γ 0 1 : S).1 (hγ 0 1)
  let γ₁ : Fin 2 → Circle → S₁ := fun i w => ⟨γ i w, γ i w, hγQ' i w, rfl⟩
  have hcomp : ∀ (u : S₁) (i : Fin 2), j u ∈ connectedComponent (γ i 1) →
      γ₁ i 1 ∈ connectedComponent u := fun u i hu => by
    have hsubQ : connectedComponent (γ i 1) ⊆ range j := fun x hx => by
      refine ⟨⟨x, x, ?_, rfl⟩, rfl⟩
      match i with
      | 0 => exact Or.inl hx
      | 1 => exact Or.inr hx
    exact (isPreconnected_connectedComponent.preimage_of_isOpenMap (inclusion_injective hS₁S)
      hj.isOpenMap hsubQ).subset_connectedComponent hu
      (show γ i 1 ∈ connectedComponent (γ i 1) from mem_connectedComponent)
  obtain ⟨e, he, hrange⟩ := exists_rim_annulus hX.isFibreClass hX.isManifold hXne
    (hSc.of_isClosed_subset (hQ.isClosed.isCompact.image continuous_subtype_val).isClosed hS₁S)
    (hS.of_isOpenEmbedding hj)
    (c := fun p => c (j p.1, p.2)) (hc.comp (hj.prodMap IsOpenEmbedding.id))
    (fun u => hc0 (j u)) hinj
    (fun u => by
      rcases hjQ u with hu | hu
      · exact ⟨γ₁ 0 1, hcomp u 0 hu, (hγ 0 1).symm ▸ hfr 0 1⟩
      · exact ⟨γ₁ 1 1, hcomp u 1 hu, (hγ 1 1).symm ▸ hfr 1 1⟩)
    (γ := fun w => (γ 0 w : X)) (γ' := fun w => (γ 1 w : X))
    (continuous_subtype_val.comp (hγc 0)) (fun a b hab => hγi 0 (Subtype.ext hab))
    (continuous_subtype_val.comp (hγc 1)) (fun a b hab => hγi 1 (Subtype.ext hab))
    (fun x => ⟨fun ⟨hx, hxf⟩ => by
      rcases hrimS ⟨x, hS₁S hx⟩ hxf with ⟨w, hw⟩ | ⟨w, hw⟩
      · exact Or.inl ⟨w, congrArg Subtype.val hw⟩
      · exact Or.inr ⟨w, congrArg Subtype.val hw⟩, fun hx => by
      rcases hx with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · exact ⟨⟨γ 0 w, hγQ' 0 w, rfl⟩, (hγ 0 w).symm ▸ hfr 0 w⟩
      · exact ⟨⟨γ 1 w, hγQ' 1 w, rfl⟩, (hγ 1 w).symm ▸ hfr 1 w⟩⟩)
    ⟨l, fun s => Subtype.ext ((hl s).trans (hγ 0 _).symm), hlc⟩
  -- in space, with both ends as parametrised
  set A₀ : Set (EuclideanSpace ℝ (Fin 3)) := Subtype.val '' S₁
  let ι : S₁ ≃ₜ A₀ := IsEmbedding.subtypeVal.homeomorphImage S₁
  have hA₀X : A₀ ⊆ X := by
    rintro _ ⟨u, -, rfl⟩
    exact u.2
  obtain ⟨e₂, he0, he1, -⟩ := hX.isFibreClass.exists_annulus_ends hA₀X (e.trans ι)
    (γ := ρ 0) (γ' := ρ 1) (fun w => (congrArg Subtype.val (he w)).trans (hγ 0 w))
    (hz.continuous 1) (hz.injective 1) (by
      have := congrArg (image (Subtype.val : X → EuclideanSpace ℝ (Fin 3))) hrange
      rw [← range_comp, ← range_comp] at this
      refine Eq.trans this (congrArg range (funext fun w => hγ 1 w)))
    (hz.core 0) (hz.core 1)
  refine ⟨A₀, e₂, ?_, ((hQ.isClosed.isCompact.image continuous_subtype_val).image
    continuous_subtype_val).isClosed, ?_, he0, he1, fun p => ⟨fun hp => ?_, ?_⟩⟩
  · rw [hSA]
    exact image_mono hS₁S
  · rw [hSA, ← image_sdiff Subtype.val_injective, hS₁def,
      show S \ Subtype.val '' Q = Subtype.val '' Qᶜ by
        ext u
        exact ⟨fun ⟨hu, hn⟩ => ⟨⟨u, hu⟩, fun hq => hn ⟨_, hq, rfl⟩, rfl⟩,
          fun ⟨x, hx, hxu⟩ => ⟨hxu ▸ x.2, fun ⟨y, hy, hyu⟩ =>
            hx (Subtype.ext (hyu.trans hxu.symm) ▸ hy)⟩⟩]
    exact ((hQ.compl.isClosed.isCompact.image continuous_subtype_val).image
      continuous_subtype_val).isClosed
  · obtain ⟨u, hu, hup⟩ := (e₂ p).2
    have hf : ((⟨u, hS₁S hu⟩ : S) : X).1 ∈ frontier X := hup.symm ▸ hp
    rcases hrimS _ hf with ⟨w, hw⟩ | ⟨w, hw⟩ <;>
      have hw' := congrArg (fun x : S => (x : X).1) hw
    · left
      rw [← e₂.injective (Subtype.ext ((he0 w).trans ((hγ 0 w).symm.trans (hw'.trans hup))))]
    · right
      rw [← e₂.injective (Subtype.ext ((he1 w).trans ((hγ 1 w).symm.trans (hw'.trans hup))))]
  · rintro (hp | hp)
    · rw [show p = (p.1, 0) from Prod.ext rfl hp, he0]
      exact hfr 0 _
    · rw [show p = (p.1, 1) from Prod.ext rfl hp, he1]
      exact hfr 1 _

end LowDimensionalTopology.Tower
