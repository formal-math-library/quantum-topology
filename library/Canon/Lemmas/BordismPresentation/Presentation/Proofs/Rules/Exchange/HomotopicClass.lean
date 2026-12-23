/-
Homotopic diffeomorphisms of closed surfaces have one class of mapping cylinders.
-/
import Canon.Bridge.Proofs.Manifold.Isotopy
import Canon.Lemmas.BordismPresentation.ModularFunctor.HomeomorphPreservesAt
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.TopHandle
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Kernel
import Canon.Lemmas.BordismPresentation.Presentation.Rules.Translate

/-!
# Homotopic diffeomorphisms have one class

An orientation-preserving diffeomorphism of a closed surface, not assumed connected, which is
homotopic to the identity is isotopic to it component by component, by the theorem of Dehn,
Nielsen and Baer, so the class of its mapping cylinder is the identity.

## Main results

* `BordismPresentation.areIsotopic_refl_of_homotopic`: the isotopy.
* `BordismPresentation.ofDiffeo_eq_id_of_homotopic`: the class is the identity.
-/

open scoped Manifold ContDiff unitInterval Topology
open Set Function Topology CategoryTheory BordismB
open BordismPresentation.Surgery

noncomputable section

namespace BordismPresentation

variable {L L' : ClosedOrientedManifold 2}

/-- On one component, a diffeomorphism homotopic to the identity has a family of maps from it
to the identity, each a homeomorphism of the component. -/
theorem exists_family_component {f : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier}
    (hf : L.orientation.Preserves L.orientation f)
    (h : (f.toHomeomorph : C(L.carrier, L.carrier)).Homotopic (ContinuousMap.id L.carrier))
    (x : L.carrier) :
    ∃ (K : C(I × L.carrier, L.carrier)), ∀ y ∈ connectedComponent x,
      K (0, y) = f y ∧ K (1, y) = y ∧ ∀ t, K (t, y) ∈ connectedComponent x ∧
        (∀ y' ∈ connectedComponent x, K (t, y) = K (t, y') → y = y') ∧
        ∃ y' ∈ connectedComponent x, K (t, y') = y := by
  classical
  have : LocallyConnectedSpace L.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) L.carrier
  obtain ⟨H⟩ := h
  have hkeep : ∀ y, f y ∈ connectedComponent y := fun y =>
    (isPreconnected_range (f := fun t : I => H (t, y))
      (H.continuous.comp (Continuous.prodMk_left y))).subset_connectedComponent
        ⟨1, H.map_one_left y⟩ ⟨0, H.map_zero_left y⟩
  let U : TopologicalSpace.Opens L.carrier := ⟨connectedComponent x, isOpen_connectedComponent⟩
  have hU : IsClosed (U : Set L.carrier) := isClosed_connectedComponent
  have hmem : ∀ y, y ∈ U ↔ f y ∈ U := fun y => by
    show y ∈ connectedComponent x ↔ f y ∈ connectedComponent x
    rw [← connectedComponent_eq_iff_mem, ← connectedComponent_eq_iff_mem,
      connectedComponent_eq (hkeep y)]
  -- the surface of the component and the restricted diffeomorphism
  let C := L.restrictOpens U hU
  let fC : C.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ C.carrier :=
    { toEquiv := f.toEquiv.subtypeEquiv hmem
      contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff U _).1
        (f.contMDiff.comp contMDiff_subtype_val)
      contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff U _).1
        (f.symm.contMDiff.comp contMDiff_subtype_val) }
  have hfC : C.orientation.Preserves C.orientation fC := by
    have h1 : C.orientation.Preserves L.orientation (Subtype.val ∘ fC) :=
      hf.comp (g := (Subtype.val : U → L.carrier))
        (L.orientation.restrictOpens_preserves U) (f.mdifferentiable (by simp))
        ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp))
    exact fun y => Manifold.Orientation.PreservesAt.of_comp_left
      (L.orientation.restrictOpens_preserves U (fC y)) (h1 y)
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp) _)
      (fC.mdifferentiable (by simp) y)
  obtain ⟨n, hn⟩ := Knot.CassonGordon.exists_isOfType_connectedComponent L.orientation x
  let Sg : Surface.ClosedOriented C.carrier n := ⟨C.orientation, hn⟩
  have hHU : ∀ p : I × C.carrier, H (p.1, p.2.1) ∈ U := fun p => by
    have e : H (p.1, p.2.1) ∈ connectedComponent p.2.1 :=
      (isPreconnected_range (f := fun t : I => H (t, p.2.1))
        (H.continuous.comp (Continuous.prodMk_left p.2.1))).subset_connectedComponent
          ⟨1, H.map_one_left _⟩ ⟨p.1, rfl⟩
    show H (p.1, p.2.1) ∈ connectedComponent x
    rwa [← connectedComponent_eq (show p.2.1 ∈ connectedComponent x from p.2.2)] at e
  have hC : (fC.toHomeomorph : C(C.carrier, C.carrier)).Homotopic (ContinuousMap.id _) :=
    ⟨{ toFun := fun p => ⟨H (p.1, p.2.1), hHU p⟩
       continuous_toFun := (H.continuous.comp (continuous_fst.prodMk
         (continuous_subtype_val.comp continuous_snd))).subtype_mk _
       map_zero_left := fun y => Subtype.ext (H.map_zero_left y.1)
       map_one_left := fun y => Subtype.ext (H.map_one_left y.1) }⟩
  obtain ⟨F, hF0, hF1, hF⟩ := Homeomorph.isotopicThrough_iff.1
    (isotopicThrough_one_of_homotopic Sg (f := fC.toHomeomorph)
      (Surface.mem_homeoGroup_empty (o := Sg.orientation)
        ((ModularFunctor.preserves_iff_homeomorphPreserves fC).1 hfC)) hC)
  choose k _ hk using hF
  refine ⟨⟨fun p => if hp : p.2 ∈ U then (F (p.1, ⟨p.2, hp⟩)).1 else p.2, ?_⟩, fun y hy => ?_⟩
  · refine continuous_iff_continuousAt.2 fun p => ?_
    by_cases hp : p.2 ∈ U
    · have hopen : IsOpenEmbedding fun q : I × C.carrier => (q.1, q.2.1) :=
        IsOpenEmbedding.id.prodMap U.2.isOpenEmbedding_subtypeVal
      refine (hopen.continuousAt_iff (x := (p.1, ⟨p.2, hp⟩))).1
        ((continuous_subtype_val.comp F.continuous).congr fun q => ?_).continuousAt
      show (F q).1 = if hp : q.2.1 ∈ U then (F (q.1, ⟨q.2.1, hp⟩)).1 else q.2.1
      rw [dif_pos q.2.2]
      rfl
    · exact continuous_snd.continuousAt.congr
        (Filter.eventually_of_mem ((hU.isOpen_compl.preimage continuous_snd).mem_nhds hp)
          fun q hq => by
          show q.2 = if hp : q.2 ∈ U then (F (q.1, ⟨q.2, hp⟩)).1 else q.2
          rw [dif_neg (show q.2 ∉ U from hq)])
  · have hy' : y ∈ U := hy
    simp only [ContinuousMap.coe_mk, dif_pos hy']
    refine ⟨congrArg Subtype.val (hF0 ⟨y, hy'⟩), congrArg Subtype.val (hF1 ⟨y, hy'⟩),
      fun t => ⟨(F (t, ⟨y, hy'⟩)).2, fun y' hy'' e => ?_, ?_⟩⟩
    · rw [dif_pos (show y' ∈ U from hy'')] at e
      exact congrArg Subtype.val ((k t).injective (((hk t ⟨y, hy'⟩).trans (Subtype.ext e)).trans
        (hk t ⟨y', hy''⟩).symm))
    · refine ⟨((k t).symm ⟨y, hy'⟩).1, ((k t).symm ⟨y, hy'⟩).2, ?_⟩
      rw [dif_pos (show ((k t).symm ⟨y, hy'⟩).1 ∈ U from ((k t).symm ⟨y, hy'⟩).2)]
      exact congrArg Subtype.val ((hk t _).symm.trans ((k t).apply_symm_apply ⟨y, hy'⟩))

/-- An orientation-preserving diffeomorphism of a closed surface homotopic to the identity is
isotopic to it. -/
theorem areIsotopic_refl_of_homotopic {f : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier}
    (hf : L.orientation.Preserves L.orientation f)
    (h : (f.toHomeomorph : C(L.carrier, L.carrier)).Homotopic (ContinuousMap.id L.carrier)) :
    Canon.AreIsotopic (Homeomorph.refl L.carrier) f.toHomeomorph := by
  have : LocallyConnectedSpace L.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) L.carrier
  choose K hK using exists_family_component hf h
  let rep : L.carrier → L.carrier := fun y => (ConnectedComponents.mk y).out
  have hrep : ∀ y, y ∈ connectedComponent (rep y) := fun y =>
    ConnectedComponents.coe_eq_coe'.1 (Quotient.out_eq (ConnectedComponents.mk y)).symm
  have hloc : ∀ {y z}, z ∈ connectedComponent y → rep z = rep y := fun hz =>
    congrArg Quotient.out (ConnectedComponents.coe_eq_coe'.2 hz)
  let Q : I → L.carrier → L.carrier := fun t y => K (rep y) (σ t, y)
  have hc : Continuous fun p : I × L.carrier => Q p.1 p.2 :=
    continuous_iff_continuousAt.2 fun p =>
      ((K (rep p.2)).continuous.comp
        ((unitInterval.continuous_symm.comp continuous_fst).prodMk
          continuous_snd)).continuousAt.congr
          (Filter.eventually_of_mem ((isOpen_connectedComponent.preimage continuous_snd).mem_nhds
            (show p.2 ∈ connectedComponent p.2 from mem_connectedComponent))
              fun r hr => (congrArg (fun c => K c (σ r.1, r.2)) (hloc hr)).symm)
  have hrepQ : ∀ t y, rep (Q t y) = rep y := fun t y =>
    (hloc ((hK (rep y) y (hrep y)).2.2 (σ t)).1).trans (hloc (hrep y)).symm
  have hb : ∀ t, Bijective (Q t) := fun t => by
    refine ⟨fun y y' e => ?_, fun y => ?_⟩
    · have hr : rep y = rep y' := by rw [← hrepQ t y, e, hrepQ t y']
      exact ((hK (rep y) y (hrep y)).2.2 (σ t)).2.1 y' (hr ▸ hrep y')
        (by simpa only [Q, ← hr] using e)
    · obtain ⟨y', hy', e⟩ := ((hK (rep y) y (hrep y)).2.2 (σ t)).2.2
      refine ⟨y', ?_⟩
      show K (rep y') (σ t, y') = y
      rwa [show rep y' = rep y from (hloc hy').trans (hloc (hrep y)).symm]
  let P : I → L.carrier ≃ₜ L.carrier := fun t =>
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (hb t))
      (hc.comp (continuous_const.prodMk continuous_id))
  exact Canon.areIsotopic_of_family P hc (continuous_family_symm hc)
    (fun y => show K (rep y) (σ 0, y) = y by
      rw [unitInterval.symm_zero]; exact (hK _ y (hrep y)).2.1)
    fun y => show K (rep y) (σ 1, y) = f y by rw [unitInterval.symm_one]; exact (hK _ y (hrep y)).1

/-- **An orientation-preserving diffeomorphism homotopic to the identity has the class of the
identity.** -/
theorem ofDiffeo_eq_id_of_homotopic {f : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L.carrier}
    (hf : L.orientation.Preserves L.orientation f)
    (h : (f.toHomeomorph : C(L.carrier, L.carrier)).Homotopic (ContinuousMap.id L.carrier)) :
    (Hom.ofDiffeo f hf : L ⟶ L) = 𝟙 L := by
  obtain ⟨θ, hθ, hg⟩ := Handle.exists_comm_of_homeomorph (W := cylinder L) (W' := cylinder L)
    (Homeomorph.refl _) (θ := Homeomorph.refl L.carrier) (fun _ => rfl) (fun w => by
      refine ⟨cylinderProj L w, (isPreconnected_range (f := fun t : I => ((t, cylinderProj L w) :
        Icc (0 : ℝ) 1 × L.carrier)) (Continuous.prodMk_left _)).subset_connectedComponent
          ⟨w.1, rfl⟩ ⟨0, ?_⟩⟩
      exact (inEnd_cylinder_apply L _).symm) hf (areIsotopic_refl_of_homotopic hf h)
  obtain rfl : θ = Homeomorph.refl L.carrier :=
    Homeomorph.ext fun y => (Handle.injective_outEnd (cylinder L) (hθ y)).symm
  obtain ⟨_, e⟩ := hg (Diffeomorph.refl (𝓡 2) L.carrier ∞)
    (Canon.areIsotopic_of_family (fun _ => Homeomorph.refl _) continuous_snd continuous_snd
      (fun _ => rfl) fun _ => rfl)
  rw [Hom.ofDiffeo_refl] at e
  exact ((Category.comp_id _).symm.trans e.symm).trans (Category.id_comp (𝟙 L))

end BordismPresentation
