import Canon.AlgebraicTopology.Quasicategory.Stable.Spectrum.SuspensionOfSpaces
import Canon.Bridge.Proofs.InfinityCat.SpectraUniversal.UniversalProperty
import Canon.Lemmas.InfinityCat.PresheafValues
import Canon.Lemmas.InfinityCat.UniversalArrowIso
import Canon.Lemmas.InfinityCat.UniversalArrowIsomorphism
import Canon.Lemmas.InfinityCat.RepresentableExamples
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.InfinityCat.PrL
import Canon.Lemmas.InfinityCat.RightAdjointLimits
import Canon.Lemmas.SSet.FunctorComplexHo
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SphereUnique
import Canon.Bridge.Proofs.InfinityCat.SpectraUniversal.SpectraPresentable

/-!
# Uniqueness of the colimit-preserving extension of a point of spaces

Spaces are the presheaves on a point, and restriction along the Yoneda embedding of the point is
an equivalence from the colimit-preserving functors into a cocomplete quasicategory to that
quasicategory. So two colimit-preserving functors out of spaces whose values at the point are
isomorphic are naturally equivalent, and in particular two colimit extensions of one object along
the point are.

## Main results

* `FoundationalLemmas.areNaturallyEquivalent_of_vertexIso_point`
* `FoundationalLemmas.areNaturallyEquivalent_of_isColimitExtensionOfPoint`
* `FoundationalLemmas.areNaturallyEquivalent_spectra_of_isUniversalArrow`: two colimit-preserving
  functors from spaces to spectra that send the point to sphere spectra are naturally equivalent.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SSet

noncomputable section

namespace FoundationalLemmas

open InfinityCat (IsEquivalence AreNaturallyEquivalent IsUniversalArrow cocontinuousFunctors)

/-- The only vertex of the point. -/
abbrev dot : (Δ[0] : SSet.{w + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

/-- The Yoneda embedding of the point, evaluated at the point, is the point of spaces up to
isomorphism. -/
theorem exists_yoneda_point : ∃ j : (Δ[0] : SSet.{w + 1}) ⟶ presheaves.{w} (Δ[0] : SSet.{w + 1}),
    InfinityFoundations.IsYonedaEmbedding j ∧
      VertexIso kanComplexNerve.{w}
        ((evalAt kanComplexNerve.{w} (opObjEquiv.symm dot)).app _ (j.app _ dot))
        kanComplexNerve.point.{w} := by
  let J : SSet.{w + 1} := Δ[0]
  have : Quasicategory kanComplexNerve.{w} := quasicategory_kanComplexNerve
  have : Quasicategory J := ChainColimit.quasicategory_stdSimplex 0
  have : Quasicategory J.op := JoyalHorn.quasicategory_op
  have : ∀ n, Small.{w} (J.obj n) := fun n => small_map SSet.stdSimplex.objEquiv
  obtain ⟨j, hj⟩ := InfinityFoundations.exists_isYonedaEmbedding J
  obtain ⟨χ, hχ⟩ := id hj.2
  let c₀ : J.op _⦋0⦌ := opObjEquiv.symm dot
  obtain ⟨hm, hi⟩ := InfinityFoundations.isStronglyInitial_classified_target hj.1 hχ c₀
  obtain ⟨η, -, hη⟩ := InfinityFoundations.exists_universalArrow_evalAt_of_isStronglyInitial hm hi
    (InfinityFoundations.hasColimitsAlong_vertex c₀) fun k z θ =>
      InfinityCat.isColimitCylinder_of_isWeakEquivalence_points k z θ
  have hT : Limits.IsTerminal J.op := SSet.stdSimplex.isTerminalObj₀.isTerminalObj opFunctor J
  have : IsIso (evalAt kanComplexNerve.{w} c₀) :=
    SSet.isIso_evalAt_of_isTerminal hT _ c₀
  let e := asIso (evalAt kanComplexNerve.{w} c₀)
  have hp : e.hom.app _ (e.inv.app _ kanComplexNerve.point.{w}) = kanComplexNerve.point.{w} :=
    ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id _) _
  have h₀ := InfinityCat.RepresentableExamples.isUniversalArrow_iso e
    (e.inv.app _ kanComplexNerve.point.{w})
  obtain ⟨η₀, hη₀⟩ : ∃ η₀ : Edge kanComplexNerve.point.{w}
      (e.hom.app _ (e.inv.app _ kanComplexNerve.point.{w})), IsUniversalArrow e.hom η₀ := by
    exact ⟨_, InfinityCat.IsUniversalArrow.of_endpoints_eq h₀ hp rfl
      (Edge.mk _ ((Edge.id _).src_eq.trans hp) (Edge.id _).tgt_eq) rfl⟩
  obtain ⟨γ, hγ, -⟩ := hη.exists_iso hη₀
  have h : VertexIso (presheaves.{w} J) (j.app _ (opObjEquiv c₀))
      (e.inv.app _ kanComplexNerve.point.{w}) := by
    exact ⟨@asIso _ _ _ _ _ hγ⟩
  have h' := nonempty_hoIso_map e.hom h
  rw [hp] at h'
  exact ⟨j, hj, h'⟩

/-- Two colimit-preserving functors from spaces to a cocomplete quasicategory with isomorphic
values at the point are naturally equivalent. -/
theorem areNaturallyEquivalent_of_vertexIso_point {D : SSet.{w + 1}} [Quasicategory D]
    (hD : InfinityCat.HasSmallColimits.{w} D) {F G : infinityCategoryOfSpaces.{w} ⟶ D}
    (hF : PreservesSmallColimits.{w} F) (hG : PreservesSmallColimits.{w} G)
    (h : VertexIso D (F.app _ kanComplexNerve.point.{w}) (G.app _ kanComplexNerve.point.{w})) :
    AreNaturallyEquivalent F G := by
  let J : SSet.{w + 1} := Δ[0]
  let P := presheaves.{w} J
  let UP := uliftFunctor.{0, w + 1}.obj P
  have : Quasicategory kanComplexNerve.{w} := quasicategory_kanComplexNerve
  have : Quasicategory J := ChainColimit.quasicategory_stdSimplex 0
  have : Quasicategory J.op := JoyalHorn.quasicategory_op
  have : ∀ n, Small.{w} (J.obj n) := fun n => small_map SSet.stdSimplex.objEquiv
  have : Quasicategory P := inferInstance
  obtain ⟨j, hj, ⟨ij⟩⟩ := exists_yoneda_point.{w}
  let c₀ : J.op _⦋0⦌ := opObjEquiv.symm dot
  have hT : Limits.IsTerminal J.op := SSet.stdSimplex.isTerminalObj₀.isTerminalObj opFunctor J
  have : IsIso (evalAt kanComplexNerve.{w} c₀) :=
    SSet.isIso_evalAt_of_isTerminal hT _ c₀
  let up : UP ≅ P := NatIso.ofComponents (fun n => Equiv.toIso Equiv.ulift) fun _ => rfl
  let e : UP ≅ infinityCategoryOfSpaces.{w} := up ≪≫ asIso (evalAt kanComplexNerve.{w} c₀)
  have : Quasicategory UP := InfinityCat.quasicategory_of_iso up.symm
  have : Quasicategory infinityCategoryOfSpaces.{w} := quasicategory_kanComplexNerve
  have he : PreservesSmallColimits.{w} e.hom :=
    fun _ _ _ _ hc => (InfinityCat.Adjunction.ofIso (C := ⟨UP, ‹_›⟩)
      (D := ⟨infinityCategoryOfSpaces.{w}, ‹_›⟩) (ObjectProperty.homMk e.hom)
      (ObjectProperty.homMk e.inv) e.hom_inv_id e.inv_hom_id).mapsToColimit hc
  let jU : J ⟶ UP := j ≫ up.inv
  have hres := InfinityFoundations.isEquivalence_restriction_cocontinuousFunctors.{0} hj
    (E := D) hD
  let R := (cocontinuousFunctors.{w} UP D).ι ≫ (pre jU).app D
  have hR : IsEquivalence R := by
    let i : J ≅ uliftFunctor.{0, w + 1}.obj J :=
      NatIso.ofComponents (fun n => Equiv.toIso Equiv.ulift.symm) fun _ => rfl
    have hi : jU = i.hom ≫ uliftFunctor.{0, w + 1}.map j := rfl
    have : IsIso ((pre i.hom).app D) :=
      ⟨(pre i.inv).app D, by rw [← NatTrans.comp_app, ← pre_map, i.inv_hom_id, pre_id,
          NatTrans.id_app],
        by rw [← NatTrans.comp_app, ← pre_map, i.hom_inv_id, pre_id, NatTrans.id_app]⟩
    have h₂ := hres.comp (InfinityCat.isEquivalence_of_isIso_map ((pre i.hom).app D))
    have hpre : R = ((cocontinuousFunctors.{w} UP D).ι ≫
        (pre (uliftFunctor.{0, w + 1}.map j)).app D) ≫ (pre i.hom).app D := by
      rw [Category.assoc, ← NatTrans.comp_app, ← pre_map, ← hi]
    exact hpre ▸ h₂
  have mem : ∀ {K : infinityCategoryOfSpaces.{w} ⟶ D}, PreservesSmallColimits.{w} K →
      diagramVertex (e.hom ≫ K) ∈ (cocontinuousFunctors.{w} UP D).obj (op ⦋0⦌) := by
    intro K hK
    refine (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 ?_
    change PreservesSmallColimits.{w} (homOfVertex (diagramVertex (e.hom ≫ K)))
    rw [homOfVertex_diagramVertex_eq]
    exact InfinityCat.PresentableObj.preservesSmallColimits_comp he hK
  let a : (cocontinuousFunctors.{w} UP D : SSet.{w + 1}) _⦋0⦌ := ⟨_, mem hF⟩
  let b : (cocontinuousFunctors.{w} UP D : SSet.{w + 1}) _⦋0⦌ := ⟨_, mem hG⟩
  let q := jU.app _ dot
  have hRv : ∀ (K : infinityCategoryOfSpaces.{w} ⟶ D) (hK : PreservesSmallColimits.{w} K),
      R.app _ ⟨_, mem hK⟩ = diagramVertex (const ((e.hom ≫ K).app _ q) : J ⟶ D) := by
    intro K hK
    change ((pre jU).app D).app _ (diagramVertex (e.hom ≫ K)) = _
    rw [pre_app_diagramVertex]
    refine congrArg diagramVertex ?_
    apply SSet.yonedaEquiv.injective
    have h₀ : ∀ f : J ⟶ D, SSet.yonedaEquiv f = f.app _ dot := fun f => by
      refine congrArg (f.app _) ?_
      exact stdSimplex.obj₀Equiv.injective (Fin.ext (by omega))
    rw [h₀, h₀, const_app_vertex]
    rfl
  have hq : ∀ K : infinityCategoryOfSpaces.{w} ⟶ D, (e.hom ≫ K).app _ q =
      K.app _ ((evalAt kanComplexNerve.{w} c₀).app _ (j.app _ dot)) := fun K => rfl
  obtain ⟨iF⟩ := nonempty_hoIso_map F ⟨ij⟩
  obtain ⟨iG⟩ := nonempty_hoIso_map G ⟨ij⟩
  obtain ⟨m⟩ := h
  have hc : Nonempty ((hoFunctor.obj.equiv ((ihom J).obj D)).symm (R.app _ a) ≅
      (hoFunctor.obj.equiv ((ihom J).obj D)).symm (R.app _ b)) := by
    rw [hRv F hF, hRv G hG, hq, hq]
    exact nonempty_hoIso_diagramVertex_const J ⟨iF ≪≫ m ≪≫ iG.symm⟩
  obtain ⟨c⟩ := hc
  have := InfinityCat.isEquivalence_hoFunctor_map hR
  let d : (hoFunctor.obj.equiv _).symm a ≅ (hoFunctor.obj.equiv _).symm b :=
    (hoFunctor.map R).toFunctor.preimageIso c
  obtain ⟨d'⟩ := nonempty_hoIso_map (cocontinuousFunctors.{w} UP D).ι ⟨d⟩
  have hnat : AreNaturallyEquivalent (e.hom ≫ F) (e.hom ≫ G) :=
    InfinityCat.areNaturallyEquivalent_iff_nonempty_iso.2 ⟨d'⟩
  have := hnat.comp_left e.inv
  rwa [e.inv_hom_id_assoc, e.inv_hom_id_assoc] at this

/-- Two colimit extensions of one object along the point are naturally equivalent, in a
cocomplete quasicategory. -/
theorem areNaturallyEquivalent_of_isColimitExtensionOfPoint {D : SSet.{w + 1}} [Quasicategory D]
    (hD : InfinityCat.HasSmallColimits.{w} D)
    {c : D _⦋0⦌} {F G : infinityCategoryOfSpaces.{w} ⟶ D}
    (hF : IsColimitExtensionOfPoint F c) (hG : IsColimitExtensionOfPoint G c) :
    AreNaturallyEquivalent F G := by
  obtain ⟨i⟩ := hF.2
  obtain ⟨j⟩ := hG.2
  exact areNaturallyEquivalent_of_vertexIso_point hD hF.1 hG.1 ⟨i ≪≫ j.symm⟩

/-- Two colimit-preserving functors from spaces to spectra that send the point to spectra
isomorphic to sphere spectra (targets of universal arrows from the point to `Ω^∞`) are naturally
equivalent. -/
theorem areNaturallyEquivalent_spectra_of_isUniversalArrow
    {F G : infinityCategoryOfSpaces.{w} ⟶ InfinityFoundations.spectra.{w}}
    (hF : PreservesSmallColimits.{w} F) (hG : PreservesSmallColimits.{w} G)
    {E E' : InfinityFoundations.spectra.{w} _⦋0⦌}
    {e : Edge kanComplexNerve.point.{w} (InfinityFoundations.omegaInfinity.app _ E)}
    {e' : Edge kanComplexNerve.point.{w} (InfinityFoundations.omegaInfinity.app _ E')}
    (he : IsUniversalArrow InfinityFoundations.omegaInfinity.{w} e)
    (he' : IsUniversalArrow InfinityFoundations.omegaInfinity.{w} e')
    (hFE : VertexIso _ (F.app _ kanComplexNerve.point.{w}) E)
    (hGE : VertexIso _ (G.app _ kanComplexNerve.point.{w}) E') : AreNaturallyEquivalent F G := by
  obtain ⟨h, hp⟩ := InfinityFoundations.exists_isPresentable_spectra.{w}
  obtain ⟨i⟩ := hFE
  obtain ⟨j⟩ := hGE
  obtain ⟨k⟩ := SigmaInfinity.vertexIso_spectra_of_isUniversalArrow he he'
  exact areNaturallyEquivalent_of_vertexIso_point hp.1 hF hG ⟨i ≪≫ k ≪≫ j.symm⟩

/-- Any two suspension spectrum functors are naturally equivalent. -/
theorem areNaturallyEquivalent_of_isSuspensionSpectrumFunctor
    {F G : infinityCategoryOfSpaces.{w} ⟶ InfinityFoundations.spectra.{w}}
    (hF : IsSuspensionSpectrumFunctor F) (hG : IsSuspensionSpectrumFunctor G) :
    AreNaturallyEquivalent F G :=
  let ⟨_, ⟨_, he⟩, hF', hFE⟩ := hF
  let ⟨_, ⟨_, he'⟩, hG', hGE⟩ := hG
  areNaturallyEquivalent_spectra_of_isUniversalArrow hF' hG' he he' hFE hGE

end FoundationalLemmas
