import Canon.Bridge.Proofs.InfinityCat.Presheaves.TestingEdges
import Canon.Lemmas.CobordismGeneral.Localisation.NatEquiv
import Canon.Lemmas.InfinityCat.AdjunctionRestriction
import Canon.Lemmas.InfinityCat.CatTransfer.Localization
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.Monadicity.InvertibleArrows
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.BandCocones
import Canon.Lemmas.InfinityCat.Stable.SpectraUniversal.StableValue
import Canon.Lemmas.InfinityCat.EvaluationExtension
import Canon.Lemmas.InfinityCat.LocalObjects.UliftComparison

/-!
# Spectrum diagrams as local presheaves

A small set `W` of edges of presheaves on the opposite of the cylinder of the band has the
spectrum diagrams as local objects.  For a stable `D` the functors out of presheaves that preserve
small colimits and invert `W` are, by their value at the representable of the base vertex, the
objects of `D`, when restriction along the Yoneda embedding is an equivalence.

See more: Lurie, *Higher algebra*, Corollary 1.4.4.6.

## Main results

* `InfinityFoundations.exists_spectrumEdges`
-/

universe v w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SSet

noncomputable section

namespace InfinityFoundations

open InfinityCat (Band IsLocalObject IsEquivalence cocontinuousFunctors
  cocontinuousInvertingFunctors)

variable {J P D : SSet.{u}}

open InfinityCat CobordismGeneral.Localisation in
/-- **Colimit preserving functors that invert edges testing cocones.**  If restriction along `j`
is an equivalence and the functors preserving small colimits invert `W` exactly when their
restrictions lie in a class `Q` that is closed under natural equivalence, and evaluation at `v`
is an equivalence on `Q`, then evaluation at `j v` is one on those inverting `W`. -/
theorem isEquivalence_evalAt_inverting [Quasicategory J] [Quasicategory P] [Quasicategory D]
    (j : J ⟶ P) (v : J _⦋0⦌)
    (hres : IsEquivalence ((cocontinuousFunctors.{w} P D).ι ≫ (pre j).app D))
    (W : Set (P _⦋1⦌)) (Q : Set (((ihom J).obj D) _⦋0⦌))
    (hQ : ∀ g g' : ((ihom J).obj D) _⦋0⦌,
      AreNaturallyEquivalent (homOfVertex g) (homOfVertex g') → g' ∈ Q → g ∈ Q)
    (hWQ : ∀ G : ((ihom P).obj D) _⦋0⦌, SSet.PreservesSmallColimits.{w} (homOfVertex G) →
      ((∀ e ∈ W, D.IsInvertibleEdge ((homOfVertex G).app _ e)) ↔ ((pre j).app D).app _ G ∈ Q))
    (hval : IsEquivalence ((InfinityCat.fullSubcomplex _ Q).ι ≫ evalAt D v)) :
    IsEquivalence
      ((cocontinuousInvertingFunctors.{w} W D).ι ≫ evalAt D (j.app _ v)) := by
  let A : SSet.{u} := (cocontinuousFunctors.{w} P D : SSet.{u})
  have : Quasicategory A := InfinityCat.quasicategory_fullSubcomplex _
  let F : A ⟶ (ihom J).obj D := (cocontinuousFunctors.{w} P D).ι ≫ (pre j).app D
  obtain ⟨-, -, G, hη, hε⟩ := id hres
  obtain ⟨η, η₀, η₁, hη'⟩ := id hη
  obtain ⟨ε, ε₀, ε₁, hε'⟩ := id hε
  let P' : Set (A _⦋0⦌) := {a | F.app _ a ∈ Q}
  have hG : ∀ g ∈ Q, G.app _ g ∈ P' := fun g hg => by
    have hi : ((ihom J).obj D).VertexIso ((G ≫ F).app _ g) g :=
      vertexIso_app_of_areNaturallyEquivalent hε g
    refine hQ _ g (CobordismGeneral.Localisation.areNaturallyEquivalent_of_natEquiv
      ((CobordismGeneral.Localisation.natEquiv_iff_vertexIso _ _).2 ?_)) hg
    rw [diagramVertex_homOfVertex_eq, diagramVertex_homOfVertex_eq]
    exact hi
  obtain ⟨F', hF', hF'e⟩ := exists_isEquivalence_restrict_fullSubcomplex (P := P') (Q := Q) η ε
    η₀ η₁ ε₀ ε₁ (fun x hx => hx) hG (fun x _ => hη' x) (fun y _ => hε' y)
  -- the functors that also invert `W`
  let I := cocontinuousInvertingFunctors.{w} W D
  have hinv : ∀ g : ((ihom P).obj D) _⦋0⦌, g ∈ invertingFunctors W D ↔
      ∀ e ∈ W, D.IsInvertibleEdge ((homOfVertex g).app _ e) := fun g =>
    ⟨fun h e he => (let ⟨I⟩ := (h e he).nonempty_invStruct; ⟨I.ofEq rfl⟩),
      fun h e he => isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl
        (isInvertibleEdge_mk' (h e he))⟩
  have hmem : ∀ a : A _⦋0⦌, a ∈ P' ↔ a.1 ∈ invertingFunctors W D := fun a => by
    rw [hinv, hWQ a.1 ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 a.2)]
    rfl
  let k₀ : (I : SSet.{u}) ⟶ A := Subcomplex.homOfLE inf_le_left
  have hk₀ : Subcomplex.range k₀ ≤ InfinityCat.fullSubcomplex A P' :=
    InfinityCat.range_le_fullSubcomplex _ fun a => by
      rw [hmem]
      exact (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 a.2.2
  let k := Subcomplex.lift k₀ hk₀
  have : IsIso k := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro n
    rw [isIso_iff_bijective]
    refine ⟨fun x y hxy => Subtype.ext (congrArg (fun z => z.1.1) hxy), fun y => ?_⟩
    have h₂ : y.1.1 ∈ (InfinityCat.fullSubcomplex _ (invertingFunctors W D)).obj n := fun v =>
      (hmem (A.map v.op y.1)).1 (y.2 v)
    exact ⟨⟨y.1.1, ⟨y.1.2, h₂⟩⟩, Subtype.ext (Subtype.ext rfl)⟩
  have : Quasicategory (I : SSet.{u}) :=
    quasicategory_of_iso (asIso k).symm
  have hk : I.ι ≫ evalAt D (j.app _ v) =
      k ≫ F' ≫ (InfinityCat.fullSubcomplex _ Q).ι ≫ evalAt D v := by
    rw [reassoc_of% hF', Subcomplex.lift_ι_assoc]
    simp only []
    rw [pre_comp_evalAt]
    rfl
  rw [hk]
  exact (isEquivalence_of_isIso k).comp (hF'e.comp hval)

open InfinityCat in
/-- **Diagrams on the lifted opposite of the cylinder of the band that carry the lifted cocones to
colimit cocones** are, for a stable `D`, the objects of `D`. -/
theorem isEquivalence_evalAt_liftedCospectrum {D : SSet.{max (w + 1) v}} (hD : IsStableCategory D)
    [Quasicategory D] {ι : Type (w + 1)} {U : ι → SSet.{w + 1}}
    (h : ∀ i, U i ⊗ Δ[1] ⟶ (nerve Band.{w + 1} ⊗ Δ[1]).op)
    (x : ι → (nerve Band.{w + 1} ⊗ Δ[1]).op _⦋0⦌)
    (hband : ∀ (X : SSet.{max (w + 1) v}) [Quasicategory X]
      (G : nerve Band.{max (w + 1) v} ⊗ Δ[1] ⟶ X),
        (∀ i, IsColimitCocone
            (uliftCylinder.{v} (h i) ≫ bandOpIso.{v, w + 1}.hom ≫ opFunctor.map G)
            ((opFunctor.map G).app _ (bandOpIso.{v, w + 1}.hom.app _ (ULift.up (x i))))) ↔
          diagramVertex G ∈ (spectrumDiagrams X).obj (op ⦋0⦌)) :
    IsEquivalence ((InfinityCat.fullSubcomplex
        ((ihom (uliftFunctor.{v}.obj (nerve Band.{w + 1} ⊗ Δ[1]).op)).obj D)
        {g | ∀ i, IsColimitCocone (uliftCylinder.{v} (h i) ≫ homOfVertex g)
          ((homOfVertex g).app _ (ULift.up (x i)))}).ι ≫
      evalAt D (ULift.up (opObjEquiv.symm
        ((ι₁ : nerve Band.{w + 1} ⟶ nerve Band.{w + 1} ⊗ Δ[1]).app _
          (staircaseToBand.app _ (staircaseVertex 0)))))) := by
  let φ := bandOpIso.{v, w + 1}
  have : Quasicategory D.op := JoyalHorn.quasicategory_op
  have : Quasicategory D.op.op := JoyalHorn.quasicategory_op
  have : IsIso ((pre φ.inv).app D) :=
    ⟨(pre φ.hom).app D, by rw [← NatTrans.comp_app, ← pre_map, φ.hom_inv_id, pre_id,
        NatTrans.id_app],
      by rw [← NatTrans.comp_app, ← pre_map, φ.inv_hom_id, pre_id, NatTrans.id_app]⟩
  obtain ⟨e, he⟩ := exists_iso_fullSubcomplex (asIso ((pre φ.inv).app D))
    (P := {g | ∀ i, IsColimitCocone (uliftCylinder.{v} (h i) ≫ homOfVertex g)
      ((homOfVertex g).app _ (ULift.up (x i)))})
    (Q := {g | diagramVertex (LeftExactCone.opMap (homOfVertex g)) ∈
      (spectrumDiagrams D.op).obj (op ⦋0⦌)}) fun g => by
    change _ ↔ diagramVertex (LeftExactCone.opMap (homOfVertex (((pre φ.inv).app D).app _ g))) ∈
      (spectrumDiagrams D.op).obj (op ⦋0⦌)
    rw [homOfVertex_pre_app_vertex, ← hband D.op (LeftExactCone.opMap (φ.inv ≫ homOfVertex g))]
    refine forall_congr' fun i => ?_
    have e : opFunctor.map (LeftExactCone.opMap (φ.inv ≫ homOfVertex g)) =
        (φ.inv ≫ homOfVertex g) ≫ eqToHom (LeftExactCone.op_op D).symm := by
      rw [LeftExactCone.opMap, Functor.map_comp, LeftExactCone.opFunctor_map_opFunctor_map,
        eqToHom_map]
      simp
    have e' : φ.hom ≫ opFunctor.map (LeftExactCone.opMap (φ.inv ≫ homOfVertex g)) =
        homOfVertex g ≫ eqToHom (LeftExactCone.op_op D).symm := by
      rw [e, Category.assoc, φ.hom_inv_id_assoc]
    change _ ↔ InfinityCat.IsColimitCocone (uliftCylinder.{v} (h i) ≫ φ.hom ≫
      opFunctor.map (LeftExactCone.opMap (φ.inv ≫ homOfVertex g)))
      ((φ.hom ≫ opFunctor.map (LeftExactCone.opMap (φ.inv ≫ homOfVertex g))).app _
        (ULift.up (x i)))
    rw [e']
    exact (isColimitCocone_comp_iso_iff (eqToHom (LeftExactCone.op_op D).symm)
      (uliftCylinder.{v} (h i) ≫ homOfVertex g) _).symm
  have hv : ((pre φ.inv).app D) ≫ evalAt D (opObjEquiv.symm
      ((ι₁ : nerve Band.{max (w + 1) v} ⟶ nerve Band.{max (w + 1) v} ⊗ Δ[1]).app _
        (staircaseToBand.app _ (staircaseVertex 0)))) = evalAt D (ULift.up (opObjEquiv.symm
        ((ι₁ : nerve Band.{w + 1} ⟶ nerve Band.{w + 1} ⊗ Δ[1]).app _
          (staircaseToBand.app _ (staircaseVertex 0))))) := by
    rw [pre_comp_evalAt]
    rfl
  rw [← hv, ← Category.assoc]
  have h' := (isEquivalence_of_isIso e.hom).comp (isEquivalence_evalAt_cospectrum hD)
  rwa [← Category.assoc, he] at h'

/-- **Spectrum diagrams as local presheaves.**  A small set `W` of edges of presheaves on the
opposite of the cylinder of the band has the spectrum diagrams as local objects, and for a stable
`D` in any larger universe evaluation at the representable of the base vertex is an equivalence
from the colimit preserving functors inverting `W` to `D`. -/
theorem exists_spectrumEdges
    [Quasicategory (nerve Band.{w + 1} ⊗ Δ[1]).op]
    [Quasicategory (presheaves.{w} (nerve Band.{w + 1} ⊗ Δ[1]).op)]
    (j : (nerve Band.{w + 1} ⊗ Δ[1]).op ⟶ presheaves.{w} (nerve Band.{w + 1} ⊗ Δ[1]).op)
    {φ : mapsFromRepresentables j ⟶ classifiedFibration (evaluation _)}
    (hφ : InfinityCat.IsEquivalenceOver (mapsFromRepresentables.proj j)
      (classifiedFibration.proj (evaluation _)) φ) :
    ∃ W : Set ((presheaves.{w} (nerve Band.{w + 1} ⊗ Δ[1]).op) _⦋1⦌), Small.{w} W ∧
      (∀ X, IsLocalObject W X ↔
        diagramVertex (eqToHom (LeftExactCone.op_op (nerve Band.{w + 1} ⊗ Δ[1])).symm ≫
            homOfVertex X) ∈
          (spectrumDiagrams kanComplexNerve.{w}).obj (op ⦋0⦌)) ∧
      ∀ D : SSet.{max (w + 1) v}, IsStableCategory D →
        IsEquivalence ((cocontinuousFunctors.{w} _ D).ι ≫
          (pre (uliftFunctor.{v}.map j)).app D) →
        IsEquivalence ((cocontinuousInvertingFunctors.{w}
            (ULift.down ⁻¹' W : Set ((uliftFunctor.{v}.obj
              (presheaves.{w} (nerve Band.{w + 1} ⊗ Δ[1]).op)) _⦋1⦌)) D).ι ≫
          evalAt D (ULift.up (j.app _ (opObjEquiv.symm
            ((ι₁ : nerve Band.{w + 1} ⟶ nerve Band.{w + 1} ⊗ Δ[1]).app _
              (staircaseToBand.app _ (staircaseVertex 0))))))) := by
  have : Quasicategory kanComplexNerve.{w} := quasicategory_kanComplexNerve
  obtain ⟨ι, U, h, x, hι, hU, hx, hband, hbandv⟩ := exists_bandCocones.{v, w}
  obtain ⟨s, hs, -, hedge⟩ := exists_edges_testing_cocones j hφ U hU h x hx
  refine ⟨Set.range s, small_range _, fun X => ?_, fun D hD hres => ?_⟩
  · rw [hs, ← hband kanComplexNerve (eqToHom (LeftExactCone.op_op _).symm ≫ homOfVertex X)]
    refine forall_congr' fun i => iff_of_eq ?_
    have e : LeftExactCone.opMap (homOfVertex X) =
        opFunctor.map (eqToHom (LeftExactCone.op_op _).symm ≫ homOfVertex X) := by
      rw [LeftExactCone.opMap, Functor.map_comp, eqToHom_map]
    rw [e]
  · have := hD.quasicategory
    refine isEquivalence_evalAt_inverting (uliftFunctor.{v}.map j) _ hres _ _ ?_ (fun G hG => ?_)
      (isEquivalence_evalAt_liftedCospectrum.{v} hD h x hbandv)
    · intro g g' e hg' i
      refine (InfinityCat.IsColimitCocone.comp_iff_of_areNaturallyEquivalent e ?_).2 (hg' i)
      rw [InfinityCat.ι₁_uliftCylinder, hx i]
      rfl
    · have hinv : ∀ i, D.IsInvertibleEdge ((homOfVertex G).app _ (ULift.up (s i))) ↔
          InfinityCat.IsColimitCocone
            (InfinityCat.uliftCylinder.{v} (h i ≫ j) ≫ homOfVertex G)
            ((homOfVertex G).app _ (ULift.up (j.app _ (x i)))) := fun i => by
        obtain ⟨hc, c, hcx, hp, hb, e, hhc, hse⟩ := hedge i
        have hU' : ∀ n, Small.{w} ((uliftFunctor.{v}.obj (U i)).obj n) := fun n => by
          have := hU i n
          exact small_map Equiv.ulift
        rw [hse]
        exact (InfinityCat.isColimitCocone_ulift_comp_iff_isInvertibleEdge e (homOfVertex G)
          ((InfinityCat.preservesSmallColimits_iff _).1 hG _ hU' _ _
            ((InfinityCat.isColimitCocone_ulift_iff.{v} hc c).2 hhc))).symm
      rw [Set.mem_ofPred_eq, homOfVertex_pre_app_vertex]
      refine ⟨fun hW i => ?_, fun hQ e he => ?_⟩
      · have h' := (hinv i).1 (hW (ULift.up (s i)) ⟨i, rfl⟩)
        rwa [InfinityCat.uliftCylinder_comp, Category.assoc] at h'
      · obtain ⟨i, hi⟩ := he
        obtain rfl : ULift.up (s i) = e := ULift.ext _ _ hi
        refine (hinv i).2 ?_
        rw [InfinityCat.uliftCylinder_comp, Category.assoc]
        exact hQ i

end InfinityFoundations
