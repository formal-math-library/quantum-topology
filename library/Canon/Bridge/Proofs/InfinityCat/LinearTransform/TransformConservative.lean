import Canon.Bridge.Proofs.InfinityCat.GeneratorTransport
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.AdjunctionOfDualisables
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.TransformColimits
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.TransformFreeObjects
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.LinearAdjoint.Underlying
import Canon.Lemmas.InfinityCat.Stable.OrthogonalDetects
import Canon.Lemmas.InfinityCat.Stable.StableIso

/-!
# Integral transforms are conservative

At an object `m` with `hB m` dualisable the value of an integral transform has the left adjoint
`c ↦ (hB m)^∨ ⊗ hC c`.  So an edge of kernels with invertible transform looks invertible from all
these objects, and is invertible when they detect invertible edges (Ben-Zvi, Francis and Nadler,
*Integral transforms and Drinfeld centers*, proof of Theorem 4.14).

## Main results

* `InfinityCat.isConservative_transform_of_detectsInvertible`.
* `InfinityCat.detectsInvertible_setOf_iso`: objects detecting zero objects, read along an
  isomorphism, detect invertible edges.
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

variable {E : SymmetricMonoidalInfinityCategory.{u}}
  {T : (underlying E.proj : SSet.{u}) ⊗ (underlying E.proj : SSet.{u}) ⟶ underlying E.proj}
  {A B C : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1} {qC : C ⟶ NDelta.{u} 1}
  {f : A ⟶ B} {g : A ⟶ C} {hB : B ⟶ associativeMonoidalTotal E.proj}
  {hC : C ⟶ associativeMonoidalTotal E.proj}

/-- An equivalence reaches every object up to isomorphism in the homotopy category. -/
theorem IsEquivalence.exists_hoObj_iso {X Y : SSet.{u}} {F : X ⟶ Y} (hF : IsEquivalence F)
    (y : Y _⦋0⦌) : ∃ x, Nonempty (hoObj (F.app _ x) ≅ hoObj y) := by
  have := isEquivalence_hoFunctor_map hF
  obtain ⟨x, hx⟩ := Truncated.HomotopyCategory.mk_surjective
    ((hoFunctor.map F).toFunctor.objPreimage (hoObj y))
  exact ⟨x, ⟨eqToIso (congrArg (hoFunctor.map F).toFunctor.obj hx) ≪≫
    (hoFunctor.map F).toFunctor.objObjPreimageIso (hoObj y)⟩⟩

/-- An equivalence detects isomorphisms of objects of the homotopy category. -/
theorem IsEquivalence.nonempty_hoObj_iso_of_app {X Y : SSet.{u}} {F : X ⟶ Y}
    (hF : IsEquivalence F) {a b : X _⦋0⦌} (i : hoObj (F.app _ a) ≅ hoObj (F.app _ b)) :
    Nonempty (hoObj a ≅ hoObj b) :=
  haveI := isEquivalence_hoFunctor_map hF
  ⟨(hoFunctor.map F).toFunctor.preimageIso (X := hoObj a) (Y := hoObj b) i⟩

/-- The value of a functor given up to an equivalence `u` and a commutative square. -/
theorem nonempty_hoObj_iso_of_square {W U V C' Z : SSet.{u}} [Quasicategory W] [Quasicategory Z]
    {F : W ⟶ U} {L : W ⟶ V} {S : V ⟶ U} {u : U ⟶ Z} {K : Z ⟶ Z} {S' : W ⟶ C'} {D : C' ⟶ U}
    (hu : IsEquivalence u) (hF : AreNaturallyEquivalent (F ≫ u) (L ≫ S ≫ u ≫ K))
    (hsq : L ≫ S = S' ≫ D) {z : W _⦋0⦌} {c : C' _⦋0⦌} (j : hoObj (S'.app _ z) ≅ hoObj c)
    {x : U _⦋0⦌} (i : hoObj ((D ≫ u ≫ K).app _ c) ≅ hoObj (u.app _ x)) :
    Nonempty (hoObj (F.app _ z) ≅ hoObj x) := by
  obtain ⟨η⟩ := hF.nonempty_iso_hoFunctor
  refine hu.nonempty_hoObj_iso_of_app (η.app (hoObj z) ≪≫ eqToIso ?_ ≪≫
    (hoFunctor.map (D ≫ u ≫ K)).toFunctor.mapIso j ≪≫ i)
  exact congrArg (fun k => hoObj ((u ≫ K).app _ (k.app _ z))) hsq

/-- The slices under a value of a left adjoint solve boxes over an edge that the right adjoint
inverts. -/
theorem Adjunction.solvesBoxes_app_edge {C' D' : SSet.QCat.{u}} {F : C' ⟶ D'} {G : D' ⟶ C'}
    (adj : Adjunction F G) (z : C'.obj _⦋0⦌) {a b : D'.obj _⦋0⦌} (e : Edge a b)
    (he : IsInvertibleEdge (e.map G.hom)) :
    SolvesBoxes (altSlice.forget (SSet.const (F.hom.app _ z) : (Δ[0] : SSet.{u}) ⟶ D'.obj))
      (SSet.yonedaEquiv.symm e.edge) := by
  have := C'.property
  refine adj.solvesBoxes_app z ?_
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact (SSet.isInvertibleEdge_iff_isIso_homMk _).2 ((isInvertibleEdge_iff_isIso_class _).1 he)

open leftModuleOfFunctor in
/-- **The transform is conservative** when objects `(hB m)^∨ ⊗ hC c` detect invertible edges. -/
theorem isConservative_transform_of_detectsInvertible (hT : E.IsTensorProduct T)
    [IsIso (associativeUnderlying E.proj)] (hp : IsDeltaMonoidal 1 p)
    (hqB : IsDeltaMonoidal 1 qB) (hqC : IsDeltaMonoidal 1 qC) (hf : IsMonoidalFunctor p qB f)
    (hg : IsMonoidalFunctor p qC g) (hhB : IsMonoidalFunctor qB (associativeMonoidal E.proj) hB)
    (hhC : IsMonoidalFunctor qC (associativeMonoidal E.proj) hC)
    {φ : leftModuleOfFunctor qC g ⟶ leftModuleOfFunctor (associativeMonoidal E.proj) (g ≫ hC)}
    (hφa : φ ≫ arrow (associativeMonoidal E.proj) (g ≫ hC) =
      arrow qC g ≫ (ihom (Δ[1] : SSet.{u})).map hC)
    {hM : Quasicategory (leftModuleOfFunctor qC g)}
    {hN' : Quasicategory (leftModuleOfFunctor (associativeMonoidal E.proj) (g ≫ hC))}
    {R : leftModuleOfFunctor (associativeMonoidal E.proj) (g ≫ hC) ⟶ leftModuleOfFunctor qC g}
    {adj : Adjunction (C := ⟨_, hM⟩) (D := ⟨_, hN'⟩) (ObjectProperty.homMk φ)
      (ObjectProperty.homMk R)}
    (hadj : IsLinearAdjunction p (M := ⟨_, hM⟩) (N := ⟨_, hN'⟩) (toAlgebra qC g)
      (toAlgebra (associativeMonoidal E.proj) (g ≫ hC)) adj)
    {Φ : (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}) ⟶
      cocontinuousLinearFunctors.{w} p (toAlgebra qB f) (toAlgebra qC g)}
    {T₀ : (tensoredUnderlying p (toAlgebra qB f) : SSet.{u}) ⊗
      (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}) ⟶
      tensoredUnderlying p (toAlgebra (associativeMonoidal E.proj) (g ≫ hC))}
    (hΦ : (tensoredUnderlying p (toAlgebra qB f)).ι ▷ _ ≫
        MonoidalClosed.uncurry (Φ ≫ (cocontinuousLinearFunctors.{w} p (toAlgebra qB f)
          (toAlgebra qC g)).ι) =
      (T₀ ≫ hadj.2.1.underlying) ≫ (tensoredUnderlying p (toAlgebra qC g)).ι)
    (hT₀ : AreEquivalentMaps (T₀ ≫ (fibreSource (hg.comp_proj hhC) 0 :
        _ ⟶ (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u})))
      ((fibreSource hf.1 0 ≫ fibreMap hB hhB.1 (NDelta.corolla 1)) ▷ _ ≫
        (associativeUnderlying E.proj ⊗ₘ associativeUnderlying E.proj) ≫ T ≫
          (inv (associativeUnderlying E.proj) : (underlying E.proj : SSet.{u}) ⟶
            (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}))))
    {G : Set ((deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}) _⦋0⦌)}
    (hdet : DetectsInvertible G)
    (hG : ∀ x ∈ G, ∃ (m : (tensoredUnderlying p (toAlgebra qB f) : SSet.{u}) _⦋0⦌)
      (a' : (underlying E.proj : SSet.{u}) _⦋0⦌) (c : (deltaUnderlying 1 qC : SSet.{u}) _⦋0⦌),
      IsDualPair (homotopyIndex E.proj)
        (Truncated.HomotopyCategory.mk ((associativeUnderlying E.proj).app _
          ((fibreSource hf.1 0 ≫ fibreMap hB hhB.1 (NDelta.corolla 1)).app _ m)).1)
        (Truncated.HomotopyCategory.mk a'.1) ∧
      Nonempty (hoObj ((fibreMap hC hhC.1 (NDelta.corolla 1) ≫ associativeUnderlying E.proj ≫
        lift (SSet.const a') (𝟙 _) ≫ T).app _ c) ≅
          hoObj ((associativeUnderlying E.proj).app _ x))) :
    IsConservative Φ := by
  have := E.isSymmetricMonoidal
  have := quasicategory_nDelta_one.{u}
  have hqE := isDeltaMonoidal_associativeMonoidal E.proj
  have hgE : IsMonoidalFunctor p (associativeMonoidal E.proj) (g ≫ hC) :=
    ⟨hg.comp_proj hhC, fun e he => hhC.2 _ (hg.2 e he)⟩
  have := hqE.isCoCartesianFibration.1
  have := hqB.isCoCartesianFibration.1
  have := hqC.isCoCartesianFibration.1
  have := (hg.isLeftTensored_module hp hqC).isCoCartesianFibration.1
  have := (hf.isLeftTensored_module hp hqB).isCoCartesianFibration.1
  have := (hgE.isLeftTensored_module hp hqE).isCoCartesianFibration.1
  have : Quasicategory (underlying E.proj : SSet.{u}) := E.underlyingQCat.property
  have : Quasicategory (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}) :=
    quasicategory_fibre _ _
  have : Quasicategory (deltaUnderlying 1 qC : SSet.{u}) := quasicategory_fibre _ _
  have hC₀ : Quasicategory (tensoredUnderlying p (toAlgebra qC g) : SSet.{u}) :=
    quasicategory_fibre _ _
  have hE₀ : Quasicategory
      (tensoredUnderlying p (toAlgebra (associativeMonoidal E.proj) (g ≫ hC)) : SSet.{u}) :=
    quasicategory_fibre _ _
  have hSE := (isEquivalence_iff_isCategoricalEquivalence _).2
    (isCategoricalEquivalence_fibreSource_zero hp hqE hgE)
  have hSC := (isEquivalence_iff_isCategoricalEquivalence _).2
    (isCategoricalEquivalence_fibreSource_zero hp hqC hg)
  obtain ⟨adj₀⟩ := hadj.nonempty_underlyingAdjunction
  have hsq := IsMonoidalFunctor.underlying_moduleMap_fibreSource hφa hhC hg hadj.1
  intro a b e he
  refine hdet e fun x hx => ?_
  obtain ⟨m, a', c, ha', ⟨i⟩⟩ := hG x hx
  obtain ⟨F, ⟨adjF⟩, hF⟩ :=
    exists_leftAdjoint_familyValue_of_isDualPair hT hSE hT₀ m a' ha' adj₀
  obtain ⟨z, ⟨j⟩⟩ := hSC.exists_hoObj_iso c
  obtain ⟨k⟩ := nonempty_hoObj_iso_of_square
    (isEquivalence_of_isIso (associativeUnderlying E.proj)) hF hsq j i
  refine SolvesBoxes.of_hoObj_iso k (adjF.solvesBoxes_app_edge z e ?_)
  have h := he.map (cocontinuousLinearFunctorsUnderlying.{w} p (toAlgebra qB f) (toAlgebra qC g) ≫
    SSet.evalAt (tensoredUnderlying p (toAlgebra qC g) : SSet.{u}) m)
  refine isInvertibleEdge_of_edge_eq ?_ h
  exact congrArg (fun k => k.app _ e.edge) (transform_evalAt hΦ m)

/-- Along an isomorphism, objects of a stable ∞-category out of whose reach only zero objects lie
give objects that detect invertible edges. -/
theorem detectsInvertible_setOf_iso {X Y : SSet.{u}} (e : X ≅ Y) (hY : IsStableCategory Y)
    (P : Y _⦋0⦌ → Prop)
    (horth : ∀ z : Y _⦋0⦌,
      (∀ y, P y → Subsingleton (hoObj y ⟶ hoObj z)) → IsZeroVertex Y z) :
    DetectsInvertible {x : X _⦋0⦌ | ∃ y, P y ∧ Nonempty (hoObj y ≅ hoObj (e.hom.app _ x))} := by
  have hX := isStableCategory_of_iso e.symm hY
  refine detectsInvertible_of_orthogonal hX _ fun z hz => ?_
  rw [← Iso.hom_inv_id_app_apply e _ z]
  refine isZeroVertex_app_iso e.symm (horth _ fun y hy => ?_)
  have := hX.quasicategory
  have := hY.quasicategory
  have := isEquivalence_hoFunctor_map (isEquivalence_of_isIso e.hom)
  have h₀ : e.hom.app _ (e.inv.app _ y) = y := Iso.inv_hom_id_app_apply e _ y
  have hs := hz (e.inv.app _ y) ⟨y, hy, ⟨eqToIso (congrArg hoObj h₀.symm)⟩⟩
  let F := (hoFunctor.map e.hom).toFunctor
  exact @Equiv.subsingleton _ (hoObj (e.inv.app _ y) ⟶ hoObj z)
    (((eqToIso (congrArg hoObj h₀.symm)).homCongr (Iso.refl _)).trans
      ((Functor.FullyFaithful.ofFullyFaithful F).homEquiv (X := hoObj (e.inv.app _ y))
        (Y := hoObj z)).symm) hs

end InfinityCat
