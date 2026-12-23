import Canon.Bridge.Proofs.InfinityCat.IndCompletion.SliceFiltered
import Canon.Bridge.Proofs.InfinityCat.Presheaves.Naturality
import Canon.Lemmas.InfinityCat.LocalObjects.OrthRetract
import Canon.Lemmas.InfinityCat.LocalObjects.OverContraction

/-!
# Slices over presheaves see diagrams as slices over the point see their values

Let `φ` be an equivalence over `Cᵒᵖ × P(C)` from the maps out of the values of `j` to the values
of presheaves, and `X` a presheaf with values `g : C ⟶ Spacesᵒᵖ`.  A map of diagrams in `C` is
orthogonal to the fat slice over `X` after applying `j` exactly when it is orthogonal to the fat
slice over the point after applying `g`: both fibrations over `C` are, after reversing the
simplices, homotopy retracts of each other.

See more: Lurie, *Higher topos theory*, Lemma 5.1.5.2.

## Main results

* `InfinityCat.isOrth_op_iff`: left fibrations that are retracts of each other.
* `InfinityFoundations.isOrth_slice_comp_iff`: the theorem.
-/

universe w u

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd lift_fst_assoc lift_snd_assoc)

noncomputable section

namespace InfinityCat

open SSet

attribute [local instance] SSet.opFunctor_isEquivalence SSet.opFunctor_monoidalClosedFunctor

variable {T U B A W : SSet.{u}} {p : T ⟶ B} {q : U ⟶ B}

/-- Left fibrations that are homotopy retracts of each other over the base have, after reversing
the simplices, the same orthogonal maps of diagrams. -/
theorem isOrth_op_iff (hp : leftFibrations p) (hq : leftFibrations q)
    (h : ∃ (f : T ⟶ U) (g : U ⟶ T) (Φ : T ⊗ Δ[1] ⟶ T), f ≫ q = p ∧ g ≫ p = q ∧
      ι₀ ≫ Φ = f ≫ g ∧ ι₁ ≫ Φ = 𝟙 T ∧ Φ ≫ p = fst _ _ ≫ p)
    (h' : ∃ (f : U ⟶ T) (g : T ⟶ U) (Φ : U ⊗ Δ[1] ⟶ U), f ≫ p = q ∧ g ≫ q = p ∧
      ι₀ ≫ Φ = f ≫ g ∧ ι₁ ≫ Φ = 𝟙 U ∧ Φ ≫ q = fst _ _ ≫ q)
    {d : W ⟶ B.op} {i : A ⟶ W} [Mono i] :
    IsOrth (opFunctor.map p) d i ↔ IsOrth (opFunctor.map q) d i := by
  have key : ∀ {T U : SSet.{u}} {p : T ⟶ B} {q : U ⟶ B}, leftFibrations p →
      (∃ (f : T ⟶ U) (g : U ⟶ T) (Φ : T ⊗ Δ[1] ⟶ T), f ≫ q = p ∧ g ≫ p = q ∧
        ι₀ ≫ Φ = f ≫ g ∧ ι₁ ≫ Φ = 𝟙 T ∧ Φ ≫ p = fst _ _ ≫ p) →
      IsOrth (opFunctor.map q) d i → IsOrth (opFunctor.map p) d i := by
    rintro T U p q hp ⟨f, g, Φ, hf, hg, h₀, h₁, hΦ⟩ hd
    obtain ⟨Ψ, k₀, k₁, hΨ⟩ := exists_op_retraction h₀ h₁ hΦ
    exact (liftsHomotopiesFromOne_op hp).isOrth_of_retraction (opFunctor.map f) (opFunctor.map g)
      (by rw [← Functor.map_comp, hf]) (by rw [← Functor.map_comp, hg]) Ψ k₀ k₁ hΨ hd
  exact ⟨key hq h', key hp h⟩

/-- Orthogonality to the opposite of the opposite of a map is orthogonality to the map. -/
theorem isOrth_op_op_iff {R C : SSet.{u}} (π : R ⟶ C) {d : W ⟶ C.op.op} {i : A ⟶ W} :
    IsOrth (opFunctor.map (opFunctor.map π)) d i ↔
      IsOrth π (d ≫ eqToHom (LeftExactCone.op_op C)) i :=
  isOrth_iff_of_isPullback (G := eqToHom (LeftExactCone.op_op C))
    (G' := eqToHom (LeftExactCone.op_op R)) (IsPullback.of_horiz_isIso ⟨by
      rw [LeftExactCone.opFunctor_map_opFunctor_map]
      simp⟩)

end InfinityCat

namespace InfinityFoundations

open SSet InfinityCat

attribute [local instance] SSet.opFunctor_isEquivalence SSet.opFunctor_monoidalClosedFunctor

variable {C : SSet.{w + 1}}

/-- **Slices over presheaves and slices over the point.** -/
theorem isOrth_slice_comp_iff [SSet.Quasicategory (presheaves.{w} C)]
    (j : C ⟶ presheaves.{w} C)
    {φ : mapsFromRepresentables j ⟶ classifiedFibration (evaluation C)}
    (hφ : IsEquivalenceOver (mapsFromRepresentables.proj j)
      (classifiedFibration.proj (evaluation C)) φ) (X : (presheaves.{w} C) _⦋0⦌)
    {A W : SSet.{w + 1}} (d : W ⟶ C) (i : A ⟶ W) [Mono i] :
    IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm X : Δ[0] ⟶ presheaves.{w} C)) (d ≫ j) i ↔
      IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm
          (opObjEquiv.symm kanComplexNerve.point : (kanComplexNerve.{w}).op _⦋0⦌) : Δ[0] ⟶ _))
        (d ≫ LeftExactCone.opMap (homOfVertex X)) i := by
  have : SSet.Quasicategory kanComplexNerve.{w} := quasicategory_kanComplexNerve
  have : SSet.Quasicategory kanComplexNerve.{w}.op := JoyalHorn.quasicategory_op
  have : opFunctor.{w + 1}.IsEquivalence := opEquivalence.{w + 1}.isEquivalence_functor
  let P := presheaves.{w} C
  let S := kanComplexNerve.{w}
  let F := homOfVertex X
  let π := altSliceOver.forget (SSet.yonedaEquiv.symm X : Δ[0] ⟶ P)
  let d' : W ⟶ C.op.op := d ≫ eqToHom (LeftExactCone.op_op C).symm
  have hπ : LiftsHomotopiesFromOne π := LiftsHomotopiesFromOne.altSliceOver_forget X
  -- the opposite of the slice along `j`
  let R := pullback π j
  let T : R.op ⟶ C.op := opFunctor.map (pullback.snd π j)
  have hRpb : IsPullback (opFunctor.map (pullback.fst π j)) T (opFunctor.map π)
      (opFunctor.map j) :=
    Functor.map_isPullback opFunctor (IsPullback.of_hasPullback π j)
  have hTlf : leftFibrations T :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) hRpb hπ.leftFibrations_op
  -- the arrows of `P` into `X`
  let b : P.op ⟶ P.op ⊗ P := lift (𝟙 _) (SSet.const X)
  let U := pullback P.twistedDiagonal b
  let qU : U ⟶ P.op := pullback.snd _ _
  have hqU : leftFibrations qU := MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
    (IsPullback.of_hasPullback _ b) (leftFibrations_twistedDiagonal P)
  have hb : IsPullback b (stdSimplex.isTerminalObj₀.from _) (snd P.op P)
      (SSet.const X : Δ[0] ⟶ P) := by
    refine IsPullback.mk' (by rw [lift_snd, comp_const]) (fun Z φ φ' h' _ ↦ ?_) fun Z a c h' ↦
      ⟨a ≫ fst _ _, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_,
        stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    · simpa only [b, Category.assoc, lift_fst, Category.comp_id] using
        congrArg (fun m ↦ m ≫ fst P.op P) h'
    · rw [Category.assoc, lift_fst, Category.comp_id]
    · rw [Category.assoc, lift_snd, comp_const, h', comp_const]
  have hU : IsPullback (pullback.fst P.twistedDiagonal b) (qU ≫ stdSimplex.isTerminalObj₀.from _)
      (P.twistedDiagonal ≫ snd P.op P) (SSet.const X : Δ[0] ⟶ P) :=
    (IsPullback.of_hasPullback _ b).paste_vert hb
  let v₀ := pullback.lift (f := P.twistedDiagonal) (g := b)
    (SSet.yonedaEquiv.symm (TwistedArrow.idArrow X))
    (SSet.yonedaEquiv.symm (opObjEquiv.symm X)) (by
      rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
      exact congrArg SSet.yonedaEquiv.symm (Prod.ext
        (TwistedArrow.source_idArrow (opObjEquiv.symm X))
        ((TwistedArrow.target_idArrow X).trans
          (InfinityCat.const_app_vertex X (opObjEquiv.symm X : P.op _⦋0⦌)).symm)))
  have hv : (pullback.fst P.twistedDiagonal b).app _ (SSet.yonedaEquiv v₀) =
      TwistedArrow.idArrow X := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  have hw : leftAnodyne v₀ := by
    simpa using (TwistedArrow.isStronglyInitial_of_isPullback hU hv).leftAnodyne
  obtain ⟨v, hva, hvX⟩ := altSliceOver.exists_leftAnodyne_op X
  have hwX : v₀ ≫ qU = SSet.yonedaEquiv.symm (opObjEquiv.symm X) := pullback.lift_snd _ _ _
  have hTU := hπ.leftFibrations_op.exists_retraction_of_leftAnodyne hqU hva hw
    (hvX.trans hwX.symm)
  have hUT := hqU.exists_retraction_of_leftAnodyne hπ.leftFibrations_op hw hva
    (hwX.trans hvX.symm)
  -- the fibre over `X` of the maps out of the values of `j`, and the values of `X`
  let bC : C.op ⟶ C.op ⊗ P := lift (𝟙 _) (SSet.const X)
  let M := pullback (mapsFromRepresentables.proj j) bC
  let t : M ⟶ C.op := pullback.snd _ _
  let i' : M ⟶ edgewiseSubdivision.obj P := pullback.fst (mapsFromRepresentables.proj j) bC ≫
    pullback.fst P.twistedDiagonal (opFunctor.map j ▷ P)
  have hM₀ : IsPullback i' t P.twistedDiagonal (lift (opFunctor.map j) (SSet.const X)) := by
    have := (IsPullback.of_hasPullback (mapsFromRepresentables.proj j) bC).paste_horiz
      (IsPullback.of_hasPullback P.twistedDiagonal (opFunctor.map j ▷ P))
    rwa [CartesianMonoidalCategory.lift_whiskerRight, Category.id_comp] at this
  have hM : IsPullback (pullback.lift i' (t ≫ opFunctor.map j) (by
      rw [hM₀.w, Category.assoc, CartesianMonoidalCategory.comp_lift,
        CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.comp_lift, Category.comp_id,
        comp_const, ← Category.assoc, comp_const]))
      t qU (opFunctor.map j) := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ b)
    rw [pullback.lift_fst, CartesianMonoidalCategory.comp_lift, Category.comp_id, comp_const]
    exact hM₀
  have hp : leftFibrations (mapsFromRepresentables.proj j) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) (IsPullback.of_hasPullback _ _)
      (leftFibrations_twistedDiagonal P)
  have ht : leftFibrations t := MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
    (IsPullback.of_hasPullback (mapsFromRepresentables.proj j) bC) hp
  have hev : IsPullback (classifiedFibration.proj (evaluation C)) (pullback.snd _ _) (evaluation C)
      pointedSpacesProjection := IsPullback.of_hasPullback _ _
  have hpt : leftFibrations pointedSpacesProjection.{w} := altSlice.leftFibrations_forget _
  have hq : leftFibrations (classifiedFibration.proj (evaluation C)) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) hev.flip hpt
  have hbF : bC ≫ evaluation C = F := by
    simp only [bC, F, homOfVertex, InfinityFoundations.evaluation, MonoidalClosed.uncurry_eq,
      ← Category.assoc, CartesianMonoidalCategory.lift_whiskerLeft, SSet.yonedaEquiv_symm_zero,
      comp_const]
  let E : classifiedFibration (bC ≫ evaluation C) ⟶ C.op :=
    classifiedFibration.proj (bC ≫ evaluation C)
  have hE : IsPullback (classifiedFibration.baseChange bC (evaluation C)) E
      (classifiedFibration.proj (evaluation C)) bC := by
    refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _) hev.flip
    have e : classifiedFibration.baseChange bC (evaluation C) ≫
        pullback.snd (evaluation C) pointedSpacesProjection =
        pullback.snd (bC ≫ evaluation C) pointedSpacesProjection :=
      (pullback.lift_snd _ _ _).trans (Category.comp_id _)
    rw [e]
    exact (IsPullback.of_hasPullback _ _).flip
  have hEpb : IsPullback (pullback.snd (bC ≫ evaluation C) pointedSpacesProjection) E
      pointedSpacesProjection (bC ≫ evaluation C) := (IsPullback.of_hasPullback _ _).flip
  have hElf : leftFibrations E := MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
    hEpb hpt
  obtain ⟨he, g₀, hg₀, hH, hK⟩ := hφ
  obtain ⟨H, H₀, H₁, hHp, -⟩ := hH.exists_invertibleTransformation
  obtain ⟨K, K₀, K₁, hKq, -⟩ := hK.exists_invertibleTransformation
  rw [Category.id_comp] at hHp
  have hKq' : K ≫ classifiedFibration.proj (evaluation C) =
      fst _ _ ≫ classifiedFibration.proj (evaluation C) := by
    rw [hKq, Category.assoc, he, hg₀]
  obtain ⟨H', H'₀, H'₁, hH'⟩ := hp.exists_reverse_over H H₀ H₁ hHp
  obtain ⟨K', K'₀, K'₁, hK'⟩ := hq.exists_reverse_over K K₀ K₁ hKq'
  have hME : ∃ (f : M ⟶ _) (g : _ ⟶ M) (Φ : M ⊗ Δ[1] ⟶ M), f ≫ E = t ∧ g ≫ t = E ∧
      ι₀ ≫ Φ = f ≫ g ∧ ι₁ ≫ Φ = 𝟙 M ∧ Φ ≫ t = fst _ _ ≫ t := by
    obtain ⟨f, g, Φ, hf, hg, h₀, h₁, hΦ⟩ :=
      hp.exists_retraction_of_homotopyInverse hq φ he g₀ hg₀ H H₀ H₁ hHp K K₀ K₁ hKq'
    exact exists_retraction_baseChange (IsPullback.of_hasPullback _ bC) hE hf hg h₀ h₁ hΦ
  have hEM : ∃ (f : _ ⟶ M) (g : M ⟶ _) (Φ : _ ⊗ Δ[1] ⟶ classifiedFibration (bC ≫ evaluation C)),
      f ≫ t = E ∧ g ≫ E = t ∧ ι₀ ≫ Φ = f ≫ g ∧ ι₁ ≫ Φ = 𝟙 _ ∧ Φ ≫ E = fst _ _ ≫ E := by
    obtain ⟨f, g, Φ, hf, hg, h₀, h₁, hΦ⟩ :=
      hq.exists_retraction_of_homotopyInverse hp g₀ hg₀ φ he K' K'₀ K'₁
        hK' H' H'₀ H'₁ hH'
    exact exists_retraction_baseChange hE (IsPullback.of_hasPullback _ bC) hf hg h₀ h₁ hΦ
  -- the slice under the point and the slice over the point of the opposite
  let pt' : S.op _⦋0⦌ := opObjEquiv.symm kanComplexNerve.point
  let π' := altSliceOver.forget (SSet.yonedaEquiv.symm pt' : Δ[0] ⟶ S.op)
  have hπ' : LiftsHomotopiesFromOne π' := LiftsHomotopiesFromOne.altSliceOver_forget pt'
  let T' : (altSliceOver (SSet.yonedaEquiv.symm pt' : Δ[0] ⟶ S.op)).op ⟶ S :=
    opFunctor.map π' ≫ eqToHom (LeftExactCone.op_op S)
  have hT' : leftFibrations T' :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (IsPullback.of_horiz_isIso (fst := 𝟙 _) (g := eqToHom (LeftExactCone.op_op S).symm)
        (snd := T') ⟨by simp [T']⟩) hπ'.leftFibrations_op
  obtain ⟨v', hv'a, hv'X⟩ := altSliceOver.exists_leftAnodyne_op pt'
  have hu₀ := HomInitial.isStronglyInitial_identity (X := S) kanComplexNerve.point
  let u₀ : (altSlice (SSet.const kanComplexNerve.point.{w} : Δ[0] ⟶ S)) _⦋0⦌ :=
    altSlice.coconeVertexOf (SSet.const kanComplexNerve.point) kanComplexNerve.point
      (comp_const _ _) (comp_const _ _)
  have hu : v' ≫ T' = SSet.yonedaEquiv.symm u₀ ≫ pointedSpacesProjection :=
    (show v' ≫ T' = SSet.yonedaEquiv.symm kanComplexNerve.point by
      rw [reassoc_of% hv'X, SSet.yonedaEquiv_symm_comp]
      congr 1
      simp only [pt', eqToHom_app]
      rfl).trans (by
        rw [SSet.yonedaEquiv_symm_comp]
        exact congrArg SSet.yonedaEquiv.symm
          (SSet.yonedaEquiv_const kanComplexNerve.point.{w}).symm)
  have hpS := hT'.exists_retraction_of_leftAnodyne hpt hv'a hu₀.leftAnodyne hu
  have hSp := hpt.exists_retraction_of_leftAnodyne hT' hu₀.leftAnodyne hv'a hu.symm
  -- the chain
  have e₁ : IsOrth π (d ≫ j) i ↔ IsOrth (opFunctor.map T) d' i := by
    rw [isOrth_op_op_iff, show d' ≫ eqToHom (LeftExactCone.op_op C) = d by simp [d']]
    exact (isOrth_iff_of_isPullback (IsPullback.of_hasPullback π j)).symm
  have e₂ : IsOrth (opFunctor.map T) d' i ↔ IsOrth (opFunctor.map t) d' i := by
    refine isOrth_op_iff hTlf ht ?_ ?_
    · obtain ⟨f, g, Φ, hf, hg, h₀, h₁, hΦ⟩ := hTU
      exact exists_retraction_baseChange hRpb hM hf hg h₀ h₁ hΦ
    · obtain ⟨f, g, Φ, hf, hg, h₀, h₁, hΦ⟩ := hUT
      exact exists_retraction_baseChange hM hRpb hf hg h₀ h₁ hΦ
  have e₄ : IsOrth (opFunctor.map E) d' i ↔
      IsOrth (opFunctor.map pointedSpacesProjection) (d ≫ LeftExactCone.opMap F) i := by
    refine (isOrth_iff_of_isPullback (Functor.map_isPullback opFunctor hEpb)).trans
      (iff_of_eq ?_)
    rw [hbF, LeftExactCone.opMap]
    rfl
  have e₅ : IsOrth (opFunctor.map T') (d ≫ LeftExactCone.opMap F) i ↔
      IsOrth π' (d ≫ LeftExactCone.opMap F) i := by
    have hsq : CommSq (eqToHom (LeftExactCone.op_op _)) (opFunctor.map T') π' (𝟙 S.op) :=
      ⟨by simp [T', LeftExactCone.opFunctor_map_opFunctor_map, eqToHom_map]⟩
    rw [isOrth_iff_of_isPullback (IsPullback.of_horiz_isIso hsq), Category.comp_id]
  exact e₁.trans (e₂.trans ((isOrth_op_iff ht hElf hME hEM).trans
    (e₄.trans ((isOrth_op_iff hpt hT' hSp hpS).trans e₅))))

end InfinityFoundations
