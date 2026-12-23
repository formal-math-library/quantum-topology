/-
Comparison of a slice of a coherent nerve with a corepresented left fibration.
-/
import Canon.Bridge.Proofs.InfinityCat.CoherentSliceFamilies
import Canon.Bridge.Proofs.InfinityCat.CoherentSliceVertices
import Canon.Bridge.Proofs.InfinityCat.Presheaves.ClassifiedInitial
import Canon.Lemmas.InfinityCat.CoCartesianBaseEquivalence
import Canon.Lemmas.InfinityCat.CoherentEquivalence
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.LeftFibrationVertices

/-!
# Slices of coherent nerves and corepresented left fibrations

Along an equivalence from a coherent nerve to a quasicategory, a left fibration with a strongly
initial vertex over the image of `X` receives a fibrewise weak equivalence from the slice under
`X`. An endomorphism of the left fibration with the value of a map `g` at the initial vertex is
precomposition with `g` on the families of maps out of `X`.

## Main results

* `CoherentNerve.exists_sliceComparison`
* `CoherentNerve.exists_edge_mapVertex`: an edge of the slice from `f` to `f ≫ g`.
* `CoherentNerve.areNaturallyEquivalentOver_precomp`
-/

universe v u

open CategoryTheory MonoidalCategory Simplicial Opposite SimplicialCategory SSet Limits
  InfinityCat InfinityCat.KanExtensions
open CartesianMonoidalCategory (fst snd lift)

noncomputable section

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {B : SSet.{max u v}}

/-- The vertex of the slice of a map lies over its target. -/
theorem forget_mapVertex {X T : C} (f : X ⟶ T) :
    (altSlice.forget _).app (op ⦋0⦌) ((familyInSlice X T).app (op ⦋0⦌) (mapVertex f)) =
      vertexOf T :=
  (congrArg (fun φ : liftedHom X T ⟶ SimplicialNerve C => φ.app (op ⦋0⦌) (mapVertex f))
    (familyInSlice_forget X T)).trans (InfinityCat.const_app_vertex _ _)

/-- An edge of the slice from a map to its composite with a map, over that map. -/
theorem exists_edge_mapVertex {X T T' : C} (f : X ⟶ T) (g : T ⟶ T') :
    ∃ e : SSet.Edge ((familyInSlice X T).app (op ⦋0⦌) (mapVertex f))
        ((familyInSlice X T').app (op ⦋0⦌) (mapVertex (f ≫ g))),
      (altSlice.forget _).app (op ⦋1⦌) e.edge = (morphismEdge g).edge := by
  let D := AsSmall.{max u v} C
  let G : D ⥤ C := AsSmall.down
  let a : D := AsSmall.up.obj X
  let x : Under a := Under.mk (AsSmall.up.map f)
  let y : Under a := Under.mk (AsSmall.up.map (f ≫ g))
  let h : x ⟶ y := Under.homMk (AsSmall.up.map g) (AsSmall.up.map_comp f g).symm
  let e := (nerve.edgeMk h).map (toUnderSlice (underFamily G a))
  refine ⟨e.ofEq ?_ ?_, ?_⟩
  · rw [familyInSlice_app_morphism]
    exact toUnderSlice_underFamily_app a x
  · rw [familyInSlice_app_morphism]
    exact toUnderSlice_underFamily_app a y
  · change (altSlice.forget _).app _
      ((toUnderSlice (underFamily G a)).app _ (nerve.edgeMk h).edge) = _
    refine (congrArg (fun φ : nerve (Under a) ⟶ SimplicialNerve C => φ.app (op ⦋1⦌)
      (nerve.edgeMk h).edge) (altSlice.lift_forget' _ _ _ _)).trans ?_
    exact congrArg ((ofNerve C).app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl (by
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm))

variable [∀ A A' : C, KanComplex (sHom A A')] [Quasicategory (SimplicialNerve C)]
  [Quasicategory B] {W : CategoryTheory.Over B} {T₀ : SimplicialNerve C ⟶ B} {X : C}

/-- Along an equivalence of the bases, a left fibration with a strongly initial vertex over the
image of `X` receives a fibrewise weak equivalence from the slice under `X`. -/
theorem exists_sliceComparison (hT : InfinityCat.IsEquivalence T₀) (hW : leftFibrations W.hom)
    {i : W.left _⦋0⦌} (hi : IsStronglyInitial i) (hi₀ : W.hom.app _ i = T₀.app _ (vertexOf X)) :
    ∃ (θ : altSlice (SSet.const (vertexOf X) :
          (Δ[0] : SSet.{max u v}) ⟶ SimplicialNerve C) ⟶ W.left)
      (hθ : θ ≫ W.hom = altSlice.forget _ ≫ T₀),
      θ.app _ ((familyInSlice X X).app (op ⦋0⦌) (mapVertex (𝟙 X))) = i ∧
      ∀ s : (Δ[0] : SSet.{max u v}) ⟶ SimplicialNerve C, HigherCat.IsWeakEquivalence
        (leftFibrations.onFibre (pullback.lift θ (altSlice.forget _) hθ)
          (pullback.lift_snd (f := W.hom) (g := T₀) _ _ hθ) s) := by
  have hS : leftFibrations (altSlice.forget (SSet.const (vertexOf X) :
      (Δ[0] : SSet.{max u v}) ⟶ SimplicialNerve C)) := InfinityCat.altSlice.leftFibrations_forget _
  have hE : leftFibrations (pullback.snd W.hom T₀) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (IsPullback.of_hasPullback _ _) hW
  have hb := isStronglyInitial_familyInSlice_id (C := C) X
  obtain ⟨θ, hθ, hθi⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial hW
    (altSlice.forget _ ≫ T₀) hb i
    (hi₀.trans (congrArg (T₀.app _) (forget_mapVertex (𝟙 X))).symm)
  refine ⟨θ, hθ, hθi, fun s => ?_⟩
  obtain ⟨-, -, G, -, hG⟩ := id hT
  have hfst : InfinityCat.IsEquivalence (pullback.fst W.hom T₀) :=
    ((leftFibrations.isCoCartesianFibration hW).exists_isEquivalence_lift_of_isPullback
      (IsPullback.of_hasPullback W.hom T₀) hT hG.symm).1
  let ℓ := pullback.lift θ (altSlice.forget _) hθ
  have hℓ : IsStronglyInitial (ℓ.app _ ((familyInSlice X X).app (op ⦋0⦌) (mapVertex (𝟙 X)))) :=
    hfst.isStronglyInitial_of_app ((((congrArg (fun φ => φ.app (op ⦋0⦌)
      ((familyInSlice X X).app (op ⦋0⦌) (mapVertex (𝟙 X))))
        (pullback.lift_fst θ (altSlice.forget _) hθ)).trans hθi) :
      (pullback.fst W.hom T₀).app _ (ℓ.app _ _) = i).symm ▸ hi)
  exact ((SSet.leftFibrations.isEquivalence_of_isStronglyInitial hS hE ℓ (pullback.lift_snd _ _ _)
    hb hℓ).isEquivalenceOver (leftFibrations.isCoCartesianFibration hS)
      (leftFibrations.isCoCartesianFibration hE)
      (pullback.lift_snd _ _ _)).isWeakEquivalence_onFibre s

/-- An endomorphism whose value at the initial vertex is that of `g` is precomposition with `g`
on the families of maps out of `X`. -/
theorem areNaturallyEquivalentOver_precomp (hW : leftFibrations W.hom)
    {θ : altSlice (SSet.const (vertexOf X) :
      (Δ[0] : SSet.{max u v}) ⟶ SimplicialNerve C) ⟶ W.left}
    (hθ : θ ≫ W.hom = altSlice.forget _ ≫ T₀) (M : W ⟶ W) (g : X ⟶ X)
    (hM : AreNaturallyEquivalentOver W.hom
      (SSet.const (M.left.app _ (θ.app _ ((familyInSlice X X).app (op ⦋0⦌) (mapVertex (𝟙 X))))) :
        (Δ[0] : SSet.{max u v}) ⟶ W.left)
      (SSet.const (θ.app _ ((familyInSlice X X).app (op ⦋0⦌) (mapVertex g)))))
    {T : C} {Y : SSet.{v}} (a : Y ⟶ sHom X T) :
    AreNaturallyEquivalentOver W.hom
      (SSet.uliftFunctor.{u}.map a ≫ familyInSlice X T ≫ θ ≫ M.left)
      (SSet.uliftFunctor.{u}.map (a ≫ sPrecomp g T) ≫ familyInSlice X T ≫ θ) := by
  obtain ⟨Φ, hΦ, hfam⟩ := exists_precompFamily (X := X) (Z := X) (mapVertex g)
  have hpre : ∀ T : C, lift (stdSimplex.isTerminalObj₀.from _) (𝟙 (liftedHom X T)) ≫
      familyComp (SSet.const (mapVertex g) : (Δ[0] : SSet.{max u v}) ⟶ liftedHom X X) T =
        SSet.uliftFunctor.{u}.map (sPrecomp g T) := fun T => rfl
  have hb := isStronglyInitial_familyInSlice_id (C := C) X
  have hΦid : Φ.app _ ((familyInSlice X X).app (op ⦋0⦌) (mapVertex (𝟙 X))) =
      (familyInSlice X X).app (op ⦋0⦌) (mapVertex g) := by
    refine (congrArg (fun φ : liftedHom X X ⟶ _ => φ.app (op ⦋0⦌) (mapVertex (𝟙 X)))
      (hfam X)).trans (congrArg ((familyInSlice X X).app (op ⦋0⦌)) ?_)
    rw [hpre]
    refine congrArg ULift.up ?_
    change sComp (constSimplex g (op ⦋0⦌)) (homEquiv' X X (𝟙 X)) = homEquiv' X X g
    rw [constSimplex_zero]
    exact (homEquiv'_comp g (𝟙 X)).symm.trans (congrArg (homEquiv' X X) (Category.comp_id g))
  have h : AreNaturallyEquivalentOver W.hom (θ ≫ M.left) (Φ ≫ θ) := by
    refine hW.areNaturallyEquivalentOver_of_vertex
      ((familyInSlice X X).app (op ⦋0⦌) (mapVertex (𝟙 X))) ?_ ?_ (Eq.mpr ?_ hM)
    · have := hb.leftAnodyne
      rwa [SSet.yonedaEquiv_symm_zero] at this
    · rw [Category.assoc, Category.assoc, Over.w M, hθ, reassoc_of% hΦ]
    · exact congrArg (fun v => AreNaturallyEquivalentOver W.hom _ (SSet.const (θ.app _ v))) hΦid
  have h' := CatTransfer.areNaturallyEquivalentOver_comp_left
    (SSet.uliftFunctor.{u}.map a ≫ familyInSlice X T) h
  simp only [Category.assoc] at h'
  rw [reassoc_of% ((hfam T).trans (congrArg (· ≫ familyInSlice X T) (hpre T)))] at h'
  rw [Functor.map_comp, Category.assoc]
  exact h'

end CoherentNerve

end
