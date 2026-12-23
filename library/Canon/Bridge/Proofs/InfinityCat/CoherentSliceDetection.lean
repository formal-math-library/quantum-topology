/-
Natural equivalence of families in a slice of a coherent nerve detects their classes.
-/
import Canon.Bridge.Proofs.InfinityCat.CoherentSliceFamilies
import Canon.InfinityCat.EquivalentOver
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ClassesProduct
import Canon.Lemmas.InfinityCat.LeftStraighten.FibrewiseInitial
import Canon.Lemmas.InfinityCat.UniversalMapFactor
import Canon.Lemmas.SSet.ComponentSubcomplex
import Canon.Lemmas.SSet.UliftUniverse

/-!
# Families in a slice of a coherent nerve have the classes of their maps

Let a left fibration pulled back to a coherent nerve receive a fibrewise weak equivalence from the
slice under `X`. Two families of maps from `X` to `T` whose images in the fibration are naturally
equivalent over the base then have the same class.

## Main results

* `SSet.Ulift.classOf_eq_of_classOf_map`: lifting to a larger universe is injective on classes.
* `CoherentNerve.classOf_eq_of_areNaturallyEquivalentOver`
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  SimplicialCategory
open DerivedGeometry (classOf classMap classMap_classOf bijective_classMap exists_mapEdge
  δ_one_mapEdge δ_zero_mapEdge mapEdge classOf_eq_of_homotopy)

noncomputable section

/-- Lifting to a larger universe is injective on classes of maps. -/
theorem SSet.Ulift.classOf_eq_of_classOf_map {X Y : SSet.{v}} {f g : X ⟶ Y}
    (h : classOf _ (SSet.uliftFunctor.{u}.map f) = classOf _ (SSet.uliftFunctor.{u}.map g)) :
    classOf X f = classOf X g := by
  let X' := SSet.uliftFunctor.{u}.obj X
  let Y' := SSet.uliftFunctor.{u}.obj Y
  let down (w : (sHom X' Y') _⦋0⦌) : π₀ (sHom X Y) :=
    classOf X (SSet.Ulift.fullyFaithful.preimage ((homEquiv' X' Y').symm w))
  have hdown : ∀ φ : X ⟶ Y, down (homEquiv' X' Y' (SSet.uliftFunctor.{u}.map φ)) = classOf X φ :=
    fun φ => congrArg (classOf X) (SSet.Ulift.fullyFaithful.map_injective
      (((SSet.Ulift.fullyFaithful).map_preimage _).trans ((homEquiv' X' Y').symm_apply_apply _)))
  suffices key : ∀ v w, Relation.EqvGen SSet.π₀Rel v w → down v = down w by
    rw [← hdown f, ← hdown g]
    exact key _ _ ((SSet.π₀.mk_eq_mk_iff _ _).1 h)
  intro a b hab
  induction hab with
  | rel a b hab =>
    obtain ⟨E⟩ := hab
    obtain ⟨H, hH⟩ := exists_mapEdge E.edge
    have h₀ : SSet.ι₀ ≫ H = (homEquiv' X' Y').symm a :=
      (homEquiv' X' Y').eq_symm_apply.2
        ((δ_one_mapEdge H).symm.trans ((congrArg _ hH).trans E.src_eq))
    have h₁ : SSet.ι₁ ≫ H = (homEquiv' X' Y').symm b :=
      (homEquiv' X' Y').eq_symm_apply.2
        ((δ_zero_mapEdge H).symm.trans ((congrArg _ hH).trans E.tgt_eq))
    let c : SSet.uliftFunctor.{u}.obj (X ⊗ Δ[1]) ≅ X' ⊗ Δ[1] :=
      SSet.Ulift.tensorIso X Δ[1] ≪≫ whiskerLeftIso X' (SSet.Ulift.simplexIso.{u} ⦋1⦌)
    let H' : X ⊗ Δ[1] ⟶ Y := SSet.Ulift.fullyFaithful.preimage (c.hom ≫ H)
    have hH' : SSet.uliftFunctor.{u}.map H' = c.hom ≫ H :=
      SSet.Ulift.fullyFaithful.map_preimage _
    have e₀ : SSet.uliftFunctor.{u}.map (SSet.ι₀ : X ⟶ X ⊗ Δ[1]) ≫ c.hom = SSet.ι₀ := by
      ext d x
      · rfl
      · exact SSet.stdSimplex.ext _ _ fun _ => rfl
    have e₁ : SSet.uliftFunctor.{u}.map (SSet.ι₁ : X ⟶ X ⊗ Δ[1]) ≫ c.hom = SSet.ι₁ := by
      ext d x
      · rfl
      · exact SSet.stdSimplex.ext _ _ fun _ => rfl
    refine classOf_eq_of_homotopy X ({ h := H', h₀ := ?_, h₁ := ?_, rel := ?_ } :
      SSet.Homotopy (SSet.Ulift.fullyFaithful.preimage ((homEquiv' X' Y').symm a))
        (SSet.Ulift.fullyFaithful.preimage ((homEquiv' X' Y').symm b)))
    · refine SSet.Ulift.fullyFaithful.map_injective ?_
      rw [Functor.map_comp, hH', reassoc_of% e₀, h₀]
      exact (SSet.Ulift.fullyFaithful.map_preimage _).symm
    · refine SSet.Ulift.fullyFaithful.map_injective ?_
      rw [Functor.map_comp, hH', reassoc_of% e₁, h₁]
      exact (SSet.Ulift.fullyFaithful.map_preimage _).symm
    · ext ⟨⟨m⟩⟩ ⟨⟨x, hx⟩, _⟩
      exact hx.elim
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'

namespace CoherentNerve

open SSet InfinityCat InfinityCat.KanExtensions Limits

open HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- The fibres of a left fibration are Kan complexes. -/
theorem kanComplex_pullback_point {E S : SSet.{u}} {p : E ⟶ S} (hp : leftFibrations p)
    (s : (Δ[0] : SSet.{u}) ⟶ S) : KanComplex (pullback p s) := by
  have hBs : leftFibrations (pullback.snd p s) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) (IsPullback.of_hasPullback _ _) hp
  have : KanComplex (Δ[0] : SSet.{u}) :=
    (isFibrant_iff_of_isTerminal (𝟙 _) stdSimplex.isTerminalObj₀).2 inferInstance
  have := hBs.fibration_of_kanComplex
  exact (isFibrant_iff_of_isTerminal (pullback.snd p s) stdSimplex.isTerminalObj₀).2 inferInstance

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] [∀ A B : C, KanComplex (sHom A B)]
  [Quasicategory (SimplicialNerve C)] {B : SSet.{max u v}} {X T : C} {Y : SSet.{v}}

/-- Families of maps whose images under a fibrewise weak equivalence out of the slice are
naturally equivalent over the base have the same class. -/
theorem classOf_eq_of_areNaturallyEquivalentOver {g : SimplicialNerve C ⟶ B}
    {W : CategoryTheory.Over B}
    (hW : leftFibrations W.hom)
    {θ : altSlice (SSet.const (vertexOf X) :
      (Δ[0] : SSet.{max u v}) ⟶ SimplicialNerve C) ⟶ W.left}
    (hθ : θ ≫ W.hom = altSlice.forget _ ≫ g)
    (hwe : ∀ s : (Δ[0] : SSet.{max u v}) ⟶ SimplicialNerve C, HigherCat.IsWeakEquivalence
      (leftFibrations.onFibre (pullback.lift θ (altSlice.forget _) hθ)
        (pullback.lift_snd (f := W.hom) (g := g) _ _ hθ) s))
    {a b : Y ⟶ sHom X T}
    (e : AreNaturallyEquivalentOver W.hom
      (SSet.uliftFunctor.{u}.map a ≫ familyInSlice X T ≫ θ)
      (SSet.uliftFunctor.{u}.map b ≫ familyInSlice X T ≫ θ)) :
    classOf Y a = classOf Y b := by
  have hS : leftFibrations (altSlice.forget (SSet.const (vertexOf X) :
      (Δ[0] : SSet.{max u v}) ⟶ SimplicialNerve C)) := InfinityCat.altSlice.leftFibrations_forget _
  have hB : leftFibrations (pullback.snd W.hom g) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (IsPullback.of_hasPullback _ _) hW
  let pt : ∀ {Z : SSet.{max u v}}, Z ⟶ Δ[0] := fun {Z} => stdSimplex.isTerminalObj₀.from Z
  let s : (Δ[0] : SSet.{max u v}) ⟶ SimplicialNerve C := SSet.const (vertexOf T)
  let Φ := leftFibrations.onFibre (pullback.lift θ (altSlice.forget _) hθ)
    (pullback.lift_snd (f := W.hom) (g := g) _ _ hθ) s
  obtain ⟨-, H, h₀, h₁, hH, -⟩ := e
  have hfam : familyInSlice X T ≫ θ ≫ W.hom = SSet.const (g.app _ (vertexOf T)) := by
    rw [hθ, reassoc_of% familyInSlice_forget X T, const_comp]
  have hlift : H ≫ W.hom = (pt ≫ s) ≫ g := by
    rw [hH]
    simp only [Category.assoc, hfam, comp_const, s, const_comp]
  let H' : SSet.uliftFunctor.{u}.obj Y ⊗ Δ[1] ⟶ pullback (pullback.snd W.hom g) s :=
    pullback.lift (pullback.lift H (pt ≫ s) hlift) pt (pullback.lift_snd _ _ _)
  have hend : ∀ (ι : SSet.uliftFunctor.{u}.obj Y ⟶ SSet.uliftFunctor.{u}.obj Y ⊗ Δ[1])
      (f : Y ⟶ sHom X T),
      ι ≫ H = SSet.uliftFunctor.{u}.map f ≫ familyInSlice X T ≫ θ →
      ι ≫ H' = SSet.uliftFunctor.{u}.map f ≫ familyInFibre X T ≫ Φ := fun ι f hf => by
    refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    have hfst : familyInFibre X T ≫ pullback.fst _ _ = familyInSlice X T := pullback.lift_fst _ _ _
    simp only [H', Φ, Category.assoc, pullback.lift_fst]
    refine pullback.hom_ext ?_ ?_
    · simp only [Category.assoc, pullback.lift_fst, hf]
      exact congrArg (_ ≫ ·) ((congrArg (· ≫ θ) hfst.symm).trans (Category.assoc _ _ _))
    · simp only [Category.assoc, pullback.lift_snd, s, comp_const]
      refine Eq.symm ?_
      refine (congrArg (_ ≫ ·) (((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ altSlice.forget _) hfst)).trans (familyInSlice_forget X T))).trans ?_
      exact comp_const _ _
  have hcls : classOf _ (SSet.uliftFunctor.{u}.map a ≫ familyInFibre X T ≫ Φ) =
      classOf _ (SSet.uliftFunctor.{u}.map b ≫ familyInFibre X T ≫ Φ) :=
    classOf_eq_of_homotopy _ ({
        h := H'
        h₀ := hend ι₀ a h₀
        h₁ := hend ι₁ b h₁
        rel := NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => x.1.2.elim) } :
          SSet.Homotopy
          (SSet.uliftFunctor.{u}.map a ≫ familyInFibre X T ≫ Φ)
          (SSet.uliftFunctor.{u}.map b ≫ familyInFibre X T ≫ Φ))
  rw [← Category.assoc, ← Category.assoc, ← classMap_classOf, ← classMap_classOf,
    ← classMap_classOf, ← classMap_classOf] at hcls
  have := kanComplex_pullback_point hS s
  have := kanComplex_pullback_point hB s
  have : KanComplex (liftedHom X T) := inferInstance
  refine SSet.Ulift.classOf_eq_of_classOf_map
    ((bijective_classMap _ (isHomotopyEquivalence_of_isWeakEquivalence
      (isWeakEquivalence_familyInFibre X T))).1 ?_)
  exact (bijective_classMap _ (isHomotopyEquivalence_of_isWeakEquivalence (hwe _))).1 hcls

end CoherentNerve

end
