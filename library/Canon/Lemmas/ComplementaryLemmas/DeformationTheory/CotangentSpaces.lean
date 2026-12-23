import Canon.AlgebraicGeometry.Prestack.DeformationTheory
import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.ZeroVertex
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.Filtered.LeftKan
import Canon.Lemmas.InfinityCat.Filtered.LeftLifting
import Canon.Lemmas.InfinityCat.StronglyInitialContraction
import Canon.Lemmas.InfinityCat.UniversalMapRestriction

/-!
# Connective cotangent spaces

The deformations of a point of a prestack form a left fibration over the connective modules, and
the prestack has connective cotangent spaces exactly if this left fibration has an initial object
at every point.  Cotangent spaces are pro-cotangent spaces.

## Main results

* `ComplementaryLemmas.DeformationTheory.leftFibrations_module`: the left fibration of deformations.
* `ComplementaryLemmas.DeformationTheory.hasCotangentSpaces_zero_iff`: connective cotangent spaces.
* `ComplementaryLemmas.DeformationTheory.HasCotangentSpaces.hasProCotangentSpaces`.
-/

universe u

open CategoryTheory Limits Opposite SSet Simplicial MonoidalCategory CartesianMonoidalCategory
open InfinityCat DerivedGeometry

noncomputable section

namespace ComplementaryLemmas.DeformationTheory

section

variable {k : Type u} [CommRing k] (Y : Prestack k) (y : Y.points _⦋0⦌)

/-- **The deformations of a point form a left fibration** over the connective modules. -/
theorem leftFibrations_module : leftFibrations (deformationsAt.module Y y) := by
  intro A B j hj
  refine ⟨fun {f g} sq => ?_⟩
  let o : (Δ[1] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  let i : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1] := SSet.const o
  have : Mono i := stdSimplex.isTerminalObj₀.mono_from _
  let e := (InfinityCat.fibre (deformations.point Y) y).ι
  let g' : B ⟶ animatedModules k := g ≫ (InfinityCat.fibre _ _).ι
  let F := f ≫ e ≫ pullback.fst _ _
  let H := g' ≫ augmentation k
  have hi : ∀ {Z X : SSet.{u + 1}} (G : Z ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X),
      i ▷ Z ≫ MonoidalClosed.uncurry G = snd _ _ ≫ G ≫ SSet.evalAt X o := by
    intro Z X G
    have h : i ▷ Z = lift (SSet.const o) (snd _ _) := by
      ext1 <;> simp [i, SSet.comp_const]
    rw [h, MonoidalClosed.uncurry_eq, lift_whiskerLeft_assoc, SSet.evalAt]
    simp only [← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id]
  have hsq : f ≫ e ≫ pullback.snd _ _ = j ≫ g' := by
    have h := congrArg (· ≫ (InfinityCat.fibre _ _).ι) sq.w
    simpa [deformationsAt.module, e, g'] using h
  have hF : F ≫ SSet.evalAt _ o = SSet.const y := by
    have h := congrArg (f ≫ ·) (InfinityCat.fibre_ι_comp (deformations.point Y) y)
    rw [SSet.comp_const] at h
    simpa only [F, e, deformations.point, Category.assoc] using h
  have hFH : F ≫ (ihom _).map Y.proj = j ≫ H := by
    simp only [F, H, Category.assoc, pullback.condition]
    rw [← Category.assoc e, ← Category.assoc f, hsq, Category.assoc]
  have hH : H ≫ SSet.evalAt _ o = SSet.const (Y.proj.app _ y) := by
    have h := congrArg (g ≫ ·) (InfinityCat.fibre_ι_comp (animatedModules.toAlgebra k)
      (Y.proj.app _ y))
    rw [Category.assoc, augmentation_target, Category.assoc]
    simpa [SSet.comp_const] using h
  obtain ⟨L, hL, hu, hv⟩ := Y.property.exists_lift_pushoutProduct i j
    (leftAnodyne_pushoutObjObjι _ (leftHornInclusions_le_leftAnodyne _ hj))
    (MonoidalClosed.uncurry H) (SSet.const y) (MonoidalClosed.uncurry F)
    (by rw [hi, hH, SSet.comp_const, SSet.const_comp])
    (by rw [← MonoidalClosed.uncurry_natural_right, hFH, MonoidalClosed.uncurry_natural_left])
    (by rw [hi, hF, SSet.comp_const, SSet.comp_const])
  let l := MonoidalClosed.curry L
  have hlast : l ≫ SSet.evalAt _ o = SSet.const y := by
    have h := congrArg (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 B) ≫ ·)
      ((hi l).symm.trans ((congrArg (i ▷ B ≫ ·) (MonoidalClosed.uncurry_curry L)).trans hu))
    simpa [SSet.comp_const] using h
  let m : B ⟶ deformations Y := pullback.lift l g' (by
    rw [← MonoidalClosed.curry_natural_right, hL, MonoidalClosed.curry_uncurry])
  have hm : m ≫ deformations.point Y = SSet.const y := by
    rw [deformations.point, pullback.lift_fst_assoc, hlast]
  refine ⟨⟨Subcomplex.lift m (InfinityCat.range_le_fibre _ _ _ hm),
    (cancel_mono e).1 (pullback.hom_ext ?_ ?_), ?_⟩⟩
  · simp only [e, Category.assoc, Subcomplex.lift_ι_assoc, m, pullback.lift_fst]
    rw [← MonoidalClosed.curry_natural_left, hv, MonoidalClosed.curry_uncurry]
  · simp only [e, Category.assoc, Subcomplex.lift_ι_assoc, m, pullback.lift_snd]
    exact hsq.symm
  · rw [← cancel_mono (InfinityCat.fibre _ _).ι]
    simp only [deformationsAt.module, Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc]
    exact pullback.lift_snd _ _ _

end

section

variable {C : SSet.{u + 1}} {W : Over C}

/-- A corepresentable functor is pro-corepresentable, by a constant pro-object. -/
theorem IsCorepresentable.isProCorepresentable (hW : leftFibrations W.hom)
    (h : IsCorepresentable W) : IsProCorepresentable W := by
  obtain ⟨v, hv⟩ := h
  let J := Discrete PUnit.{u + 1}
  let o : (nerve (AsSmall.{u + 1} J)) _⦋0⦌ := ComposableArrows.mk₀ (AsSmall.up.obj ⟨PUnit.unit⟩)
  let i : nerve (AsSmall.{u + 1} J) ⟶ W.left := SSet.const v
  have : IsIso (SSet.const o : (Δ[0] : SSet.{u + 1}) ⟶ nerve (AsSmall.{u + 1} J)) :=
    ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _, by
      ext n x
      exact CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => ULift.ext _ _
        (Subsingleton.elim (α := (⟨PUnit.unit⟩ : J) ⟶ ⟨PUnit.unit⟩) _ _)⟩
  refine ⟨J, inferInstance, inferInstance, i ≫ W.hom, Over.homMk i rfl, hW, trivial,
    fun W' hW' _ => isLocalAlong_of_leftAnodyne _ ?_ hW'⟩
  rw [← leftAnodyne.cancel_left_of_respectsIso (SSet.const o : (Δ[0] : SSet.{u + 1}) ⟶ _)]
  have h := IsStronglyInitial.leftAnodyne hv
  rwa [yonedaEquiv_symm_zero] at h

/-- A functor `M ↦ V(M[0])` is `V`. -/
theorem isDesuspension_isCorepresentable_zero_iff [Quasicategory C] (hW : leftFibrations W.hom) :
    IsDesuspension IsCorepresentable 0 W ↔ IsCorepresentable W := by
  have := hW.innerFibration
  have : Quasicategory W.left := quasicategory_of_innerFibration W.hom
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨S, rfl, V, hV, ⟨v, hv⟩, e, he⟩
    have : InnerFibration (pullback.snd V.hom (𝟙 C)) := leftFibrations.innerFibration
      (MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ _ hV)
    have : Quasicategory (pullback V.hom (𝟙 C)) :=
      quasicategory_of_innerFibration (pullback.snd _ _)
    obtain ⟨-, -, g, h₁, h₂⟩ := he.isEquivalence
    have hg : IsEquivalence g := ⟨inferInstance, inferInstance, e, h₂.symm, h₁.symm⟩
    have hi : IsStronglyInitial ((inv (pullback.fst V.hom (𝟙 C))).app _ v) :=
      (isStronglyInitial_app_iff_of_isIso _ _).2 hv
    exact ⟨_, hg.isStronglyInitial_app hi⟩
  · have : InnerFibration (pullback.snd W.hom (𝟙 C)) := leftFibrations.innerFibration
      (MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ _ hW)
    refine ⟨𝟙 _, rfl, W, hW, h, pullback.lift (𝟙 _) W.hom (by simp), pullback.lift_snd _ _ _,
      pullback.fst _ _, by simp [pullback.condition], ?_, ?_⟩
    · rw [pullback.lift_fst]
      exact CatTransfer.areNaturallyEquivalentOver_rfl _
    · rw [show pullback.fst W.hom (𝟙 C) ≫ pullback.lift (𝟙 _) W.hom (by simp) = 𝟙 _ from
        pullback.hom_ext (by rw [Category.assoc, pullback.lift_fst, Category.comp_id,
          Category.id_comp]) (by rw [Category.assoc, pullback.lift_snd, pullback.condition,
          Category.comp_id, Category.id_comp])]
      exact CatTransfer.areNaturallyEquivalentOver_rfl _

end

variable {k : Type u} [CommRing k] {Y : Prestack k} {n : ℕ}

/-- **Connective cotangent spaces**: the deformations of each point have an initial object. -/
theorem hasCotangentSpaces_zero_iff : HasCotangentSpaces Y 0 ↔
    ∀ y : Y.points _⦋0⦌, ∃ v : (deformationsAt Y y) _⦋0⦌, IsStronglyInitial v :=
  forall_congr' fun y =>
    have := Cotangent.quasicategory_modulesOver (Y.proj.app _ y)
    isDesuspension_isCorepresentable_zero_iff (leftFibrations_module Y y)

/-- Cotangent spaces are pro-cotangent spaces. -/
theorem HasCotangentSpaces.hasProCotangentSpaces (h : HasCotangentSpaces Y n) :
    HasProCotangentSpaces Y n := fun y =>
  let ⟨S, hS, V, hV, hP, e⟩ := h y
  ⟨S, hS, V, hV, hP.isProCorepresentable hV, e⟩

/-- A corepresentable deformation theory is a deformation theory. -/
theorem HasCorepresentableDeformationTheory.hasDeformationTheory
    (h : HasCorepresentableDeformationTheory Y n) : HasDeformationTheory Y n :=
  ⟨h.1, ⟨h.2.1.1.hasProCotangentSpaces, h.2.1.2⟩, h.2.2⟩

end ComplementaryLemmas.DeformationTheory

end
