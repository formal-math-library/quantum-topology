/-
Classes of families pulled back along equivalences over the targets.
-/
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.Limits.StronglyFinalOp
import Canon.Lemmas.InfinityCat.Monadicity.OppositeAdjunction
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.ArrowFinals
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.RestrictSections

/-!
# Classes of families along equivalences over the targets

If two simplicial sets over the targets are homotopy equivalent over them by invertible
homotopies, pulling families back is an equivalence between the classes of families on them that
these maps keep, so it takes final families to final families (Lurie, *Higher topos theory*,
1.2.7.3).

## Main results

* `FieldTheoryResults.DefectTriple.isEquivalence_classRestrict`.
* `FieldTheoryResults.DefectTriple.isStronglyFinal_of_classRestrict`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple

open Squares (classSections)

variable {P₀ D X S L L' : SSet.{u}} {u : P₀ ⊗ D ⟶ S} {q : X ⟶ S} {m : P₀ _⦋0⦌} {B : D ⟶ X}
  {t : L ⟶ D} {t' : L' ⟶ D} {P : (P₀ ⊗ L ⟶ X) → Prop} {P' : (P₀ ⊗ L' ⟶ X) → Prop}

/-- Families pulled back along a map over the targets that keeps the classes. -/
def classRestrict (e : L' ⟶ L) (he : e ≫ t = t')
    (hP : ∀ g, g ≫ q = P₀ ◁ t ≫ u → P g → P' (P₀ ◁ e ≫ g)) :
    (classSections u q m B t P : SSet.{u}) ⟶ (classSections u q m B t' P' : SSet.{u}) :=
  restrictSections (P₀ ◁ e) (by rw [← MonoidalCategory.whiskerLeft_comp_assoc, he]) e
    (by rw [lift_whiskerLeft, Category.id_comp, comp_lift, comp_const, Category.comp_id])
    (by rw [← Category.assoc, he]) hP

/-- Its map on a family. -/
theorem lift_classRestrict (e : L' ⟶ L) (he : e ≫ t = t')
    (hP : ∀ g, g ≫ q = P₀ ◁ t ≫ u → P g → P' (P₀ ◁ e ≫ g))
    (y : (classSections u q m B t P : SSet.{u}) _⦋0⦌) :
    lift (𝟙 _) (SSet.const ((classRestrict e he hP).app _ y)) ≫
        uncurry (classSections u q m B t' P').ι =
      P₀ ◁ e ≫ lift (𝟙 _) (SSet.const y) ≫ uncurry (classSections u q m B t P).ι :=
  lift_restrictSections _ _ _ _ _ _ y

/-- A homotopy of the identity over the targets gives one of the identity of the class. -/
theorem areNaturallyEquivalent_classRestrict [InnerFibration q] [Quasicategory S]
    (hB : B ≫ q = lift (SSet.const m) (𝟙 D) ≫ u) (f : L ⟶ L) (hf : f ≫ t = t)
    (hP : ∀ g, g ≫ q = P₀ ◁ t ≫ u → P g → P (P₀ ◁ f ≫ g))
    (H : L ⊗ Δ[1] ⟶ L) (h₀ : ι₀ ≫ H = 𝟙 L) (h₁ : ι₁ ≫ H = f) (hHt : H ≫ t = fst _ _ ≫ t)
    (hH : IsInvertibleTransformation H) :
    AreNaturallyEquivalent (𝟙 (classSections u q m B t P : SSet.{u}))
      (classRestrict f hf hP) := by
  let Y := classSections u q m B t P
  let F : (P₀ ⊗ L) ⊗ ((Y : SSet.{u}) ⊗ Δ[1]) ⟶ X :=
    lift (lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _ ≫ snd _ _) ≫ H))
      (snd _ _ ≫ fst _ _) ≫ uncurry Y.ι
  have hend : ∀ (i : Fin 2) (y : (Y : SSet.{u}) _⦋0⦌),
      lift (𝟙 _) (SSet.const ((y, stdSimplex.obj₀Equiv.symm i) :
          ((Y : SSet.{u}) ⊗ Δ[1]) _⦋0⦌)) ≫ F =
        P₀ ◁ (lift (𝟙 L) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ H) ≫
          lift (𝟙 _) (SSet.const y) ≫ uncurry Y.ι := fun i y => by
    ext d ⟨p, l⟩
    rfl
  have hF : Subcomplex.range (curry F) ≤ Y := by
    refine range_curry_le_relativeSections F ?_ ?_ fun k => ?_
    · rw [Category.assoc, uncurry_relativeSections_comp, lift_fst_assoc]
      ext d ⟨⟨p, l⟩, y, s⟩
      exact congrArg (fun a => u.app d (p, a))
        (ConcreteCategory.congr_hom (NatTrans.congr_app hHt d) ((l, s) : (L ⊗ Δ[1]).obj d) :)
    · ext d ⟨l, y, s⟩
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app
        (whiskerRight_uncurry_relativeSections (q := q) (v := P₀ ◁ t ≫ u) (P := P)
          (m := lift (SSet.const m) (𝟙 L)) (B := t ≫ B)) d)
        ((H.app d (l, s), y) : (L ⊗ (Y : SSet.{u})).obj d) :).trans ?_
      exact congrArg (B.app d)
        (ConcreteCategory.congr_hom (NatTrans.congr_app hHt d) ((l, s) : (L ⊗ Δ[1]).obj d) :)
    · obtain ⟨y, s⟩ := k
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
      rw [hend]
      obtain rfl | rfl : i = 0 ∨ i = 1 := Fin.exists_fin_two.1 ⟨i, rfl⟩
      · rw [show lift (𝟙 L) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ H = 𝟙 L from h₀,
          MonoidalCategory.whiskerLeft_id, Category.id_comp]
        exact (relativeSections_vertex y).1
      · rw [show lift (𝟙 L) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ H = f from h₁]
        exact hP _ (relativeSections_vertex y).2 (relativeSections_vertex y).1
  have hmono : Mono (lift (SSet.const m) (𝟙 L)) :=
    SplitMono.mono ⟨snd _ _, lift_snd _ _⟩
  refine ⟨Subcomplex.lift (curry F) hF, ?_, ?_, fun y => ?_⟩
  · rw [← cancel_mono Y.ι, Category.assoc, Subcomplex.lift_ι, Category.id_comp]
    refine uncurry_injective ?_
    rw [uncurry_natural_left, uncurry_curry]
    ext d ⟨⟨p, l⟩, y⟩
    exact congrArg (fun a => (uncurry Y.ι).app d ((p, a), y))
      (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ d) l :)
  · rw [← cancel_mono Y.ι, Category.assoc, Subcomplex.lift_ι]
    refine uncurry_injective ?_
    rw [uncurry_natural_left, uncurry_curry]
    refine Eq.trans ?_ ((uncurry_natural_left _ _).trans
      (whiskerLeft_restrictSections _ _ _ _ _ _)).symm
    ext d ⟨⟨p, l⟩, y⟩
    exact congrArg (fun a => (uncurry Y.ι).app d ((p, a), y))
      (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ d) l :)
  · refine isInvertibleEdge_relativeSections (m := lift (SSet.const m) (𝟙 L))
      (v := P₀ ◁ t ≫ u) ?_ _ (lift (𝟙 _) (SSet.const y) ▷ Δ[1] ≫ (α_ _ _ _).hom ≫ F) ?_
      fun k => ?_
    · rw [Category.assoc, hB, ← Category.assoc t, comp_lift, comp_const, Category.comp_id,
        lift_whiskerLeft_assoc, Category.id_comp]
    · refine (SSet.yonedaEquiv_comp (lift (SSet.const y) (𝟙 _) ≫ Subcomplex.lift (curry F) hF)
        Y.ι).symm.trans ?_
      rw [Category.assoc, Subcomplex.lift_ι, ← curry_natural_left]
      refine congrArg SSet.yonedaEquiv (congrArg curry ?_)
      ext d ⟨w, s⟩
      rfl
    · obtain ⟨p, l⟩ := k
      have := quasicategory_of_innerFibration q
      let at' : L ⟶ X := lift (SSet.const p) (𝟙 L) ≫ lift (𝟙 _) (SSet.const y) ≫ uncurry Y.ι
      refine isInvertibleEdge_of_edge_eq (f := (Edge.mk'
        (SSet.yonedaEquiv (lift (SSet.const l) (𝟙 Δ[1]) ≫ H))).map at') ?_ ((hH l).map at')
      refine (SSet.yonedaEquiv_comp _ at').symm.trans (congrArg SSet.yonedaEquiv ?_)
      ext d s
      rfl

/-- **Pulling back along an equivalence over the targets is an equivalence of the classes.** -/
theorem isEquivalence_classRestrict [InnerFibration q] [Quasicategory S]
    (hB : B ≫ q = lift (SSet.const m) (𝟙 D) ≫ u) (e : L' ⟶ L) (s : L ⟶ L') (he : e ≫ t = t')
    (hs : s ≫ t' = t) (hPe : ∀ g, g ≫ q = P₀ ◁ t ≫ u → P g → P' (P₀ ◁ e ≫ g))
    (hPs : ∀ g, g ≫ q = P₀ ◁ t' ≫ u → P' g → P (P₀ ◁ s ≫ g))
    (H : L ⊗ Δ[1] ⟶ L) (h₀ : ι₀ ≫ H = 𝟙 L) (h₁ : ι₁ ≫ H = s ≫ e) (hHt : H ≫ t = fst _ _ ≫ t)
    (hH : IsInvertibleTransformation H)
    (H' : L' ⊗ Δ[1] ⟶ L') (h₀' : ι₀ ≫ H' = 𝟙 L') (h₁' : ι₁ ≫ H' = e ≫ s)
    (hHt' : H' ≫ t' = fst _ _ ≫ t') (hH' : IsInvertibleTransformation H') :
    IsEquivalence (classRestrict (m := m) (B := B) e he hPe) := by
  have hY : Quasicategory (classSections u q m B t P : SSet.{u}) := quasicategory_relativeSections
  have hY' : Quasicategory (classSections u q m B t' P' : SSet.{u}) :=
    quasicategory_relativeSections
  have hse : (s ≫ e) ≫ t = t := by rw [Category.assoc, he, hs]
  have hes : (e ≫ s) ≫ t' = t' := by rw [Category.assoc, hs, he]
  have hQ : ∀ g, g ≫ q = P₀ ◁ t ≫ u → P g → P (P₀ ◁ (s ≫ e) ≫ g) := fun g hg h => by
    rw [MonoidalCategory.whiskerLeft_comp_assoc]
    refine hPs _ ?_ (hPe g hg h)
    rw [Category.assoc, hg, ← MonoidalCategory.whiskerLeft_comp_assoc, he]
  have hQ' : ∀ g, g ≫ q = P₀ ◁ t' ≫ u → P' g → P' (P₀ ◁ (e ≫ s) ≫ g) := fun g hg h => by
    rw [MonoidalCategory.whiskerLeft_comp_assoc]
    refine hPe _ ?_ (hPs g hg h)
    rw [Category.assoc, hg, ← MonoidalCategory.whiskerLeft_comp_assoc, hs]
  refine ⟨hY, hY', classRestrict s hs hPs, ?_, ?_⟩
  · convert areNaturallyEquivalent_classRestrict hB _ hse hQ H h₀ h₁ hHt hH using 1
    rw [← cancel_mono (classSections u q m B t P).ι, Category.assoc]
    refine uncurry_injective ?_
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_natural_left]
    refine (congrArg (_ ◁ classRestrict e he hPe ≫ ·)
      (whiskerLeft_restrictSections _ _ _ _ _ _)).trans ?_
    refine (whisker_exchange_assoc _ _ _).trans ((congrArg ((P₀ ◁ s) ▷ _ ≫ ·)
      (whiskerLeft_restrictSections _ _ _ _ _ _)).trans ?_)
    refine Eq.trans ?_ (whiskerLeft_restrictSections _ _ _ _ _ _).symm
    rw [← comp_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp]
  · convert (areNaturallyEquivalent_classRestrict hB _ hes hQ' H' h₀' h₁' hHt' hH').symm using 1
    rw [← cancel_mono (classSections u q m B t' P').ι, Category.assoc]
    refine uncurry_injective ?_
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_natural_left]
    refine (congrArg (_ ◁ classRestrict s hs hPs ≫ ·)
      (whiskerLeft_restrictSections _ _ _ _ _ _)).trans ?_
    refine (whisker_exchange_assoc _ _ _).trans ((congrArg ((P₀ ◁ e) ▷ _ ≫ ·)
      (whiskerLeft_restrictSections _ _ _ _ _ _)).trans ?_)
    refine Eq.trans ?_ (whiskerLeft_restrictSections _ _ _ _ _ _).symm
    rw [← comp_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp]

/-- **An equivalence of the classes keeps final families.** -/
theorem isStronglyFinal_of_classRestrict {e : L' ⟶ L} {he : e ≫ t = t'}
    {hP : ∀ g, g ≫ q = P₀ ◁ t ≫ u → P g → P' (P₀ ◁ e ≫ g)}
    (hE : IsEquivalence (classRestrict (m := m) (B := B) e he hP))
    {z : (classSections u q m B t P : SSet.{u}) _⦋0⦌} (hz : IsStronglyFinal z)
    {w : (classSections u q m B t' P' : SSet.{u}) _⦋0⦌}
    (hw : lift (𝟙 _) (SSet.const w) ≫ uncurry (Subcomplex.ι _) =
      P₀ ◁ e ≫ lift (𝟙 _) (SSet.const z) ≫ uncurry (Subcomplex.ι _)) : IsStronglyFinal w := by
  obtain rfl : w = (classRestrict e he hP).app _ z :=
    relativeSections_ext (hw.trans (lift_classRestrict e he hP z).symm)
  exact (isStronglyFinal_iff_isStronglyInitial_op _).2
    (hE.op.isStronglyInitial_app ((isStronglyFinal_iff_isStronglyInitial_op _).1 hz))

end FieldTheoryResults.DefectTriple

end
