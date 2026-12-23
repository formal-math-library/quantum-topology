import Canon.Bridge.Proofs.InfinityCat.SectionKan.Restrict
import Canon.Lemmas.InfinityCat.AdjunctionComposition
import Canon.Lemmas.InfinityCat.PrLLimits.InitialOver
import Canon.Lemmas.InfinityCat.SectionKan.LowExtension
import Canon.Lemmas.InfinityCat.SectionKan.LowPart
import Canon.Lemmas.InfinityCat.SectionKan.PointSections
import Canon.Lemmas.InfinityCat.SectionKan.Steps

/-!
# Sections on the wide subcategory from an object of a fibre

Let `o` and `z` be a pointed pair for a class `W` of arrows of `B` and `p` a coCartesian
fibration over the nerve of `B` whose fibre over `o` has coproducts of two objects and whose
vertices over `z` are final over the base.  If the sections on the low part extend to sections on
the pointed stage that are initial over restriction, then evaluation at `o` of the sections on
the subcategory has a left adjoint (Lurie, *Higher algebra*, Section 3.1.3).

## Main definitions and results

* `InfinityCat.SectionKan.evalSub`: evaluation at an object of the subcategory.
* `InfinityCat.SectionKan.IsPointedPair.isInitialOver_restrictBottom`,
  `InfinityCat.SectionKan.IsPointedPair.exists_isInitialOver_restrictBottom`: sections that are
  initial over restriction to the low part and free on the cospan are initial over restriction to
  time `0`, and exist.
* `InfinityCat.SectionKan.IsPointedPair.exists_iso_fibre`: the sections at time `0` are the fibre
  over `o`.
* `InfinityCat.SectionKan.IsPointedPair.exists_adjunction_evalSub`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat.SectionKan

variable {B : Type u} [Category.{0} B] {W I : MorphismProperty B} [W.IsMultiplicative]
  {X : SSet.{u}} {p : X ⟶ nerve B} {o z : B}

variable (W I p) in
/-- Evaluation at an object of the subcategory. -/
abbrev evalSub (b : Sub W) :
    (fullSections p (nerveMap (subIncl W)) (cartesianCondition p (nerveMap (subIncl W)) I) :
      SSet.{u}) ⟶ (fibre p (nerveEquiv.symm ((subIncl W).obj b)) : SSet.{u}) :=
  Subcomplex.lift ((fullSections p (nerveMap (subIncl W)) _).ι ≫
      evalVertex X (nerveEquiv.symm b : (nerve (Sub W)) _⦋0⦌))
    ((range_evalVertex_le p _ _ inf_le_left).trans (le_of_eq (congrArg (fibre p)
      (ComposableArrows.ext₀ rfl))))

theorem evalSub_ι (b : Sub W) :
    evalSub W I p b ≫ (fibre p (nerveEquiv.symm ((subIncl W).obj b))).ι =
      (fullSections p (nerveMap (subIncl W)) _).ι ≫
        evalVertex X (nerveEquiv.symm b : (nerve (Sub W)) _⦋0⦌) :=
  Subcomplex.lift_ι _ _

variable (W o) in
/-- The object at time `0` of the pointed stage, over `o` in the base. -/
abbrev bottomProj :
    Stage.Bottom (fun b : Sub W ↦ (subIncl W).obj b = o) (identities (Sub W)) ⥤ Sub W :=
  Stage.bottom _ _ ⋙ Stage.proj _ _

/-- Restriction to time `0` factors through restriction to the low part. -/
theorem restrictBottom_eq_restrictToLow :
    restrictBottom p (subIncl W) Set.univ (cartesianCondition p (nerveMap (subIncl W)) I) =
      restrictToLow W I p o z ≫
        IsPointedPair.restrictLow (p := p) (v := nerveMap (lowProj W o z)) (Q := Set.univ)
          (P := Set.univ) fun _ _ _ ↦ trivial := by
  refine (cancel_mono (fullSections p _ Set.univ).ι).1 ?_
  refine (restrict_ι _ _ _).trans (Eq.trans ?_ (((Category.assoc _ _ _).trans
    ((congrArg (restrictToLow W I p o z ≫ ·) (restrict_ι _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (fun φ ↦ φ ≫ (MonoidalClosed.pre
        (nerveMap (lowBottom W o z))).app X) (restrict_ι _ _ _)).trans
          (Category.assoc _ _ _))))).symm))
  exact congrArg ((pointedSections W I p o).ι ≫ ·) (congrArg (fun φ ↦ φ.app X)
    (MonoidalClosed.pre_map (nerveMap (lowBottom W o z)) (nerveMap (isLow W o z).ι)))

namespace IsPointedPair

/-- **A section that is initial over restriction to the low part and free on the cospan is
initial over restriction to time `0`.** -/
theorem isInitialOver_restrictBottom [InnerFibration p] (hP : IsPointedPair W o z)
    (hfin : ∀ x : X _⦋0⦌, p.app _ x = nerveEquiv.symm z → IsFinalOver p x)
    (m : (pointedSections W I p o : SSet.{u}) _⦋0⦌)
    (hm : IsInitialOver (restrictToLow W I p o z) m)
    (hfree : hP.IsFreeOnCospan p (nerveMap (lowProj W o z))
      ((homVertexEquiv _ X).symm ((restrictToLow W I p o z).app _ m).1)) :
    IsInitialOver (restrictBottom p (subIncl W) Set.univ
      (cartesianCondition p (nerveMap (subIncl W)) I)) m :=
  (congrArg (fun φ ↦ IsInitialOver φ m) restrictBottom_eq_restrictToLow).mpr
    (hm.comp (hP.isInitialOver_restrict (Q := Set.univ)
      (fun _ hb x hx ↦ hfin x (hx.trans (ComposableArrows.ext₀ hb))) (fun _ _ _ ↦ trivial) _
      hfree))

/-- **Sections at time `0` extend to sections on the pointed stage that are initial over
restriction.** -/
theorem exists_isInitialOver_restrictBottom (hP : IsPointedPair W o z)
    (hp : IsCoCartesianFibration p)
    (hfin : ∀ x : X _⦋0⦌, p.app _ x = nerveEquiv.symm z → IsFinalOver p x)
    (hzero : ∃ x : X _⦋0⦌, p.app _ x = nerveEquiv.symm z)
    (hcol : ∀ d : nerve LowEnd.{u} ⟶ (fibre p (nerveEquiv.symm o) : SSet.{u}),
      ∃ F, nerveMap (Join.inclLeft LowEnd.{u} (Fin 1)) ≫ F = d ∧
        NerveCone.IsColimitOver (Limits.terminal.from _) F)
    (hext : ∀ a, ∃ m, (restrictToLow W I p o z).app (op ⦋0⦌) m = a ∧
      IsInitialOver (restrictToLow W I p o z) m)
    (a : (fullSections p (nerveMap (bottomProj W o ⋙ subIncl W)) Set.univ : SSet.{u}) _⦋0⦌) :
    ∃ m, (restrictBottom p (subIncl W) Set.univ
        (cartesianCondition p (nerveMap (subIncl W)) I)).app (op ⦋0⦌) m = a ∧
      IsInitialOver (restrictBottom p (subIncl W) Set.univ
        (cartesianCondition p (nerveMap (subIncl W)) I)) m := by
  have := hp.1
  obtain ⟨l, hl, -, hlf⟩ := hP.exists_isInitialOver_restrict
    (v := nerveMap (lowProj W o z)) (P := Set.univ) (Q := Set.univ) hp
    (fun b hb x hx ↦ hfin x (hx.trans (ComposableArrows.ext₀ hb)))
    (hzero.imp fun x hx ↦ hx.trans (ComposableArrows.ext₀ rfl))
    (by
      rw [show ((nerveMap hP.cospan ≫ nerveMap (lowProj W o z)).app (op ⦋0⦌)
        (nerveEquiv.symm (Join.right 0))) = nerveEquiv.symm o from ComposableArrows.ext₀ rfl]
      exact hcol)
    (fun _ _ ↦ trivial) (fun _ _ _ ↦ trivial) a
  obtain ⟨m, hm, hmi⟩ := hext l
  refine ⟨m, (congrArg (fun φ ↦ φ.app (op ⦋0⦌) m) restrictBottom_eq_restrictToLow).trans
    ((congrArg _ hm).trans hl), hP.isInitialOver_restrictBottom hfin m hmi (hm.symm ▸ hlf)⟩

/-- **The sections at time `0` are the fibre over `o`,** by evaluation. -/
theorem exists_iso_fibre (hP : IsPointedPair W o z) :
    ∃ e : (fullSections p (nerveMap (bottomProj W o ⋙ subIncl W)) Set.univ : SSet.{u}) ≅
        (fibre p (nerveEquiv.symm o) : SSet.{u}),
      e.hom ≫ (fibre p (nerveEquiv.symm o)).ι =
        (fullSections p (nerveMap (bottomProj W o ⋙ subIncl W)) Set.univ).ι ≫
          evalVertex X (nerveEquiv.symm hP.bottomObj :
            (nerve (Stage.Bottom (fun b : Sub W ↦ (subIncl W).obj b = o)
              (identities (Sub W)))) _⦋0⦌) := by
  let O' : Sub W → Prop := fun b ↦ (subIncl W).obj b = o
  let b₀ : (nerve (Stage.Bottom O' (identities (Sub W)))) _⦋0⦌ := nerveEquiv.symm hP.bottomObj
  have hb₀ : 𝟙 (nerve (Stage.Bottom O' (identities (Sub W)))) = SSet.const b₀ := by
    refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun y ↦ ?_
    obtain ⟨⟨m⟩⟩ := d
    exact (hP.bottom_chain y).trans (CategoryTheory.Functor.ext (fun _ ↦ rfl)
      (fun _ _ _ ↦ Subsingleton.elim _ _) :
        ((Functor.const (Fin (m + 1))).obj hP.bottomObj : ComposableArrows _ m) =
          (SSet.const b₀ : nerve (Stage.Bottom O' (identities (Sub W))) ⟶ _).app _ y)
  have := isIso_evalSection p (nerveMap (bottomProj W o ⋙ subIncl W)) hb₀
  have key : ∀ {s : (nerve B) _⦋0⦌}
      (f : (fullSections p (nerveMap (bottomProj W o ⋙ subIncl W)) Set.univ : SSet.{u}) ≅
        (fibre p s : SSet.{u})) {s' : (nerve B) _⦋0⦌}, s = s' →
      ∃ g : (fullSections p (nerveMap (bottomProj W o ⋙ subIncl W)) Set.univ : SSet.{u}) ≅
        (fibre p s' : SSet.{u}), g.hom ≫ (fibre p s').ι = f.hom ≫ (fibre p s).ι := by
    rintro s f _ rfl
    exact ⟨f, rfl⟩
  obtain ⟨e, he⟩ := key (asIso (evalSection p (nerveMap (bottomProj W o ⋙ subIncl W)) Set.univ b₀))
    (show _ = nerveEquiv.symm o from ComposableArrows.ext₀ rfl)
  exact ⟨e, he.trans (evalSection_ι _ _ _ _)⟩

/-- **Evaluation at `o` of the sections on the subcategory has a left adjoint.** -/
theorem exists_adjunction_evalSub (hP : IsPointedPair W o z)
    (hp : IsCoCartesianFibration p)
    (hfin : ∀ x : X _⦋0⦌, p.app _ x = nerveEquiv.symm z → IsFinalOver p x)
    (hzero : ∃ x : X _⦋0⦌, p.app _ x = nerveEquiv.symm z)
    (hcol : ∀ d : nerve LowEnd.{u} ⟶ (fibre p (nerveEquiv.symm o) : SSet.{u}),
      ∃ F, nerveMap (Join.inclLeft LowEnd.{u} (Fin 1)) ≫ F = d ∧
        NerveCone.IsColimitOver (Limits.terminal.from _) F)
    (hext : ∀ a, ∃ m, (restrictToLow W I p o z).app (op ⦋0⦌) m = a ∧
      IsInitialOver (restrictToLow W I p o z) m) :
    ∃ (hA : Quasicategory (fibre p (nerveEquiv.symm o) : SSet.{u}))
      (hB : Quasicategory (fullSections p (nerveMap (subIncl W))
        (cartesianCondition p (nerveMap (subIncl W)) I) : SSet.{u}))
      (F : (⟨_, hA⟩ : QCat.{u}) ⟶ ⟨_, hB⟩),
      Nonempty (InfinityCat.Adjunction F (ObjectProperty.homMk (evalSub W I p (toSub W o)))) := by
  have := hp.1
  obtain ⟨hA, hB, F, ⟨adj⟩⟩ := exists_adjunction_restrict
    (O := fun b : Sub W ↦ (subIncl W).obj b = o) (W := identities (Sub W))
    p (subIncl W) Set.univ (cartesianCondition p (nerveMap (subIncl W)) I) (fun _ _ _ ↦ trivial)
    (hP.exists_isInitialOver_restrictBottom hp hfin hzero hcol hext)
  obtain ⟨e, he⟩ := hP.exists_iso_fibre (p := p)
  have hC : Quasicategory (fibre p (nerveEquiv.symm o) : SSet.{u}) := quasicategory_fibre _ _
  let eF : (⟨_, hC⟩ : QCat.{u}) ⟶ ⟨_, hA⟩ := ObjectProperty.homMk e.inv
  let eG : (⟨_, hA⟩ : QCat.{u}) ⟶ ⟨_, hC⟩ := ObjectProperty.homMk e.hom
  obtain ⟨adj'⟩ := Adjunction.nonempty_comp
    (Adjunction.ofIso eF eG e.inv_hom_id e.hom_inv_id) adj
  refine ⟨hC, hB, eF ≫ F, ⟨?_⟩⟩
  refine cast (congrArg (InfinityCat.Adjunction (eF ≫ F)) (ObjectProperty.hom_ext _ ?_)) adj'
  refine (cancel_mono (fibre p (nerveEquiv.symm o)).ι).1 ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) he).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ evalVertex X _)
    (restrict_ι (q := p) (P := cartesianCondition p (nerveMap (subIncl W)) I) (Q := Set.univ)
      (u := nerveMap (bottomProj W o ⋙ subIncl W)) (v := nerveMap (subIncl W))
      (nerveMap (bottomProj W o)) rfl fun _ _ _ ↦ trivial)).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (evalSub_ι (toSub W o)).symm)
  exact congrArg (_ ≫ ·) ((pre_evalVertex _ _).trans (congrArg (evalVertex X)
    (ComposableArrows.ext₀ rfl)))

end IsPointedPair

end InfinityCat.SectionKan
