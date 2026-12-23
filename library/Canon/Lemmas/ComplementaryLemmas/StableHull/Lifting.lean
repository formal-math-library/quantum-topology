import Canon.Lemmas.ComplementaryLemmas.StableHull.Cells
import Canon.Lemmas.InfinityCat.PrRLimits.IsofibrationOp
import Canon.Lemmas.InfinityCat.Stable.Additive.ZeroObject
import Canon.Lemmas.InfinityCat.Stable.PushoutOver
import Canon.Lemmas.InfinityCat.Stable.RelativeExtension
import Canon.Lemmas.InfinityCat.Stable.SquareRecorner
import Canon.Lemmas.InfinityCat.Stable.StablePushouts

/-!
# Isofibrations of stable ∞-categories lift the cells

We mark all zero objects and pushout squares of a stable ∞-category. An isofibration between two
of them that keeps the marks has the right lifting property against the cells, and so does its
opposite.

## Main results

* `ComplementaryLemmas.StableHull.lifts`
-/

universe u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory SSet InfinityCat

namespace ComplementaryLemmas.StableHull

/-- The figures that the marks stand for: pushout squares and zero objects. -/
def IsExactFigure {X : SSet.{u}} : (figures shape).obj X → Prop
  | ⟨false, s⟩ => IsInitialExtension squareSpan.ι s
  | ⟨true, v⟩ => IsZeroVertex X (SSet.yonedaEquiv v)

open Simplicial

/-- A stable ∞-category in which exactly the zero objects and the pushout squares are
marked. -/
structure IsSaturated (X : Marked shape.{u}) : Prop where
  isStable : IsStableCategory X.right
  injective : Function.Injective X.hom
  mem_range_iff (x : (figures shape).obj X.right) : x ∈ Set.range X.hom ↔ IsExactFigure x

/-- Pushout squares and zero objects of a stable ∞-category are the same as those of the opposite.
-/
theorem isExactFigure_reverse {X : SSet.{u}} (hX : IsStableCategory X) (x : (figures shape).obj X) :
    IsExactFigure (reverse x) ↔ IsExactFigure x := by
  have := hX.quasicategory
  have : Quasicategory X.op := SSet.JoyalHorn.quasicategory_op
  obtain ⟨_ | _, s⟩ := x
  · exact (isPushoutSquare_iff_isInitialExtension (opSquare s)).symm.trans
      ((isPullbackSquare_iff_opSquare s).symm.trans
        ((isPullbackSquare_iff_isPushoutSquare_of_stable hX s).trans
          (isPushoutSquare_iff_isInitialExtension s)))
  · exact (iff_of_eq (congrArg (IsZeroVertex X.op) (yonedaEquiv_reverseVertex s))).trans
      (isZeroVertex_op_iff _)

theorem reverse_injective {X : SSet.{u}} :
    Function.Injective (reverse : (figures shape).obj X → (figures shape).obj X.op) :=
  Function.LeftInverse.injective (g := fun x =>
    (figures shape).map (opFunctorCompOpFunctorIso.hom.app X) (reverse x)) map_reverse_reverse

theorem reverse_surjective {X : SSet.{u}} :
    Function.Surjective (reverse : (figures shape).obj X → (figures shape).obj X.op) := fun x =>
  ⟨(figures shape).map (opFunctorCompOpFunctorIso.hom.app X) (reverse x),
    (reverse_map _ _).trans (map_reverse_reverse (X := X.op) x)⟩

/-- The opposite of a saturated marked simplicial set is saturated. -/
theorem IsSaturated.flip {X : Marked shape.{u}} (hX : IsSaturated X) :
    IsSaturated (flip.obj X) where
  isStable := isStableCategory_op hX.isStable
  injective := reverse_injective.comp hX.injective
  mem_range_iff x := by
    obtain ⟨x, rfl⟩ := reverse_surjective x
    exact Iff.trans ⟨fun ⟨t, ht⟩ => ⟨t, reverse_injective ht⟩,
      fun ⟨t, ht⟩ => ⟨t, congrArg reverse ht⟩⟩
        ((hX.mem_range_iff x).trans (isExactFigure_reverse hX.isStable x).symm)

/-- Lifting against the addition of simplices. -/
theorem hasLiftingProperty_extend {A X Y : Marked shape.{u}} {Z : SSet.{u}} (j : A.right ⟶ Z)
    (p : X ⟶ Y) (H : ∀ (u : A ⟶ X) (v : Z ⟶ Y.right), u.right ≫ p.right = j ≫ v →
      ∃ l : Z ⟶ X.right, j ≫ l = u.right ∧ l ≫ p.right = v) :
    HasLiftingProperty (extend A j) p where
  sq_hasLift {u v} sq := by
    obtain ⟨l, hl, hlp⟩ := H u v.right (congrArg CommaMorphism.right sq.w)
    refine ⟨⟨{ l := { left := u.left, right := l, w := ?_ }
               fac_left := CommaMorphism.ext (Category.id_comp _) hl
               fac_right := CommaMorphism.ext ((congrArg CommaMorphism.left sq.w).trans
                (Category.id_comp _)) hlp }⟩⟩
    refine u.w.trans ?_
    rw [← hl, Functor.map_comp]
    exact (Category.assoc _ _ _).symm

/-- Lifting against the addition of a marked figure. -/
theorem hasLiftingProperty_bareHom {A Z : SSet.{u}} {X Y : Marked shape.{u}}
    (hY : Function.Injective Y.hom) (j : A ⟶ Z) (z : (figures shape).obj Z) (p : X ⟶ Y)
    (H : ∀ (u : A ⟶ X.right) (v : Z ⟶ Y.right), (figures shape).map v z ∈ Set.range Y.hom →
      u ≫ p.right = j ≫ v → ∃ l : Z ⟶ X.right, j ≫ l = u ∧ l ≫ p.right = v ∧
        (figures shape).map l z ∈ Set.range X.hom) :
    HasLiftingProperty (bareHom (Y := single z) j) p where
  sq_hasLift {u v} sq := by
    obtain ⟨l, hl, hlp, t, ht⟩ := H u.right v.right
      ⟨v.left PUnit.unit, hom_left_apply v PUnit.unit⟩ (congrArg CommaMorphism.right sq.w)
    refine ⟨⟨{ l := singleHom l t ht
               fac_left := CommaMorphism.ext (by ext t; exact t.elim) hl
               fac_right := CommaMorphism.ext ?_ hlp }⟩⟩
    ext
    refine hY ((hom_left_apply p t).trans ((congrArg ((figures shape).map p.right) ht).trans ?_))
    exact ((ConcreteCategory.congr_hom ((figures shape).map_comp l p.right) z).symm.trans
      (congrArg (fun f => (figures shape).map f z) hlp)).trans (hom_left_apply v PUnit.unit).symm

/-- A map of saturated marked simplicial sets keeps zero objects and pushout squares. -/
theorem IsSaturated.isExactFigure_map {X Y : Marked shape.{u}} (hX : IsSaturated X)
    (hY : IsSaturated Y) (p : X ⟶ Y) {x : (figures shape).obj X.right} (hx : IsExactFigure x) :
    IsExactFigure ((figures shape).map p.right x) := by
  obtain ⟨t, rfl⟩ := (hX.mem_range_iff x).2 hx
  exact (hY.mem_range_iff _).1 ⟨p.left t, hom_left_apply p t⟩

/-- A map of saturated marked simplicial sets keeps zero objects. -/
theorem IsSaturated.isZeroVertex_app {X Y : Marked shape.{u}} (hX : IsSaturated X)
    (hY : IsSaturated Y) (p : X ⟶ Y) {o : X.right _⦋0⦌} (ho : IsZeroVertex X.right o) :
    IsZeroVertex Y.right (p.right.app _ o) := by
  obtain ⟨o, rfl⟩ := SSet.yonedaEquiv.surjective o
  exact (congrArg (IsZeroVertex Y.right) (SSet.yonedaEquiv_comp o p.right)).mp
    (hX.isExactFigure_map hY p (x := ⟨true, o⟩) ho)

/-- A strongly initial vertex is initial over the point. -/
theorem isInitialOver_point {X : SSet.{u}} {x : X _⦋0⦌} (hx : IsStronglyInitial x) (f : X ⟶ Δ[0]) :
    IsInitialOver f x := fun n σ τ _ hσ => by
  obtain ⟨l, hl⟩ := hx n σ hσ
  exact ⟨l, hl, stdSimplex.isTerminalObj₀.hom_ext _ _⟩

/-- **Isofibrations of stable ∞-categories lift the cells.** -/
theorem hasLiftingProperty_arrow {X Y : Marked shape.{u}} (hX : IsSaturated X) (hY : IsSaturated Y)
    (p : X ⟶ Y) (hp : InfinityCat.IsIsofibration p.right) (k : Cell) :
    HasLiftingProperty (Cell.arrow.{u} k).hom p := by
  obtain ⟨qX, qY, hi, hlift⟩ := hp
  rcases k with ⟨n, i, h₀, hn⟩ | _ | n | _ | n
  · refine hasLiftingProperty_extend _ _ fun u v h => ?_
    have sq : CommSq u.right (Λ[n + 2, i] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι p.right v := ⟨h⟩
    have := hi.mem _ (horn_ι_mem_innerHornInclusions h₀ hn)
    obtain ⟨⟨l, hl, hlp⟩⟩ := (this.sq_hasLift sq).exists_lift
    exact ⟨l, hl, hlp⟩
  · refine hasLiftingProperty_bareHom hY.injective _ _ _ fun u v hv _ => ?_
    have hw : IsZeroVertex Y.right (SSet.yonedaEquiv v) := (hY.mem_range_iff _).1 hv
    obtain ⟨o, ho⟩ := hX.isStable.exists_zero
    have ho' := hX.isZeroVertex_app hY p ho
    let i := (isZero_hoObj ho').iso (isZero_hoObj hw)
    obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq i.hom
    obtain ⟨x, e', ⟨J⟩, he'⟩ := hlift o _ e
      (SSet.nonempty_invStruct_of_isIso_homMk e (by rw [he]; exact i.isIso_hom))
    have : IsIso (Truncated.HomotopyCategory.homMk e'.toTruncated) := isIso_homMk_of_invStruct J
    have hx : IsZeroVertex X.right x := isZeroVertex_of_iso (@asIso _ _ _ _ _ this) ho
    refine ⟨SSet.yonedaEquiv.symm x, Subcomplex.isInitialBot.hom_ext _ _,
      SSet.yonedaEquiv.injective ?_, (hX.mem_range_iff _).2 ?_⟩
    · exact (SSet.yonedaEquiv_comp _ _).trans ((congrArg (p.right.app _)
        (Equiv.apply_symm_apply _ x)).trans ((e'.map p.right).tgt_eq.symm.trans
          ((congrArg (Y.right.δ 0) he').trans e.tgt_eq)))
    · exact (congrArg (IsZeroVertex X.right) ((congrArg SSet.yonedaEquiv
        (Category.id_comp _)).trans (Equiv.apply_symm_apply _ x))).mpr hx
  · refine hasLiftingProperty_extend _ _ fun u v h => ?_
    have hz : IsZeroVertex X.right (u.right.app _ (boundaryVertex n 0)) := by
      refine (congrArg (IsZeroVertex X.right) ((SSet.yonedaEquiv_comp _ _).trans
        (congrArg (u.right.app _) (Equiv.apply_symm_apply _ _)))).mp
          ((hX.mem_range_iff _).1 ⟨_, hom_left_apply u PUnit.unit⟩)
    have hz' := hX.isZeroVertex_app hY p hz
    have := IsInitialOver.of_comp (π := p.right) (ρ := stdSimplex.isTerminalObj₀.from Y.right)
      (isInitialOver_point (isStronglyInitial_of_isHomInitial hz.1) _)
      (isInitialOver_point (isStronglyInitial_of_isHomInitial hz'.1) _)
    exact this n u.right v h rfl
  · refine hasLiftingProperty_bareHom hY.injective _ _ _ fun u v hv h => ?_
    have hy : IsInitialExtension squareSpan.ι v := (hY.mem_range_iff _).1 hv
    obtain ⟨z, hz, hpo⟩ := exists_pushoutSquare_of_stable hX.isStable u
    have hz' := (isPushoutSquare_iff_isInitialExtension z).1 hpo
    obtain ⟨l, hl, hlz, hlp⟩ := exists_pushoutSquare_over (p := p.right)
      (fun x b e I => hlift x b e ⟨I⟩) hz' (hX.isExactFigure_map hY p (x := ⟨false, z⟩) hz') hy
        (by rw [← Category.assoc, hz, h])
    exact ⟨l, hlz.trans hz, hlp, (hX.mem_range_iff _).2 hl⟩
  · refine hasLiftingProperty_extend _ _ fun u v h => ?_
    have hz := (hX.mem_range_iff _).1 ⟨_, hom_left_apply u PUnit.unit⟩
    have hzp := hX.isExactFigure_map hY p hz
    exact IsInitialExtension.exists_extension_over hz hzp u.right (Category.assoc _ _ _).symm v h

/-- Isofibrations of stable ∞-categories lift the cells and the opposite ones. -/
theorem lifts {X Y : Marked shape.{u}} (hX : IsSaturated X) (hY : IsSaturated Y) (p : X ⟶ Y)
    (hp : InfinityCat.IsIsofibration p.right) : Lifts p := fun k =>
  ⟨hasLiftingProperty_arrow hX hY p hp k,
    hasLiftingProperty_arrow hX.flip hY.flip (StableHull.flip.map p) hp.op k⟩

end ComplementaryLemmas.StableHull
