import Canon.CobordismProgram.InvertibleTheories.Proofs.Spectra.Assembly.Delooping
import Canon.Lemmas.HigherCat.CospanInvariance

/-!
# A contracted map into a path fibration gives an equivalence to the loops

Let `f : P ⟶ Y` be a map of Kan complexes with `P` contractible and `j : S ⟶ P` a map whose image
lies over the base point, such that `S` is the homotopy fibre of `f` through `j`. A contraction
`H` of `j` to a point over the base point gives a loop of `Y` at each point of `S`, and the map
`S ⟶ Ω Y` so defined is a weak equivalence: moving a point along `H` joins its constant path to
that loop.

## Main definitions

* `CobordismProgram.shrinkTime`: the shortening of a cylinder to a time.

## Main results

* `CobordismProgram.isWeakEquivalence_loopLift_of_contraction`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
  HigherCat
open SSet (loopLift loopEval loopLevel_hom_ext whiskerRight_loopLift_loopEval)

noncomputable section

namespace CobordismProgram

/-- The point `x` at the earlier of the times `s` and `t`. -/
def shrinkTime (S : SSet.{u}) : (Δ[1] : SSet.{u}) ⊗ (S ⊗ Δ[1]) ⟶ S ⊗ Δ[1] :=
  lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ intervalMin)

/-- At time `0` the shrinking is the start of the cylinder. -/
theorem incl_zero_shrinkTime (S : SSet.{u}) :
    pathSpace.incl (S ⊗ Δ[1]) 0 ≫ shrinkTime S = fst _ _ ≫ SSet.ι₀ := by
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp [pathSpace.incl, shrinkTime]) ?_
  have h : pathSpace.incl (S ⊗ Δ[1]) 0 ≫
      lift (fst (Δ[1] : SSet.{u}) (S ⊗ Δ[1])) (snd _ _ ≫ snd _ _) =
      snd S Δ[1] ≫ lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) := by
    ext : 1 <;> simp [pathSpace.incl, SSet.comp_const]
  rw [Category.assoc, shrinkTime, lift_snd, reassoc_of% h, lift_const_zero_id_intervalMin,
    SSet.comp_const, Category.assoc, SSet.ι₀_snd, SSet.comp_const]

/-- At time `1` the shrinking does nothing. -/
theorem incl_one_shrinkTime (S : SSet.{u}) :
    pathSpace.incl (S ⊗ Δ[1]) 1 ≫ shrinkTime S = 𝟙 _ := by
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp [pathSpace.incl, shrinkTime]) ?_
  ext k ⟨x, t⟩
  refine SSet.stdSimplex.ext _ _ fun i => ?_
  change min (1 : Fin 2) (SSet.stdSimplex.asOrderHom t i) = SSet.stdSimplex.asOrderHom t i
  exact min_eq_right (Fin.le_last _)

/-- The start of the cylinder stays. -/
theorem ι₀_shrinkTime (S : SSet.{u}) :
    ((Δ[1] : SSet.{u}) ◁ SSet.ι₀) ≫ shrinkTime S = snd _ _ ≫ SSet.ι₀ := by
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp [shrinkTime]) ?_
  ext k ⟨s, x⟩
  refine SSet.stdSimplex.ext _ _ fun i => ?_
  change min (SSet.stdSimplex.asOrderHom s i) (0 : Fin 2) = 0
  exact min_eq_right (Fin.zero_le _)

/-- On the end of the cylinder the shrinking is the time. -/
theorem ι₁_shrinkTime (S : SSet.{u}) :
    ((Δ[1] : SSet.{u}) ◁ SSet.ι₁) ≫ shrinkTime S = (β_ _ _).hom := by
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp [shrinkTime]) ?_
  ext k ⟨s, x⟩
  refine SSet.stdSimplex.ext _ _ fun i => ?_
  change min (SSet.stdSimplex.asOrderHom s i) (1 : Fin 2) = SSet.stdSimplex.asOrderHom s i
  exact min_eq_left (Fin.le_last _)

variable {S P Y : SSet.{u}} [SSet.KanComplex P] [SSet.KanComplex Y] {ℓ : 𝟙_ SSet.{u} ⟶ Y}

/-- **A contraction of the fibre in the total space is an equivalence to the loops.** -/
theorem isWeakEquivalence_loopLift_of_contraction {f : P ⟶ Y} {j : S ⟶ P}
    (hP : IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from P))
    (H : S ⊗ Δ[1] ⟶ P) (hH₀ : SSet.ι₀ ≫ H = j) {p₀ : Δ[0] ⟶ P}
    (hH₁ : SSet.ι₁ ≫ H = SSet.stdSimplex.isTerminalObj₀.from S ≫ p₀)
    (hp₀ : p₀ ≫ f = toUnit _ ≫ ℓ)
    (w : SSet.stdSimplex.isTerminalObj₀.from S ≫ toUnit _ ≫ ℓ = j ≫ f)
    (hw : IsWeakEquivalence (hoPullback.lift w))
    (G : S ⊗ Δ[1] ⟶ Y) (hG : H ≫ f = G)
    (hGb : (S ◁ (∂Δ[1]).ι) ≫ G = toUnit _ ≫ ℓ) :
    IsWeakEquivalence (loopLift G hGb) := by
  have := kanComplex_stdSimplex_zero.{u}
  let b : (Δ[0] : SSet.{u}) ⟶ Y := toUnit _ ≫ ℓ
  have := kanComplex_hoPullback b f
  have hΦ : IsWeakEquivalence (hoPullback.map (f := b) (g := b) (f' := b) (g' := f)
      (𝟙 _) p₀ (𝟙 Y) (by simp) (by rw [Category.comp_id, hp₀])) :=
    isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_of_isIso _)
      (hP.of_comp_right (by
        rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (p₀ ≫ _) (𝟙 _)]
        exact isWeakEquivalence_of_isIso _))
      (isWeakEquivalence_of_isIso _) _ _
  have hL : IsWeakEquivalence (loopToHoPullback ℓ) :=
    @isWeakEquivalence_of_isIso _ _ _ (isIso_loopToHoPullback ℓ)
  refine (hL.comp hΦ).of_comp_right (hw.of_homotopyClass_eq ?_)
  let T : S ⊗ Δ[1] ⟶ hoPullback b f :=
    hoPullback.mk (SSet.stdSimplex.isTerminalObj₀.from _) H (curry (shrinkTime S ≫ G))
      (by
        rw [pathSpace.comp_ev, uncurry_curry, reassoc_of% (incl_zero_shrinkTime S), ← hG,
          reassoc_of% hH₀, ← w, ← Category.assoc, ← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ ℓ) (toUnit_unique _ _))
      (by rw [pathSpace.comp_ev, uncurry_curry, reassoc_of% (incl_one_shrinkTime S), hG])
  have e₀ : SSet.ι₀ ≫ T = hoPullback.lift w := by
    refine hoPullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_ ?_
    · rw [Category.assoc, hoPullback.mk_snd, hH₀, hoPullback.lift_snd]
    · rw [Category.assoc, hoPullback.mk_path, hoPullback.lift_path, ← curry_natural_left,
        reassoc_of% (ι₀_shrinkTime S), ← hG, reassoc_of% hH₀, ← w]
      apply uncurry_injective
      rw [uncurry_curry, uncurry_natural_left, uncurry_natural_left, pathSpace.const,
        uncurry_curry]
      simp only [whiskerLeft_snd_assoc, whiskerLeft_snd]
  have e₁ : SSet.ι₁ ≫ T = loopLift G hGb ≫ loopToHoPullback ℓ ≫
      hoPullback.map (f := b) (g := b) (f' := b) (g' := f) (𝟙 _) p₀ (𝟙 Y)
        (by simp) (by rw [Category.comp_id, hp₀]) := by
    refine hoPullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_ ?_
    · simp only [T, loopToHoPullback, Category.assoc, hoPullback.mk_snd, hoPullback.map_snd,
        hH₁]
      simp only [← Category.assoc]
      exact congrArg (· ≫ p₀) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    · have hπ : loopToHoPullback ℓ ≫ hoPullback.path b b =
          curry ((β_ Δ[1] _).hom ≫ loopEval) := hoPullback.mk_path _ _ _ _ _
      simp only [T, Category.assoc, hoPullback.mk_path, hoPullback.map_path,
        ← curry_natural_left, reassoc_of% (ι₁_shrinkTime S)]
      rw [reassoc_of% hπ, CategoryTheory.Functor.map_id, Category.comp_id, ← curry_natural_left,
        BraidedCategory.braiding_naturality_right_assoc, whiskerRight_loopLift_loopEval]
  exact HomotopyClass.mk_eq_of_homotopy
    { h := T
      h₀ := e₀
      h₁ := e₁
      rel := by
        ext _ ⟨⟨_, hx⟩, _⟩
        simp at hx }

end CobordismProgram
