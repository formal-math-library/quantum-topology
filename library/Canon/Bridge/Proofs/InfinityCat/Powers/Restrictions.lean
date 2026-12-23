import Canon.Bridge.Proofs.InfinityCat.Rectification.CoCartesianEdges
import Canon.Lemmas.InfinityCat.DeltaPowerEvaluation
import Canon.HigherCat.MoritaDelta
import Canon.InfinityCat.DeltaOfSymmetric

/-!
# The powers at the corolla

The powers of an infinity-category with `n + m` compatible tensor products are coCartesian
sections, so that evaluation at the identity is a trivial fibration over `N((Δⁿ)ᵒᵖ)` onto the
corresponding pullback. At the corolla this pullback is the restriction to the first `n` tensor
products.

## Main results

* `InfinityCat.exists_trivialFibration_slicePower`
* `InfinityCat.exists_trivialFibration_slicePower_corolla`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MorphismProperty
open CategoryTheory.Prod

namespace InfinityCat

section Delta

variable {n m : ℕ} {C' : SSet.{u}}

/-- Functors to `Δᴺ` are equal when their coordinates are. -/
theorem DeltaN.functor_ext {A : Type u} [Category.{0} A] {N : ℕ} {F G : A ⥤ DeltaN.{u} N}
    (h : ∀ j, F ⋙ DeltaN.coord j = G ⋙ DeltaN.coord j) : F = G :=
  (show DeltaN.ofFactors (fun j => F ⋙ DeltaN.coord j) =
      DeltaN.ofFactors fun j => G ⋙ DeltaN.coord j
    from congrArg DeltaN.ofFactors (funext h))

/-- Appending the corolla is the inclusion of the first axes. -/
theorem DeltaN.prod'_corolla_append (n m : ℕ) :
    Functor.prod' (𝟭 (DeltaN.{u} n))
        ((Functor.const (DeltaN.{u} n)).obj (DeltaN.of.{u} fun _ : Fin m => ⦋1⦌)) ⋙
      DeltaN.append n m = DeltaN.axes (Fin.castAddEmb m) := by
  refine DeltaN.functor_ext fun j => ?_
  change Functor.prod' (𝟭 _) ((Functor.const _).obj _) ⋙ DeltaN.appendFactor n m j =
    Function.extend _ DeltaN.coord (fun _ => (Functor.const _).obj ⦋1⦌) j
  induction j using Fin.addCases with
  | left i =>
    rw [DeltaN.appendFactor, Fin.addCases_left,
      show Fin.castAdd m i = (Fin.castAddEmb m) i from rfl,
      (Fin.castAddEmb m).injective.extend_apply]
    rfl
  | right i =>
    rw [DeltaN.appendFactor, Fin.addCases_right, Function.extend_apply']
    · rfl
    · rintro ⟨a, ha⟩
      exact absurd (congrArg Fin.val ha) (by simp [Fin.natAdd]; omega)

/-- The identity of `J`, initial in the opposite of the category of maps into `J`. -/
noncomputable def sliceIdInitial (J : Fin m → SimplexCategory) :
    IsInitial (op (Over.mk (𝟙 (DeltaN.of.{u} J)))) :=
  initialOpOfTerminal Over.mkIdTerminal

/-- Evaluation at the identity of `J` is a trivial fibration from the `J`-th power onto the
pullback. -/
theorem exists_trivialFibration_slicePower (p' : C' ⟶ NDelta.{u} (n + m))
    (hp : IsCoCartesianFibration p') (J : Fin m → SimplexCategory) {Y : SSet.{u}} {t : Y ⟶ C'}
    {π : Y ⟶ NDelta.{u} n}
    (sq : IsPullback t π p'
      (lift (SSet.const (nerveEquiv.symm (op (Over.mk (𝟙 (DeltaN.of.{u} J))))))
        (𝟙 (NDelta.{u} n)) ≫ sliceBase.{u} n J)) :
    ∃ e : (slicePower n p' J : SSet.{u}) ⟶ Y, e ≫ π = slicePower.proj n p' J ∧
      (monomorphisms SSet.{u}).rlp e := by
  obtain ⟨e, h₁, -, h₂⟩ := hp.exists_evaluation_trivialFibration
    (P := (Over (DeltaN.of.{u} J))ᵒᵖ) (g := sliceBase.{u} n J) (sliceIdInitial J) sq
  exact ⟨e, h₁, h₂⟩

/-- The power at the corolla has a trivial fibration onto the restriction to the first tensor
products, over the base. -/
theorem exists_trivialFibration_slicePower_corolla (p' : C' ⟶ NDelta.{u} (n + m))
    (hp : IsCoCartesianFibration p') {C : SSet.{u}} {p : C ⟶ NDelta.{u} n}
    (h : IsDeltaRestriction (Fin.castAddEmb m) p' p) :
    ∃ e : (slicePower n p' (fun _ : Fin m => ⦋1⦌) : SSet.{u}) ⟶ C,
      e ≫ p = slicePower.proj n p' (fun _ : Fin m => ⦋1⦌) ∧ (monomorphisms SSet.{u}).rlp e := by
  obtain ⟨t, sq⟩ := h
  refine exists_trivialFibration_slicePower p' hp _ (t := t) ?_
  have e : lift (SSet.const (nerveEquiv.symm (op (Over.mk (𝟙 (DeltaN.of.{u}
      fun _ : Fin m => ⦋1⦌)))))) (𝟙 (NDelta.{u} n)) ≫ sliceBase.{u} n (fun _ : Fin m => ⦋1⦌) =
        NDelta.axes.{u} (Fin.castAddEmb m) :=
    (lift_const_nerveProd_comp (B := (DeltaN.{u} n)ᵒᵖ) _ _).trans
      (congrArg (fun F : DeltaN.{u} n ⥤ DeltaN.{u} (n + m) => nerveMap F.op)
        (DeltaN.prod'_corolla_append n m))
  exact e ▸ sq

end Delta

end InfinityCat
