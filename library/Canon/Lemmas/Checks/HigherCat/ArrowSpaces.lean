/-
The space of arrows of a Segal space as an iterated homotopy fibre product.
-/
import Canon.HigherCat.SegalSpace
import Canon.Lemmas.Checks.HigherCatHomotopy.MorphismSpace
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.HigherCat.LoopingPath

/-!
# The space of arrows as an iterated homotopy fibre product

Calaque and Scheimbauer (Section 1.3.1) write the space of arrows from `x` to `y` in a Segal space
as the iterated homotopy fibre product of `{x}`, `X₁` and `{y}` over `X₀`. The library takes one
homotopy fibre, of the map sending an arrow to its source and target. Both spaces are weakly
equivalent over `X₁`. When that map is a Kan fibration, as in the convention with Reedy fibrant
Segal spaces, both are the fibre itself.

## Main statements

* `Checks.ArrowSpaces.exists_swap`: the order of the two sides of a homotopy fibre product.
* `Checks.ArrowSpaces.exists_mapSpace_toIterated`: the iterated homotopy fibre product.
* `Checks.ArrowSpaces.isWeakEquivalence_fibre`: the fibre of a Kan fibration.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen Opposite HigherCat

namespace Checks.ArrowSpaces

variable {P X Y Z : SSet.{u}}

/-- The ends of a family of paths, read off from the adjoint edge of the space of families. -/
theorem comp_ev_eq (w : Δ[1] ⟶ (ihom P).obj Z) (r : P ⟶ pathSpace Z)
    (h : uncurry r = lift (snd Δ[1] P) (fst Δ[1] P) ≫ uncurry w) (i : Fin 2) :
    r ≫ pathSpace.ev Z i = lift (𝟙 P) (SSet.stdSimplex.isTerminalObj₀.from P) ≫
      uncurry (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) ≫ w) := by
  rw [pathSpace.comp_ev, h, uncurry_natural_left, ← Category.assoc, ← Category.assoc]
  congr 1

/-- A family of paths in a Kan complex can be reversed. -/
theorem exists_reversed [SSet.KanComplex Z] (q : P ⟶ pathSpace Z) :
    ∃ r : P ⟶ pathSpace Z,
      r ≫ pathSpace.ev Z 0 = q ≫ pathSpace.ev Z 1 ∧
        r ≫ pathSpace.ev Z 1 = q ≫ pathSpace.ev Z 0 := by
  let u : Δ[1] ⟶ (ihom P).obj Z := curry (lift (snd P Δ[1]) (fst P Δ[1]) ≫ uncurry q)
  obtain ⟨v, h₁, h₀⟩ := exists_reverse_edge _ u
  rw [SSet.stdSimplex.δ_one_eq_const, SSet.stdSimplex.δ_zero_eq_const] at h₁ h₀
  have hu := comp_ev_eq u q <| by
    rw [uncurry_curry, ← Category.assoc, comp_lift, lift_snd, lift_fst, lift_fst_snd,
      Category.id_comp]
  have hv := comp_ev_eq v (curry (lift (snd Δ[1] P) (fst Δ[1] P) ≫ uncurry v)) (uncurry_curry _)
  exact ⟨_, (hv 0).trans ((congrArg (fun t => _ ≫ uncurry t) h₁).trans (hu 1).symm),
    (hv 1).trans ((congrArg (fun t => _ ≫ uncurry t) h₀).trans (hu 0).symm)⟩

/-- The homotopy fibre product is the fibre product of the pairs of points with the paths. -/
theorem isPullback_ends (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsPullback (hoPullback.path f g) (lift (hoPullback.fst f g) (hoPullback.snd f g))
      (lift (pathSpace.ev Z 0) (pathSpace.ev Z 1)) (lift (fst X Y ≫ f) (snd X Y ≫ g)) := by
  have h : lift (hoPullback.fst f g) (hoPullback.snd f g) =
      pullback.fst (lift (fst X Y ≫ f) (snd X Y ≫ g))
        (lift (pathSpace.ev Z 0) (pathSpace.ev Z 1)) := by
    ext : 1
    · rw [lift_fst]; rfl
    · rw [lift_snd]; rfl
  rw [h]
  exact (IsPullback.of_hasPullback _ _).flip

/-- The order of the two sides of a homotopy fibre product of Kan complexes is immaterial: there
is a weak homotopy equivalence that exchanges the two projections. -/
theorem exists_swap [SSet.KanComplex X] [SSet.KanComplex Y] [SSet.KanComplex Z] (f : X ⟶ Z)
    (g : Y ⟶ Z) :
    ∃ e : hoPullback f g ⟶ hoPullback g f, IsWeakEquivalence e ∧
      e ≫ hoPullback.fst g f = hoPullback.snd f g ∧
        e ≫ hoPullback.snd g f = hoPullback.fst f g := by
  obtain ⟨r, h₀, h₁⟩ := exists_reversed (𝟙 (pathSpace Z))
  rw [Category.id_comp] at h₀ h₁
  have hr : IsWeakEquivalence r :=
    .of_comp_right (isWeakEquivalence_pathSpace_ev Z 0) (h₀ ▸ isWeakEquivalence_pathSpace_ev Z 1)
  have := fibration_lift_pathSpace_ev Z
  have := kanComplex_pathSpace Z
  have := kanComplex_tensor X Y
  have := kanComplex_tensor Y X
  have := kanComplex_tensor Z Z
  have hs (A B : SSet.{u}) : IsWeakEquivalence (lift (snd A B) (fst A B)) :=
    have : IsIso (lift (snd A B) (fst A B)) := ⟨lift (snd B A) (fst B A), by simp, by simp⟩
    isWeakEquivalence_of_isIso _
  have hm := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
    (f := lift (fst X Y ≫ f) (snd X Y ≫ g)) (g := lift (pathSpace.ev Z 0) (pathSpace.ev Z 1))
    (f' := lift (fst Y X ≫ g) (snd Y X ≫ f)) (g' := lift (pathSpace.ev Z 0) (pathSpace.ev Z 1))
    (hs X Y) hr (hs Z Z) (by simp) (by simp [h₀, h₁])
  let e : hoPullback f g ⟶ hoPullback g f :=
    hoPullback.mk (hoPullback.snd f g) (hoPullback.fst f g) (hoPullback.path f g ≫ r)
      (by rw [Category.assoc, h₀, hoPullback.condition₁])
      (by rw [Category.assoc, h₁, hoPullback.condition₀])
  have h := (isWeakEquivalence_hoPullback_lift_of_isPullback (isPullback_ends f g)).comp hm
  rw [hoPullback.lift_map] at h
  have he : e ≫ hoPullback.lift (isPullback_ends g f).w.symm = hoPullback.lift _ :=
    (hoPullback.comp_lift _ _).trans (hoPullback.lift_congr _
      (p' := lift (hoPullback.fst f g) (hoPullback.snd f g) ≫ lift (snd X Y) (fst X Y))
      (q' := hoPullback.path f g ≫ r) (by simp [e]) (by simp [e]))
  exact ⟨e, .of_comp_right (isWeakEquivalence_hoPullback_lift_of_isPullback
    (isPullback_ends g f)) (he ▸ h), hoPullback.mk_fst .., hoPullback.mk_snd ..⟩

/-- The homotopy fibre of a pair of maps over a pair of points is an iterated homotopy fibre
product. -/
theorem exists_toIterated [SSet.KanComplex X] [SSet.KanComplex Z] (s t : X ⟶ Z) (x y : Δ[0] ⟶ Z) :
    ∃ e : hoPullback (lift s t) (lift x y) ⟶ hoPullback (hoPullback.snd x s ≫ t) y,
      IsWeakEquivalence e ∧
        e ≫ hoPullback.fst _ _ ≫ hoPullback.snd _ _ = hoPullback.fst _ _ := by
  have := kanComplex_stdSimplex_zero.{u}
  have := kanComplex_hoPullback s x
  have := kanComplex_hoPullback x s
  obtain ⟨e, he, -, h⟩ := exists_swap s x
  have hm := isWeakEquivalence_hoPullback_map he (isWeakEquivalence_id Δ[0])
    (f' := hoPullback.fst s x ≫ t) (g' := y) (f := hoPullback.snd x s ≫ t) (g := y)
    (by rw [Category.comp_id, ← Category.assoc, h]) (by rw [Category.comp_id, Category.id_comp])
  exact ⟨_, (isWeakEquivalence_of_isIso (MorphismSpace.iteratedIso s t x y).hom).comp hm,
    by simp [h, MorphismSpace.iteratedIso, MorphismSpace.toIterated]⟩

/-- **The space of arrows.** The space of arrows from `x` to `y` in a Segal space is the iterated
homotopy fibre product of `{x}`, `X₁` and `{y}` over `X₀`, along the source and the target of an
arrow. -/
theorem exists_mapSpace_toIterated {X : SimplicialObject SSet.{u}} (hX : IsSegalSpace X)
    (x y : (X _⦋0⦌) _⦋0⦌) :
    ∃ e : mapSpace X x y ⟶ hoPullback
        (hoPullback.snd (SSet.const x : Δ[0] ⟶ X _⦋0⦌)
          (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) ≫
            X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
        (SSet.const y : Δ[0] ⟶ X _⦋0⦌),
      IsWeakEquivalence e ∧
        e ≫ hoPullback.fst _ _ ≫ hoPullback.snd _ _ = hoPullback.fst _ _ :=
  have := hX.1 0
  have := hX.1 1
  exists_toIterated _ _ _ _

/-- When the pair of source and target is a Kan fibration, the space of arrows from `x` to `y` is
the fibre over `(x, y)`. -/
theorem isWeakEquivalence_fibre {X : SimplicialObject SSet.{u}}
    [Fibration (lift (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))]
    (x y : (X _⦋0⦌) _⦋0⦌) {F : SSet.{u}} {i : F ⟶ X _⦋1⦌} {j : F ⟶ Δ[0]}
    (h : IsPullback i j (lift (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)) (lift (SSet.const x) (SSet.const y))) :
    IsWeakEquivalence (hoPullback.lift h.w : F ⟶ mapSpace X x y) :=
  isWeakEquivalence_hoPullback_lift_of_fibration_fst h

end Checks.ArrowSpaces
