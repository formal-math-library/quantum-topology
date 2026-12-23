import Canon.InfinityCat.MappingFibration
import Canon.Lemmas.DerivedGeometry.MappingPrestack.LeftLifting
import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian

/-!
# Pulling back along the source of arrows changes nothing up to homotopy over the base

Let `q : T ⟶ B` be a left fibration and `z : Z ⟶ B` any map.  Send a pair `(t, w)` over a point
`b` to the triple `(t, 𝟙 b, w)` of a point of `T`, an arrow out of its image and a point of `Z`
over the end of the arrow.  We show that this map has a retraction over `B` and that the triples
deform into it over `B`: lift the arrow to `T` from its source and shrink it towards its end.

This is what turns maps `T ×_B Z ⟶ W` over `B` into maps from `T` to the simplicial set of maps
out of `Z` from the corepresentable left fibrations, with no use of the Yoneda lemma or of
colimits.

## Main definitions

* `SSet.ArrowRetraction.arrowTriples q z`: the triples.
* `SSet.ArrowRetraction.constTriple q z`: the map from the pairs.

## Main results

* `SSet.ArrowRetraction.exists_deformation_over_ends`
* `SSet.ArrowRetraction.exists_deformation`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite Simplicial
open Limits

noncomputable section

namespace SSet.ArrowRetraction

variable {B M M' : SSet.{u}}

/-- The source of an arrow. -/
abbrev source (B : SSet.{u}) : (ihom Δ[1]).obj B ⟶ B :=
  InfinityCat.arrowSource B

/-- The target of an arrow. -/
abbrev target (B : SSet.{u}) : (ihom Δ[1]).obj B ⟶ B :=
  InfinityCat.arrowTarget B

/-- A family of arrows as a homotopy. -/
def toHomotopy (g : M ⟶ (ihom Δ[1]).obj B) : M ⊗ Δ[1] ⟶ B :=
  (β_ M Δ[1]).hom ≫ MonoidalClosed.uncurry g

/-- A homotopy as a family of arrows. -/
def toArrows (G : M ⊗ Δ[1] ⟶ B) : M ⟶ (ihom Δ[1]).obj B :=
  MonoidalClosed.curry ((β_ Δ[1] M).hom ≫ G)

/-- A homotopy is recovered from its family of arrows. -/
theorem toHomotopy_toArrows (G : M ⊗ Δ[1] ⟶ B) : toHomotopy (toArrows G) = G := by
  rw [toHomotopy, toArrows, uncurry_curry, SymmetricCategory.symmetry_assoc]

/-- Families of arrows are determined by their homotopies. -/
theorem toHomotopy_injective {g g' : M ⟶ (ihom Δ[1]).obj B} (h : toHomotopy g = toHomotopy g') :
    g = g' :=
  MonoidalClosed.uncurry_injective ((cancel_epi (β_ M Δ[1]).hom).1 h)

/-- Restriction of a family of arrows. -/
theorem toHomotopy_comp (k : M' ⟶ M) (g : M ⟶ (ihom Δ[1]).obj B) :
    toHomotopy (k ≫ g) = k ▷ Δ[1] ≫ toHomotopy g := by
  rw [toHomotopy, toHomotopy, uncurry_natural_left, BraidedCategory.braiding_naturality_left_assoc]

/-- A vertex of the interval gives the evaluation of a family of arrows there. -/
theorem comp_evalAt (g : M ⟶ (ihom Δ[1]).obj B) (k : (Δ[1] : SSet.{u}) _⦋0⦌) :
    g ≫ evalAt B k = lift (𝟙 M) (const k) ≫ toHomotopy g := by
  rw [evalAt, toHomotopy, MonoidalClosed.uncurry_eq, ← Category.assoc (lift (𝟙 M) (const k)),
    lift_braiding_hom, lift_whiskerLeft_assoc, Category.id_comp, ← Category.assoc, comp_lift,
    Category.comp_id, comp_const]

/-- The source of a family of arrows is the initial end of its homotopy. -/
theorem comp_source (g : M ⟶ (ihom Δ[1]).obj B) : g ≫ source B = ι₀ ≫ toHomotopy g :=
  comp_evalAt g _

/-- The target of a family of arrows is the final end of its homotopy. -/
theorem comp_target (g : M ⟶ (ihom Δ[1]).obj B) : g ≫ target B = ι₁ ≫ toHomotopy g :=
  comp_evalAt g _

/-- The constant arrows. -/
def constArrow (B : SSet.{u}) : B ⟶ (ihom Δ[1]).obj B :=
  toArrows (fst B Δ[1])

/-- The homotopy of constant arrows is constant. -/
theorem toHomotopy_comp_constArrow (f : M ⟶ B) :
    toHomotopy (f ≫ constArrow B) = fst M Δ[1] ≫ f := by
  rw [toHomotopy_comp, constArrow, toHomotopy_toArrows, whiskerRight_fst]

/-- Constant arrows start where they are. -/
theorem constArrow_source : constArrow B ≫ source B = 𝟙 B := by
  rw [comp_source, constArrow, toHomotopy_toArrows, ι₀_fst]

/-- Constant arrows end where they are. -/
theorem constArrow_target : constArrow B ≫ target B = 𝟙 B := by
  rw [comp_target, constArrow, toHomotopy_toArrows, ι₁_fst]

/-- The maximum of two points of the interval. -/
def maxMap : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] where
  app _ := ↾fun x ↦ stdSimplex.objMk
    ⟨fun i ↦ max (stdSimplex.asOrderHom x.1 i) (stdSimplex.asOrderHom x.2 i),
      fun _ _ h ↦ max_le_max ((stdSimplex.asOrderHom x.1).monotone h)
        ((stdSimplex.asOrderHom x.2).monotone h)⟩
  naturality _ _ _ := rfl

/-- The maximum with `0` on the left is the other point. -/
theorem lift_zero_maxMap {N : SSet.{u}} (f : N ⟶ Δ[1]) :
    lift (const (stdSimplex.obj₀Equiv.symm 0)) f ≫ maxMap = f := by
  ext n x
  induction n using Opposite.rec with | _ n =>
  induction n using SimplexCategory.rec with | _ n =>
  exact stdSimplex.ext _ _ fun i ↦ max_eq_right (Fin.zero_le _)

/-- The maximum with `0` on the right is the other point. -/
theorem lift_maxMap_zero {N : SSet.{u}} (f : N ⟶ Δ[1]) :
    lift f (const (stdSimplex.obj₀Equiv.symm 0)) ≫ maxMap = f := by
  ext n x
  induction n using Opposite.rec with | _ n =>
  induction n using SimplexCategory.rec with | _ n =>
  exact stdSimplex.ext _ _ fun i ↦ max_eq_left (Fin.zero_le _)

/-- The maximum with `1` on the left is `1`. -/
theorem lift_one_maxMap {N : SSet.{u}} (f : N ⟶ Δ[1]) :
    lift (const (stdSimplex.obj₀Equiv.symm 1)) f ≫ maxMap =
      const (stdSimplex.obj₀Equiv.symm 1) := by
  ext n x
  induction n using Opposite.rec with | _ n =>
  induction n using SimplexCategory.rec with | _ n =>
  exact stdSimplex.ext _ _ fun i ↦ max_eq_left (Fin.le_last _)

/-- The maximum with `1` on the right is `1`. -/
theorem lift_maxMap_one {N : SSet.{u}} (f : N ⟶ Δ[1]) :
    lift f (const (stdSimplex.obj₀Equiv.symm 1)) ≫ maxMap =
      const (stdSimplex.obj₀Equiv.symm 1) := by
  ext n x
  induction n using Opposite.rec with | _ n =>
  induction n using SimplexCategory.rec with | _ n =>
  exact stdSimplex.ext _ _ fun i ↦ max_eq_right (Fin.le_last _)

/-- A family of arrows shrunk towards their ends: at time `τ` the arrow runs from the point `τ`
of the given one to its end. -/
def shrink (g : M ⟶ (ihom Δ[1]).obj B) : M ⊗ Δ[1] ⟶ (ihom Δ[1]).obj B :=
  toArrows ((α_ _ _ _).hom ≫ (M ◁ maxMap) ≫ toHomotopy g)

/-- The arrows shrink to their ends. -/
theorem ι₁_shrink (g : M ⟶ (ihom Δ[1]).obj B) :
    ι₁ ≫ shrink g = (g ≫ target B) ≫ constArrow B := by
  refine toHomotopy_injective ?_
  rw [toHomotopy_comp, shrink, toHomotopy_toArrows, toHomotopy_comp_constArrow, comp_target,
    ← Category.assoc, ← Category.assoc, ← Category.assoc (fst M Δ[1])]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp [ι₁]
  · have : (ι₁ : M ⟶ M ⊗ Δ[1]) ▷ Δ[1] ≫ (α_ M Δ[1] Δ[1]).hom ≫ snd _ _ =
        lift (const (stdSimplex.obj₀Equiv.symm 1)) (snd M Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [ι₁]
    simp only [Category.assoc, whiskerLeft_snd]
    rw [reassoc_of% this, lift_one_maxMap, ι₁_snd, comp_const]

/-- The arrows start as they are. -/
theorem ι₀_shrink (g : M ⟶ (ihom Δ[1]).obj B) : ι₀ ≫ shrink g = g := by
  refine toHomotopy_injective ?_
  rw [toHomotopy_comp, shrink, toHomotopy_toArrows, ← Category.assoc, ← Category.assoc]
  conv_rhs => rw [← Category.id_comp (toHomotopy g)]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp [ι₀]
  · have : (ι₀ : M ⟶ M ⊗ Δ[1]) ▷ Δ[1] ≫ (α_ M Δ[1] Δ[1]).hom ≫ snd _ _ =
        lift (const (stdSimplex.obj₀Equiv.symm 0)) (snd M Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [ι₀]
    simp only [Category.assoc, whiskerLeft_snd]
    rw [reassoc_of% this, lift_zero_maxMap, Category.id_comp]

/-- The sources of the shrinking arrows run along the given ones. -/
theorem shrink_source (g : M ⟶ (ihom Δ[1]).obj B) : shrink g ≫ source B = toHomotopy g := by
  rw [comp_source, shrink, toHomotopy_toArrows, ← Category.assoc, ← Category.assoc]
  conv_rhs => rw [← Category.id_comp (toHomotopy g)]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp [ι₀]
  · have : (ι₀ : M ⊗ Δ[1] ⟶ (M ⊗ Δ[1]) ⊗ Δ[1]) ≫ (α_ M Δ[1] Δ[1]).hom ≫ snd _ _ =
        lift (snd M Δ[1]) (const (stdSimplex.obj₀Equiv.symm 0)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [ι₀]
    simp only [Category.assoc, whiskerLeft_snd]
    rw [reassoc_of% this, lift_maxMap_zero, Category.id_comp]

/-- The ends of the shrinking arrows do not move. -/
theorem shrink_target (g : M ⟶ (ihom Δ[1]).obj B) :
    shrink g ≫ target B = fst M Δ[1] ≫ g ≫ target B := by
  rw [comp_target, comp_target g, shrink, toHomotopy_toArrows, ← Category.assoc, ← Category.assoc,
    ← Category.assoc (fst M Δ[1])]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp [ι₁]
  · have : (ι₁ : M ⊗ Δ[1] ⟶ (M ⊗ Δ[1]) ⊗ Δ[1]) ≫ (α_ M Δ[1] Δ[1]).hom ≫ snd _ _ =
        lift (snd M Δ[1]) (const (stdSimplex.obj₀Equiv.symm 1)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [ι₁]
    simp only [Category.assoc, whiskerLeft_snd]
    rw [reassoc_of% this, lift_maxMap_one, ι₁_snd, comp_const]

variable {T Z : SSet.{u}} (q : T ⟶ B) (z : Z ⟶ B)

/-- The pairs of a point of `T` and an arrow out of its image. -/
abbrev arrowPairs : SSet.{u} := pullback q (source B)

/-- The triples of a point of `T`, an arrow out of its image and a point of `Z` over the end of
the arrow. -/
abbrev arrowTriples : SSet.{u} := pullback (pullback.snd q (source B) ≫ target B) z

/-- The base point of a triple: the end of its arrow. -/
abbrev arrowTriples.hom : arrowTriples q z ⟶ B := pullback.snd _ _ ≫ z

/-- The pair `(t, w)` as the triple with a constant arrow. -/
def constTriple : pullback q z ⟶ arrowTriples q z :=
  pullback.lift
    (pullback.lift (pullback.fst q z) (pullback.fst q z ≫ q ≫ constArrow B)
      (by simp only [Category.assoc, constArrow_source, Category.comp_id]))
    (pullback.snd q z)
    (by rw [pullback.lift_snd_assoc, Category.assoc, Category.assoc, constArrow_target,
      Category.comp_id, pullback.condition])

/-- The triple of a pair lies over the same point. -/
theorem constTriple_hom : constTriple q z ≫ arrowTriples.hom q z = pullback.snd q z ≫ z := by
  rw [constTriple, arrowTriples.hom, pullback.lift_snd_assoc]

/-- **The triples deform onto the pairs, keeping their ends.** -/
theorem exists_deformation_over_ends (hq : leftFibrations q) :
    ∃ (r : arrowTriples q z ⟶ pullback q z) (H : arrowTriples q z ⊗ Δ[1] ⟶ arrowTriples q z),
      r ≫ pullback.snd q z = pullback.snd _ z ∧ constTriple q z ≫ r = 𝟙 _ ∧
      ι₀ ≫ H = 𝟙 _ ∧ ι₁ ≫ H = r ≫ constTriple q z ∧
      H ≫ pullback.snd _ z = fst _ _ ≫ pullback.snd _ z := by
  let P := pullback.fst (pullback.snd q (source B) ≫ target B) z
  let x := P ≫ pullback.fst q (source B)
  let g := P ≫ pullback.snd q (source B)
  let w := pullback.snd (pullback.snd q (source B) ≫ target B) z
  have hg : x ≫ q = g ≫ source B := by
    simp only [x, g, Category.assoc, pullback.condition]
  have hw : g ≫ target B = w ≫ z := by
    simp only [g, w, P, Category.assoc, pullback.condition]
  let e := constTriple q z
  have hex : e ≫ x = pullback.fst q z := by
    simp only [e, x, P, constTriple, pullback.lift_fst_assoc, pullback.lift_fst]
  have heg : e ≫ g = (pullback.fst q z ≫ q) ≫ constArrow B := by
    simp only [e, g, P, constTriple, pullback.lift_fst_assoc, pullback.lift_snd, Category.assoc]
  have hew : e ≫ w = pullback.snd q z := by
    simp only [e, w, constTriple, pullback.lift_snd]
  have : Mono e := ⟨fun a b h ↦ pullback.hom_ext
    (by simpa only [Category.assoc, hex] using h =≫ x)
    (by simpa only [Category.assoc, hew] using h =≫ w)⟩
  obtain ⟨L, hLq, hLe, hL₀⟩ := hq.exists_homotopy_lift e (toHomotopy g)
    (fst _ _ ≫ pullback.fst q z) x
    (by rw [← toHomotopy_comp, heg, toHomotopy_comp_constArrow, Category.assoc])
    (by rw [hg, comp_source])
    (by rw [hex, ι₀_fst_assoc])
  have hr : (ι₁ ≫ L) ≫ q = w ≫ z := by
    rw [Category.assoc, hLq, ← comp_target, hw]
  let r : arrowTriples q z ⟶ pullback q z := pullback.lift (ι₁ ≫ L) w hr
  let H : arrowTriples q z ⊗ Δ[1] ⟶ arrowTriples q z :=
    pullback.lift (pullback.lift L (shrink g) (by rw [shrink_source, hLq])) (fst _ _ ≫ w)
      (by rw [pullback.lift_snd_assoc, shrink_target, hw, Category.assoc])
  refine ⟨r, H, ?_, ?_, ?_, ?_, ?_⟩
  · exact pullback.lift_snd _ _ _
  · apply pullback.hom_ext
    · simp only [r, Category.assoc, pullback.lift_fst, Category.id_comp]
      rw [← Category.assoc, ← ι₁_comp, Category.assoc, hLe, ι₁_fst_assoc]
    · simp only [r, Category.assoc, pullback.lift_snd, Category.id_comp]
      exact hew
  · apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp only [H, Category.assoc, pullback.lift_fst, Category.id_comp]
        exact hL₀
      · simp only [H, Category.assoc, pullback.lift_fst_assoc, pullback.lift_snd,
          Category.id_comp]
        exact ι₀_shrink g
    · simp only [H, w, Category.assoc, pullback.lift_snd, Category.id_comp, ι₀_fst_assoc]
  · apply pullback.hom_ext
    · apply pullback.hom_ext
      · simp only [H, r, constTriple, Category.assoc, pullback.lift_fst]
      · simp only [H, r, constTriple, Category.assoc, pullback.lift_fst_assoc, pullback.lift_snd,
          pullback.lift_fst]
        rw [ι₁_shrink, comp_target, Category.assoc, reassoc_of% hLq]
    · simp only [H, r, w, constTriple, Category.assoc, pullback.lift_snd, ι₁_fst_assoc]
  · exact pullback.lift_snd _ _ _

/-- **The triples deform over the base onto the pairs.** -/
theorem exists_deformation (hq : leftFibrations q) :
    ∃ (r : arrowTriples q z ⟶ pullback q z) (H : arrowTriples q z ⊗ Δ[1] ⟶ arrowTriples q z),
      r ≫ pullback.snd q z ≫ z = arrowTriples.hom q z ∧ constTriple q z ≫ r = 𝟙 _ ∧
      ι₀ ≫ H = 𝟙 _ ∧ ι₁ ≫ H = r ≫ constTriple q z ∧
      H ≫ arrowTriples.hom q z = fst _ _ ≫ arrowTriples.hom q z := by
  obtain ⟨r, H, hr, hr', h₀, h₁, hH⟩ := exists_deformation_over_ends q z hq
  exact ⟨r, H, by rw [arrowTriples.hom, reassoc_of% hr], hr', h₀, h₁, by
    rw [arrowTriples.hom, reassoc_of% hH]⟩

end SSet.ArrowRetraction
