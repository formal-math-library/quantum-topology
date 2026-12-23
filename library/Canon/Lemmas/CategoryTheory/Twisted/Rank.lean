/-
Twisted direct sums whose twist lowers a rank.
-/
import Canon.Lemmas.CategoryTheory.Twisted.ClosedMorphisms
import Canon.Lemmas.CategoryTheory.Twisted.Sums
import Canon.Lemmas.ChainFactorization.DerivedExtension.InducedComplex
import Canon.Lemmas.ChainFactorization.DerivedExtension.Triangular

/-!
# Morphisms of twisted direct sums

A twisted direct sum `X` has *rank* `r` if its twist lowers the function `r` on the summands.  Then
the morphisms from `X` are a triangular product, and the morphisms from an object to `X` are a
triangular sum.

## Main definitions

* `CategoryTheory.Twisted.HasRank`: the twist lowers a function on the summands.

## Main results

* `CategoryTheory.Twisted.isHomologyIso_rightComp`: a quasi-isomorphism on the morphisms from the
  summands is one on the morphisms from the twisted direct sum.
-/

universe t w v u

noncomputable section

namespace CategoryTheory

open ChainDGCategory ChainFactorization ChainFactorization.DerivedExtension
open scoped DirectSum

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]
  [ChainDGCategory R C]

namespace Sums

omit [ChainDGCategory R C] in
theorem mul_apply_eq_zero {Z : C} {X Y : Sums.{t} R C} {g : Mat X Y} {x : Row Z X} {k : Y.ι}
    (h : ∀ j, x j = 0 ∨ g j k = 0) : mul g x k = 0 := by
  refine row_induction (R := R) (P := fun x => mul (R := R) g x k = 0)
    (S := fun j => LinearMap.ker (Linear.rightComp R Z (g j k))) (fun j => LinearMap.mem_ker.2 ?_)
    (by rw [map_zero]; rfl)
    (fun x y hx hy => by rw [map_add, DirectSum.add_apply, hx, hy, add_zero])
    fun j a ha => by
      rw [mul_single]
      exact ha
  rcases h j with h | h <;> simp [h]

/-- The restriction of a morphism to a summand. -/
def restrict (X Y : Sums.{t} R C) (i : X.ι) : (X ⟶ Y) →ₗ[R] (of (X.obj i) ⟶ Y) where
  toFun f := ⟨fun _ => f.1 i, bounded_induction (P := fun f => (fun _ => f i) ∈
    bounded (of (X.obj i)) Y) f.2 (zero_mem _) (fun _ _ h h' => add_mem h h')
      fun n _ hf => matDeg_le_bounded n fun _ j => hf i j⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The component at a summand of a morphism from an object. -/
def component (Z : C) (Y : Sums.{t} R C) (j : Y.ι) : (of Z ⟶ Y) →ₗ[R] (Z ⟶ Y.obj j) where
  toFun f := f.1 PUnit.unit j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem single_apply_mem {Z : C} {Y : Sums.{t} R C} {j : Y.ι} {n : ℤ} {a : Z ⟶ Y.obj j}
    (ha : a ∈ homDeg Z (Y.obj j) n) (k : Y.ι) : single Y j a k ∈ homDeg Z (Y.obj k) n := by
  by_cases h : k = j
  · subst h
    rwa [single_apply_self]
  · rw [single_apply_of_ne h]
    exact zero_mem _

/-- Every row is a morphism from an object. -/
theorem mem_bounded {Z : C} {Y : Sums.{t} R C} (x : Row Z Y) :
    (fun _ => x) ∈ bounded (of Z) Y :=
  row_induction (R := R) (P := fun x => (fun _ => x) ∈ bounded (of Z) Y) (S := fun _ => ⊤)
    (fun _ => Submodule.mem_top) (zero_mem _) (fun x y hx hy => add_mem hx hy) fun j a _ =>
      hom_induction (P := fun a => (fun _ => single Y j a) ∈ bounded (of Z) Y) a
        (by rw [map_zero]; exact zero_mem _) (fun a b ha hb => by rw [map_add]; exact add_mem ha hb)
          fun n a ha => matDeg_le_bounded n fun _ => single_apply_mem ha

end Sums

namespace Twisted

open Sums

variable (R) in
/-- An object as a twisted direct sum. -/
abbrev of (Z : C) : Twisted R (Sums.{t} R C) := ofObj R _ (Sums.of Z)

theorem diff_ofObj (Z : C) (Y : Twisted R C) (f : Z ⟶ Y.obj) :
    diff (ofObj R C Z) Y f = d Z Y.obj f + f ≫ Y.twist :=
  sub_eq_self.2 (Limits.zero_comp (C := C))

/-- The twist of a twisted direct sum lowers the function `r` on the summands. -/
def HasRank (X : Twisted R (Sums.{t} R C)) (r : X.obj.ι → ℕ) : Prop :=
  ∀ i j, r i ≤ r j → X.twist.1 i j = 0

variable {X Y Y' : Twisted R (Sums.{t} R C)} {r : X.obj.ι → ℕ}

theorem isProduct (hX : X.HasRank r) (Y : Twisted R (Sums.{t} R C)) : (GComplex.hom X Y).IsProduct r
    (fun i => GComplex.hom (of R (X.obj.obj i)) Y) (restrict X.obj Y.obj) where
  mem hf i _ j := hf i j
  eq_zero {n f} hf h := Subtype.ext (funext fun i => congrArg (fun g => g.1 PUnit.unit) (h i))
  exists_mem {n f} hf := ⟨⟨fun i => (f i).1 PUnit.unit, matDeg_le_bounded n fun i => hf i _⟩,
    fun i => hf i _, fun i => rfl⟩
  ev_d {n f} i hf h := by
    have h₁ := diff_apply (X := X) (Y := Y) hf
    have h₂ := diff_ofObj (Sums.of (X.obj.obj i)) Y (restrict X.obj Y.obj i f)
    have h₃ : restrict X.obj Y.obj i (X.twist ≫ show X.obj ⟶ Y.obj from f) = 0 :=
      Subtype.ext (funext fun _ => row_ext fun k => mul_apply_eq_zero (g := f.1) fun j =>
        (le_or_gt (r i) (r j)).imp (hX i j) fun hj => congrArg (fun g => g.1 PUnit.unit k) (h j hj))
    refine (congrArg (restrict X.obj Y.obj i) h₁).trans (Eq.trans ?_ h₂.symm)
    rw [map_sub, Units.smul_def, map_zsmul, h₃, smul_zero, sub_zero]
    rfl

/-- **Semifree lemma.** If composition with `a` is a quasi-isomorphism on the morphisms from the
summands, it is one on the morphisms from the twisted direct sum. -/
theorem isHomologyIso_rightComp (hX : X.HasRank r) {a : Y ⟶ Y'} (ha : closedDegZero _ a)
    (h : ∀ i, IsHomologyIso (d (of R (X.obj.obj i)) Y) (d (of R (X.obj.obj i)) Y')
      (Linear.rightComp R _ a)) : IsHomologyIso (d X Y) (d X Y') (Linear.rightComp R X a) :=
  (isProduct hX Y).isHomologyIso (isProduct hX Y') (fun hf => comp_mem_of_right hf ha.1)
    (LinearMap.ext fun f => (d_comp_of_right f ha).symm) (fun _ _ _ hf => comp_mem_of_right hf ha.1)
    (fun _ _ _ => rfl) h

theorem isSum (hX : X.HasRank r) (Z : C) : (GComplex.hom (of R Z) X).IsSum r
    (fun j => GComplex.hom Z (X.obj.obj j)) (component Z X.obj) where
  eq_zero {f} hf := Subtype.ext (funext fun _ => row_ext hf)
  finite f := by
    classical
    exact (DFinsupp.support (f.1 PUnit.unit)).finite_toSet.subset fun j hj =>
      DFinsupp.mem_support_iff.2 hj
  exists_eq {y} hy := by
    classical
    let x : Row Z X.obj := DFinsupp.mk hy.toFinset fun j => y j
    refine ⟨⟨_, mem_bounded x⟩, fun j => (DFinsupp.mk_apply : x j = _).trans ?_⟩
    simpa using Eq.symm
  ev_d j f h := by
    refine (congrArg (component Z X.obj j) (diff_ofObj (Sums.of Z) X f)).trans ?_
    rw [map_add]
    exact add_eq_left.2 (mul_apply_eq_zero fun k => (lt_or_ge (r j) (r k)).imp (h k) fun hk => by
      rw [hX k j hk])

end Twisted

end CategoryTheory
