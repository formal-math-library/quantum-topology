import Canon.Lemmas.DerivedGeometry.MappingPrestack.ArrowRetraction
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# Currying maps of left fibrations over a simplicial set

A map over a base with a retraction and a deformation over the base induces a weak equivalence on
the simplicial sets of maps over the base.  Applied to the triples of a point, an arrow out of it
and a point of `Z` over the end, this says that maps `T ×_B Z ⟶ W` are the same, up to homotopy,
as maps out of these triples, that is maps from `T` into the mapping prestack.

## Main results

* `SSet.ArrowRetraction.isWeakEquivalence_precomp_of_deformation`
* `SSet.ArrowRetraction.isWeakEquivalence_precomp_constTriple`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
open Limits

noncomputable section

namespace SSet.ArrowRetraction

variable {B S T W : SSet.{u}}

/-- A vertical homotopy gives, on maps over the base, a homotopy of the precompositions. -/
theorem exists_homotopy_precomp {π : T ⟶ B} {πS : S ⟶ B} (p : W ⟶ B) {f g : S ⟶ T}
    (hf : f ≫ π = πS) (hg : g ≫ π = πS) (H : S ⊗ Δ[1] ⟶ T) (h₀ : ι₀ ≫ H = f) (h₁ : ι₁ ≫ H = g)
    (hπ : H ≫ π = fst _ _ ≫ πS) :
    Nonempty (SSet.Homotopy (InfinityCat.mapOver.precomp f hf p)
      (InfinityCat.mapOver.precomp g hg p)) := by
  let M := InfinityCat.mapOver π p
  let Φ : S ⊗ (M ⊗ Δ[1]) ⟶ W :=
    lift ((S ◁ snd M Δ[1]) ≫ H) (snd S (M ⊗ Δ[1]) ≫ fst M Δ[1]) ≫ InfinityCat.mapOver.ev π p
  have hΦ : Φ ≫ p = fst S _ ≫ πS := by
    simp only [Φ, M, Category.assoc, InfinityCat.mapOver.ev_comp, lift_fst_assoc, hπ,
      whiskerLeft_fst_assoc]
  refine ⟨InfinityCat.homotopyMk (InfinityCat.mapOver.curry πS p Φ hΦ) ?_ ?_⟩
  · apply InfinityCat.mapOver.hom_ext
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
      InfinityCat.mapOver.whiskerLeft_curry_ev, InfinityCat.mapOver.whiskerLeft_precomp_ev]
    simp only [Φ, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, ← MonoidalCategory.whiskerLeft_comp_assoc]
      rw [ι₀_snd, whiskerLeft_const_zero, Category.assoc, h₀, whiskerRight_fst]
    · simp only [Category.assoc, lift_snd]
      rfl
  · apply InfinityCat.mapOver.hom_ext
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
      InfinityCat.mapOver.whiskerLeft_curry_ev, InfinityCat.mapOver.whiskerLeft_precomp_ev]
    simp only [Φ, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, ← MonoidalCategory.whiskerLeft_comp_assoc]
      rw [ι₁_snd, InfinityCat.whiskerLeft_const_one, Category.assoc, h₁, whiskerRight_fst]
    · simp only [Category.assoc, lift_snd]
      rfl

/-- Restriction along an identity is the identity. -/
theorem precomp_id {π : T ⟶ B} (p : W ⟶ B) (f : T ⟶ T) (hf : f ≫ π = π) (h : f = 𝟙 T) :
    InfinityCat.mapOver.precomp f hf p = 𝟙 _ := by
  subst h
  apply InfinityCat.mapOver.hom_ext
  rw [InfinityCat.mapOver.whiskerLeft_precomp_ev, id_whiskerRight, MonoidalCategory.whiskerLeft_id]

/-- Restrictions compose. -/
theorem precomp_comp {π : T ⟶ B} {πS : S ⟶ B} {R : SSet.{u}} {πR : R ⟶ B} (p : W ⟶ B) (i : S ⟶ T)
    (hi : i ≫ π = πS) (j : R ⟶ S) (hj : j ≫ πS = πR) :
    InfinityCat.mapOver.precomp i hi p ≫ InfinityCat.mapOver.precomp j hj p =
      InfinityCat.mapOver.precomp (j ≫ i) (by rw [Category.assoc, hi, hj]) p := by
  apply InfinityCat.mapOver.hom_ext
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
    InfinityCat.mapOver.whiskerLeft_precomp_ev, whisker_exchange_assoc,
    InfinityCat.mapOver.whiskerLeft_precomp_ev, InfinityCat.mapOver.whiskerLeft_precomp_ev,
    comp_whiskerRight, Category.assoc]

/-- **A map with a vertical deformation retraction induces a weak equivalence on maps.** -/
theorem isWeakEquivalence_precomp_of_deformation {π : T ⟶ B} {πS : S ⟶ B} (p : W ⟶ B) (i : S ⟶ T)
    (hi : i ≫ π = πS) (r : T ⟶ S) (hrπ : r ≫ πS = π) (hr : i ≫ r = 𝟙 S) (H : T ⊗ Δ[1] ⟶ T)
    (h₀ : ι₀ ≫ H = 𝟙 T) (h₁ : ι₁ ≫ H = r ≫ i) (hπ : H ≫ π = fst _ _ ≫ π) :
    HigherCat.IsWeakEquivalence (InfinityCat.mapOver.precomp i hi p) := by
  obtain ⟨K⟩ := exists_homotopy_precomp p (Category.id_comp π)
    (by rw [Category.assoc, hi, hrπ]) H h₀ h₁ hπ
  rw [precomp_id p (𝟙 T) _ rfl] at K
  refine HigherCat.isWeakEquivalence_of_homotopyInverse _
    (InfinityCat.mapOver.precomp r hrπ p) ?_ ?_
  · rw [precomp_comp]
    exact (HigherCat.HomotopyClass.mk_eq_of_homotopy K).symm
  · rw [precomp_comp, precomp_id p (i ≫ r) _ hr]

/-- **Currying.** For a left fibration `q`, maps over the base out of the triples restrict by a
weak equivalence to maps out of the pairs. -/
theorem isWeakEquivalence_precomp_constTriple {Z : SSet.{u}} (q : T ⟶ B) (hq : leftFibrations q)
    (z : Z ⟶ B) (p : W ⟶ B) :
    HigherCat.IsWeakEquivalence
      (InfinityCat.mapOver.precomp (constTriple q z) (constTriple_hom q z) p) := by
  obtain ⟨r, H, hr, her, h₀, h₁, hH⟩ := exists_deformation q z hq
  exact isWeakEquivalence_precomp_of_deformation p _ _ r hr her H h₀ h₁ hH

end SSet.ArrowRetraction
