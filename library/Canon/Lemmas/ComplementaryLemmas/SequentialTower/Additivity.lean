import Canon.Lemmas.ComplementaryLemmas.SequentialTower.SpectralObject
import Canon.Lemmas.StableHomotopy.HomotopyGroupCommGrpAdditive

/-!
# Homotopy groups of finite products of spectra

A map into a finite power of a spectrum induces on homotopy groups the sum of the maps that its
components induce.
-/

universe u

open CategoryTheory SequentialSpectrum

noncomputable section

namespace ComplementaryLemmas.SequentialTower

/-- The zero map of spectra induces the zero homomorphism of homotopy groups. -/
theorem group_map_zero (k : ℤ) (X Y : SequentialSpectrum.{u}) : (group k).map (0 : X ⟶ Y) = 0 := by
  ext x
  refine Eq.trans ?_ (hoHomotopyGroupCommGrp_map_zero (toHomotopyCategory.obj X)
    (toHomotopyCategory.obj Y) k x)
  rw [← toHomotopyCategory.map_zero X Y]
  rfl

/-- A weak equivalence of spectra induces isomorphisms of homotopy groups. -/
theorem isIso_group_map (k : ℤ) {X Y : SequentialSpectrum.{u}} {f : X ⟶ Y}
    (h : weakEquivalences f) : IsIso ((group k).map f) :=
  (ConcreteCategory.isIso_iff_bijective _).2 (h k)

variable {J : Type} [Finite J] {X : J → SequentialSpectrum.{u}}

/-- A homomorphism to a homotopy group of a finite product is determined by its components. -/
theorem group_pi_hom_ext {k : ℤ} {A : AddCommGrpCat.{u}} {f g : A ⟶ (group k).obj (pi X)}
    (h : ∀ j, f ≫ (group k).map (piProj X j) = g ≫ (group k).map (piProj X j)) : f = g := by
  ext x
  exact homotopyGroupMap_piProj_injective X k fun j => ConcreteCategory.congr_hom (h j) x

/-- The inclusion of a factor in a power of a spectrum. -/
def single {J : Type} [DecidableEq J] (L : SequentialSpectrum.{u}) (j : J) :
    L ⟶ pi fun _ : J => L :=
  piLift fun i => if i = j then 𝟙 L else 0

section

variable {J : Type} [DecidableEq J] (L : SequentialSpectrum.{u}) {n : ℕ} (x : L.space n)

/-- The inclusion of a factor is the identity in the coordinate of this factor. -/
theorem single_app_self (j : J) : Hom.app (single L j) n x j = x :=
  congrArg (fun φ : L ⟶ L => Hom.app φ n x) (if_pos (rfl : j = j))

/-- The inclusion of a factor is constant in the coordinates of the other factors. -/
theorem single_app_of_ne {i j : J} (h : i ≠ j) : Hom.app (single L j) n x i = L.base n :=
  congrArg (fun φ : L ⟶ L => Hom.app φ n x) (if_neg h)

end

/-- A map into a finite power of a spectrum induces the sum of the maps that its components
induce. -/
theorem group_map_piLift {J : Type} [Fintype J] [DecidableEq J] {A L : SequentialSpectrum.{u}}
    (k : ℤ) (φ : J → (A ⟶ L)) : (group k).map (piLift φ) =
      ∑ j, (group k).map (φ j) ≫ (group k).map (single L j) := by
  refine group_pi_hom_ext fun i => ?_
  rw [← Functor.map_comp, piLift_piProj, Preadditive.sum_comp, Finset.sum_eq_single i]
  · rw [Category.assoc, ← Functor.map_comp, single, piLift_piProj, if_pos rfl,
      CategoryTheory.Functor.map_id, Category.comp_id]
  · intro j _ hj
    rw [Category.assoc, ← Functor.map_comp, single, piLift_piProj, if_neg hj.symm, group_map_zero,
      Limits.comp_zero]
  · exact fun h => (h (Finset.mem_univ i)).elim

end ComplementaryLemmas.SequentialTower
