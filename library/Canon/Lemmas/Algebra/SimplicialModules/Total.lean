import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Exact.Basic
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.AlgebraicTopology.SimplicialObject.Basic

/-!
# Totalization of simplicial modules with a differential

A simplicial module with a differential has a total differential on the sum of its levels: the
alternating sum of the faces and the differential with the sign of the level.

## Main definitions

* `SimplicialDifferential.faceSum K p`, `SimplicialDifferential.totalMap K d`.
* `SimplicialDifferential.IsKFlat d ε`: tensor products with exact modules stay exact.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory DirectSum

namespace SimplicialDifferential

variable {A : SimplicialObject CommRingCat.{u}}
  (K : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat))

/-- The alternating sum of the faces of an element of the level `p + 1`. -/
noncomputable def faceSum (p : ℕ) : K.obj (op ⦋p + 1⦌) →+ K.obj (op ⦋p⦌) :=
  ∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) • (K.presheaf.map (SimplexCategory.δ i).op).hom

/-- The total differential: the faces, plus the differential with the sign of the level. -/
noncomputable def totalMap (d : K ⟶ K) :
    (⨁ p : ℕ, K.obj (op ⦋p⦌)) →+ ⨁ p : ℕ, K.obj (op ⦋p⦌) :=
  DirectSum.toAddMonoid fun p => ((-1 : ℤ) ^ p) •
      (DirectSum.of (fun p : ℕ => K.obj (op ⦋p⦌)) p).comp (d.app (op ⦋p⦌)).hom.toAddMonoidHom +
    match p with
    | 0 => 0
    | q + 1 => (DirectSum.of (fun p : ℕ => K.obj (op ⦋p⦌)) q).comp (faceSum K q)

/-- The components of the total differential. -/
theorem totalMap_apply (d : K ⟶ K) (x : ⨁ p : ℕ, K.obj (op ⦋p⦌)) (p : ℕ) :
    totalMap K d x p = ((-1 : ℤ) ^ p) • d.app (op ⦋p⦌) (x p) + faceSum K p (x (p + 1)) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of q y =>
    rw [totalMap, DirectSum.toAddMonoid_of, AddMonoidHom.add_apply]
    cases q with
    | zero =>
      rcases eq_or_ne p 0 with rfl | hp
      · simp [DirectSum.of_eq_of_ne _ _ _ (Nat.succ_ne_zero 0)]
      · simp [DirectSum.of_eq_of_ne _ _ _ hp, DirectSum.of_eq_of_ne _ _ _ (Nat.succ_ne_zero p)]
    | succ q =>
      simp only [AddMonoidHom.smul_apply, AddMonoidHom.comp_apply, DirectSum.add_apply,
        DirectSum.smul_apply, LinearMap.toAddMonoidHom_coe]
      congr 1
      · rcases eq_or_ne p (q + 1) with rfl | hp
        · simp
        · simp [DirectSum.of_eq_of_ne _ _ _ hp]
      · rcases eq_or_ne p q with rfl | hp
        · simp
        · simp [DirectSum.of_eq_of_ne _ _ _ hp,
            DirectSum.of_eq_of_ne _ _ _ (show p + 1 ≠ q + 1 by omega)]
  | add x y hx hy =>
    simp only [map_add, DirectSum.add_apply, hx, hy, smul_add]
    abel

theorem faceSum_apply (p : ℕ) (x : K.obj (op ⦋p + 1⦌)) :
    faceSum K p x = ∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) • K.map (SimplexCategory.δ i).op x :=
  AddMonoidHom.finsetSum_apply (fun i : Fin (p + 2) =>
    ((-1 : ℤ) ^ (i : ℕ)) • (K.presheaf.map (SimplexCategory.δ i).op).hom) _ x

theorem faceSum_eq_objD (p : ℕ) :
    faceSum K p = (AlgebraicTopology.AlternatingFaceMapComplex.objD K.presheaf p).hom := by
  let e : (K.presheaf.obj (op ⦋p + 1⦌) ⟶ K.presheaf.obj (op ⦋p⦌)) →+
      (K.presheaf.obj (op ⦋p + 1⦌) →+ K.presheaf.obj (op ⦋p⦌)) :=
    AddMonoidHom.mk' AddCommGrpCat.Hom.hom fun _ _ => rfl
  exact ((map_sum e _ Finset.univ).trans (Finset.sum_congr rfl fun i _ => map_zsmul e _ _)).symm

/-- Two alternating sums of faces compose to zero. -/
theorem faceSum_faceSum (p : ℕ) (x : K.obj (op ⦋p + 1 + 1⦌)) :
    faceSum K p (faceSum K (p + 1) x) = 0 := by
  rw [faceSum_eq_objD, faceSum_eq_objD]
  exact ConcreteCategory.congr_hom
    (AlgebraicTopology.AlternatingFaceMapComplex.d_squared K.presheaf p) x

/-- Maps of simplicial modules commute with the sums of the faces. -/
theorem app_faceSum {L : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)} (f : K ⟶ L)
    (p : ℕ) (x : K.obj (op ⦋p + 1⦌)) :
    f.app (op ⦋p⦌) (faceSum K p x) = faceSum L p (f.app (op ⦋p + 1⦌) x) := by
  let g : K.obj (op ⦋p⦌) →+ L.obj (op ⦋p⦌) := (f.app (op ⦋p⦌)).hom.toAddMonoidHom
  change g (faceSum K p x) = _
  exact (congrArg g (faceSum_apply K p x)).trans ((map_sum g _ _).trans
    ((Finset.sum_congr rfl fun i _ => (map_zsmul g _ _).trans
      (congrArg _ (PresheafOfModules.naturality_apply f (SimplexCategory.δ i).op x))).trans
        (faceSum_apply L p _).symm))

/-- The total differential has square zero. -/
theorem totalMap_totalMap (d : K ⟶ K) (hd : d ≫ d = 0) (x : ⨁ p : ℕ, K.obj (op ⦋p⦌)) :
    totalMap K d (totalMap K d x) = 0 := by
  refine DFinsupp.ext fun p => ?_
  have hdd : ∀ y : K.obj (op ⦋p⦌), d.app (op ⦋p⦌) (d.app (op ⦋p⦌) y) = 0 := fun y =>
    congrArg (fun f : K ⟶ K => f.app (op ⦋p⦌) y) hd
  rw [totalMap_apply, totalMap_apply, totalMap_apply]
  simp only [map_add, map_zsmul, hdd, smul_zero, zero_add, faceSum_faceSum, add_zero,
    app_faceSum, smul_smul, DFinsupp.zero_apply]
  rw [← add_smul, pow_succ]
  simp

/-- The map of totalizations of a map of simplicial modules. -/
noncomputable def totalHom {L : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)}
    (f : K ⟶ L) : (⨁ p : ℕ, K.obj (op ⦋p⦌)) →+ ⨁ p : ℕ, L.obj (op ⦋p⦌) :=
  DirectSum.map fun p => (f.app (op ⦋p⦌)).hom.toAddMonoidHom

theorem totalHom_apply {L : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)} (f : K ⟶ L)
    (x : ⨁ p : ℕ, K.obj (op ⦋p⦌)) (p : ℕ) : totalHom K f x p = f.app (op ⦋p⦌) (x p) := by
  simp [totalHom]

/-- The map of totalizations commutes with the total differentials. -/
theorem totalHom_totalMap {L : PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)}
    (f : K ⟶ L) (d : K ⟶ K) (d' : L ⟶ L) (h : d ≫ f = f ≫ d') (x : ⨁ p : ℕ, K.obj (op ⦋p⦌)) :
    totalHom K f (totalMap K d x) = totalMap L d' (totalHom K f x) := by
  refine DFinsupp.ext fun p => ?_
  rw [totalHom_apply, totalMap_apply, totalMap_apply, totalHom_apply, totalHom_apply, map_add,
    map_zsmul, app_faceSum]
  exact congrArg (· + _) (congrArg (((-1 : ℤ) ^ p) • ·)
    (congrArg (fun g : K ⟶ L => g.app (op ⦋p⦌) (x p)) h))

/-- A module with a differential `d` and a sign `ε` is K-flat when its tensor products with exact
modules with differential are exact. -/
def IsKFlat {R : Type u} [CommRing R] {C : ModuleCat.{u} R} (d ε : C ⟶ C) : Prop :=
  ∀ (M : ModuleCat.{u} R) (t : M ⟶ M), Function.Exact t t →
    Function.Exact (d ▷ M + ε ⊗ₘ t : C ⊗ M ⟶ C ⊗ M) (d ▷ M + ε ⊗ₘ t : C ⊗ M ⟶ C ⊗ M)

end SimplicialDifferential
