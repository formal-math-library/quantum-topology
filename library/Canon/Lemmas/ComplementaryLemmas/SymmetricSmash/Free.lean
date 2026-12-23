import Canon.Lemmas.ComplementaryLemmas.SymmetricSmash.Colimits
import Canon.Lemmas.ComplementaryLemmas.SymmetricSmash.Elements

/-!
# Free symmetric spectra of simplicial sets

The functor that takes level `n` of a symmetric spectrum has a left adjoint: the free symmetric
spectrum on a simplicial set in level `n`.

## Main definitions

* `ComplementaryLemmas.SymmetricSmash.freeSpectrum`: the free symmetric spectrum.

## Main results

* `ComplementaryLemmas.SymmetricSmash.isRightAdjoint_levelFunctor`: levels have left adjoints.
-/

universe u

open CategoryTheory Simplicial
open SSet.SymmetricSpectrum

noncomputable section

namespace ComplementaryLemmas.SymmetricSmash

namespace Free

/-- The words that generate the free symmetric spectrum on the simplicial set `K` in level `n`: base
points, simplices of `K`, permutations and structure maps. -/
inductive Word (K : SSet.{u}) (n : ℕ) (k : SimplexCategoryᵒᵖ) : ℕ → Type u
  /-- A base point. -/
  | base (m : ℕ) : Word K n k m
  /-- A simplex of `K`. -/
  | of (x : K.obj k) : Word K n k n
  /-- A permutation, applied to a word. -/
  | act {m : ℕ} (γ : Equiv.Perm (Fin m)) (w : Word K n k m) : Word K n k m
  /-- A structure map, applied to a word. -/
  | σ {m : ℕ} (w : Word K n k m) (t : (Δ[1] : SSet.{u}).obj k) : Word K n k (m + 1)

variable {K : SSet.{u}} {n m : ℕ} {k k' : SimplexCategoryᵒᵖ} {Z : SSet.SymmetricSpectrum.{u}}

/-- The simplicial operators on words. -/
def Word.map (θ : k ⟶ k') {m : ℕ} (w : Word K n k m) : Word K n k' m :=
  match w with
  | .base m => .base m
  | .of x => .of (K.map θ x)
  | .act γ w => .act γ (w.map θ)
  | .σ w t => .σ (w.map θ) ((Δ[1] : SSet.{u}).map θ t)

/-- The value of a word in a symmetric spectrum with a map of `K` to its level `n`. -/
def Word.value (f : K ⟶ Z.X n) {m : ℕ} (w : Word K n k m) : (Z.X m).obj k :=
  match w with
  | .base m => pt Z m k
  | .of x => f.app k x
  | .act γ w => mv γ (w.value f)
  | .σ w t => st (w.value f) t

/-- The value of words commutes with the simplicial operators. -/
theorem Word.value_map (f : K ⟶ Z.X n) (θ : k ⟶ k') (w : Word K n k m) :
    (w.map θ).value f = (Z.X m).map θ (w.value f) := by
  induction w with
  | base m => exact (map_pt θ).symm
  | of x => exact (map_app f θ x).symm
  | act γ w ih => exact (congrArg (mv γ) ih).trans (map_mv γ θ _).symm
  | σ w t ih => exact (congrArg (st · _) ih).trans (map_st θ _ t).symm

/-- Two words are identified when they have the same value in every symmetric spectrum. -/
def Rel (K : SSet.{u}) (n : ℕ) (k : SimplexCategoryᵒᵖ) (m : ℕ) (v w : Word K n k m) : Prop :=
  ∀ (Z : SSet.SymmetricSpectrum.{u}) (f : K ⟶ Z.X n), v.value f = w.value f

/-- Level `m` of the free symmetric spectrum. -/
def level (K : SSet.{u}) (n m : ℕ) : SSet.{u} where
  obj k := Quot (Rel K n k m)
  map θ := TypeCat.ofHom (Quot.map (Word.map θ) fun v w h Z f => by
    rw [Word.value_map, Word.value_map, h Z f])
  map_id k := ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind
    exact Quot.sound fun Z f => by rw [Word.value_map]; simp
  map_comp θ θ' := ConcreteCategory.hom_ext _ _ fun x => by
    induction x using Quot.ind
    exact Quot.sound fun Z f => by rw [Word.value_map, Word.value_map, Word.value_map]; simp

/-- The operations of the free symmetric spectrum. -/
def elements (K : SSet.{u}) (n : ℕ) : Elements.{u} where
  X := level K n
  pt m _ := Quot.mk _ (.base m)
  ac γ := Quot.map (Word.act γ) fun _ _ h Z f => congrArg (mv γ) (h Z f)
  st x t := Quot.map (Word.σ · t) (fun _ _ h Z f => congrArg (SymmetricSmash.st · t) (h Z f)) x
  map_pt _ _ _ _ := rfl
  map_ac _ _ _ _ _ x := by induction x using Quot.ind; rfl
  map_st _ _ _ _ x _ := by induction x using Quot.ind; rfl
  ac_one _ _ x := by
    induction x using Quot.ind
    exact Quot.sound fun _ _ => mv_refl _
  ac_mul _ _ γ δ x := by
    induction x using Quot.ind
    exact Quot.sound fun _ _ => (mv_mv δ γ _).symm
  ac_pt _ _ γ := Quot.sound fun _ _ => mv_pt γ
  st_pt _ _ t := Quot.sound fun _ _ => st_pt t
  st_boundary _ _ x _ ht := by
    induction x using Quot.ind
    exact Quot.sound fun _ _ => st_boundary _ ht
  st_ac _ _ γ x t := by
    induction x using Quot.ind
    exact Quot.sound fun _ _ => st_mv γ _ t
  st_st _ _ x s t := by
    induction x using Quot.ind
    exact Quot.sound fun _ _ => st_st _ s t

end Free

/-- The free symmetric spectrum on the simplicial set `K` in level `n`. -/
def freeSpectrum (K : SSet.{u}) (n : ℕ) : SSet.SymmetricSpectrum.{u} :=
  (Free.elements K n).spectrum

/-- Maps out of the free symmetric spectrum on `K` in level `n` are maps of `K` to level `n`. -/
def freeHomEquiv (K : SSet.{u}) (n : ℕ) (Z : SSet.SymmetricSpectrum.{u}) :
    (freeSpectrum K n ⟶ Z) ≃ (K ⟶ (levelFunctor n).obj Z) where
  toFun φ :=
    { app k := TypeCat.ofHom fun x => (Hom.app φ n).app k (Quot.mk _ (.of x))
      naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun x =>
        (map_app (Hom.app φ n) θ (Quot.mk _ (.of x))).symm }
  invFun f := homOf (fun _ _ => Quot.lift (Free.Word.value f) fun _ _ h => h Z f)
    (fun _ _ _ θ x => by
      induction x using Quot.ind
      exact (Free.Word.value_map f θ _).symm)
    (fun _ _ => rfl)
    (fun _ _ _ x => by induction x using Quot.ind; rfl)
    (fun _ _ x _ => by induction x using Quot.ind; rfl)
  left_inv φ := hom_ext_app fun m k x => by
    induction x using Quot.ind with | mk w
    induction w with
    | base m => exact (hom_pt φ m k).symm
    | of x => rfl
    | act γ w ih => exact (congrArg (mv γ) ih).trans (hom_mv φ γ _).symm
    | σ w t ih => exact (congrArg (st · t) ih).trans (hom_st φ _ t).symm
  right_inv f := rfl

/-- The functor that takes a level of a symmetric spectrum has a left adjoint. -/
instance isRightAdjoint_levelFunctor (n : ℕ) : (levelFunctor.{u} n).IsRightAdjoint :=
  (Adjunction.adjunctionOfEquivLeft (fun K Z => freeHomEquiv K n Z)
    fun _ _ _ _ _ => rfl).isRightAdjoint

end ComplementaryLemmas.SymmetricSmash
