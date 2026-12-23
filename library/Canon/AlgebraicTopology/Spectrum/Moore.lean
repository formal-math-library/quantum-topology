import Canon.AlgebraicTopology.Spectrum.Completion
import Canon.CategoryTheory.Triangulated.HomotopyColimit
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Monoidal.Closed.Basic


universe w v u

open CategoryTheory Limits MonoidalCategory

namespace CategoryTheory.Pretriangulated

variable (C : Type u) [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]

structure EilenbergMacLaneObject (A : Type w) [AddCommGroup A] where
  obj : C
  homotopyZero : ((𝟙_ C) ⟶ obj) ≃+ A
  subsingleton_homotopy (k : ℤ) : k ≠ 0 → Subsingleton ((𝟙_ C)⟦k⟧ ⟶ obj)

variable {C}

def EilenbergMacLaneObject.unit {A : Type w} [AddCommGroupWithOne A]
    (H : EilenbergMacLaneObject C A) : 𝟙_ C ⟶ H.obj :=
  H.homotopyZero.symm 1

variable (C) in
structure RatModIntMooreSpectrum (H : EilenbergMacLaneObject C ℚ) where
  obj : C
  quot : H.obj ⟶ obj
  bdry : obj ⟶ (𝟙_ C)⟦(1 : ℤ)⟧
  distinguished : Triangle.mk H.unit quot bdry ∈ distTriang C

namespace RatModIntMooreSpectrum

variable [MonoidalClosed C] {H : EilenbergMacLaneObject C ℚ} (M : RatModIntMooreSpectrum C H)

abbrev profiniteCompletion : C ⥤ C :=
  shiftFunctor C (1 : ℤ) ⋙ ihom M.obj

def completionMap (e : shiftFunctor C (1 : ℤ) ≅ tensorLeft ((𝟙_ C)⟦(1 : ℤ)⟧)) (X : C) :
    X ⟶ M.profiniteCompletion.obj X :=
  MonoidalClosed.curry (M.bdry ▷ X ≫ e.inv.app X)

end RatModIntMooreSpectrum

section Telescope

variable {X : C} {d : ℤ}

def selfMapTelescopeMap (v : X⟦d⟧ ⟶ X) (n : ℕ) :
    X⟦-((n : ℤ) * d)⟧ ⟶ X⟦-(((n + 1 : ℕ) : ℤ) * d)⟧ :=
  (shiftFunctorAdd' C d (-(((n + 1 : ℕ) : ℤ) * d)) (-((n : ℤ) * d)) (by
      rw [Nat.cast_succ, add_one_mul, neg_add, add_left_comm, add_neg_cancel, add_zero])).hom.app
    X ≫ v⟦-(((n + 1 : ℕ) : ℤ) * d)⟧'

variable [HasCoproductsOfShape ℕ C]

structure SelfMapTelescope (v : X⟦d⟧ ⟶ X) where
  obj : C
  incl (n : ℕ) : X⟦-((n : ℤ) * d)⟧ ⟶ obj
  isHomotopyColimit : IsHomotopyColimit (selfMapTelescopeMap v) incl

structure MooreSpectrum.V1Telescope {p : ℕ} [Fact p.Prime] (M : MooreSpectrum C p 1)
    (_hp : Odd p) (v₁ : M.obj⟦2 * (p : ℤ) - 2⟧ ⟶ M.obj) extends SelfMapTelescope v₁ where
  iterate_ne_zero (n : ℕ) :
    (Functor.ofSequence (selfMapTelescopeMap v₁)).map (homOfLE n.zero_le) ≠ 0

end Telescope

noncomputable def generalizedEilenbergMacLane [HasProductsOfShape ℤ C] (V : ℤ → Type w)
    [∀ n, AddCommGroup (V n)] (H : ∀ n, EilenbergMacLaneObject C (V n)) : C :=
  ∏ᶜ fun n : ℤ => (H n).obj⟦n⟧

end CategoryTheory.Pretriangulated
