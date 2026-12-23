import Canon.AlgebraicTopology.Spectrum.Moore
import Mathlib.Data.PNat.Defs


universe v u

open CategoryTheory Limits MonoidalCategory

namespace CategoryTheory.Pretriangulated

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [MonoidalCategory C]

def IsVSelfMap (K : ℕ → C) (k : ℕ) {X : C} {d : ℤ} (v : X⟦d⟧ ⟶ X) : Prop :=
  (∀ n : ℤ, Function.Bijective fun a : (𝟙_ C)⟦n⟧ ⟶ K k ⊗ X⟦d⟧ => a ≫ K k ◁ v) ∧
    ∀ m : ℕ, m ≠ k → ∃ N : ℕ, ∀ (n : ℤ) (a : (𝟙_ C)⟦n⟧ ⟶ K m ⊗ X),
      a ≫ K m ◁ ((shiftFunctorZero' C (-(((0 : ℕ) : ℤ) * d)) (by simp)).inv.app X ≫
        (Functor.ofSequence (selfMapTelescopeMap v)).map (homOfLE N.zero_le)) = 0

def vSelfMapDegree (p k : ℕ) (j : ℕ+) : ℤ :=
  ((j : ℕ) : ℤ) * (2 * ((p : ℤ) ^ k - 1))

structure GeneralizedMooreSpectrum (K : ℕ → C) (p : ℕ) [Fact p.Prime] {n : ℕ} (i : Fin n → ℕ+)
    where
  obj : Fin (n + 1) → C
  base : obj 0 ≅ 𝟙_ C
  v (k : Fin n) : (obj k.castSucc)⟦vSelfMapDegree p k (i k)⟧ ⟶ obj k.castSucc
  incl (k : Fin n) : obj k.castSucc ⟶ obj k.succ
  bdry (k : Fin n) : obj k.succ ⟶ (obj k.castSucc)⟦vSelfMapDegree p k (i k)⟧⟦(1 : ℤ)⟧
  distinguished (k : Fin n) : Triangle.mk (v k) (incl k) (bdry k) ∈ distTriang C
  v_zero (h : 0 < n) : (shiftFunctorZero' C _ (by simp [vSelfMapDegree])).inv.app _ ≫ v ⟨0, h⟩ =
    ((p : ℤ) ^ (i ⟨0, h⟩ : ℕ)) • 𝟙 _
  isVSelfMap (k : Fin n) (hk : (k : ℕ) ≠ 0) : IsVSelfMap K k (v k)

structure MooreSpectrumM14 (K : ℕ → C) where
  moore : MooreSpectrum C 2 1
  v : moore.obj⟦(8 : ℤ)⟧ ⟶ moore.obj
  isVSelfMap : IsVSelfMap K 1 v
  obj : C
  incl : moore.obj ⟶ obj
  bdry : obj ⟶ moore.obj⟦(8 : ℤ)⟧⟦(1 : ℤ)⟧
  distinguished : Triangle.mk v incl bdry ∈ distTriang C

structure MooreSpectrumM14.V2SelfMap {K : ℕ → C} (M : MooreSpectrumM14 K) where
  v : M.obj⟦(192 : ℤ)⟧ ⟶ M.obj
  isVSelfMap : IsVSelfMap K 2 v

structure MooreSpectrumM1432 (K : ℕ → C) where
  toM14 : MooreSpectrumM14 K
  v₂ : toM14.V2SelfMap
  obj : C
  incl : toM14.obj ⟶ obj
  bdry : obj ⟶ toM14.obj⟦(192 : ℤ)⟧⟦(1 : ℤ)⟧
  distinguished : Triangle.mk v₂.v incl bdry ∈ distTriang C

end CategoryTheory.Pretriangulated
