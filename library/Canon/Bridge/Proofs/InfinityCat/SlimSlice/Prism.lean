import Canon.Bridge.Proofs.InfinityCat.SlimSlice.CylinderHomotopy
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.RelativeJoin.Fill

/-!
# Homotopies read off natural families on cylinders over joins

A natural family of maps on the cylinders over the joins gives homotopies of cylinders on
`(K ⊗ Δ[n]) ⊗ Δ[1]`: the level and the time of the homotopy choose the kind of the vertex of the
cylinder over the join.

## Main definitions

* `InfinityCat.prismHomotopy g φ`: the homotopy of a choice `φ` of kinds.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open Canon.RelativeJoin

variable {K Y : SSet.{u}} {n : ℕ}

/-- The four kinds of vertices of the cylinder over a join with a given coordinate and value: at
level `0` over the first value, at levels `0` and `1` over the value, and at the bottom. -/
def kindPos {m : ℕ} (j : Fin (m + 1)) (i : Fin (n + 1)) : Fin 4 → Pos m n
  | 0 => .up j 0 0
  | 1 => .up j i 0
  | 2 => .up j i 1
  | 3 => .bot i

/-- The kinds are monotone. -/
theorem kindPos_mono {m : ℕ} {j j' : Fin (m + 1)} (hj : j ≤ j') {i i' : Fin (n + 1)} (hi : i ≤ i')
    {k k' : Fin 4} (hk : k ≤ k') : kindPos j i k ≤ kindPos j' i' k' := by
  match k, k', hk with
  | 0, 0, _ => exact ⟨hj, le_rfl, le_rfl⟩
  | 0, 1, _ => exact ⟨hj, Fin.zero_le _, le_rfl⟩
  | 0, 2, _ => exact ⟨hj, Fin.zero_le _, Fin.zero_le _⟩
  | 0, 3, _ => exact Fin.zero_le i'
  | 1, 1, _ => exact ⟨hj, hi, le_rfl⟩
  | 1, 2, _ => exact ⟨hj, hi, Fin.zero_le _⟩
  | 1, 3, _ => exact hi
  | 2, 2, _ => exact ⟨hj, hi, le_rfl⟩
  | 2, 3, _ => exact hi
  | 3, 3, _ => exact hi
  | 1, 0, h | 2, 0, h | 2, 1, h | 3, 0, h | 3, 1, h | 3, 2, h => exact absurd h (by decide)

/-- The kinds are natural in the left part. -/
theorem mapPos_kindPos {a b : SimplexCategory} (f : a ⟶ b) (j : Fin (a.len + 1))
    (i : Fin (n + 1)) (k : Fin 4) :
    Pos.mapPos f (kindPos j i k) = kindPos (f.toOrderHom j) i k := by
  match k with
  | 0 | 1 | 2 | 3 => rfl

/-- The chain of given values, levels and times for a choice of kinds. -/
def kindChain (φ : Fin 2 × Fin 2 →o Fin 4) {a : SimplexCategory} (s : a ⟶ ⦋n⦌) (t e : a ⟶ ⦋1⦌) :
    Chain a.len n (op a) :=
  (show Monotone fun l : Fin (a.len + 1) ↦
      kindPos l (s.toOrderHom l) (φ (t.toOrderHom l, e.toOrderHom l)) from
    fun _ _ h ↦ kindPos_mono h (s.toOrderHom.monotone h)
      (φ.monotone ⟨t.toOrderHom.monotone h, e.toOrderHom.monotone h⟩)).functor

/-- The vertices of the chain. -/
theorem vert_kindChain (φ : Fin 2 × Fin 2 →o Fin 4) {a : SimplexCategory} (s : a ⟶ ⦋n⦌)
    (t e : a ⟶ ⦋1⦌) (l : Fin (a.len + 1)) :
    vert (kindChain φ s t e) l =
      kindPos l (s.toOrderHom l) (φ (t.toOrderHom l, e.toOrderHom l)) :=
  rfl

/-- The homotopy given by a natural family and a choice of kinds. -/
def prismHomotopy (g : K ⟶ mapsFrom (cylinders n) Y) (φ : Fin 2 × Fin 2 →o Fin 4) :
    Δ[1] ⊗ ((K ⊗ Δ[n]) ⊗ Δ[1]) ⟶ Y where
  app a := ↾fun q ↦ (g.app a q.2.1.1).app a ⟨kindChain φ (stdSimplex.objEquiv q.2.1.2)
    (stdSimplex.objEquiv q.2.2) (stdSimplex.objEquiv q.1)⟩
  naturality a b f := ConcreteCategory.hom_ext _ _ fun q ↦ by
    show (g.app b (K.map f q.2.1.1)).app b ⟨kindChain φ (f.unop ≫ stdSimplex.objEquiv q.2.1.2)
        (f.unop ≫ stdSimplex.objEquiv q.2.2) (f.unop ≫ stdSimplex.objEquiv q.1)⟩ =
      Y.map f ((g.app a q.2.1.1).app a ⟨kindChain φ _ _ _⟩)
    rw [NatTrans.naturality_apply g f q.2.1.1]
    refine Eq.trans ?_ (NatTrans.naturality_apply (g.app a q.2.1.1) f _)
    refine congrArg (fun y ↦ (g.app a q.2.1.1).app b ⟨y⟩) (chain_ext fun l ↦ ?_)
    exact mapPos_kindPos f.unop l _ _

/-- The value of the homotopy of a choice of kinds. -/
theorem prismHomotopy_app (g : K ⟶ mapsFrom (cylinders n) Y) (φ : Fin 2 × Fin 2 →o Fin 4)
    (a : SimplexCategoryᵒᵖ) (κ : K.obj a) (s : a.unop ⟶ ⦋n⦌) (t e : a.unop ⟶ ⦋1⦌) :
    (prismHomotopy g φ).app a (stdSimplex.objEquiv.symm e,
        ((κ, stdSimplex.objEquiv.symm s), stdSimplex.objEquiv.symm t)) =
      (g.app a κ).app a ⟨kindChain φ s t e⟩ := by
  show (g.app a κ).app a ⟨kindChain φ (stdSimplex.objEquiv.{u} (stdSimplex.objEquiv.symm s))
    (stdSimplex.objEquiv.{u} (stdSimplex.objEquiv.symm t))
    (stdSimplex.objEquiv.{u} (stdSimplex.objEquiv.symm e))⟩ = _
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The kinds from the cylinder to the middle. -/
def fromCylinder : Fin 2 × Fin 2 →o Fin 4 :=
  ⟨fun x ↦ if x.1 = 0 then 1 else if x.2 = 0 then 2 else 3, by decide⟩

/-- The kinds from the collapse to the middle. -/
def fromCollapse : Fin 2 × Fin 2 →o Fin 4 :=
  ⟨fun x ↦ if x.1 = 0 then (if x.2 = 0 then 0 else 2) else 3, by decide⟩

/-- A value at level `t` before the homotopy from the cylinder. -/
theorem fromCylinder_cases (t e : Fin 2) :
    (t = 0 ∧ fromCylinder (t, e) = 1) ∨ (t = 1 ∧ e = 0 ∧ fromCylinder (t, e) = 2) ∨
      (t = 1 ∧ e = 1 ∧ fromCylinder (t, e) = 3) := by
  revert t e
  decide

/-- A value at level `t` during the homotopy from the collapse. -/
theorem fromCollapse_cases (t e : Fin 2) :
    (t = 0 ∧ e = 0 ∧ fromCollapse (t, e) = 0) ∨ (t = 0 ∧ e = 1 ∧ fromCollapse (t, e) = 2) ∨
      (t = 1 ∧ fromCollapse (t, e) = 3) := by
  revert t e
  decide

end InfinityCat
