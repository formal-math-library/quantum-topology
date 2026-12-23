import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.Algebra.Module.Submodule.RestrictScalars
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

noncomputable section

open Pointwise

namespace Topology

/-- A closed disk in `X` centred at `x`: an embedding of the closed unit disk of `ℂ` sending `0`
to `x` whose open interior `D°` has open image.
See more: ben-zvi-nadler-betti, §4.5, unnumbered.
Catalogue: rt-con-punctured-topological-surface-s-x-d. -/
structure EmbeddedDisk (X : Type*) [TopologicalSpace X] (x : X) where
  /-- The embedding of the closed unit disk. -/
  toFun : Metric.closedBall (0 : ℂ) 1 → X
  isEmbedding : IsEmbedding toFun
  map_center : toFun ⟨0, Metric.mem_closedBall_self zero_le_one⟩ = x
  isOpen_interior : IsOpen (toFun '' ((↑) ⁻¹' Metric.ball (0 : ℂ) 1))

/-- The punctured surface `S = X \ D°`: remove the open disk `D°`, keep its boundary circle.
See more: ben-zvi-nadler-betti, §4.5, unnumbered.
Catalogue: rt-con-punctured-topological-surface-s-x-d. -/
def EmbeddedDisk.puncturedSurface {X : Type*} [TopologicalSpace X] {x : X}
    (D : EmbeddedDisk X x) : Set X :=
  (D.toFun '' ((↑) ⁻¹' Metric.ball (0 : ℂ) 1))ᶜ

end Topology

namespace LinearEquiv

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]

/-- The automorphisms unipotent for a flag `F₀ ≤ F₁ ≤ ⋯` (`F₀ = 0`, `F_k = M` in the
source): `g` and `g⁻¹` move each `F_{i+1}` only by `F_i` (⸢strictly upper-triangular⸣).
`N_{k,D_y}` at `A = R⟦t⟧`, `N_{k,D*_y}` at `A = R⸨t⸩`, with `F_i = M_i`.
See more: gaitsgory-vanishing-conjecture, §4.2, unnumbered.
Catalogue: rt-def-unipotent-group-scheme-n-k-d-y-group-indscheme-n-k-d-y. -/
def unipotentSubgroup (F : ℕ →o Submodule A M) : Subgroup (M ≃ₗ[A] M) where
  carrier := {g | ∀ i, ∀ m ∈ F (i + 1), g m - m ∈ F i ∧ g.symm m - m ∈ F i}
  one_mem' {i m} _ := by
    show m - m ∈ F i ∧ m - m ∈ F i
    simp only [sub_self, Submodule.zero_mem, and_self]
  mul_mem' {g h} hg hh i m hm := by
    have up : ∀ y ∈ F (i + 1), ∀ z, z - y ∈ F i → z ∈ F (i + 1) := fun y hy z hz => by
      simpa only [sub_add_cancel] using (F (i + 1)).add_mem (F.monotone (Nat.le_succ i) hz) hy
    have h1 := up m hm _ (hh i m hm).1
    have h2 := up m hm _ (hg i m hm).2
    refine ⟨?_, ?_⟩
    · show g (h m) - m ∈ F i
      simpa only [sub_add_sub_cancel] using (F i).add_mem (hg i _ h1).1 (hh i m hm).1
    · show h.symm (g.symm m) - m ∈ F i
      simpa only [sub_add_sub_cancel] using (F i).add_mem (hh i _ h2).2 (hg i m hm).2
  inv_mem' {g} hg i m hm := ⟨(hg i m hm).2, (hg i m hm).1⟩

end LinearEquiv

section Lattice

variable {O K V : Type*} [CommRing O] [CommRing K] [Algebra O K] [AddCommGroup V] [Module K V]
  [Module O V] [IsScalarTower O K V]

namespace LinearEquiv

/-- `N_{k,D*_y} ∩ Stab(L)` for an `O`-lattice `L ⊆ V`: `N_{k,D_y}` at `L = Λ = M|_{D_y}` (the
automorphisms of `M|_{D*_y}` preserving `M|_{D_y}`) and `N^i_{k,D*_y}` at `L = Λ_i`.
See more: gaitsgory-vanishing-conjecture, §4.2, unnumbered.
Catalogue: rt-def-unipotent-group-scheme-n-k-d-y-group-indscheme-n-k-d-y. -/
def unipotentLatticeStabilizer (F : ℕ →o Submodule K V) (L : Submodule O V) :
    Subgroup (V ≃ₗ[K] V) :=
  unipotentSubgroup F ⊓ MulAction.stabilizer (V ≃ₗ[K] V) (L : Set V)

end LinearEquiv

namespace Submodule

/-- `Λ_i = Σ_j t^{ij} (Λ ∩ F_j)`, the lattice whose stabiliser is `N^i` (split case:
`t^{-iρ̌} N(O) t^{iρ̌}`, entry `(a, b)` with pole of order `≤ i(b - a)`); `Λ_0 = Λ` once
`F_k = V`.
See more: gaitsgory-vanishing-conjecture, §4.2, unnumbered.
Catalogue: rt-def-unipotent-group-scheme-n-k-d-y-group-indscheme-n-k-d-y. -/
def heckeLattice (Λ : Submodule O V) (t : O) (F : ℕ →o Submodule K V) (i : ℕ) :
    Submodule O V :=
  ⨆ j, t ^ (i * j) • (Λ ⊓ (F j).restrictScalars O)

end Submodule

namespace LinearEquiv

/-- `HN^y_k = N_{k,D*_y}/N_{k,D_y}` over the point `(Λ ⊆ V, F)` of `Q^y_k` (the fibre of
`pr_k`).
See more: gaitsgory-vanishing-conjecture, §4.2, unnumbered.
Catalogue: rt-def-hecke-type-ind-scheme-hn-y-k-unipotent-group. -/
abbrev unipotentHecke (F : ℕ →o Submodule K V) (Λ : Submodule O V) : Type _ :=
  unipotentSubgroup F ⧸ (unipotentLatticeStabilizer F Λ).subgroupOf (unipotentSubgroup F)

/-- `HN^{i,y}_k = N^i_{k,D*_y}/N_{k,D_y}` over the point `(Λ ⊆ V, F)` (the fibre of `pr^i_k`).
See more: gaitsgory-vanishing-conjecture, §4.2, unnumbered.
Catalogue: rt-def-hecke-type-ind-scheme-hn-y-k-unipotent-group. -/
abbrev unipotentHeckeFiltration (t : O) (F : ℕ →o Submodule K V) (Λ : Submodule O V)
    (i : ℕ) : Type _ :=
  unipotentLatticeStabilizer F (Λ.heckeLattice t F i) ⧸
    (unipotentLatticeStabilizer F Λ).subgroupOf
      (unipotentLatticeStabilizer F (Λ.heckeLattice t F i))

/-- The inclusion `HN^{i,y}_k → HN^y_k`, `g N_{k,D_y} ↦ g N_{k,D_y}` for `g ∈ N^i_{k,D*_y}`
(`N^i_{k,D*_y} ⊆ N_{k,D*_y}`); `HN^y_k = ⋃_i HN^{i,y}_k` along these maps.
See more: gaitsgory-vanishing-conjecture, §4.2, unnumbered.
Catalogue: rt-def-hecke-type-ind-scheme-hn-y-k-unipotent-group. -/
def unipotentHeckeFiltration.toUnipotentHecke (t : O) (F : ℕ →o Submodule K V)
    (Λ : Submodule O V) (i : ℕ) : unipotentHeckeFiltration t F Λ i → unipotentHecke F Λ :=
  Quotient.map' (Subgroup.inclusion inf_le_left) fun a b h => by
    rw [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf] at h ⊢
    exact h

end LinearEquiv

end Lattice

namespace Matrix.GeneralLinearGroup

variable {O K Λ : Type*} [CommRing O] [CommRing K] [Algebra O K] [Zero Λ] {n : ℕ}

/-- `g O^n ∩ O^n`, read in `O^n`: for `g ∈ GL_n(K)^+` the kernel of `O^n ↠ O^n / g O^n`.
See more: fgkv-geometric-whittaker, §4.1, unnumbered (p. 16).
Catalogue: rt-con-l-e-x-function-coh-n-associated-l-e-m-x. -/
def lattice (g : GL (Fin n) K) : Submodule O (Fin n → O) :=
  (LinearMap.range (((g : Matrix (Fin n) (Fin n) K).mulVecLin.restrictScalars O) ∘ₗ
    (Algebra.linearMap O K).compLeft (Fin n))).comap ((Algebra.linearMap O K).compLeft (Fin n))

open Classical in
/-- `L_{E,x}` on `GL_n(K_x)`: `φ(g O^n)` on `GL_n(K_x)^+` (entries in `O_x`), `0`
elsewhere, where `φ` (the function of the sheaves `L_{E,m,x}`, all `m`) reads a point `O^n/L`
of `Coh_n(x)` on `L`.
See more: fgkv-geometric-whittaker, §4.1, unnumbered (p. 16).
Catalogue: rt-con-l-e-x-function-coh-n-associated-l-e-m-x. -/
def cohFunction (φ : Submodule O (Fin n → O) → Λ) (g : GL (Fin n) K) : Λ :=
  if ∀ i j, (g : Matrix (Fin n) (Fin n) K) i j ∈ Set.range (algebraMap O K) then
    φ (lattice g)
  else 0

end Matrix.GeneralLinearGroup
