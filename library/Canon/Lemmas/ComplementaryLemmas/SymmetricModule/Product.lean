import Canon.AlgebraicTopology.Spectrum.Symmetric.Module
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Products of based maps from spheres under the action on a module

For a right module `M` over a symmetric ring spectrum `R` of spaces, based maps `f : Sᵃ → M_n` and
`g : Sᵇ → R_m` have a geometric product `f·g : S^{a+b} → M_{n+m}`. A based map on `Sᵃ` is given as a
loop on the cube of dimension `a`.

## Main definitions

* `ComplementaryLemmas.SymmetricModule.loopProduct`: the geometric product.
* `ComplementaryLemmas.SymmetricModule.Nullhomotopy`: an extension of a based map over the cone.
* `ComplementaryLemmas.SymmetricModule.Nullhomotopy.mulRight`,
  `ComplementaryLemmas.SymmetricModule.Nullhomotopy.mulLeft`: its products with a based map.
-/

open CategoryTheory OnePoint Topology SymmetricRingSpectrum SymmetricSpectrum
open scoped unitInterval

noncomputable section

universe u

namespace ComplementaryLemmas.SymmetricModule

variable {R : SymmetricRingSpectrum.{u}} (M : R.RightModule)

/-- The pointwise product of maps from a compact Hausdorff space to a module and the ring. -/
def pointwiseProduct {A : Type} [TopologicalSpace A] [CompactSpace A] [T2Space A] {n m k : ℕ}
    (h : n + m = k) (x : C(A, M.M n)) (r : C(A, R.R m)) : C(A, M.M k) :=
  ⟨fun a => M.α n m k h (x a) (r a),
    (M.kcont_α n m k h (i := CompHaus.of (ULift.{u} A)) ⟨fun a => (x a.down, r a.down),
      (x.continuous.comp continuous_uliftDown).prodMk
        (r.continuous.comp continuous_uliftDown)⟩).comp continuous_uliftUp⟩

/-- The first `a` of `a + b` coordinates of a cube. -/
def firstCoords {a b d : ℕ} (h : a + b = d) : C(Fin d → I, Fin a → I) :=
  ⟨fun t i => t (Fin.cast h (Fin.castAdd b i)), by fun_prop⟩

/-- The last `b` of `a + b` coordinates of a cube. -/
def lastCoords {a b d : ℕ} (h : a + b = d) : C(Fin d → I, Fin b → I) :=
  ⟨fun t i => t (Fin.cast h (Fin.natAdd a i)), by fun_prop⟩

/-- A point of the boundary of a cube has its first or its last coordinates in the boundary. -/
theorem mem_boundary_coords {a b d : ℕ} (h : a + b = d) {t : Fin d → I}
    (ht : t ∈ Cube.boundary (Fin d)) : firstCoords h t ∈ Cube.boundary (Fin a) ∨
      lastCoords h t ∈ Cube.boundary (Fin b) := by
  subst h
  obtain ⟨i, hi⟩ := ht
  induction i using Fin.addCases with
  | left i => exact .inl ⟨i, hi⟩
  | right i => exact .inr ⟨i, hi⟩

variable {a b d n m k : ℕ}

/-- **The geometric product** `f·g : S^{a+b} → M_{n+m}` of based maps `f : Sᵃ → M_n` and
`g : Sᵇ → R_m`, the composite of `f ∧ g` and the action `M_n ∧ R_m → M_{n+m}`. -/
def loopProduct (hd : a + b = d) (hk : n + m = k) (f : GenLoop (Fin a) (M.M n) (M.base n))
    (g : GenLoop (Fin b) (R.R m) (R.base m)) : GenLoop (Fin d) (M.M k) (M.base k) :=
  ⟨pointwiseProduct M hk (f.1.comp (firstCoords hd)) (g.1.comp (lastCoords hd)), fun t ht => by
    rcases mem_boundary_coords hd ht with h | h
    · exact (congrArg (M.α n m k hk · _) (f.2 _ h)).trans (M.α_base_left _ _ _ _ _)
    · exact (congrArg (M.α n m k hk _) (g.2 _ h)).trans (M.α_base_right _ _ _ _ _)⟩

/-- **A nullhomotopy** of a based map `u : Sᵈ → X`, an extension over the cone `C(Sᵈ)`: a homotopy
from `u` to the constant map that fixes the boundary of the cube. -/
abbrev Nullhomotopy {X : Type u} [TopologicalSpace X] {x : X} (u : GenLoop (Fin d) X x) :=
  u.1.HomotopyRel (GenLoop.const (N := Fin d) (x := x)).1 (Cube.boundary (Fin d))

namespace Nullhomotopy

variable {M}

/-- The nullhomotopy `H·Sᵇ` of `f·g` that a nullhomotopy `H` of `f` gives. -/
def mulRight (hd : a + b = d) (hk : n + m = k) {f : GenLoop (Fin a) (M.M n) (M.base n)}
    (H : Nullhomotopy f) (g : GenLoop (Fin b) (R.R m) (R.base m)) :
    Nullhomotopy (loopProduct M hd hk f g) where
  toContinuousMap := pointwiseProduct M hk
    (H.toContinuousMap.comp ((ContinuousMap.id I).prodMap (firstCoords hd)))
    ((g.1.comp (lastCoords hd)).comp ContinuousMap.snd)
  map_zero_left t := congrArg (M.α n m k hk · _) (H.apply_zero _)
  map_one_left t := (congrArg (M.α n m k hk · _) (H.apply_one _)).trans (M.α_base_left _ _ _ _ _)
  prop' s t ht := by
    refine Eq.trans ?_ ((loopProduct M hd hk f g).2 t ht).symm
    rcases mem_boundary_coords hd ht with h | h
    · exact (congrArg (M.α n m k hk · _) ((H.eq_fst s h).trans (f.2 _ h))).trans
        (M.α_base_left _ _ _ _ _)
    · exact (congrArg (M.α n m k hk _) (g.2 _ h)).trans (M.α_base_right _ _ _ _ _)

/-- The nullhomotopy `Sᵃ·H` of `f·g` that a nullhomotopy `H` of `g` gives. -/
def mulLeft (hd : a + b = d) (hk : n + m = k) (f : GenLoop (Fin a) (M.M n) (M.base n))
    {g : GenLoop (Fin b) (R.R m) (R.base m)} (H : Nullhomotopy g) :
    Nullhomotopy (loopProduct M hd hk f g) where
  toContinuousMap := pointwiseProduct M hk ((f.1.comp (firstCoords hd)).comp ContinuousMap.snd)
    (H.toContinuousMap.comp ((ContinuousMap.id I).prodMap (lastCoords hd)))
  map_zero_left t := congrArg (M.α n m k hk _) (H.apply_zero _)
  map_one_left t := (congrArg (M.α n m k hk _) (H.apply_one _)).trans (M.α_base_right _ _ _ _ _)
  prop' s t ht := by
    refine Eq.trans ?_ ((loopProduct M hd hk f g).2 t ht).symm
    rcases mem_boundary_coords hd ht with h | h
    · exact (congrArg (M.α n m k hk · _) (f.2 _ h)).trans (M.α_base_left _ _ _ _ _)
    · exact (congrArg (M.α n m k hk _) ((H.eq_fst s h).trans (g.2 _ h))).trans
        (M.α_base_right _ _ _ _ _)

end Nullhomotopy

end ComplementaryLemmas.SymmetricModule
