/-
Pull-backs of complexes with local conditions.
-/
import Canon.Lemmas.DeligneWeight.Comparison.Truncation

/-!
# Pull-backs of complexes with local conditions

A pull-back along a continuous map `g : Y → X` takes the elements of a complex with local conditions
on `X` to those of one on `Y`, and the conditions over `V` to the conditions over `g ⁻¹ V`.  It
gives a map of the Čech complexes.

## Main definitions

* `FurtherNotions.DeligneWeight.LocalComplex.PullBack g F G`: the pull-backs along `g`.
* `FurtherNotions.DeligneWeight.LocalComplex.PullBack.cechHom φ`: the map of the Čech complexes.
* `FurtherNotions.DeligneWeight.LocalComplex.PullBack.truncate φ`: the pull-back of the canonical
  truncations.
-/

open Topology

namespace FurtherNotions.DeligneWeight.LocalComplex

universe u u' u'' v v' v''

/-- A **pull-back** of complexes with local conditions along the map `g`. -/
structure PullBack {X : Type u} {Y : Type u'} (g : Y → X) (F : LocalComplex.{u, v} X)
    (G : LocalComplex.{u', v'} Y) where
  /-- The map of the elements. -/
  f : F.A →+ G.A
  f_d : ∀ a, f (F.d a) = G.d (f a)
  f_mem : ∀ {V n m a}, a ∈ F.P V n m → f a ∈ G.P (g ⁻¹' V) n m

namespace PullBack

variable {X : Type u} {Y : Type u'} {g : Y → X} {F : LocalComplex.{u, v} X}
  {G : LocalComplex.{u', v'} Y} (φ : PullBack g F G)

/-- The **pull-back of the canonical truncations**. -/
abbrev truncate : PullBack g F.truncate G.truncate where
  f := φ.f
  f_d := φ.f_d
  f_mem ha := ⟨φ.f_mem ha.1, fun h => φ.f_mem (ha.2.1 h), fun h => by
    rw [← φ.f_d]
    exact φ.f_mem (ha.2.2 h)⟩

/-- The pull-back of Čech cochains. -/
def cech : F.Cech →+ G.Cech where
  toFun w b y := φ.f (w b (g ∘ y))
  map_zero' := by
    funext b y
    simp
  map_add' v w := by
    funext b y
    simp

theorem cech_apply (w : F.Cech) (b : ℕ) (y : Fin (b + 1) → Y) :
    φ.cech w b y = φ.f (w b (g ∘ y)) := rfl

/-- The pull-back commutes with the differentials of the Čech complexes. -/
theorem cech_cechD (w : F.Cech) : φ.cech (F.cechD w) = G.cechD (φ.cech w) := by
  funext b y
  have h : φ.f (F.cechFace w b (g ∘ y)) = G.cechFace (φ.cech w) b y := by
    cases b with
    | zero => exact map_zero φ.f
    | succ b =>
      simp only [cech_apply, cechFace_succ, map_sum, map_zsmul]
      rfl
  rw [cech_apply, cechD_apply, cechD_apply, map_add, map_zsmul, φ.f_d, h, cech_apply]

/-- The map of the Čech complexes that a pull-back along a continuous map gives. -/
def cechHom [TopologicalSpace X] [TopologicalSpace Y] (hg : Continuous g) :
    FilteredComplex.Hom F.cechComplex G.cechComplex where
  toFun := φ.cech
  map_d' := φ.cech_cechD
  map_mem' := fun ⟨N, hN, hw⟩ => ⟨fun y => g ⁻¹' N (g y), fun _ => hg.continuousAt (hN _),
    fun b y => G.anti Set.preimage_iInter.ge (φ.f_mem (hw b (g ∘ y)))⟩

end PullBack

end FurtherNotions.DeligneWeight.LocalComplex
