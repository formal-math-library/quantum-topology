/-
Čech complexes as complexes with weight filtrations.
-/
import Canon.Lemmas.DeligneWeight.Algebra.FilteredComplex
import Canon.Lemmas.DeligneWeight.Comparison.LocalMap

/-!
# The Čech complex as a complex with a weight filtration

The Čech complex of a complex with local conditions is a complex with a weight filtration, and so is
the complex of the elements that satisfy the conditions everywhere.  A local quasi-isomorphism of
complexes with local conditions gives a quasi-isomorphism of their Čech complexes.

## Main definitions

* `FurtherNotions.DeligneWeight.LocalComplex.cechComplex F`: the Čech complex.
* `FurtherNotions.DeligneWeight.LocalComplex.globalComplex F`: the elements with the conditions over the
  whole space.
* `FurtherNotions.DeligneWeight.LocalComplex.Hom.cechHom φ`: the map of the Čech complexes.
* `FurtherNotions.DeligneWeight.LocalComplex.IsBoundedBelow F`: in low degrees the filtration is
  constant.

## Main results

* `FurtherNotions.DeligneWeight.LocalComplex.Hom.IsLocalQuasiIso.bijectiveBetween`: one step of the
  filtration.
* `FurtherNotions.DeligneWeight.LocalComplex.Hom.isQuasiIso_cechHom`: all steps.
-/

open Topology

namespace FurtherNotions.DeligneWeight.LocalComplex

universe u v v'

/-- The elements of a complex with local conditions, with the **conditions over the whole space** as
filtration. -/
abbrev globalComplex {X : Type u} (F : LocalComplex.{u, v} X) : FilteredComplex where
  carrier := F.A
  d := F.d
  weight n m := F.P Set.univ n m
  d_d := F.d_d
  monotone_weight _ _ _ h _ := F.mono h
  d_mem := F.d_mem

section

variable {X : Type u} [TopologicalSpace X]

/-- The **Čech complex** of a complex with local conditions, with its filtration. -/
abbrev cechComplex (F : LocalComplex.{u, v} X) : FilteredComplex where
  carrier := F.Cech
  d := F.cechD
  weight n m := F.cechStep n m
  d_d := F.cechD_cechD
  monotone_weight _ _ _ h := cechStep_mono h
  d_mem := cechD_mem

/-- A map of complexes with local conditions gives a map of their Čech complexes. -/
def Hom.cechHom {F : LocalComplex.{u, v} X} {G : LocalComplex.{u, v'} X} (φ : F.Hom G) :
    FilteredComplex.Hom F.cechComplex G.cechComplex where
  toFun := φ.cech
  map_d' := φ.cech_cechD
  map_mem' := φ.cech_mem

end

/-- The complex is **bounded below**: in degrees that are low enough, the step `m` of the filtration
is the step before. -/
def IsBoundedBelow {X : Type u} (F : LocalComplex.{u, v} X) : Prop :=
  ∀ m : ℤ, ∃ k : ℤ, ∀ V n, n < k → ∀ a ∈ F.P V n m, a ∈ F.P V n (m - 1)

namespace Hom

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
  {F : LocalComplex.{u, v} X} {G : LocalComplex.{u, v'} X} {φ : F.Hom G}

/-- **The Čech principle for one step**: a local quasi-isomorphism in the step `m` of the filtration
is bijective on the cohomology of this graded piece of the Čech complexes. -/
theorem IsLocalQuasiIso.bijectiveBetween {m k : ℤ} (h : φ.IsLocalQuasiIso m)
    (hF : ∀ V n, n < k → ∀ a ∈ F.P V n m, a ∈ F.P V n (m - 1))
    (hG : ∀ V n, n < k → ∀ a ∈ G.P V n m, a ∈ G.P V n (m - 1)) :
    φ.cechHom.BijectiveBetween (m - 1) m where
  mem_coboundaries n x hx hfx := by
    obtain ⟨y, hy, hxy⟩ := FilteredComplex.mem_coboundaries.1 hfx
    obtain ⟨w, hw, -, -, h1, -⟩ := h.exists_cech (n := n - 1) (w := x) (v := -y) hF hG
      (by simpa using hx.1) (neg_mem hy) (by
        rw [show n - 1 + 2 = n + 1 by ring]
        exact hx.2) (by
        rw [map_neg, ← sub_eq_add_neg, sub_add_cancel]
        exact hxy)
    refine FilteredComplex.mem_coboundaries.2 ⟨-w, neg_mem hw, ?_⟩
    rw [map_neg, sub_neg_eq_add]
    simpa using h1
  exists_lift n y hy := by
    obtain ⟨w, hw, v, hv, h1, h2⟩ := h.exists_cech (n := n) (w := 0) (v := y) hF hG (zero_mem _)
      hy.1 (by simp [zero_mem]) (by
        rw [map_zero, zero_add]
        exact hy.2)
    rw [zero_add] at h1
    rw [← sub_sub] at h2
    exact ⟨w, ⟨hw, h1⟩, FilteredComplex.mem_coboundaries.2 ⟨v, hv, h2⟩⟩

/-- **The Čech principle**: a local quasi-isomorphism of complexes with local conditions gives a
quasi-isomorphism of their Čech complexes. -/
theorem isQuasiIso_cechHom (h : ∀ m, φ.IsLocalQuasiIso m) (hF : F.IsBoundedBelow)
    (hG : G.IsBoundedBelow) : φ.cechHom.IsQuasiIso := by
  intro m
  obtain ⟨k, hk⟩ := hF m
  obtain ⟨k', hk'⟩ := hG m
  exact (h m).bijectiveBetween (k := min k k') (fun V n hn => hk V n (by omega))
    fun V n hn => hk' V n (by omega)

end Hom

end FurtherNotions.DeligneWeight.LocalComplex
