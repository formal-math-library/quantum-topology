import Canon.DerivedGeometry.DG.Homology
import Canon.DerivedGeometry.DG.RestrictScalars
import Canon.Lemmas.DerivedGeometry.DGModule.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations

/-!
# Torsion in the homology of dg modules

A dg module is torsion at a cycle `f` of degree zero when a power of `f` takes every cycle into
the boundaries.  Nilpotency of the class of `f` makes every module torsion, and a module torsion
at functions generating the unit ideal of `H₀` is acyclic.

* `DerivedGeometry.DGModule.IsAcyclic`, `DerivedGeometry.DGModule.IsTorsionAt`.
* `DerivedGeometry.DGModule.isTorsionAt_of_d_eq`: a function with a null homotopy.
* `DerivedGeometry.DGModule.isTorsionAt_of_isNilpotent`: nilpotent classes.
* `DerivedGeometry.DGModule.isAcyclic_of_span_eq_top`: functions generating the unit ideal.
-/

universe u v

open CategoryTheory CommDGAlgCat

namespace DerivedGeometry.DGModule

variable {k : Type v} [CommRing k] {A B : DGAlgCat.{u} k}

/-- All homology groups vanish. -/
def IsAcyclic (M : DGModule A) : Prop :=
  ∀ n, M.HomologyVanishes n

/-- A power of `f` takes every cycle into the boundaries. -/
def IsTorsionAt (M : DGModule A) (f : A.carrier) : Prop :=
  ∀ n, ∀ z ∈ M.cycles n, ∃ j : ℕ, f ^ j • z ∈ M.boundaries n

theorem mem_cycles {M : DGModule A} {n : ℤ} {z : M.carrier} :
    z ∈ M.cycles n ↔ z ∈ M.deg n ∧ M.d z = 0 :=
  Iff.rfl

theorem mem_boundaries {M : DGModule A} {n : ℤ} {z : M.carrier} :
    z ∈ M.boundaries n ↔ ∃ y ∈ M.deg (n + 1), M.d y = z :=
  AddSubgroup.mem_map

variable {M : DGModule A}

/-- A cycle of degree zero takes cycles to cycles. -/
theorem smul_mem_cycles {c : A.carrier} (hc : c ∈ A.deg 0) (hdc : A.d c = 0) {n : ℤ}
    {z : M.carrier} (hz : z ∈ M.cycles n) : c • z ∈ M.cycles n :=
  ⟨by simpa using M.smul_mem hc hz.1, by
    show M.d (c • z) = 0
    rw [M.d_smul z hc, hdc, zero_smul, (mem_cycles.1 hz).2, smul_zero, smul_zero, add_zero]⟩

/-- A cycle of degree zero takes boundaries to boundaries. -/
theorem smul_mem_boundaries {c : A.carrier} (hc : c ∈ A.deg 0) (hdc : A.d c = 0) {n : ℤ}
    {z : M.carrier} (hz : z ∈ M.boundaries n) : c • z ∈ M.boundaries n := by
  obtain ⟨y, hy, rfl⟩ := mem_boundaries.1 hz
  refine mem_boundaries.2 ⟨c • y, by simpa using M.smul_mem hc hy, ?_⟩
  rw [M.d_smul y hc, hdc, zero_smul, zero_add]
  simp

/-- A boundary of the algebra takes cycles to boundaries. -/
theorem d_smul_mem_boundaries {y : A.carrier} (hy : y ∈ A.deg 1) {n : ℤ} {z : M.carrier}
    (hz : z ∈ M.cycles n) : A.d y • z ∈ M.boundaries n :=
  mem_boundaries.2 ⟨y • z, by rw [add_comm]; exact M.smul_mem hy hz.1, by
    rw [M.d_smul z hy, (mem_cycles.1 hz).2, smul_zero, smul_zero, add_zero]⟩

/-- An acyclic module is torsion. -/
theorem IsAcyclic.isTorsionAt (h : M.IsAcyclic) (f : A.carrier) : M.IsTorsionAt f :=
  fun n z hz => ⟨0, by rw [pow_zero, one_smul]; exact h n hz⟩

/-- A module over an algebra in which `f` is a boundary is torsion at `f`. -/
theorem isTorsionAt_of_d_eq {e f : A.carrier} (he : e ∈ A.deg 1) (hd : A.d e = f) :
    M.IsTorsionAt f :=
  fun _ _ hz => ⟨1, by rw [pow_one, ← hd]; exact d_smul_mem_boundaries he hz⟩

/-- A restriction of scalars is torsion at `f` when the module is torsion at the image of `f`. -/
theorem IsTorsionAt.restrictScalars {φ : A ⟶ B} {N : DGModule B} {f : A.carrier}
    (h : N.IsTorsionAt (φ.toAlgHom f)) : (N.restrictScalars φ).IsTorsionAt f := fun n z hz => by
  obtain ⟨j, hj⟩ := h n z hz
  refine ⟨j, ?_⟩
  show φ.toAlgHom (f ^ j) • (show N.carrier from z) ∈ N.boundaries n
  rw [map_pow]
  exact hj

section Comm

variable {R : CommDGAlgCat.{u} k} {M : DGModule R.obj}

/-- A module is torsion at a cycle with nilpotent class. -/
theorem isTorsionAt_of_isNilpotent {f : zeroCycles R}
    (hf : IsNilpotent (toZeroHomology R f)) : M.IsTorsionAt f.1 := fun n z hz => by
  obtain ⟨j, hj⟩ := hf
  rw [← map_pow] at hj
  obtain ⟨y, hy, hdy⟩ := Ideal.Quotient.eq_zero_iff_mem.1 hj
  refine ⟨j, ?_⟩
  rw [← SubmonoidClass.coe_pow, ← hdy]
  exact d_smul_mem_boundaries hy hz

variable (M) in
/-- The cycles of degree zero that take a cycle into the boundaries. -/
def annihilator (n : ℤ) (z : M.carrier) : Ideal (zeroCycles R) where
  carrier := {c | c.1 • z ∈ M.boundaries n}
  add_mem' {a b} ha hb := by
    show (a.1 + b.1) • z ∈ M.boundaries n
    rw [add_smul]
    exact add_mem ha hb
  zero_mem' := by
    show (0 : R.obj.carrier) • z ∈ M.boundaries n
    rw [zero_smul]
    exact zero_mem _
  smul_mem' c a ha := by
    show (c.1 * a.1) • z ∈ M.boundaries n
    rw [mul_smul]
    exact smul_mem_boundaries c.2.1 c.2.2 ha

/-- A module torsion at functions generating the unit ideal of `H₀` is acyclic. -/
theorem isAcyclic_of_span_eq_top {ι : Type*} {f : ι → zeroCycles R}
    (hf : Ideal.span (Set.range fun a => toZeroHomology R (f a)) = ⊤)
    (h : ∀ a, M.IsTorsionAt (f a).1) : M.IsAcyclic := fun n z hz => by
  let I := annihilator M n z
  have hI : I.radical = ⊤ := by
    have hb : zeroBoundaries R ≤ I := fun c ⟨y, hy, hdy⟩ => by
      show c.1 • z ∈ M.boundaries n
      rw [← hdy]
      exact d_smul_mem_boundaries hy hz
    have hle : Ideal.span (Set.range f) ⊔ zeroBoundaries R ≤ I.radical := by
      refine sup_le (Ideal.span_le.2 ?_) (hb.trans Ideal.le_radical)
      rintro _ ⟨a, rfl⟩
      obtain ⟨j, hj⟩ := h a n z hz
      exact ⟨j, by show ((f a) ^ j).1 • z ∈ M.boundaries n; rwa [SubmonoidClass.coe_pow]⟩
    refine top_le_iff.1 (le_trans (le_of_eq ?_) hle)
    rw [← Ideal.mk_ker (I := zeroBoundaries R), RingHom.ker_eq_comap_bot,
      ← Ideal.comap_map_of_surjective (Ideal.Quotient.mk (zeroBoundaries R))
        Ideal.Quotient.mk_surjective, Ideal.map_span, ← Set.range_comp]
    exact ((congrArg (Ideal.comap _) hf).trans Ideal.comap_top).symm
  have h1 : (1 : zeroCycles R) ∈ I := by rw [Ideal.radical_eq_top.1 hI]; trivial
  have h2 : (1 : R.obj.carrier) • z ∈ M.boundaries n := h1
  rwa [one_smul] at h2

end Comm

end DerivedGeometry.DGModule
