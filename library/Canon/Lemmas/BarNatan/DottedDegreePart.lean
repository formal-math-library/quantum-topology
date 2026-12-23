/-
The homogeneous parts of the morphisms of the category of dotted cobordisms.
-/
import Canon.Lemmas.BarNatan.DottedGrading
import Mathlib.Algebra.DirectSum.Decomposition

/-!
# The homogeneous parts of a morphism of `Cob³•/l`

The module of the morphisms of `Cob3Dotl R k` between two smoothings is the direct sum of its
submodules of the homogeneous morphisms of the various degrees
(`BarNatan.Cob3Dotl.isInternal_homDeg`).  This file names the components of a morphism in this
decomposition, its homogeneous parts, and shows that taking the part of a degree commutes with
the composition with a homogeneous morphism: the part of degree `a + b` of `f ≫ g` is `f`
composed with the part of degree `b` of `g` when `f` is homogeneous of degree `a`, and likewise
on the other side.  So the part of degree `0` of a homotopy between chain maps of degree `0`
is a homotopy of degree `0`.

## Main definitions

* `BarNatan.Cob3Dotl.degPart`: the homogeneous part of degree `d` of a morphism, as a linear
  map.

## Main results

* `BarNatan.Cob3Dotl.degPart_of_mem`, `BarNatan.Cob3Dotl.degPart_of_mem_of_ne`: the parts of a
  homogeneous morphism.
* `BarNatan.Cob3Dotl.hom_induction_homDeg`: every morphism is a sum of homogeneous morphisms.
* `BarNatan.Cob3Dotl.comp_degPart`, `BarNatan.Cob3Dotl.degPart_comp`: the parts of a composite
  with a homogeneous morphism.
-/

open CategoryTheory

namespace BarNatan

namespace Cob3Dotl

variable {k : ℕ} (R : Type) [CommRing R] {O O' O'' : Smoothing k}

/-- The homogeneous part of degree `d` of a morphism of `Cob3Dotl R k`: its component in the
submodule of the homogeneous morphisms of degree `d`, for the decomposition of the module of
morphisms into these submodules. -/
noncomputable def degPart (d : ℤ) :
    (Cob3Dotl.of R O ⟶ Cob3Dotl.of R O') →ₗ[R] (Cob3Dotl.of R O ⟶ Cob3Dotl.of R O') :=
  letI := (isInternal_homDeg R O O').chooseDecomposition
  (homDeg R O O' d).subtype ∘ₗ DirectSum.component R ℤ (fun d => homDeg R O O' d) d ∘ₗ
    (DirectSum.decomposeLinearEquiv (homDeg R O O')).toLinearMap

/-- The homogeneous part of degree `d` is homogeneous of degree `d`. -/
theorem degPart_mem (d : ℤ) (f : Cob3Dotl.of R O ⟶ Cob3Dotl.of R O') :
    degPart R d f ∈ homDeg R O O' d :=
  Submodule.coe_mem _

/-- The homogeneous part of degree `d` of a homogeneous morphism of degree `d` is itself. -/
theorem degPart_of_mem {d : ℤ} {f : Cob3Dotl.of R O ⟶ Cob3Dotl.of R O'}
    (hf : f ∈ homDeg R O O' d) : degPart R d f = f := by
  let _ := (isInternal_homDeg R O O').chooseDecomposition
  exact DirectSum.decompose_of_mem_same (homDeg R O O') hf

/-- The homogeneous part of degree `d` of a homogeneous morphism of another degree is zero. -/
theorem degPart_of_mem_of_ne {d e : ℤ} {f : Cob3Dotl.of R O ⟶ Cob3Dotl.of R O'}
    (hf : f ∈ homDeg R O O' e) (h : e ≠ d) : degPart R d f = 0 := by
  let _ := (isInternal_homDeg R O O').chooseDecomposition
  exact DirectSum.decompose_of_mem_ne (homDeg R O O') hf h

/-- To prove a property of all morphisms of `Cob3Dotl R k` between two smoothings, it suffices
to prove it for zero, for the homogeneous morphisms and for sums. -/
theorem hom_induction_homDeg {P : (Cob3Dotl.of R O ⟶ Cob3Dotl.of R O') → Prop} (zero : P 0)
    (mem : ∀ (d : ℤ) (f : Cob3Dotl.of R O ⟶ Cob3Dotl.of R O'), f ∈ homDeg R O O' d → P f)
    (add : ∀ f g, P f → P g → P (f + g)) (f : Cob3Dotl.of R O ⟶ Cob3Dotl.of R O') : P f := by
  let _ := (isInternal_homDeg R O O').chooseDecomposition
  exact DirectSum.Decomposition.inductionOn (homDeg R O O') zero
    (fun {d} m => mem d m.1 m.2) (fun m m' => add m m') f

/-- The homogeneous parts of a composite with a homogeneous morphism on the left: the part of
degree `a + b` of `f ≫ g`, for `f` homogeneous of degree `a`, is `f` composed with the part of
degree `b` of `g`. -/
theorem comp_degPart {a : ℤ} {f : Cob3Dotl.of R O ⟶ Cob3Dotl.of R O'}
    (hf : f ∈ homDeg R O O' a) (g : Cob3Dotl.of R O' ⟶ Cob3Dotl.of R O'') (b : ℤ) :
    degPart R (a + b) (f ≫ g) = f ≫ degPart R b g := by
  refine hom_induction_homDeg R
    (P := fun g => degPart R (a + b) (f ≫ g) = f ≫ degPart R b g) ?_ ?_ ?_ g
  · rw [Limits.comp_zero, map_zero, map_zero, Limits.comp_zero]
  · intro e g hg
    by_cases h : e = b
    · subst h
      rw [degPart_of_mem R hg, degPart_of_mem R (comp_mem_homDeg R hf hg)]
    · rw [degPart_of_mem_of_ne R hg h,
        degPart_of_mem_of_ne R (comp_mem_homDeg R hf hg) fun h' => h (add_left_cancel h'),
        Limits.comp_zero]
  · intro g₁ g₂ h₁ h₂
    rw [Preadditive.comp_add, map_add, map_add, Preadditive.comp_add, h₁, h₂]

/-- The homogeneous parts of a composite with a homogeneous morphism on the right: the part of
degree `a + b` of `f ≫ g`, for `g` homogeneous of degree `b`, is the part of degree `a` of `f`
composed with `g`. -/
theorem degPart_comp (f : Cob3Dotl.of R O ⟶ Cob3Dotl.of R O') {b : ℤ}
    {g : Cob3Dotl.of R O' ⟶ Cob3Dotl.of R O''} (hg : g ∈ homDeg R O' O'' b) (a : ℤ) :
    degPart R (a + b) (f ≫ g) = degPart R a f ≫ g := by
  refine hom_induction_homDeg R
    (P := fun f => degPart R (a + b) (f ≫ g) = degPart R a f ≫ g) ?_ ?_ ?_ f
  · rw [Limits.zero_comp, map_zero, map_zero, Limits.zero_comp]
  · intro e f hf
    by_cases h : e = a
    · subst h
      rw [degPart_of_mem R hf, degPart_of_mem R (comp_mem_homDeg R hf hg)]
    · rw [degPart_of_mem_of_ne R hf h,
        degPart_of_mem_of_ne R (comp_mem_homDeg R hf hg) fun h' => h (add_right_cancel h'),
        Limits.zero_comp]
  · intro f₁ f₂ h₁ h₂
    rw [Preadditive.add_comp, map_add, map_add, Preadditive.add_comp, h₁, h₂]

end Cob3Dotl

end BarNatan
