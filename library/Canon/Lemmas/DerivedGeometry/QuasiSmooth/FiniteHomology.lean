import Canon.DerivedGeometry.DG.Coherent
import Canon.Lemmas.DerivedGeometry.EtaleLift.HomologyClass
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Finiteness of homology

If the part of degree `q` of a commutative dg algebra is finitely generated over a Noetherian ring
that maps to the cycles of degree zero, then `H_q` is a finitely generated module over `H₀`; this
passes along maps that are surjective on homology.  So algebras with a presentation by finitely
many generators are almost of finite type.

## Main results

* `CommDGAlgCat.finite_homologyModule_of_forall_exists_eq_sum`: the criterion.
* `CommDGAlgCat.finite_homologyModule_of_surjective`: passage along a map.
* `CommDGAlgCat.finiteType_homologyZero_of_map`: passage along a map in degree zero.
-/

universe u v w

open CategoryTheory

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] {A B : CommDGAlgCat.{v} k}

set_option synthInstance.maxHeartbeats 100000 in
/-- If each cycle of degree `q` is a combination of given finitely many elements of degree `q`
with coefficients in a Noetherian ring mapping to the cycles of degree zero, then `H_q` is
finitely generated over `H₀`. -/
theorem finite_homologyModule_of_forall_exists_eq_sum {P : Type w} [CommRing P]
    [IsNoetherianRing P] (f : P →+* zeroCycles A) {q : ℤ} {m : ℕ} (x : Fin m → A.obj.carrier)
    (hspan : ∀ z ∈ homogeneousCycles A q, ∃ c : Fin m → P, ∑ i, x i * (f (c i)).1 = z) :
    Module.Finite A.homologyZero (A.homologyModule q) := by
  classical
  let φ : (Fin m → P) →+ A.obj.carrier :=
    { toFun := fun c => ∑ i, x i * (f (c i)).1
      map_zero' := by simp
      map_add' := fun c c' => by simp [mul_add, Finset.sum_add_distrib] }
  have hφ : ∀ (p : P) (c : Fin m → P), φ (p • c) = φ c * (f p).1 := fun p c => by
    show ∑ i, x i * (f (p * c i)).1 = (∑ i, x i * (f (c i)).1) * (f p).1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm p, map_mul]
    exact (mul_assoc _ _ _).symm
  let N : Submodule P (Fin m → P) :=
    { carrier := {c | φ c ∈ homogeneousCycles A q}
      add_mem' := fun {c c'} h h' => by
        show φ (c + c') ∈ homogeneousCycles A q
        rw [map_add]
        exact add_mem h h'
      zero_mem' := by
        show φ 0 ∈ homogeneousCycles A q
        rw [map_zero]
        exact zero_mem _
      smul_mem' := fun p c h => by
        show φ (p • c) ∈ homogeneousCycles A q
        rw [hφ]
        exact mul_zeroCycle_mem_cycles h (f p) }
  have : Module.Finite P N := Module.Finite.iff_fg.2 (IsNoetherian.noetherian N)
  let cls : N → A.homologyModule q := fun c => toHomologyModule A q ⟨φ c.1, c.2⟩
  have hadd : ∀ c c' : N, cls (c + c') = cls c + cls c' := fun c c' => by
    rw [← map_add (toHomologyModule A q)]
    exact congrArg (toHomologyModule A q) (Subtype.ext (map_add φ c.1 c'.1))
  obtain ⟨t, ht⟩ := (Module.Finite.fg_top : (⊤ : Submodule P N).FG)
  refine ⟨⟨t.image cls, eq_top_iff.2 fun h _ => ?_⟩⟩
  obtain ⟨⟨z, hz⟩, rfl⟩ := toHomologyModule_surjective q h
  obtain ⟨c, rfl⟩ := hspan z hz
  suffices key : ∀ c : N, cls c ∈ Submodule.span A.homologyZero (↑(t.image cls)) from key ⟨c, hz⟩
  intro c
  have hc : c ∈ Submodule.span P (t : Set N) := ht ▸ Submodule.mem_top
  induction hc using Submodule.span_induction with
  | mem c hc => exact Submodule.subset_span (Finset.mem_image_of_mem cls hc)
  | zero =>
    have h0 : cls 0 = 0 := by
      have h := hadd 0 0
      rw [add_zero] at h
      exact left_eq_add.1 h
    rw [h0]
    exact zero_mem _
  | add c c' _ _ hc hc' => rw [hadd]; exact add_mem hc hc'
  | smul p c _ hc =>
    have h : cls (p • c) = zeroCycleClass A (f p) • cls c := by
      rw [← toHomologyModule_mul q ⟨φ c.1, c.2⟩ (f p)]
      exact congrArg (toHomologyModule A q) (Subtype.ext (hφ p c.1))
    rw [h]
    exact Submodule.smul_mem _ _ hc

/-- A map that is surjective on homology of degree `q` carries finite generation to its target. -/
theorem finite_homologyModule_of_surjective (f : A ⟶ B) {q : ℤ}
    (hf : Function.Surjective (homologyModuleMap f q))
    (hA : Module.Finite A.homologyZero (A.homologyModule q)) :
    Module.Finite B.homologyZero (B.homologyModule q) := by
  classical
  obtain ⟨t, ht⟩ := hA.fg_top
  refine ⟨⟨t.image (homologyModuleMap f q), eq_top_iff.2 fun y hy => ?_⟩⟩
  clear hy
  obtain ⟨x, rfl⟩ := hf y
  have hx : x ∈ Submodule.span A.homologyZero (t : Set (A.homologyModule q)) :=
    ht ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (Finset.mem_image_of_mem _ hx)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [LinearMap.map_smulₛₗ]; exact Submodule.smul_mem _ _ hx

/-- A map that is surjective on `H₀` carries finite type to its target. -/
theorem finiteType_homologyZero_of_map (f : A ⟶ B)
    (hf : Function.Surjective (homologyZeroMap f)) (hA : Algebra.FiniteType k A.homologyZero) :
    Algebra.FiniteType k B.homologyZero :=
  Algebra.FiniteType.of_surjective
    (((DGAlgCat.homologyMap f.hom).comp A.homologyZero.val).codRestrict B.homologyZero
      fun x => homologyMap_mem f x.2) hf

end CommDGAlgCat
