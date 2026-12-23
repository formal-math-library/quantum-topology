/-
Differentiable modules over formal series, by smooth families.
-/
import Canon.FieldTheory.BV.QuantumObservables
import Canon.Lemmas.FieldTheory.SmoothFamilies

/-!
# Differentiable modules over formal series

A differentiable vector space has smooth families over `ℝⁿ`, and its maps are those that take smooth
families to smooth families.  For convenient vector spaces these are the bounded maps.  So the
modules over `ℝ[[ħ]]` whose action is bounded are those whose action is smooth, and a
prefactorization algebra with bounded operations is one with smooth operations.

## Main results

* `BVTheory.isDifferentiableSeriesModule_iff_contDiff`: **modules with a smooth action**.
* `FurtherNotions.PrefactorizationAlgebra.isDifferentiable_iff_contDiff`: **prefactorization algebras
  with smooth operations**.
-/

open Filter Topology Set
open scoped ContDiff

namespace BVTheory

/-- The formal series with their coefficients are a convenient vector space. -/
theorem isConvenientOn_coeff :
    IsConvenientOn (fun (k : ℕ) (c : PowerSeries ℝ) => PowerSeries.coeff k c) univ where
  zero_mem := trivial
  add_mem _ _ _ _ := trivial
  smul_mem _ _ _ := trivial
  map_add k a _ b _ := map_add _ a b
  map_smul k r a _ := PowerSeries.coeff_smul k a r
  eq_zero a _ h := PowerSeries.ext h
  exists_tendsto x t B _ _ hB ht hx := by
    have hlim (k : ℕ) : ∃ a, Tendsto (fun j => PowerSeries.coeff k (x j)) atTop (𝓝 a) := by
      obtain ⟨C, hC⟩ := hB k
      refine cauchySeq_tendsto_of_complete (cauchySeq_iff_tendsto_dist_atTop_0.2 ?_)
      refine squeeze_zero (g := fun p => |t p.1 p.2| * C) (fun _ => dist_nonneg) (fun p => ?_)
        (by simpa using ht.abs.mul_const C)
      obtain ⟨b, hb, e⟩ := hx p.1 p.2
      rw [Real.dist_eq, ← map_sub, e, PowerSeries.coeff_smul, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hC b hb) (abs_nonneg _)
    choose a ha using hlim
    exact ⟨PowerSeries.mk a, trivial, fun k => by simpa using ha k⟩

variable {ι V : Type*} [AddCommGroup V] [Module ℝ V] [Module (PowerSeries ℝ) V]

/-- **Differentiable `ℝ[[ħ]]`-modules are those with a smooth action**: convenient vector spaces,
closed under series, on which constant series act as real numbers, such that a smooth family of
series takes smooth families over `ℝⁿ` to smooth families. -/
theorem isDifferentiableSeriesModule_iff_contDiff (φ : ι → V → ℝ) (S : Set V) :
    IsDifferentiableSeriesModule φ S ↔ IsConvenientOn φ S ∧
      (∀ (c : PowerSeries ℝ), ∀ x ∈ S, c • x ∈ S) ∧
      (∀ (r : ℝ), ∀ x ∈ S, PowerSeries.C r • x = r • x) ∧
      ∀ (n : ℕ) (c : EuclideanSpace ℝ (Fin n) → PowerSeries ℝ) (x : EuclideanSpace ℝ (Fin n) → V),
        (∀ k, ContDiff ℝ ∞ fun p => PowerSeries.coeff k (c p)) → (∀ p, x p ∈ S) →
        (∀ i, ContDiff ℝ ∞ fun p => φ i (x p)) → ∀ i, ContDiff ℝ ∞ fun p => φ i (c p • x p) := by
  have key (hS : IsConvenientOn φ S) (h1 : ∀ (c : PowerSeries ℝ), ∀ x ∈ S, c • x ∈ S)
      (h2 : ∀ (r : ℝ), ∀ x ∈ S, PowerSeries.C r • x = r • x) :=
    ConvenientCurves.forall_image2_iff_contDiff (ζ := φ) (m := fun (c : PowerSeries ℝ) x => c • x)
      isConvenientOn_coeff hS (fun i r c _ c' _ x hx => by
        rw [add_smul, hS.map_add i _ (h1 _ _ hx) _ (h1 _ _ hx), PowerSeries.smul_eq_C_mul, mul_smul,
          h2 _ _ (h1 _ _ hx), hS.map_smul i _ _ (h1 _ _ hx)])
      fun i r c _ x hx x' hx' => by
        rw [smul_add, hS.map_add i _ (h1 _ _ (hS.smul_mem _ _ hx)) _ (h1 _ _ hx'), ← h2 _ _ hx,
          smul_comm, h2 _ _ (h1 _ _ hx), hS.map_smul i _ _ (h1 _ _ hx)]
  constructor
  · intro h
    refine ⟨h.toIsConvenientOn, h.series_smul_mem, h.C_smul, fun n c x hc hx hxs => ?_⟩
    exact (key h.toIsConvenientOn h.series_smul_mem h.C_smul).1
      (fun A _ hA B hB hBb => h.isScalarlyBounded_smul A hA B hB hBb) n c x (fun _ => trivial)
      hc hx hxs
  · rintro ⟨hS, h1, h2, h⟩
    exact ⟨hS, h1, h2, fun A hA B hB hBb => (key hS h1 h2).2
      (fun n c x _ hc hx hxs => h n c x hc hx hxs) A (subset_univ _) hA B hB hBb⟩

end BVTheory

namespace FurtherNotions.PrefactorizationAlgebra

open TopologicalSpace (Opens)

/-- **A prefactorization algebra in differentiable cochain complexes** is one with values in
differentiable `ℝ[[ħ]]`-modules whose differentials, extension maps and products take smooth
families over `ℝⁿ` to smooth families. -/
theorem isDifferentiable_iff_contDiff {X : Type*} [TopologicalSpace X]
    (F : PrefactorizationAlgebra (PowerSeries ℝ) X)
    (probe : ∀ (U : Opens X) (p : ℤ), Set ((F.obj U).X p → ℝ)) :
    IsDifferentiable F probe ↔
      (∀ (U : Opens X) (p : ℤ), @BVTheory.IsDifferentiableSeriesModule (probe U p) ((F.obj U).X p) _
        (Module.compHom _ (algebraMap ℝ (PowerSeries ℝ))) _ Subtype.val univ) ∧
      (∀ (U : Opens X) (p : ℤ) (n : ℕ) (x : EuclideanSpace ℝ (Fin n) → (F.obj U).X p),
        (∀ φ ∈ probe U p, ContDiff ℝ ∞ fun s => φ (x s)) →
          ∀ φ ∈ probe U (p + 1), ContDiff ℝ ∞ fun s => φ ((F.obj U).d p (p + 1) (x s))) ∧
      (∀ (U W : Opens X) (h : U ≤ W) (p : ℤ) (n : ℕ)
        (x : EuclideanSpace ℝ (Fin n) → (F.obj U).X p),
        (∀ φ ∈ probe U p, ContDiff ℝ ∞ fun s => φ (x s)) →
          ∀ φ ∈ probe W p, ContDiff ℝ ∞ fun s => φ ((F.extend h).f p (x s))) ∧
      ∀ (U V W : Opens X) (hU : U ≤ W) (hV : V ≤ W) (h : Disjoint U V) (p q r : ℤ) (hr : p + q = r)
        (n : ℕ) (x : EuclideanSpace ℝ (Fin n) → (F.obj U).X p)
        (y : EuclideanSpace ℝ (Fin n) → (F.obj V).X q),
        (∀ φ ∈ probe U p, ContDiff ℝ ∞ fun s => φ (x s)) →
        (∀ φ ∈ probe V q, ContDiff ℝ ∞ fun s => φ (y s)) →
          ∀ φ ∈ probe W r, ContDiff ℝ ∞ fun s => φ (F.mul hU hV h hr (x s) (y s)) := by
  let _ (U : Opens X) (p : ℤ) : Module ℝ ((F.obj U).X p) :=
    Module.compHom _ (algebraMap ℝ (PowerSeries ℝ))
  have hlin (hF : ∀ (U : Opens X) (p : ℤ), IsConvenientOn (fun φ : probe U p => φ.1) univ)
      {U W : Opens X} {p q : ℤ} (f : (F.obj U).X p →ₗ[PowerSeries ℝ] (F.obj W).X q) :=
    ConvenientCurves.isScalarlyBoundedMap_iff_contDiff (hF U p) (f := f)
      (ζ := fun φ : probe W q => φ.1) fun φ r x _ x' _ => by
        rw [map_add, (hF W q).map_add φ _ trivial _ trivial, ← (hF W q).map_smul φ r _ trivial]
        exact congrArg (φ.1 · + _) (map_smul f (algebraMap ℝ (PowerSeries ℝ) r) x)
  have hmul (hF : ∀ (U : Opens X) (p : ℤ), IsConvenientOn (fun φ : probe U p => φ.1) univ)
      {U V W : Opens X} {p q r : ℤ}
      (m : (F.obj U).X p →ₗ[PowerSeries ℝ] (F.obj V).X q →ₗ[PowerSeries ℝ] (F.obj W).X r) :=
    ConvenientCurves.forall_image2_iff_contDiff (hF U p) (hF V q) (m := fun x y => m x y)
      (ζ := fun φ : probe W r => φ.1) (fun φ r x _ x' _ y _ => by
        rw [map_add, LinearMap.add_apply, (hF W _).map_add φ _ trivial _ trivial,
          ← (hF W _).map_smul φ r _ trivial]
        exact congrArg (φ.1 · + _) (LinearMap.congr_fun
          (map_smul m (algebraMap ℝ (PowerSeries ℝ) r) x) y)) fun φ r x _ y _ y' _ => by
        rw [map_add, (hF W _).map_add φ _ trivial _ trivial, ← (hF W _).map_smul φ r _ trivial]
        exact congrArg (φ.1 · + _) (map_smul (m x) (algebraMap ℝ (PowerSeries ℝ) r) y)
  constructor
  · intro h
    have hF (U p) := (h.isDifferentiableSeriesModule U p).toIsConvenientOn
    refine ⟨h.isDifferentiableSeriesModule, fun U p n x hx φ hφ => ?_,
      fun U W hUW p n x hx φ hφ => ?_, fun U V W hU hV hd p q r hr n x y hx hy φ hφ => ?_⟩
    · exact (hlin hF ((F.obj U).d p (p + 1)).hom).1 (h.isScalarlyBoundedMap_d U p) n x
        (fun _ => trivial) (fun φ => hx φ φ.2) ⟨φ, hφ⟩
    · exact (hlin hF ((F.extend hUW).f p).hom).1 (h.isScalarlyBoundedMap_extend hUW p) n x
        (fun _ => trivial) (fun φ => hx φ φ.2) ⟨φ, hφ⟩
    · exact (hmul hF (F.mul hU hV hd hr)).1
        (fun A _ hA B _ hB => h.isScalarlyBounded_mul hU hV hd hr A B hA hB) n x y
        (fun _ => trivial) (fun φ => hx φ φ.2) (fun _ => trivial) (fun φ => hy φ φ.2) ⟨φ, hφ⟩
  · rintro ⟨h, hd, he, hm⟩
    have hF (U p) := (h U p).toIsConvenientOn
    refine ⟨h, fun U p => ?_, fun {U W} hUW p => ?_,
      fun {U V W} hU hV hd {p q r} hr A B hA hB => ?_⟩
    · exact (hlin hF ((F.obj U).d p (p + 1)).hom).2 fun n x _ hx φ =>
        hd U p n x (fun φ hφ => hx ⟨φ, hφ⟩) φ φ.2
    · exact (hlin hF ((F.extend hUW).f p).hom).2 fun n x _ hx φ =>
        he U W hUW p n x (fun φ hφ => hx ⟨φ, hφ⟩) φ φ.2
    · exact (hmul hF (F.mul hU hV hd hr)).2 (fun n x y _ hx _ hy φ =>
        hm U V W hU hV hd p q r hr n x y (fun φ hφ => hx ⟨φ, hφ⟩) (fun φ hφ => hy ⟨φ, hφ⟩) φ φ.2)
        A (subset_univ _) hA B (subset_univ _) hB

end FurtherNotions.PrefactorizationAlgebra
