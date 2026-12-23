import Canon.Lemmas.Algebra.Homology.LocalizedHomology
import Mathlib.Algebra.DirectSum.Module

/-!
# The homology of direct sums

If a complex of modules is the direct sum of other complexes, its homology is the direct sum of
theirs.

## Main results

* `CategoryTheory.ShortComplex.bijective_toModule_homologyMap`
* `HomologicalComplex.bijective_toModule_homologyMap`
-/

universe v u

open CategoryTheory DirectSum

noncomputable section

variable {R : Type u} [CommRing R] {W : Type*} [DecidableEq W]

/-- The value of a map on a direct sum. -/
theorem DirectSum.toModule_apply_eq_sum_support {M : W → Type*} {N : Type*}
    [∀ w, AddCommGroup (M w)] [∀ w, Module R (M w)] [AddCommGroup N] [Module R N]
    [∀ w (x : M w), Decidable (x ≠ 0)]
    (f : ∀ w, M w →ₗ[R] N) (x : ⨁ w, M w) :
    DirectSum.toModule R W N f x = ∑ w ∈ x.support, f w (x w) := by
  conv_lhs => rw [← DirectSum.sum_support_of x]
  rw [map_sum]
  exact Finset.sum_congr rfl fun w _ => DirectSum.toModule_lof R w (x w)

namespace CategoryTheory.ShortComplex

variable {T : W → ShortComplex (ModuleCat.{v} R)} {S : ShortComplex (ModuleCat.{v} R)}
  (φ : ∀ w, T w ⟶ S)

/-- **Homology commutes with direct sums.** -/
theorem bijective_toModule_homologyMap
    (h₁ : Function.Surjective (DirectSum.toModule R W S.X₁ fun w => (φ w).τ₁.hom))
    (h₂ : Function.Bijective (DirectSum.toModule R W S.X₂ fun w => (φ w).τ₂.hom))
    (h₃ : Function.Injective (DirectSum.toModule R W S.X₃ fun w => (φ w).τ₃.hom)) :
    Function.Bijective (DirectSum.toModule R W S.homology fun w => (homologyMap (φ w)).hom) := by
  have hπ (w) (z : (T w).cycles) :
      homologyMap (φ w) ((T w).homologyπ z) = S.homologyπ (cyclesMap (φ w) z) :=
    congr($(homologyπ_naturality (φ w)) z)
  have hi (w) (z : (T w).cycles) : S.iCycles (cyclesMap (φ w) z) = (φ w).τ₂ ((T w).iCycles z) :=
    congr($(cyclesMap_i (φ w)) z)
  have hinj : Function.Injective S.iCycles :=
    (ModuleCat.mono_iff_injective S.iCycles).1 inferInstance
  have hf : DirectSum.toModule R W S.X₂ (fun w => (φ w).τ₂.hom) ∘ₗ
      DirectSum.lmap (fun w => (T w).f.hom) =
        S.f.hom ∘ₗ DirectSum.toModule R W S.X₁ fun w => (φ w).τ₁.hom :=
    DirectSum.linearMap_ext _ fun w => LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, DirectSum.lmap_lof, DirectSum.toModule_lof]
      exact congr($((φ w).comm₁₂) x).symm
  have hg : DirectSum.toModule R W S.X₃ (fun w => (φ w).τ₃.hom) ∘ₗ
      DirectSum.lmap (fun w => (T w).g.hom) =
        S.g.hom ∘ₗ DirectSum.toModule R W S.X₂ fun w => (φ w).τ₂.hom :=
    DirectSum.linearMap_ext _ fun w => LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, DirectSum.lmap_lof, DirectSum.toModule_lof]
      exact congr($((φ w).comm₂₃) x).symm
  classical
  refine ⟨(injective_iff_map_eq_zero _).2 fun d hd => ?_, fun c => ?_⟩
  · choose z hz using fun w => (T w).homologyπ_surjective (d w)
    let y : ⨁ w, (T w).X₂ := ∑ w ∈ d.support, .lof R W (fun w => (T w).X₂) w ((T w).iCycles (z w))
    have h4 : S.homologyπ (∑ w ∈ d.support, cyclesMap (φ w) (z w)) = 0 := by
      rw [DirectSum.toModule_apply_eq_sum_support] at hd
      rw [map_sum, ← hd]
      exact Finset.sum_congr rfl fun w _ => (hπ w (z w)).symm.trans (congrArg _ (hz w))
    obtain ⟨x, hx⟩ := (homologyπ_eq_zero_iff _).1 h4
    obtain ⟨x, rfl⟩ := h₁ x
    have h5 : y = DirectSum.lmap (fun w => (T w).f.hom) x := h₂.1 <| by
      refine Eq.trans ?_ (hx.symm.trans (LinearMap.congr_fun hf x).symm)
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [DirectSum.toModule_lof]
      exact (hi w (z w)).symm
    refine DFinsupp.ext fun w => ?_
    by_contra hw
    refine hw ((hz w).symm.trans ((homologyπ_eq_zero_iff _).2 ⟨x w, ?_⟩))
    refine (DFunLike.congr_fun h5 w).symm.trans ((DFinsupp.finsetSum_apply _ _ w).trans ?_)
    rw [Finset.sum_eq_single w]
    · exact DirectSum.lof_apply R w _
    · exact fun w' _ h => DirectSum.of_eq_of_ne w' w _ h.symm
    · exact fun h => absurd (DFinsupp.mem_support_iff.2 hw) h
  · obtain ⟨z, rfl⟩ := S.homologyπ_surjective c
    obtain ⟨y, hy⟩ := h₂.2 (S.iCycles z)
    have h4 : DirectSum.lmap (fun w => (T w).g.hom) y = 0 := h₃ <| by
      rw [map_zero]
      refine (LinearMap.congr_fun hg y).trans ((congrArg S.g hy).trans ?_)
      exact congr($(S.iCycles_g) z)
    choose z' hz' using fun w => exists_iCycles_eq (y w) (DFunLike.congr_fun h4 w)
    have h5 : ∑ w ∈ y.support, cyclesMap (φ w) (z' w) = z := hinj <| by
      rw [map_sum, ← hy, DirectSum.toModule_apply_eq_sum_support]
      exact Finset.sum_congr rfl fun w _ => (hi w (z' w)).trans (congrArg _ (hz' w))
    refine ⟨∑ w ∈ y.support, .lof R W _ w ((T w).homologyπ (z' w)), ?_⟩
    rw [map_sum, ← h5, map_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [DirectSum.toModule_lof]
    exact hπ w (z' w)

end CategoryTheory.ShortComplex

namespace HomologicalComplex

variable {ι : Type*} {c : ComplexShape ι} {L : W → HomologicalComplex (ModuleCat.{v} R) c}
  {K : HomologicalComplex (ModuleCat.{v} R) c}

/-- **The homology of a direct sum of complexes** is the direct sum of their homologies. -/
theorem bijective_toModule_homologyMap (φ : ∀ w, L w ⟶ K)
    (h : ∀ i, Function.Bijective (DirectSum.toModule R W (K.X i) fun w => ((φ w).f i).hom))
    (i : ι) : Function.Bijective
      (DirectSum.toModule R W (K.homology i) fun w => (homologyMap (φ w) i).hom) :=
  ShortComplex.bijective_toModule_homologyMap
    (fun w => (shortComplexFunctor (ModuleCat.{v} R) c i).map (φ w)) (h _).2 (h i) (h _).1

end HomologicalComplex
