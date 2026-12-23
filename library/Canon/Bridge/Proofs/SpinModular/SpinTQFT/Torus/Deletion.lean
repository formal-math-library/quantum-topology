/-
Threading one on a component of a link in a manifold deletes it.
-/
import Canon.Other.Proofs.Lemmas.Skein.Tubular.CopiesOfCopies

/-!
# Threading one deletes a component

A framed link in a manifold threaded with the constant polynomial one outside a selection of its
components is the selection threaded with the others.

## Main results

* `Canon.SkeinModule.threadEach_eq_of_band_selection`
-/

noncomputable section

open Finset
open scoped Manifold ContDiff

namespace Canon.SkeinModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : ManifoldOrientation I M} {R : Type*} [CommRing R] {A : Rˣ}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- Parallel copies with none of the components outside a selection are parallel copies of the
selection. -/
theorem isParallelCopies_selection {K K' L : FramedLink I M}
    (ι : Fin K'.numComponents ↪ Fin K.numComponents) (hb : ∀ c t, K'.band c t = K.band (ι c) t)
    {i : Fin K.numComponents → ℕ} (h0 : ∀ c, c ∉ Set.range ι → i c = 0)
    (h : K.IsParallelCopies i L) : K'.IsParallelCopies (i ∘ ι) L := by
  obtain ⟨e, δ, he, hd, hK, f, s, hs, hsδ, hL⟩ := h
  have hbij : Function.Bijective fun p : (Σ c, Fin (i (ι c))) =>
      (⟨ι p.1, p.2⟩ : Σ c, Fin (i c)) := by
    refine ⟨fun ⟨a, x⟩ ⟨b, y⟩ hab => ?_, fun ⟨c, x⟩ => ?_⟩
    · obtain rfl : a = b := ι.injective (congrArg Sigma.fst hab)
      exact congrArg (Sigma.mk a) (eq_of_heq (Sigma.mk.inj_iff.1 hab).2)
    · obtain ⟨a, rfl⟩ : c ∈ Set.range ι := by
        by_contra hc
        have := x.isLt
        have := h0 c hc
        omega
      exact ⟨⟨a, x⟩, rfl⟩
  set g := Equiv.ofBijective _ hbij
  have hf : ∀ j, (f j).1 = ι (g.symm (f j)).1 := fun j => by
    conv_lhs => rw [← g.apply_symm_apply (f j)]
    rfl
  exact ⟨fun c => e (ι c), δ, fun c => he _, fun c c' t t' u u' hu hu' hh =>
      ι.injective (hd _ _ _ _ _ _ hu hu' hh), fun c t => (hb c t).trans (hK _ t), f.trans g.symm, s,
    fun j j' hj hjs => hs j j' ((hf j).trans ((congrArg ι hj).trans (hf j').symm)) hjs, hsδ,
    fun j t => (hL j t).trans (by rw [hf j]; rfl)⟩

/-- Threading one outside a selection of the components leaves the selection. -/
theorem threadEach_eq_of_band_selection (K K' : FramedLink I M)
    (ι : Fin K'.numComponents ↪ Fin K.numComponents) (hb : ∀ c t, K'.band c t = K.band (ι c) t)
    (P : Fin K.numComponents → Polynomial R) (h1 : ∀ c, c ∉ Set.range ι → P c = 1) :
    threadEach o A K P = threadEach o A K' (P ∘ ι) := by
  classical
  have hcoe : ∀ c, c ∉ Set.range ι → (P c).support ⊆ {0} := fun c hc => by
    rw [h1 c hc, ← Polynomial.C_1]
    exact Polynomial.support_C_subset _
  rw [threadEach_eq_sum_of_subset K P
    (s := fun c => if c ∈ Set.range ι then (P c).support else {0})
    (fun c => by split_ifs with hc <;> [exact subset_rfl; exact hcoe c hc]), threadEach]
  refine sum_nbij' (fun i c => i (ι c)) (fun j => Function.extend ι j 0) (fun i hi => ?_)
    (fun j hj => ?_) (fun i hi => ?_) (fun j _ => funext fun c => ι.injective.extend_apply _ _ _)
    fun i hi => ?_
  · exact Fintype.mem_piFinset.2 fun c => by simpa using Fintype.mem_piFinset.1 hi (ι c)
  · refine Fintype.mem_piFinset.2 fun c => ?_
    by_cases hc : c ∈ Set.range ι
    · obtain ⟨a, rfl⟩ := hc
      rw [if_pos (Set.mem_range_self a), ι.injective.extend_apply]
      exact Fintype.mem_piFinset.1 hj a
    · rw [if_neg hc, Function.extend_apply' _ _ _ hc]
      simp
  · funext c
    by_cases hc : c ∈ Set.range ι
    · obtain ⟨a, rfl⟩ := hc
      exact ι.injective.extend_apply _ _ _
    · have := Fintype.mem_piFinset.1 hi c
      rw [if_neg hc, mem_singleton] at this
      rw [Function.extend_apply' _ _ _ hc, this]
      rfl
  have hz : ∀ c, c ∉ Set.range ι → i c = 0 := fun c hc => by
    have := Fintype.mem_piFinset.1 hi c
    rwa [if_neg hc, mem_singleton] at this
  congr 1
  · rw [show ∏ c, ((P ∘ ι) c).coeff (i (ι c)) = ∏ c ∈ univ.map ι, (P c).coeff (i c) from
      (prod_map univ ι fun c => (P c).coeff (i c)).symm]
    refine (prod_subset (subset_univ _) fun c _ hc => ?_).symm
    have hc' : c ∉ Set.range ι := fun ⟨a, ha⟩ => hc (mem_map.2 ⟨a, mem_univ _, ha⟩)
    rw [h1 c hc', hz c hc']
    simp
  · exact mk_eq_mk_of_isIsotopic
      ((isParallelCopies_selection ι hb hz (K.isParallelCopies_parallel i)).isIsotopic
        (K'.isParallelCopies_parallel _))

end Canon.SkeinModule

end
