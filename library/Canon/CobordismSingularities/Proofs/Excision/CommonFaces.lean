import Canon.Bridge.Proofs.HigherBord.Smoothing.Hyperplanes
import Canon.CobordismSingularities.Proofs.Excision.ParamOperator

/-!
# Common combinations relative to face hyperplanes

Near a point of a union of face hyperplanes the retractions onto the intersections of those
through it combine, by inclusion and exclusion, to the identity on the union, whatever is done
with them afterwards.  So maps which are jointly smooth along smooth maps into these hyperplanes
are smooth relative to their union by common combinations.

## Main results

* `CobordismSingularities.Excision.exists_faceCombination`
* `CobordismSingularities.Excision.isCommonRelSmooth_faceUnion`
-/

open Set Filter Canon.Bordism HigherBord
open scoped ContDiff Topology

namespace CobordismSingularities.Excision

variable {l : ℕ}

/-- Near a point of a union of face hyperplanes an affine combination of retractions into these
hyperplanes which fix the point is the identity on the union, under every function. -/
theorem exists_faceCombination {F : Finset (Fin (l + 1))} {v₀ : Fin l → ℝ}
    (hv₀ : v₀ ∈ faceUnion F) :
    ∃ (m : ℕ) (c : Fin m → ℝ) (ψ : Fin m → (Fin l → ℝ) → Fin l → ℝ) (O : Set (Fin l → ℝ)),
      IsOpen O ∧ v₀ ∈ O ∧ ∑ i, c i = 1 ∧
      (∀ i, ψ i v₀ = v₀ ∧ Continuous (ψ i) ∧ ∃ j ∈ F, ∃ γ : (Fin l → ℝ) → ExtSimplex l,
        ContDiff ℝ ∞ (fun v ↦ (γ v).1) ∧ (∀ v, (γ v).1 j = 0) ∧ ψ i = ExtSimplex.chart l ∘ γ) ∧
      ∀ v ∈ O ∩ faceUnion F, ∀ {A : Type} [AddCommGroup A] [Module ℝ A] (f : (Fin l → ℝ) → A),
        ∑ i, c i • f (ψ i v) = f v := by
  classical
  obtain ⟨j₀, hj₀F, hj₀⟩ := hv₀
  set ch := ExtSimplex.chart l
  obtain ⟨k, hk⟩ : ∃ k, (ch.symm v₀).1 k ≠ 0 := by
    by_contra h
    exact one_ne_zero ((ch.symm v₀).2.symm.trans
      (Finset.sum_eq_zero fun i _ ↦ not_not.1 fun hi ↦ h ⟨i, hi⟩))
  let J₀ := F.filter fun j ↦ (ch.symm v₀).1 j = 0
  have hkJ₀ : k ∉ J₀ := fun h ↦ hk (Finset.mem_filter.1 h).2
  let S := J₀.powerset.erase ∅
  let e : Fin S.card ≃ {J // J ∈ S} := S.equivFin.symm
  have hSJ : ∀ i, (e i).1 ⊆ J₀ := fun i ↦
    Finset.mem_powerset.1 (Finset.mem_erase.1 (e i).2).2
  -- a value which does not change on adding one element, summed with signs over the subsets
  have halt : ∀ {A : Type} [AddCommGroup A] [Module ℝ A] (f : Finset (Fin (l + 1)) → A)
      (j : Fin (l + 1)), j ∈ J₀ → (∀ J ⊆ J₀.erase j, f (insert j J) = f J) →
      ∑ i, (-1 : ℝ) ^ ((e i).1.card + 1) • f (e i).1 = f ∅ := by
    intro A _ _ f j hj hf
    let φ : Finset (Fin (l + 1)) → A := fun J ↦ (-1 : ℝ) ^ (J.card + 1) • f J
    have h0 : ∑ J ∈ (insert j (J₀.erase j)).powerset, φ J = 0 := by
      rw [Finset.sum_powerset_insert (Finset.notMem_erase j J₀), ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun J hJ ↦ ?_
      have hJ' := Finset.mem_powerset.1 hJ
      simp only [φ, hf J hJ',
        Finset.card_insert_of_notMem fun h ↦ Finset.notMem_erase j J₀ (hJ' h),
        pow_succ (-1 : ℝ) (J.card + 1), mul_neg_one, neg_smul, add_neg_cancel]
    rw [Finset.insert_erase hj,
      ← Finset.add_sum_erase _ φ (Finset.empty_mem_powerset J₀)] at h0
    calc ∑ i, φ (e i).1 = ∑ J ∈ S, φ J :=
          (Equiv.sum_comp e fun J ↦ φ J.1).trans (Finset.sum_attach S φ)
      _ = f ∅ := by
        simp only [φ, Finset.card_empty, zero_add, pow_one, neg_smul, one_smul] at h0
        exact (neg_add_eq_zero.1 h0).symm
  refine ⟨S.card, fun i ↦ (-1) ^ ((e i).1.card + 1),
    fun i v ↦ ch (faceProjection (e i).1 k (ch.symm v)),
    {v | ∀ i, (ch.symm v₀).1 i ≠ 0 → (ch.symm v).1 i ≠ 0}, ?_, fun i hi ↦ hi, ?_,
    fun i ↦ ⟨?_, ?_, ?_⟩, fun v hv A _ _ f ↦ ?_⟩
  · simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun _ ↦ isOpen_ne_fun
      ((continuous_apply i).comp (continuous_subtype_val.comp ch.symm.continuous))
      continuous_const
  · simpa using halt (fun _ ↦ (1 : ℝ)) j₀ (Finset.mem_filter.2 ⟨hj₀F, hj₀⟩) fun _ _ ↦ rfl
  · have hzero : ∀ j ∈ (e i).1, (ch.symm v₀).1 j = 0 := fun j hj ↦
      (Finset.mem_filter.1 (hSJ i hj)).2
    refine (congrArg ch (ExtSimplex.ext (funext fun i' ↦ ?_))).trans (ch.apply_symm_apply v₀)
    show (if i' ∈ (e i).1 then (0 : ℝ) else (ch.symm v₀).1 i') +
      (if i' = k then ∑ j ∈ (e i).1, (ch.symm v₀).1 j else 0) = (ch.symm v₀).1 i'
    rw [Finset.sum_eq_zero hzero, ite_self, add_zero]
    split_ifs with h
    exacts [(hzero i' h).symm, rfl]
  · exact ch.continuous.comp (Continuous.subtype_mk contDiff_faceProjection.continuous _)
  · obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.2 (Finset.mem_erase.1 (e i).2).1
    exact ⟨j, (Finset.mem_filter.1 (hSJ i hj)).1, _, contDiff_faceProjection,
      fun v ↦ faceProjection_apply_mem (fun h ↦ hkJ₀ (hSJ i h)) _ hj, rfl⟩
  · obtain ⟨hvO, j, hjF, hj⟩ := hv
    have hjJ₀ : j ∈ J₀ := Finset.mem_filter.2 ⟨hjF, not_not.1 fun h ↦ hvO j h hj⟩
    refine (halt (fun J ↦ f (ch (faceProjection J k (ch.symm v)))) j hjJ₀ fun J hJ ↦ ?_).trans ?_
    · have hk' : k ∉ insert j J := fun h ↦ hkJ₀ ((Finset.mem_insert.1 h).elim (fun h' ↦ h' ▸ hjJ₀)
        fun h' ↦ Finset.erase_subset _ _ (hJ h'))
      exact congrArg (fun x ↦ f (ch x)) (faceProjection_insert hk' hj)
    · refine congrArg f ((congrArg ch (ExtSimplex.ext (funext fun i' ↦ ?_))).trans
        (ch.apply_symm_apply v))
      show (if i' ∈ (∅ : Finset _) then (0 : ℝ) else _) +
        (if i' = k then ∑ j ∈ (∅ : Finset (Fin (l + 1))), _ else 0) = _
      simp

variable {ι : Type} {E F : ι → Type} [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
  [∀ j, NormedAddCommGroup (F j)] [∀ j, NormedSpace ℝ (F j)]

/-- Maps which are jointly smooth along smooth maps into some face hyperplanes are smooth relative
to their union by common combinations. -/
theorem isCommonRelSmooth_faceUnion (S : Finset (Fin (l + 1)))
    {g : ∀ a, E a × (Fin l → ℝ) → F a} {W : ∀ a, Set (E a × (Fin l → ℝ))}
    (hg : ∀ a, ∀ j ∈ S, ∀ γ : (Fin l → ℝ) → ExtSimplex l, ContDiff ℝ ∞ (fun v ↦ (γ v).1) →
      (∀ v, (γ v).1 j = 0) →
      ContDiffOn ℝ ∞ (fun x : E a × (Fin l → ℝ) ↦ g a (x.1, ExtSimplex.chart l (γ x.2)))
        ((fun x : E a × (Fin l → ℝ) ↦ (x.1, ExtSimplex.chart l (γ x.2))) ⁻¹' W a)) :
    IsCommonRelSmooth g W (faceUnion S) := by
  intro v₀ hv₀
  obtain ⟨m, c, ψ, O, hO, hvO, hc, hψ, hexact⟩ := exists_faceCombination hv₀
  refine ⟨m, c, ψ, O, hO, hvO, hc, fun i ↦ ⟨(hψ i).1, (hψ i).2.1, fun a ↦ ?_⟩,
    fun v hv a e _ ↦ hexact v hv fun x ↦ g a (e, x)⟩
  obtain ⟨j, hj, γ, hγ, hγj, hψγ⟩ := (hψ i).2.2
  rw [hψγ]
  exact hg a j hj γ hγ hγj

end CobordismSingularities.Excision
