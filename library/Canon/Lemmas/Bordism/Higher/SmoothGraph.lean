import Canon.Bordism.Higher.Stable
import Canon.Lemmas.Bordism.Higher.Box
import Canon.Lemmas.Bordism.Higher.FibrePreimage

/-!
# The graph of a smooth function over a box

The graph of a smooth function from `ℝ^d` to `ℝ^r` over the open box spanned by intervals is a
bordism of dimension `d` embedded in `ℝ^r × ℝ^d`.  With one coordinate more in the ambient space
there is such a graph that meets the smaller ambient space in one given point only.

## Main results

* `HigherBord.PBordSimplex.exists_graph`: the graph of a smooth function.
* `HigherBord.PBordSimplex.exists_inter_eq_singleton`: a graph through a single point.
-/

open scoped ContDiff

namespace HigherBord.PBordSimplex

variable {r d : ℕ} {k : Fin d → ℕ}

/-- The graph of a smooth function over the box spanned by intervals is a bordism. -/
theorem exists_graph (I : ∀ i, IntSimplex (k i) 0) {c : (Fin d → ℝ) → Fin r → ℝ}
    (hc : ContDiff ℝ ∞ c) :
    ∃ σ : PBordSimplex r d d k 0, σ.I = I ∧ σ.M = {x | x.1 = c x.2.1 ∧ x.2 ∈ boxFamily I} := by
  obtain ⟨τ, hI, hM⟩ := (box I).exists_toInf_image_eq r.zero_le
  have hτ : τ.M = {x | x.1 = 0 ∧ x.2 ∈ boxFamily I} := by
    refine Set.image_injective.2 Total.toInf_injective (hM.trans ?_)
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨(0, x.2), ⟨rfl, hx⟩, Prod.ext (funext fun i => ?_) rfl⟩
      simp [Total.toInf, extendZero]
    · rintro ⟨x, ⟨h0, hx⟩, rfl⟩
      refine ⟨(0, x.2), hx, Prod.ext (funext fun i => ?_) rfl⟩
      simp [Total.toInf, extendZero, h0]
  let φ : Ambient r d 0 → Fin r → ℝ := fun e => e.1 - c e.2.1
  have hφ : ContDiff ℝ ∞ φ := contDiff_fst.sub (hc.comp (contDiff_fst.comp contDiff_snd))
  have hpre : Total.fibreMap φ ⁻¹' τ.M = {x | x.1 = c x.2.1 ∧ x.2 ∈ boxFamily I} := by
    rw [hτ]
    ext x
    exact and_congr_left fun _ => sub_eq_zero
  have hb : Bornology.IsBounded (Prod.fst '' (Total.fibreMap φ ⁻¹' τ.M)) := by
    have hK : IsCompact (Set.univ.pi fun i : Fin d =>
        Set.Icc ((I i).a 0 (ExtSimplex.vertex 0))
          ((I i).b (Fin.last (k i)) (ExtSimplex.vertex 0))) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    refine ((hK.image hc.continuous).isBounded).subset ?_
    rw [hpre]
    rintro v ⟨x, ⟨hv, hbox⟩, rfl⟩
    refine ⟨x.2.1, fun i _ => ?_, hv.symm⟩
    have h := hbox i
    rw [Subsingleton.elim x.2.2 (ExtSimplex.vertex 0)] at h
    exact ⟨h.1.le, h.2.le⟩
  refine ⟨τ.fibrePreimage φ hφ (fun x u => ⟨u, ?_⟩) hb, hI, hpre⟩
  have h1 : HasFDerivAt φ (ContinuousLinearMap.fst ℝ _ _ - (fderiv ℝ c x.2.1).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))) x :=
    hasFDerivAt_fst.sub ((hc.differentiable (by simp) x.2.1).hasFDerivAt.comp x
      (hasFDerivAt_fst.comp x hasFDerivAt_snd))
  rw [h1.fderiv]
  simp

/-- Through every point over a box runs a bordism that meets the ambient space of that point
nowhere else. -/
theorem exists_inter_eq_singleton (I : ∀ i, IntSimplex (k i) 0) (a : Total r d 0)
    (ha : a.2 ∈ boxFamily I) :
    ∃ σ : PBordSimplex (r + 1) d d k 0, σ.I = I ∧
      Total.toInf '' σ.M ∩ Set.range (Total.toInf : Total r d 0 → TotalInf d 0) = {a.toInf} := by
  let c : (Fin d → ℝ) → Fin (r + 1) → ℝ := fun t => Fin.snoc a.1 (∑ i, (t i - a.2.1 i) ^ 2)
  have hc : ContDiff ℝ ∞ c := by
    refine contDiff_pi.2 fun j => ?_
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [c, Fin.snoc_last]
      fun_prop
    · simp only [c, Fin.snoc_castSucc]
      exact contDiff_const
  have hca : extendZero (r + 1) (c a.2.1) = extendZero r a.1 :=
    (extendZero_succ _ (by simp [c])).trans (congrArg _ (funext fun i => by simp [c]))
  obtain ⟨σ, hI, hM⟩ := exists_graph I hc
  refine ⟨σ, hI, Set.eq_singleton_iff_unique_mem.2
    ⟨⟨⟨(c a.2.1, a.2), hM ▸ ⟨rfl, ha⟩, Prod.ext hca rfl⟩, a, rfl⟩, ?_⟩⟩
  rintro _ ⟨⟨x, hx, rfl⟩, b, hb⟩
  rw [hM] at hx
  have h1 : ∑ i, (x.2.1 i - a.2.1 i) ^ 2 = 0 := by
    have h := congrFun (congrArg Prod.fst hb) r
    simp only [Total.toInf, extendZero, lt_irrefl, dite_false, Nat.lt_succ_self, dite_true] at h
    rw [h, hx.1]
    exact (Fin.snoc_last (α := fun _ => ℝ) _ _).symm
  have h2 : x.2.1 = a.2.1 := funext fun i => sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h1 i (Finset.mem_univ i)))
  exact Prod.ext ((congrArg (extendZero (r + 1)) (hx.1.trans (congrArg c h2))).trans hca)
    (Prod.ext h2 (Subsingleton.elim _ _))

end HigherBord.PBordSimplex
