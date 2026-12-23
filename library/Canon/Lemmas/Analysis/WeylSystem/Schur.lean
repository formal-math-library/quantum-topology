import Canon.Lemmas.Analysis.WeylSystem.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# Schur's lemma for Weyl systems

A Weyl system is irreducible when no closed subspace other than `0` and the whole space is
invariant. An operator that commutes with an irreducible system is then a scalar: otherwise two
functions of a self-adjoint commuting operator with disjoint supports would give a proper
invariant closed subspace.

## Main results

* `WeylSystem.Irreducible`: irreducibility.
* `WeylSystem.Irreducible.dense_span`: every nonzero vector is cyclic.
* `WeylSystem.exists_eq_smul_one_of_commute`: Schur's lemma.
-/

open scoped InnerProductSpace ComplexStarModule

noncomputable section

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {ω : LinearMap.BilinForm ℝ E} {W : E → H →L[ℂ] H}

namespace WeylSystem

/-- A family of operators is irreducible when `0` and the whole space are the only closed
invariant subspaces. -/
def Irreducible (W : E → H →L[ℂ] H) : Prop :=
  ∀ K : Submodule ℂ H, IsClosed (K : Set H) → (∀ v, ∀ x ∈ K, W v x ∈ K) → K = ⊥ ∨ K = ⊤

/-- The adjoint of the operator at `v` is the operator at `-v`. -/
theorem inner_map_left (hW : WeylSystem ω W) (v : E) (x y : H) :
    ⟪W v x, y⟫_ℂ = ⟪x, W (-v) y⟫_ℂ := by
  have hy : W v (W (-v) y) = y := by
    have h := DFunLike.congr_fun (hW.map_mul v (-v)) y
    simpa [hW.alt, hW.map_zero] using h
  conv_lhs => rw [← hy]
  exact (LinearMap.norm_map_iff_inner_map_map (W v)).1 (hW.norm_map v) x _

/-- In an irreducible system every nonzero vector is cyclic. -/
theorem Irreducible.dense_span (hW : WeylSystem ω W) (hirr : Irreducible W) {x : H}
    (hx : x ≠ 0) : Dense (Submodule.span ℂ (Set.range fun u => W u x) : Set H) := by
  set S := Submodule.span ℂ (Set.range fun u => W u x) with hS
  have hinv : ∀ v, ∀ y ∈ S, W v y ∈ S := by
    intro v y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨u, rfl⟩ := hy
      have h := DFunLike.congr_fun (hW.map_mul v u) x
      simp only [mul_apply_eq_comp, smul_apply] at h
      simp only [h]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    | zero => rw [_root_.map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [_root_.map_add]; exact add_mem ha hb
    | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ r ha
  rcases hirr S.topologicalClosure S.isClosed_topologicalClosure
    (fun v => fun y hy => map_mem_closure (W v).continuous hy (hinv v)) with h | h
  · refine absurd ?_ hx
    have hmem : x ∈ S.topologicalClosure :=
      S.le_topologicalClosure (Submodule.subset_span ⟨0, by simp [hW.map_zero]⟩)
    rwa [h, Submodule.mem_bot] at hmem
  · exact Submodule.dense_iff_topologicalClosure_eq_top.2 h

variable [CompleteSpace H]

omit [AddCommGroup E] [Module ℝ E] in
/-- A self-adjoint operator that commutes with an irreducible system is a real scalar. -/
theorem exists_eq_smul_one_of_isSelfAdjoint (hirr : Irreducible W) {A : H →L[ℂ] H}
    (hA : IsSelfAdjoint A) (hc : ∀ v, Commute A (W v)) : ∃ r : ℝ, A = (r : ℂ) • 1 := by
  rcases subsingleton_or_nontrivial H with hs | hs
  · exact ⟨0, ContinuousLinearMap.ext fun x => Subsingleton.elim _ _⟩
  obtain ⟨a, ha⟩ := ContinuousFunctionalCalculus.spectrum_nonempty (R := ℝ) A hA
  refine ⟨a, ?_⟩
  have hsub : spectrum ℝ A ⊆ {a} := by
    intro b hb
    rw [Set.mem_singleton_iff]
    by_contra hne
    set d := |b - a| / 2 with hd
    have hd0 : 0 < d := by
      have : 0 < |b - a| := abs_pos.2 (sub_ne_zero.2 hne)
      positivity
    let f : ℝ → ℝ := fun x => max 0 (d - |x - a|)
    let g : ℝ → ℝ := fun x => max 0 (d - |x - b|)
    have hfg : cfc f A * cfc g A = 0 := by
      rw [← cfc_mul f g A (by fun_prop) (by fun_prop)]
      refine (cfc_congr fun x _ => ?_).trans (cfc_const_zero ℝ A)
      rcases le_or_gt d |x - a| with h | h
      · simp [f, h]
      · have h' : d ≤ |x - b| := by
          have htri : |b - a| ≤ |x - a| + |x - b| := by
            rw [show b - a = x - a - (x - b) by ring]
            exact abs_sub _ _
          linarith
        simp [g, h']
    let K : Submodule ℂ H := (LinearMap.range (cfc g A).toLinearMap).topologicalClosure
    have hinv : ∀ v, ∀ x ∈ K, W v x ∈ K := fun v x hx =>
      map_mem_closure (W v).continuous hx fun y hy => by
        obtain ⟨z, rfl⟩ := hy
        exact ⟨W v z, DFunLike.congr_fun ((hc v).cfc_real g).eq z⟩
    rcases hirr K (Submodule.isClosed_topologicalClosure _) hinv with h | h
    · have hg : cfc g A = 0 := ContinuousLinearMap.ext fun z => by
        have hmem : cfc g A z ∈ K := Submodule.le_topologicalClosure _ ⟨z, rfl⟩
        rwa [h, Submodule.mem_bot] at hmem
      have := eqOn_of_cfc_eq_cfc (R := ℝ) (g := fun _ => 0)
        (hg.trans (cfc_const_zero ℝ A).symm) (hf := by fun_prop) (ha := hA) (hg := by fun_prop) hb
      simp [g] at this
      linarith
    · have hf : cfc f A = 0 := ContinuousLinearMap.ext fun z => by
        have hd' : Dense (Set.range fun w => cfc g A w) := by
          have := Submodule.dense_iff_topologicalClosure_eq_top.2 h
          rw [LinearMap.coe_range] at this
          exact this
        exact congrFun (Continuous.ext_on hd' (cfc f A).continuous continuous_const
          (g := fun _ => 0) fun y hy => by
            obtain ⟨w, rfl⟩ := hy
            exact DFunLike.congr_fun hfg w) z
      have := eqOn_of_cfc_eq_cfc (R := ℝ) (g := fun _ => 0)
        (hf.trans (cfc_const_zero ℝ A).symm) (hf := by fun_prop) (ha := hA) (hg := by fun_prop) ha
      simp [f] at this
      linarith
  rw [CFC.eq_algebraMap_of_spectrum_subset_singleton A a hsub hA,
    IsScalarTower.algebraMap_apply ℝ ℂ (H →L[ℂ] H), Algebra.algebraMap_eq_smul_one]
  rfl

/-- **Schur's lemma.** An operator that commutes with an irreducible Weyl system is a scalar. -/
theorem exists_eq_smul_one_of_commute (hW : WeylSystem ω W) (hirr : Irreducible W)
    {T : H →L[ℂ] H} (hT : ∀ v, Commute T (W v)) : ∃ c : ℂ, T = c • 1 := by
  have hstarW : ∀ v, star (W v) = W (-v) := fun v => by
    rw [ContinuousLinearMap.star_eq_adjoint]
    refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y => ?_).symm
    rw [hW.inner_map_left, neg_neg]
  have hstar : ∀ v, Commute (star T) (W v) := fun v => by
    have h := (hT (-v)).star_star
    rwa [hstarW, neg_neg] at h
  have hre : ∀ v, Commute ((ℜ T : H →L[ℂ] H)) (W v) := fun v => by
    rw [realPart_apply_coe]
    exact ((hT v).add_left (hstar v)).smul_left _
  have him : ∀ v, Commute ((ℑ T : H →L[ℂ] H)) (W v) := fun v => by
    rw [imaginaryPart_apply_coe]
    exact (((hT v).sub_left (hstar v)).smul_left _).smul_left _
  obtain ⟨r, hr⟩ := exists_eq_smul_one_of_isSelfAdjoint hirr (ℜ T).2 hre
  obtain ⟨s, hs⟩ := exists_eq_smul_one_of_isSelfAdjoint hirr (ℑ T).2 him
  refine ⟨(r : ℂ) + Complex.I * s, ?_⟩
  conv_lhs => rw [← realPart_add_I_smul_imaginaryPart T]
  rw [hr, hs, smul_smul, add_smul]

end WeylSystem
