/-
Distributional functionals are given by currents on the powers of the boundary.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.ResidualShape
import Canon.Lemmas.FieldTheory.BVBFV.Kernel.Current
import Canon.Lemmas.FieldTheory.BVBFV.State.Distributional
import Canon.Lemmas.Manifold.SmoothFormTopology.Complete

/-!
# Distributional functionals and currents

A formal function of residual and boundary fields is distributional, that is, continuous in every
boundary field, exactly when for all residual arguments and all kinds of boundary fields it is the
value of a current on a power of the boundary at the product of the fields.  A current is a
continuous linear functional on the smooth forms.  This is the kernel theorem of Schwartz.

## Main results

* `BVBFV.tendsToZeroSmoothly_iff`: smooth convergence to zero in terms of the smooth topology.
* `BVBFV.isDistributional_iff_exists_current`: the theorem.
-/

open scoped Manifold ContDiff Topology
open Filter Set Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

open Kernel

variable {n : ℕ} {P : PolarisedManifold n}

/-- Forms tend to zero smoothly exactly when they do so in the smooth topology. -/
theorem tendsToZeroSmoothly_iff {q : ℕ}
    {β : ℕ → (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ} :
    TendsToZeroSmoothly β ↔
      Tendsto β atTop (@nhds _ (smoothFormTopology (𝓡 n) P.N ℝ q) 0) := by
  rw [SmoothForms.tendsto_nhds_iff]
  refine forall₂_congr fun c k => ⟨fun h K hK hKs => ?_, fun h K hKs hK => ?_⟩
  all_goals
    have hd : ∀ (η : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ), EqOn
        (iteratedFDeriv ℝ k (formInChartB (𝓡 n) c η)) (SmoothForms.chartDeriv η c k) K :=
      fun η z hz => (iteratedFDerivWithin_of_isOpen k (isOpen_extChartAt_target c) (hKs hz)).symm
    have h0 : EqOn (0 : EuclideanSpace ℝ (Fin n) → _) (SmoothForms.chartDeriv
        (0 : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ) c k) K := fun z hz => by
      rw [← hd 0 hz, formInChart_zero]
      exact (congrFun iteratedFDeriv_fun_zero z).symm
  · exact ((h K hKs hK).congr (Eventually.of_forall fun j => hd _)).congr_right h0
  · exact ((h K hK hKs).congr (Eventually.of_forall fun j => (hd _).symm)).congr_right h0.symm

open Classical in
/-- A smooth form on the boundary, restricted to an open and closed part. -/
def restrictForm {s : Set P.N} (hs : IsClopen s) (q : ℕ) :
    smoothForms (𝓡 n) P.N q →ₗ[ℝ] formsOn P s q where
  toFun β := ⟨fun z => (if z ∈ s then (1 : ℝ) else 0) • β.1 z, isSmoothForm_piecewise hs β.2,
    fun y hy => by simp [hy]⟩
  map_add' β β' := Subtype.ext (funext fun z => smul_add _ _ _)
  map_smul' c β := Subtype.ext (funext fun z => smul_comm (if z ∈ s then (1 : ℝ) else 0) c (β.1 z))

/-- A form supported in the part is its restriction. -/
theorem restrictForm_eq {s : Set P.N} (hs : IsClopen s) {q : ℕ} (β : formsOn P s q) :
    restrictForm hs q ⟨β.1, β.2.1⟩ = β := by
  refine Subtype.ext (funext fun z => ?_)
  by_cases hz : z ∈ s
  · simp [restrictForm, hz]
  · simp [restrictForm, β.2.2 z hz]

/-- The restriction is continuous along sequences that tend to zero. -/
theorem tendsToZeroSmoothly_restrictForm {s : Set P.N} (hs : IsClopen s) {q : ℕ}
    {β : ℕ → smoothForms (𝓡 n) P.N q} (h : TendsToZeroSmoothly fun j => (β j).1) :
    TendsToZeroSmoothly fun j => (restrictForm hs q (β j)).1 := by
  intro c k K hK hc
  have h1 := Metric.tendstoUniformlyOn_iff.1 (h c k K hK hc)
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  filter_upwards [h1 ε hε] with j hj z hz
  have key : ∀ η : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ,
      (∀ᶠ x in 𝓝 ((extChartAt (𝓡 n) c).symm z), (restrictForm hs q (β j)).1 x = η x) →
        iteratedFDeriv ℝ k (formInChartB (𝓡 n) c (restrictForm hs q (β j)).1) z =
          iteratedFDeriv ℝ k (formInChartB (𝓡 n) c η) z := fun η hη => by
    have h := formInChart_eventuallyEq_of_eventuallyEq c (hK hz) hη
    rw [ModelWithCorners.range_eq_univ, nhdsWithin_univ] at h
    exact (Filter.EventuallyEq.iteratedFDeriv ℝ h k).self_of_nhds
  by_cases hs' : (extChartAt (𝓡 n) c).symm z ∈ s
  · rw [key (β j).1 (eventually_of_mem (hs.isOpen.mem_nhds hs') fun x hx => by
      simp [restrictForm, hx])]
    exact hj z hz
  · rw [key 0 (eventually_of_mem (hs.isClosed.isOpen_compl.mem_nhds hs') fun x hx => by
      simp [restrictForm, show x ∉ s from hx]), formInChart_zero]
    simpa using hε

/-- A boundary field is a restriction of a smooth form, linearly and continuously. -/
theorem exists_restriction (j : (boundaryFields P).Index) :
    ∃ ρ : smoothForms (𝓡 n) P.N (boundaryDegree j) →ₗ[ℝ] (boundaryFields P).space j,
      (∀ a, ρ ⟨stateFieldForm j a, isSmoothForm_boundaryForm j a⟩ = a) ∧
      ∀ β : ℕ → smoothForms (𝓡 n) P.N (boundaryDegree j),
        TendsToZeroSmoothly (fun k => (β k).1) →
          TendsToZeroSmoothly fun k => stateFieldForm j (ρ (β k)) := by
  rcases j with q | q
  · exact ⟨restrictForm P.isClopen_aPart q, restrictForm_eq P.isClopen_aPart,
      fun β => tendsToZeroSmoothly_restrictForm P.isClopen_aPart⟩
  · exact ⟨restrictForm P.isClopen_aPart.compl q, restrictForm_eq P.isClopen_aPart.compl,
      fun β => tendsToZeroSmoothly_restrictForm P.isClopen_aPart.compl⟩

variable {V : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]

/-- The product `π₁*β₁ ∧ ⋯ ∧ πₘ*βₘ` of boundary fields, a smooth form on a power of the boundary. -/
def fieldProduct {m : ℕ} (i : Fin m → (boundaryFields P).Index)
    (β : ∀ k, (boundaryFields P).space (i k)) :
    FormSpace (ModelWithCorners.pi fun _ : Fin m => 𝓡 n) (Fin m → P.N)
      (∑ k, boundaryDegree (i k)) :=
  ⟨productForm fun k => stateFieldForm (i k) (β k),
    isSmoothForm_productForm fun k => isSmoothForm_boundaryForm (i k) (β k)⟩

/-- **Distributional functionals are given by currents** (Schwartz's kernel theorem).  A formal
function `f` of residual and boundary fields is continuous in every boundary field exactly when for
all residual arguments `r` and all kinds `i` of boundary fields there is a current `γ` on `N ^ m`, a
continuous linear functional on the smooth forms there, with
`f (r, β₁, …, βₘ) = γ (π₁*β₁ ∧ ⋯ ∧ πₘ*βₘ)` for all boundary fields `β` of these kinds. -/
theorem isDistributional_iff_exists_current
    (f : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ) :
    IsDistributional f ↔
      f ∈ formalFunctions ((GradedSpace.ofDegrees V).prod (boundaryFields P)) ℂ ∧
        ∀ (r : List (GradedSpace.ofDegrees V).Point) (m : ℕ)
          (i : Fin m → (boundaryFields P).Index),
          ∃ γ : FormSpace (ModelWithCorners.pi fun _ : Fin m => 𝓡 n) (Fin m → P.N)
              (∑ k, boundaryDegree (i k)) →L[ℝ] ℂ,
            ∀ β : ∀ k, (boundaryFields P).space (i k),
              f (r.map (fun x => ⟨Sum.inl x.1, x.2⟩) ++ List.ofFn fun k => ⟨Sum.inr (i k), β k⟩) =
                γ (fieldProduct i β) := by
  rw [isDistributional_iff]
  refine and_congr_right fun hf => ⟨fun h r m i => ?_, fun h i a ha l => ?_⟩
  · choose ρ hρ hρ0 using fun k => exists_restriction (P := P) (i k)
    let F : ∀ k, smoothForms (𝓡 n) P.N (boundaryDegree (i k)) →
        ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point :=
      fun k β => boundaryPoint V (ρ k β)
    let B : MultilinearMap ℝ (fun k => smoothForms (𝓡 n) P.N (boundaryDegree (i k))) ℂ :=
      { toFun := fun β => f (residualList r ++ List.ofFn fun k => F k (β k))
        map_update_add' := fun β p a a' => by
          rename_i inst
          rw [Subsingleton.elim inst (instDecidableEqFin m)]
          obtain ⟨pre, post, h⟩ := exists_ofFn_update_eq F β p
          simp only [h, ← List.append_assoc]
          simp only [F, boundaryPoint, map_add]
          exact hf.1 _ _ _ _ _
        map_update_smul' := fun β p c a => by
          rename_i inst
          rw [Subsingleton.elim inst (instDecidableEqFin m)]
          obtain ⟨pre, post, h⟩ := exists_ofFn_update_eq F β p
          simp only [h, ← List.append_assoc]
          simp only [F, boundaryPoint, map_smul]
          exact hf.2.1 _ _ _ _ _ }
    obtain ⟨γ, hγ, hB⟩ := exists_current B fun p β a ha => by
      obtain ⟨pre, post, h'⟩ := exists_ofFn_update_eq F β p
      obtain ⟨s, h1, hs⟩ := exists_const_move hf (Sum.inr (i p)) (residualList r ++ pre)
      have hval : ∀ j, B (Function.update β p (a j)) =
          s * f (⟨Sum.inr (i p), ρ p (a j)⟩ :: (residualList r ++ pre ++ post)) := fun j => by
        have h2 := hs [] post (ρ p (a j))
        simp only [List.nil_append] at h2
        rw [h2, ← mul_assoc, h1, one_mul]
        show f (residualList r ++ List.ofFn fun k => F k (Function.update β p (a j) k)) = _
        rw [h', List.append_assoc]
        rfl
      simp only [hval]
      simpa using (h (i p) _ (hρ0 p a (tendsToZeroSmoothly_iff.2 ha)) _).const_mul s
    refine ⟨⟨γ, hγ⟩, fun β => ?_⟩
    have h1 := hB fun k => ⟨stateFieldForm (i k) (β k), isSmoothForm_boundaryForm (i k) (β k)⟩
    refine Eq.trans ?_ h1.symm
    show _ = f (residualList r ++ List.ofFn fun k => boundaryPoint V (ρ k ⟨_, _⟩))
    simp only [hρ]
    rfl
  · obtain ⟨r, m, κ', b, c, hc⟩ := exists_const_front hf i l
    let κ : Fin (m + 1) → (boundaryFields P).Index := Fin.cons i κ'
    let β : ℕ → ∀ k, (boundaryFields P).space (κ k) := fun j =>
      Fin.cons (α := fun k => (boundaryFields P).space (κ k)) (a j) b
    obtain ⟨γ, hv⟩ := h r (m + 1) κ
    have hval : ∀ j, f (⟨Sum.inr i, a j⟩ :: l) = c * γ (fieldProduct κ (β j)) := fun j =>
      (hc (a j)).trans (congrArg (c * ·) (hv (β j)))
    have hlim : Tendsto (fun j => fieldProduct κ (β j)) atTop (𝓝 0) := by
      refine FormSpace.tendsto_iff.2 ((tendsto_productForm (d := fun k => boundaryDegree (κ k))
        (fun k => ⟨stateFieldForm (κ k) (β 0 k), isSmoothForm_boundaryForm (κ k) (β 0 k)⟩) 0
        (fun j => ⟨stateFieldForm i (a j), isSmoothForm_boundaryForm i (a j)⟩)
        (tendsToZeroSmoothly_iff.1 ha)).congr fun j => congrArg productForm (funext fun k => ?_))
      refine Fin.cases ?_ (fun k => ?_) k
      · rw [Function.update_self]
        rfl
      · rw [Function.update_of_ne (Fin.succ_ne_zero k)]
        rfl
    simp only [hval]
    simpa using ((γ.continuous.tendsto 0).comp hlim).const_mul c

end BVBFV

end
