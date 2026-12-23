/-
Functions on the solutions of a family of equations in a Banach space.
-/
import Canon.Lemmas.FloerAnalysis.TR.Augmented
import Canon.Lemmas.FloerAnalysis.TR.ParametrisedRegular
import Canon.Lemmas.FloerAnalysis.TR.RegularOpen
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# Submersions and finitely many directions

An equation `K e + T x = 0` with a Fredholm map `T` and infinitely many directions `e`: if the
solutions take all values in a finite dimensional space, they do so in finitely many directions.

## Main results

* `FloerAnalysis.GenericCurves.exists_dual_factor`: functionals on solutions, when no functional
  kills the equations of all of them.
* `FloerAnalysis.GenericCurves.exists_finset_of_directions`: finitely many directions are enough.
* `FloerAnalysis.GenericCurves.exists_fderiv_eq_of_eventually_eq`: a map that is a function of some
  coordinates on the zeros of an equation.
* `FloerAnalysis.GenericCurves.finrank_le_of_surjective`: the rank in a further variable.
-/

open Filter Set Function Topology
open scoped ContDiff

namespace FloerAnalysis.GenericCurves

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- If no functional kills the range of a Fredholm map and some further vectors, a functional on
pairs that depends only on their image factors through a continuous functional. -/
theorem exists_dual_factor {P : Type*} [AddCommGroup P] [Module ℝ P] [CompleteSpace X]
    [CompleteSpace Y] {T : X →L[ℝ] Y} (hT : T.IsFredholm) (K : P →ₗ[ℝ] Y) {ι : Type*} (E : ι → P)
    (hcok : ∀ l : Y →L[ℝ] ℝ, (∀ x, l (T x) = 0) → (∀ i, l (K (E i)) = 0) → l = 0)
    (v : P →ₗ[ℝ] ℝ) (w : X →L[ℝ] ℝ)
    (hker : ∀ e ∈ Submodule.span ℝ (range E), ∀ x, K e + T x = 0 → v e + w x = 0) :
    ∃ l : Y →L[ℝ] ℝ, ∀ e ∈ Submodule.span ℝ (range E), ∀ x, l (K e + T x) = v e + w x := by
  obtain ⟨m, i, hi⟩ := exists_finite_augmentation (R := T.range) hT.isClosed_range
    hT.finite_coker (fun j => K (E j)) fun l h1 h2 => hcok l (fun x => h1 _ ⟨x, rfl⟩) h2
  let c : (Fin m → ℝ) →ₗ[ℝ] P := Fintype.linearCombination ℝ fun k => E (i k)
  have hc : ∀ a, c a ∈ Submodule.span ℝ (range E) := fun a => by
    rw [Fintype.linearCombination_apply]
    exact Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self _))
  let S : (Fin m → ℝ) × X →L[ℝ] Y := ((K.comp c).toContinuousLinearMap.comp
    (ContinuousLinearMap.fst ℝ _ X)) + T.comp (ContinuousLinearMap.snd ℝ _ X)
  have hS : ∀ z, S z = K (c z.1) + T z.2 := fun z => rfl
  let V : (Fin m → ℝ) × X →L[ℝ] ℝ := ((v.comp c).toContinuousLinearMap.comp
    (ContinuousLinearMap.fst ℝ _ X)) + w.comp (ContinuousLinearMap.snd ℝ _ X)
  have hsurj : S.range = ⊤ := LinearMap.range_eq_top.2 fun y => by
    obtain ⟨_, ⟨x, rfl⟩, a, ha⟩ := hi y
    refine ⟨(a, x), ?_⟩
    show K (c a) + T x = y
    rw [← ha, add_comm, Fintype.linearCombination_apply, map_sum]
    simp only [map_smul]
    rfl
  let R := S.nonlinearRightInverseOfSurjective hsurj
  have hR : ∀ y, S (R y) = y := R.right_inv
  have hSV : ∀ z z', S z = S z' → V z = V z' := fun z z' h => by
    have h1 : S (z - z') = 0 := by rw [map_sub, h, sub_self]
    have h2 := hker _ (hc (z - z').1) (z - z').2 h1
    exact sub_eq_zero.1 ((map_sub V z z').symm.trans h2)
  let l : Y →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := fun y => V (R y)
      map_add' := fun y y' => by
        rw [← map_add]
        exact hSV _ _ (by rw [map_add, hR, hR, hR])
      map_smul' := fun r y => by
        rw [RingHom.id_apply, ← map_smul]
        exact hSV _ _ (by rw [map_smul, hR, hR]) }
    (‖V‖ * R.nnnorm) fun y => by
      rw [mul_assoc]
      exact (V.le_opNorm _).trans (mul_le_mul_of_nonneg_left (R.bound y) (norm_nonneg _))
  refine ⟨l, fun e he x => ?_⟩
  set y := K e + T x
  have h1 : S (R y) = y := hR y
  have h2 := hker (e - c (R y).1) (Submodule.sub_mem _ he (hc _)) (x - (R y).2) (by
    rw [map_sub, map_sub, sub_add_sub_comm, ← hS, h1, sub_self])
  rw [map_sub, map_sub, sub_add_sub_comm] at h2
  exact (sub_eq_zero.1 h2).symm

/-- Maps that agree on the zeros of a submersion have the same derivative on its kernel. -/
theorem fderiv_eq_of_eventually_eq [CompleteSpace X] [CompleteSpace Z] {g : X → Z} {a : X}
    (hg : ContDiffAt ℝ 1 g a) (h0 : g a = 0) (hs : Surjective (fderiv ℝ g a))
    (hk : (fderiv ℝ g a).ker.ClosedComplemented) {f f' : X → Y} (hf : DifferentiableAt ℝ f a)
    (hf' : DifferentiableAt ℝ f' a) (h : ∀ᶠ x in 𝓝 a, g x = 0 → f x = f' x) {v : X}
    (hv : fderiv ℝ g a v = 0) : fderiv ℝ f a v = fderiv ℝ f' a v := by
  have hd := hg.hasStrictFDerivAt one_ne_zero
  have hr := LinearMap.range_eq_top.2 hs
  have hγ := (hd.to_implicitFunctionOfComplemented hr hk).hasFDerivAt
  have hγ0 := hd.implicitFunctionOfComplemented_apply_image hr hk
  have hz := (hd.map_implicitFunctionOfComplemented_eq hr hk).curry_nhds.self_of_nhds
  set γ := hd.implicitFunctionOfComplemented g _ hr hk (g a)
  have he : f ∘ γ =ᶠ[𝓝 0] f' ∘ γ := by
    filter_upwards [hz, hγ.continuousAt.eventually (hγ0.symm ▸ h)] with κ h1 h2
    exact h2 (h1.trans h0)
  rw [← hγ0] at hf hf'
  have h1 := DFunLike.congr_fun (((hf.hasFDerivAt.comp 0 hγ).congr_of_eventuallyEq he.symm).unique
    (hf'.hasFDerivAt.comp 0 hγ)) ⟨v, hv⟩
  rwa [hγ0] at h1

/-- A map `g` that is a function of the coordinate `m` at the zeros of `S` is onto together with `S`
where `m` is and the function is. -/
theorem exists_fderiv_eq_of_eventually_eq [CompleteSpace X] [CompleteSpace Z] {S : X → Z} {a : X}
    (hS : ContDiffAt ℝ 1 S a) (h0 : S a = 0) (hk : (fderiv ℝ S a).ker.ClosedComplemented)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : X → F} (hg : DifferentiableAt ℝ g a)
    {m : X → Y} (hm : DifferentiableAt ℝ m a) {f : Y → F} (hf : DifferentiableAt ℝ f (m a))
    (he : ∀ᶠ x in 𝓝 a, S x = 0 → g x = f (m x)) (hs : Surjective (fderiv ℝ f (m a)))
    (hdir : ∀ l v, ∃ x, fderiv ℝ S a x = l ∧ fderiv ℝ m a x = v) (l : Z) (w : F) :
    ∃ x, fderiv ℝ S a x = l ∧ fderiv ℝ g a x = w := by
  obtain ⟨x₁, h₁, -⟩ := hdir l 0
  obtain ⟨v, hv⟩ := hs (w - fderiv ℝ g a x₁)
  obtain ⟨x₂, h₂, h₃⟩ := hdir 0 v
  refine ⟨x₁ + x₂, by rw [map_add, h₁, h₂, add_zero], ?_⟩
  rw [map_add, fderiv_eq_of_eventually_eq hS h0 (fun l => (hdir l 0).imp fun x h => h.1) hk hg
    (hf.comp a hm) he h₂, fderiv_comp a hf hm, ContinuousLinearMap.comp_apply, h₃, hv,
    add_sub_cancel]

/-- If a map is onto together with a function of its argument and of a further variable, then the
function has large rank in the further variable. -/
theorem finrank_le_of_surjective {W F : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup F]
    [Module ℝ F] [FiniteDimensional ℝ F] {X Z : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Z] [Module ℝ Z] {T : X →ₗ[ℝ] Z} {A : X →ₗ[ℝ] F} {B : W →ₗ[ℝ] F}
    [FiniteDimensional ℝ T.ker] (h : ∀ z f, ∃ x w, T x = z ∧ A x + B w = f) :
    Module.finrank ℝ F ≤ Module.finrank ℝ T.ker + Module.finrank ℝ B.range := by
  have h1 : (A.domRestrict T.ker).range ⊔ B.range = ⊤ := eq_top_iff.2 fun f _ => by
    obtain ⟨x, w, hx, rfl⟩ := h 0 f
    exact Submodule.add_mem_sup ⟨⟨x, hx⟩, rfl⟩ ⟨w, rfl⟩
  rw [← finrank_top ℝ F, ← h1]
  exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
    (Nat.add_le_add_right (LinearMap.finrank_range_le _) _)

/-- A map whose first part is a map of the first variable with finite dimensional kernel has such a
kernel itself, when the further variable is in a finite dimensional space. -/
theorem finiteDimensional_ker_of_fst {W A X Z : Type*} [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] [AddCommGroup A] [Module ℝ A] [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Z] [Module ℝ Z] {T : X →ₗ[ℝ] Z} [FiniteDimensional ℝ T.ker]
    {N : X × W →ₗ[ℝ] A} (h : ∀ x w, N (x, w) = 0 → T x = 0) : FiniteDimensional ℝ N.ker :=
  Module.Finite.of_injective
    (((LinearMap.fst ℝ X W).comp N.ker.subtype).codRestrict T.ker (fun z => h _ _ z.2) |>.prod
      ((LinearMap.snd ℝ X W).comp N.ker.subtype)) fun z z' h => by
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
        exact Subtype.ext (Prod.ext (congrArg Subtype.val h1) h2)

/-- If finitely many directions complete the range of a map and the solutions in all directions have
all values, then they have them in finitely many directions. -/
theorem exists_finset_of_directions {P C ι : Type*} [AddCommGroup P] [Module ℝ P] [AddCommGroup C]
    [Module ℝ C] [FiniteDimensional ℝ C] {X Z : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Z] [Module ℝ Z] {K : P →ₗ[ℝ] Z} {T : X →ₗ[ℝ] Z} {N : P × X →ₗ[ℝ] C} {E : ι → P}
    {m : ℕ} {i : Fin m → ι}
    (h1 : ∀ z, ∃ x ∈ T.range, ∃ c : Fin m → ℝ, x + ∑ k, c k • K (E (i k)) = z)
    (h2 : ∀ v, ∃ e ∈ Submodule.span ℝ (range E), ∃ x, K e + T x = 0 ∧ N (e, x) = v) :
    ∃ Ys : Finset ι, ∀ R : Submodule ℝ P, (∀ i ∈ Ys, E i ∈ R) →
      ∀ z v, ∃ e ∈ R, ∃ x, K e + T x = z ∧ N (e, x) = v := by
  classical
  let B := Module.finBasis ℝ C
  choose e he x h0 hx using fun j => h2 (B j)
  simp only [Finsupp.mem_span_range_iff_exists_finsupp] at he
  choose k hk using he
  refine ⟨Finset.univ.image i ∪ Finset.univ.biUnion fun j => (k j).support, fun R hR z v => ?_⟩
  have he : ∀ j, e j ∈ R := fun j => hk j ▸ Submodule.sum_mem _ fun a ha =>
    R.smul_mem _ (hR a (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, ha⟩)))
  have hN : ((R.comap (LinearMap.fst ℝ P X)) ⊓ (K.coprod T).ker).map N = ⊤ := by
    rw [eq_top_iff, ← B.span_eq]
    exact Submodule.span_le.2 (range_subset_iff.2 fun j => ⟨(e j, x j), ⟨he j, h0 j⟩, hx j⟩)
  obtain ⟨_, ⟨x₁, rfl⟩, c, hc⟩ := h1 z
  set e₁ := ∑ k, c k • E (i k)
  have he₁ : e₁ ∈ R := Submodule.sum_mem _ fun a _ => R.smul_mem _
    (hR _ (Finset.mem_union_left _ (Finset.mem_image_of_mem i (Finset.mem_univ a))))
  have hz : K e₁ + T x₁ = z := by
    rw [← hc, add_comm, map_sum]
    simp only [map_smul]
  obtain ⟨⟨e₂, x₂⟩, ⟨he₂, h3⟩, h4⟩ := hN.symm ▸ Submodule.mem_top (x := v - N (e₁, x₁))
  have h3 : K e₂ + T x₂ = 0 := h3
  refine ⟨e₁ + e₂, R.add_mem he₁ he₂, x₁ + x₂, ?_, ?_⟩
  · rw [map_add, map_add, add_add_add_comm, h3, add_zero, hz]
  · rw [← Prod.mk_add_mk, map_add, h4, add_sub_cancel]

/-- A smooth map of finitely many parameters and a further variable that is onto at one value of the
latter is so at nearby ones. -/
theorem eventually_surjective_fderiv {P W L : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] {O : Set (P × W)} (hO : IsOpen O)
    {F : P × W → L} (hF : ContDiffOn ℝ ∞ F O) {t : P} {w : W} (hw : (t, w) ∈ O)
    (hs : Surjective (fderiv ℝ F (t, w)))
    [FiniteDimensional ℝ ((fderiv ℝ F (t, w)).comp (ContinuousLinearMap.inr ℝ P W)).ker] :
    ∀ᶠ w' in 𝓝 w, (t, w') ∈ O ∧ Surjective (fderiv ℝ F (t, w')) := by
  have := FiniteDimensional.complete ℝ P
  have := finiteDimensional_ker_of_comp_inr (fderiv ℝ F (t, w))
  have hι : ContinuousAt (fun w' : W => (t, w')) w := by fun_prop
  have hd : ContinuousAt (fun w' => fderiv ℝ F (t, w')) w :=
    ((hF.continuousOn_fderiv_of_isOpen hO (by simp)).continuousAt (hO.mem_nhds hw)).comp hι
  exact (hι.eventually (hO.mem_nhds hw)).and (hd.eventually
    (eventually_surjective_of_closedComplemented hs (.of_finiteDimensional _)))

end FloerAnalysis.GenericCurves
