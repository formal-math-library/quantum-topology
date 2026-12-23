import Canon.Lemmas.Bordism.Torus.StructuredSubset

/-!
# Pairs of functions and cuts

Tools for the cells given by two scalar functions: transversality read off from the two
differentials, cuts determined by their ends, and invariance under affine changes of the two
lines.

## Main results

* `HigherBord.Cuts.ext_ends`: cuts with the same ends are equal.
* `HigherBord.StructuredSubset.transversal_pair`: transversality of a pair of functions.
* `HigherBord.StructuredSubset.piZero_mk_cell_eq_of_affine`: affine changes of the lines.
-/

open Bundle Set Function CategoryTheory Simplicial Opposite HigherCat HigherCat.TwoFold
open scoped ContDiff

noncomputable section

namespace HigherBord

variable {a b : ℕ}

/-- Cuts with the same ends are equal. -/
theorem Cuts.ext_ends {I J : Cuts a b} (hl : ∀ i j, I.left i j = J.left i j)
    (hr : ∀ i j, I.right i j = J.right i j) : I = J := by
  funext i
  refine IntSimplex.ext (funext fun j => funext fun s => ?_) (funext fun j => funext fun s => ?_)
  all_goals rw [ExtSimplex.eq_vertex_zero s]
  exacts [hl i j, hr i j]

section Pair

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {s t : V → ℝ}

/-- A pair of smooth functions is smooth. -/
theorem contDiff_pair (hs : ContDiff ℝ ∞ s) (ht : ContDiff ℝ ∞ t) :
    ContDiff ℝ ∞ fun v => ![s v, t v] :=
  contDiff_pi.2 (Fin.forall_fin_two.2 ⟨hs, ht⟩)

/-- The differential of a pair of functions. -/
theorem fderiv_pair_apply {v : V} (hs : DifferentiableAt ℝ s v) (ht : DifferentiableAt ℝ t v)
    (u : V) : fderiv ℝ (fun w => ![s w, t w]) v u = ![fderiv ℝ s v u, fderiv ℝ t v u] := by
  have h := hasFDerivAt_pi.2 (Fin.forall_fin_two.2 ⟨hs.hasFDerivAt, ht.hasFDerivAt⟩ :
    ∀ i : Fin (1 + 1), HasFDerivAt (fun w => ![s w, t w] i)
      ((![fderiv ℝ s v, fderiv ℝ t v] : Fin (1 + 1) → V →L[ℝ] ℝ) i) v)
  rw [h.fderiv]
  funext i
  fin_cases i <;> rfl

end Pair

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)]
  {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace StructuredSubset

/-- A pair of functions is transversal when, in the strips of the first line, the two
differentials are jointly surjective on the tangent space and, in the strips of the second line,
the second one is not zero. -/
theorem transversal_pair (N : StructuredSubset F E n V) {s t : V → ℝ} (hs : ContDiff ℝ ∞ s)
    (ht : ContDiff ℝ ∞ t) {I : Cuts a b}
    (h0 : ∀ j, ∀ v ∈ N.carrier, I.InBox ![s v, t v] → s v ∈ Icc (I.left 0 j) (I.right 0 j) →
      ∀ x y : ℝ, ∃ u ∈ tangentSpace N.carrier v, fderiv ℝ s v u = x ∧ fderiv ℝ t v u = y)
    (h1 : ∀ j, ∀ v ∈ N.carrier, I.InBox ![s v, t v] → t v ∈ Icc (I.left 1 j) (I.right 1 j) →
      ∃ u ∈ tangentSpace N.carrier v, fderiv ℝ t v u ≠ 0) :
    N.Transversal (fun v => ![s v, t v]) I := by
  intro i j v hv hbox hlo hhi w
  have hd := fderiv_pair_apply (hs.differentiable (by simp) v) (ht.differentiable (by simp) v)
  obtain rfl | rfl : i = 0 ∨ i = 1 := by
    rcases i with ⟨_ | _ | i, hi⟩
    exacts [Or.inl rfl, Or.inr rfl, absurd hi (by omega)]
  · obtain ⟨u, hu, h0', h1'⟩ := h0 j v hv hbox ⟨hlo, hhi⟩ (w 0) (w 1)
    refine ⟨u, hu, fun i' _ => ?_⟩
    rw [hd, h0', h1']
    fin_cases i' <;> rfl
  · obtain ⟨u, hu, hne⟩ := h1 j v hv hbox ⟨hlo, hhi⟩
    refine ⟨(w 1 / fderiv ℝ t v u) • u, Submodule.smul_mem _ _ hu, fun i' hi' => ?_⟩
    obtain rfl : i' = 1 := le_antisymm (Fin.le_last i') hi'
    rw [hd]
    show fderiv ℝ t v ((w 1 / fderiv ℝ t v u) • u) = w 1
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne]

variable [FiniteDimensional ℝ V] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- Increasing affine changes of the two lines keep the path component of the cell. -/
theorem piZero_mk_cell_eq_of_affine (N : StructuredSubset F E n V) {f : V → Fin (1 + 1) → ℝ}
    (hf : ContDiff ℝ ∞ f) {I J : Cuts a b} (α β : Fin (1 + 1) → ℝ) (hα : ∀ i, 0 < α i)
    (hl : ∀ i j, J.left i j = α i * I.left i j + β i)
    (hr : ∀ i j, J.right i j = α i * I.right i j + β i) {g : V → Fin (1 + 1) → ℝ}
    (hg : ContDiff ℝ ∞ g) (hgf : ∀ v i, g v i = α i * f v i + β i) (hI : N.Fits f I) :
    ∃ hJ : N.Fits g J, SSet.π₀.mk (N.cell f hf I hI) = SSet.π₀.mk (N.cell g hg J hJ) := by
  let φ : V × ℝ → Fin (1 + 1) → ℝ := fun z i => (1 + z.2 * (α i - 1)) * f z.1 i + z.2 * β i
  have hφ : ContDiff ℝ ∞ φ := contDiff_pi.2 fun i =>
    ((contDiff_const.add (contDiff_snd.mul contDiff_const)).mul
      ((contDiff_pi.1 hf i).comp contDiff_fst)).add (contDiff_snd.mul contDiff_const)
  have hpos : ∀ (p : Icc (0 : ℝ) 1) i, 0 < 1 + p.1 * (α i - 1) := fun p i => by
    rcases le_or_gt (α i) 1 with h | h
    · nlinarith [p.2.2, hα i]
    · nlinarith [p.2.1]
  have el : ∀ (p : Icc (0 : ℝ) 1) i j, (Cuts.lerp I J p).left i j =
      (1 + p.1 * (α i - 1)) * I.left i j + p.1 * β i := fun p i j => by
    show (1 - p.1) * I.left i j + p.1 * J.left i j = _
    rw [hl]; ring
  have er : ∀ (p : Icc (0 : ℝ) 1) i j, (Cuts.lerp I J p).right i j =
      (1 + p.1 * (α i - 1)) * I.right i j + p.1 * β i := fun p i j => by
    show (1 - p.1) * I.right i j + p.1 * J.right i j = _
    rw [hr]; ring
  have hbox : ∀ (p : Icc (0 : ℝ) 1) v, (Cuts.lerp I J p).InBox (φ (v, p)) → I.InBox (f v) :=
    fun p v h i => by
      obtain ⟨h1, h2⟩ := h i
      rw [el] at h1
      rw [er] at h2
      simp only [φ] at h1 h2
      exact ⟨lt_of_mul_lt_mul_left (by linarith) (hpos p i).le,
        lt_of_mul_lt_mul_left (by linarith) (hpos p i).le⟩
  have hd : ∀ (p : Icc (0 : ℝ) 1) v u i, fderiv ℝ (fun w => φ (w, p)) v u i =
      (1 + p.1 * (α i - 1)) * fderiv ℝ f v u i := fun p v u i => by
    have h : HasFDerivAt (fun w => φ (w, p))
        (ContinuousLinearMap.pi fun i => (1 + p.1 * (α i - 1)) •
          (ContinuousLinearMap.proj i).comp (fderiv ℝ f v)) v :=
      hasFDerivAt_pi.2 fun i => ((hasFDerivAt_pi'.1
        (hf.differentiable (by simp) v).hasFDerivAt i).const_mul (1 + p.1 * (α i - 1))).add_const
          (p.1 * β i)
    rw [h.fderiv]
    rfl
  obtain ⟨⟨K, hKM, hK, hK'⟩, ht⟩ := hI
  have hh : N.FitsHomotopy φ I J := by
    refine ⟨⟨K, hKM, hK, fun p v hv h => hK' v hv (hbox p v h)⟩,
      fun p i j v hv h h1 h2 w => ?_⟩
    rw [el] at h1
    rw [er] at h2
    simp only [φ] at h1 h2
    obtain ⟨u, hu, hui⟩ := ht i j v hv (hbox p v h)
      (le_of_mul_le_mul_left (by linarith) (hpos p i))
      (le_of_mul_le_mul_left (by linarith) (hpos p i))
      (fun i => w i / (1 + p.1 * (α i - 1)))
    refine ⟨u, hu, fun i' hi' => ?_⟩
    rw [hd, hui i' hi', mul_div_cancel₀ _ (hpos p i').ne']
  have e0 : (fun v => φ (v, 0)) = f := by funext v i; simp [φ]
  have e1 : (fun v => φ (v, 1)) = g := by funext v i; simp [φ, hgf]
  have := N.piZero_mk_cell_eq_of_homotopy hφ hh
  exact ⟨e1 ▸ hh.right, ((congrArg SSet.π₀.mk (N.cell_congr _ _ e0.symm rfl)).trans this).trans
    (congrArg SSet.π₀.mk (N.cell_congr _ _ e1 rfl))⟩

end StructuredSubset

end HigherBord
