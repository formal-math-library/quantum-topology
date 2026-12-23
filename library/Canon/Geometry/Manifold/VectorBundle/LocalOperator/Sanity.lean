import Canon.Geometry.Manifold.VectorBundle.LocalOperator
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

open Bundle Set Filter Topology

open scoped Manifold ContDiff

namespace ContMDiffSection.IsLocalOperator.Sanity

/-- The smooth sections of the trivial line bundle over `ℝ` are the smooth functions. -/
theorem contMDiff_trivial_iff (f : ℝ → ℝ) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
        (fun x ↦ TotalSpace.mk' ℝ (E := Trivial ℝ ℝ) x (f x)) ↔ ContDiff ℝ ∞ f := by
  rw [← contMDiff_iff_contDiff]
  refine forall_congr' fun x₀ ↦ ?_
  rw [contMDiffAt_section]
  rfl

/-- The smooth section of the trivial line bundle over `ℝ` given by a smooth function. -/
def ofContDiff (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ, Trivial ℝ ℝ⟯ :=
  ⟨f, (contMDiff_trivial_iff f).2 hf⟩

/-- A smooth section of the trivial line bundle over `ℝ` is a smooth function. -/
theorem contDiff_section (s : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ, Trivial ℝ ℝ⟯) :
    ContDiff ℝ ∞ (fun x ↦ (s x : ℝ)) :=
  (contMDiff_trivial_iff _).1 s.contMDiff

/-- The differential operator `d/dx` on the smooth sections of the trivial line bundle
over `ℝ`. -/
noncomputable def derivOp :
    Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ, Trivial ℝ ℝ⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ, Trivial ℝ ℝ⟯ where
  toFun s :=
    ofContDiff (deriv fun x ↦ (s x : ℝ)) (contDiff_infty_iff_deriv.1 (contDiff_section s)).2
  map_add' s t := by
    ext x
    have hs := (contDiff_infty_iff_deriv.1 (contDiff_section s)).1
    have ht := (contDiff_infty_iff_deriv.1 (contDiff_section t)).1
    show deriv (fun y ↦ (s y : ℝ) + t y) x =
      deriv (fun y ↦ (s y : ℝ)) x + deriv (fun y ↦ (t y : ℝ)) x
    exact deriv_add (hs x) (ht x)
  map_smul' c s := by
    ext x
    have hs := (contDiff_infty_iff_deriv.1 (contDiff_section s)).1
    show deriv (fun y ↦ c • (s y : ℝ)) x = c • deriv (fun y ↦ (s y : ℝ)) x
    exact deriv_const_smul c (hs x)

/-- The linear operator sending a section `s` of the trivial line bundle over `ℝ` to the
constant section with value `s 1`. -/
noncomputable def evalOp : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ, Trivial ℝ ℝ⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ, Trivial ℝ ℝ⟯ where
  toFun s := ofContDiff (fun _ ↦ (s 1 : ℝ)) contDiff_const
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Test (Milnor–Stasheff, Appendix C: differential operators are local operators), in its first
nontrivial instance: `d/dx` on the smooth sections of the trivial line bundle over `ℝ` is a local
operator. -/
theorem derivOp_isLocalOperator : ContMDiffSection.IsLocalOperator derivOp := by
  intro s
  refine closure_minimal (fun x hx ↦ ?_) isClosed_closure
  by_contra h
  apply hx
  have hev : (fun y ↦ (s y : ℝ)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with y hy
    by_contra hne
    exact hy (subset_closure hne)
  show deriv (fun y ↦ (s y : ℝ)) x = 0
  rw [hev.deriv_eq]
  exact deriv_const x 0

/-- Non-instance: the operator `s ↦ (constant section with value s 1)` on the smooth sections of the
trivial line bundle over `ℝ` is linear but not a local operator. The witness is the smooth
transition function, which vanishes on `(-∞, 0]` and equals `1` at `1`. -/
theorem evalOp_not_isLocalOperator : ¬ ContMDiffSection.IsLocalOperator evalOp := by
  intro h
  let b := ofContDiff Real.smoothTransition Real.smoothTransition.contDiff
  have hsupp : closure {x | b x ≠ 0} ⊆ Ici 0 := by
    refine closure_minimal (fun x hx ↦ ?_) isClosed_Ici
    by_contra hneg
    exact hx (Real.smoothTransition.zero_of_nonpos (le_of_lt (not_le.1 hneg)))
  have hmem : (-1 : ℝ) ∈ closure {x | evalOp b x ≠ 0} := by
    apply subset_closure
    show Real.smoothTransition 1 ≠ 0
    rw [Real.smoothTransition.one]
    exact one_ne_zero
  have := hsupp (h b hmem)
  norm_num at this

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n n' : ℕ∞ω}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [VectorBundle 𝕜 F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle F' W] [∀ x, AddCommGroup (W x)] [∀ x, Module 𝕜 (W x)] [VectorBundle 𝕜 F' W]

/-- Locality (Milnor–Stasheff's gloss on the definition): if a local operator `L` is applied to a
section `s` that vanishes on an open set `U`, then `L s` vanishes on `U`. -/
theorem apply_eq_zero_of_isOpen {L : Cₛ^n⟮I; F, V⟯ →ₗ[𝕜] Cₛ^n'⟮I; F', W⟯}
    (hL : ContMDiffSection.IsLocalOperator L) {s : Cₛ^n⟮I; F, V⟯} {U : Set M} (hU : IsOpen U)
    (hs : ∀ y ∈ U, s y = 0) {x : M} (hx : x ∈ U) : L s x = 0 := by
  by_contra hne
  have h1 : x ∈ closure {y | s y ≠ 0} := hL s (subset_closure hne)
  obtain ⟨y, hyU, hy⟩ := mem_closure_iff.1 h1 U hU hx
  exact hy (hs y hyU)

/-- Degenerate case (empty base): over an empty manifold every linear map between section spaces
is a local operator, vacuously. -/
theorem isLocalOperator_of_isEmpty [IsEmpty M] (L : Cₛ^n⟮I; F, V⟯ →ₗ[𝕜] Cₛ^n'⟮I; F', W⟯) :
    ContMDiffSection.IsLocalOperator L :=
  fun _ x _ ↦ isEmptyElim x

/-- Degenerate case (zero operator): the zero map between section spaces is a local operator,
since `0 s` vanishes everywhere and so has empty support. -/
theorem zero_isLocalOperator :
    ContMDiffSection.IsLocalOperator (0 : Cₛ^n⟮I; F, V⟯ →ₗ[𝕜] Cₛ^n'⟮I; F', W⟯) := by
  intro s
  have h : {x | (0 : Cₛ^n⟮I; F, V⟯ →ₗ[𝕜] Cₛ^n'⟮I; F', W⟯) s x ≠ 0} = ∅ := by
    ext x
    simp
  rw [h, closure_empty]
  exact empty_subset _

end ContMDiffSection.IsLocalOperator.Sanity

namespace ContMDiffSection.IsLocalOperator.Sanity

/-- Degenerate case (zero operator), on a concrete bundle: the zero map on the smooth sections of
the trivial line bundle over `ℝ` is a local operator. -/
theorem zero_isLocalOperator_trivial :
    ContMDiffSection.IsLocalOperator
      (0 : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ, Trivial ℝ ℝ⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ, Trivial ℝ ℝ⟯) :=
  zero_isLocalOperator

/-- Not pointwise: some local operator on the smooth sections of the trivial line bundle over `ℝ`
sends a section vanishing at a point to a section not vanishing there. The witness is `d/dx`
applied to the identity section at `0`. -/
theorem exists_isLocalOperator_apply_ne_zero :
    ∃ L : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ, Trivial ℝ ℝ⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ, Trivial ℝ ℝ⟯,
      ContMDiffSection.IsLocalOperator L ∧
        ∃ (s : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ, Trivial ℝ ℝ⟯) (x : ℝ), s x = 0 ∧ L s x ≠ 0 := by
  refine ⟨derivOp, derivOp_isLocalOperator, ofContDiff id contDiff_id, 0, rfl, ?_⟩
  show deriv (fun y : ℝ ↦ y) 0 ≠ 0
  rw [deriv_id'']
  exact one_ne_zero

end ContMDiffSection.IsLocalOperator.Sanity
