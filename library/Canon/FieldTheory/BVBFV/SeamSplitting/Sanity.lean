import Canon.FieldTheory.BVBFV.SeamSplitting
import Canon.FieldTheory.BVBFV.BoundaryGluing.Sanity
import Canon.Lemmas.FieldTheory.BVBFV.IntervalClasses
import Canon.Lemmas.FieldTheory.BVBFV.IntervalGaugeFixing
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Existence
import Canon.Lemmas.FieldTheory.BVBFV.ReducedFields.Decomposition
import Canon.Lemmas.FieldTheory.BVBFV.ReducedFields.Gluing
import Canon.Lemmas.Supplements.BVBFV.ExtensionIntegral
import Canon.Lemmas.QuantisationTheory.BVBFV.DisjointUnion
import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# Tests for splittings along the seam

Sections and complements exist.  For all of them, and for all gauge fixings, `h₁` and `h₂` are
isomorphisms with the cohomology of `M` that preserve the pairing.  Restriction to the pieces takes
the glued classes back to `a₁` and `b₂`, the propagators extend these over the seam, and `a₂` and
`b₁` are extended by zero.  Only the components in the complements contribute to the integral over
the seam, and on them it is nondegenerate.

Two intervals that meet in one point have no reduced fields when all their fields are matched there,
and all of them when there is nothing to match.  A constant on the first interval is then extended
to a constant.
-/

noncomputable section

namespace BVBFV.SeamSplittingSanity

open scoped Manifold ContDiff
open Function Manifold Module Set IntervalModel BoundaryGluingSanity Supplements

set_option maxSynthPendingDepth 3

/-- The matrix of a perfect pairing is invertible. -/
theorem exists_inverse_matrix {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] (B : W →ₗ[ℝ] V →ₗ[ℝ] ℝ) [B.IsPerfPair] {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (χ₁ : Basis ι ℝ V) (χ₂ : Basis κ ℝ W) :
    ∃ M : Matrix ι κ ℝ, M * (.of fun j i => B (χ₂ j) (χ₁ i) : Matrix κ ι ℝ) = 1 ∧
      (.of fun j i => B (χ₂ j) (χ₁ i) : Matrix κ ι ℝ) * M = 1 := by
  have e : (.of fun j i => B (χ₂ j) (χ₁ i) : Matrix κ ι ℝ) =
      (LinearMap.toMatrix χ₂ χ₁.dualBasis B.toPerfPair).transpose := by
    ext j i
    rw [Matrix.of_apply, Matrix.transpose_apply, LinearMap.toMatrix_apply]
    exact (Basis.dualBasis_repr χ₁ (B (χ₂ j)) i).symm
  rw [e]
  refine ⟨(LinearMap.toMatrix χ₁.dualBasis χ₂ B.toPerfPair.symm).transpose, ?_, ?_⟩
  · rw [← Matrix.transpose_mul, ← LinearMap.toMatrix_comp, LinearEquiv.comp_coe,
      LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap, LinearMap.toMatrix_id,
      Matrix.transpose_one]
  · rw [← Matrix.transpose_mul, ← LinearMap.toMatrix_comp, LinearEquiv.comp_coe,
      LinearEquiv.self_trans_symm, LinearEquiv.refl_toLinearMap, LinearMap.toMatrix_id,
      Matrix.transpose_one]

section General

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P} {p q : ℕ}

/-- Sections and complements can be chosen. -/
theorem nonempty_seamSplitting (G : BoundaryGluing P₁ P₂ P) : Nonempty (SeamSplitting G) :=
  inferInstance

/-- **The maps `h₁` and `h₂` are isomorphisms** of the reduced space with the cohomology of `M`,
whatever was chosen. -/
theorem bijective_gluing (C : SeamSplitting G) (f₁ : GaugeFixing P₁) (f₂ : GaugeFixing P₂) :
    (∀ p, Bijective ((C.gluing f₁ f₂).1 p)) ∧ ∀ q, Bijective ((C.gluing f₁ f₂).2 q) :=
  ⟨C.bijective_gluingA f₁ f₂, C.bijective_gluingB f₁ f₂⟩

/-- A form in the class `h₁ (a₁, a₂)` restricts to one in the class `a₁` on the first piece, and a
form in the class `h₂ (b₁, b₂)` to one in the class `b₂` on the second. -/
theorem restrict_gluing (C : SeamSplitting G) (f₁ : GaugeFixing P₁) (f₂ : GaugeFixing P₂) :
    (∀ p v (α : P.closedA p) (α₁ : P₁.closedA p), P.classA p α = (C.gluing f₁ f₂).1 p v →
      α₁.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1 →
        P₁.classA p α₁ = v.1) ∧
    ∀ q w (β : P.closedB q) (β₂ : P₂.closedB q), P.classB q β = (C.gluing f₁ f₂).2 q w →
      β₂.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1 →
        P₂.classB q β₂ = w.2 :=
  ⟨fun p v α α₁ h h₁ => by rw [← G.restrictA_class α α₁ h₁, h, C.restrictA_gluing],
    fun q w β β₂ h h₂ => by rw [← G.restrictB_class β β₂ h₂, h, C.restrictB_gluing]⟩

/-- The class `h₁ (0, a₂)` is that of a form on `M` which vanishes on the first piece and is in the
class `a₂` on the second. -/
theorem gluingA_zero (C : SeamSplitting G) (f₁ : GaugeFixing P₁) (f₂ : GaugeFixing P₂)
    (x : C.annihilatorA p) :
    ∃ (α : P.closedA p) (α₂ : P₂.closedA p), P.classA p α = (C.gluing f₁ f₂).1 p (0, x) ∧
      P₂.classA p α₂ = x ∧ pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1 = 0 ∧
        α₂.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) α.1.1 := by
  obtain ⟨x₂, hx⟩ := classA_surjective P₂ p x
  obtain ⟨α, α₂, h, h₂, e⟩ := FurtherNotions.BVBFV.exists_extension_by_zeroA G x₂
  refine ⟨α, α₂, ?_, e.trans hx, h, h₂⟩
  rw [← G.extendA_class α α₂ h h₂, e, hx, C.gluingA_apply, map_zero, zero_add]

/-- The class `h₂ (b₁, 0)` is that of a form on `M` which vanishes on the second piece and is in the
class `b₁` on the first. -/
theorem gluingB_zero (C : SeamSplitting G) (f₁ : GaugeFixing P₁) (f₂ : GaugeFixing P₂)
    (y : C.annihilatorB q) :
    ∃ (β : P.closedB q) (β₁ : P₁.closedB q), P.classB q β = (C.gluing f₁ f₂).2 q (y, 0) ∧
      P₁.classB q β₁ = y ∧ pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1 = 0 ∧
        β₁.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) β.1.1 := by
  obtain ⟨y₁, hy⟩ := classB_surjective P₁ q y
  obtain ⟨β, β₁, h, h₁, e⟩ := FurtherNotions.BVBFV.exists_extension_by_zeroB G y₁
  refine ⟨β, β₁, ?_, e.trans hy, h, h₁⟩
  rw [← G.extendB_class β β₁ h h₁, e, hy, C.gluingB_apply, map_zero, add_zero]

/-- **Extension by zero is unique:** the classes of forms that vanish on the first piece determine
it. -/
theorem eq_extendA {κ : P₂.cohomologyA p →ₗ[ℝ] P.cohomologyA p}
    (h : ∀ (α : P.closedA p) (α₂ : P₂.closedA p),
      pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1 = 0 →
      α₂.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) α.1.1 →
        κ (P₂.classA p α₂) = P.classA p α) : κ = G.extendA p := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨x, rfl⟩ := classA_surjective P₂ p x
  obtain ⟨α, α₂, h₁, h₂, e⟩ := FurtherNotions.BVBFV.exists_extension_by_zeroA G x
  rw [← e, h α α₂ h₁ h₂, G.extendA_class α α₂ h₁ h₂]

/-- The classes of forms that vanish on the second piece determine extension by zero from the first.
-/
theorem eq_extendB {κ : P₁.cohomologyB q →ₗ[ℝ] P.cohomologyB q}
    (h : ∀ (β : P.closedB q) (β₁ : P₁.closedB q),
      pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1 = 0 →
      β₁.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) β.1.1 →
        κ (P₁.classB q β₁) = P.classB q β) : κ = G.extendB q := by
  refine LinearMap.ext fun y => ?_
  obtain ⟨y, rfl⟩ := classB_surjective P₁ q y
  obtain ⟨β, β₁, h₁, h₂, e⟩ := FurtherNotions.BVBFV.exists_extension_by_zeroB G y
  rw [← e, h β β₁ h₁ h₂, G.extendB_class β β₁ h₁ h₂]

/-- A class on the first piece is the restriction of one on `M` exactly when its restriction to the
seam is in `L₂^⊥`. -/
theorem seamA_mem_orthogonalA_iff (x : P₁.cohomologyA p) :
    G.seamA p x ∈ G.orthogonalA p ↔ ∃ (α : P.closedA p) (α₁ : P₁.closedA p),
      α₁.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1 ∧
        P₁.classA p α₁ = x := by
  rw [← G.exists_restrictA_eq_iff]
  constructor
  · rintro ⟨x', rfl⟩
    obtain ⟨α, rfl⟩ := classA_surjective P _ x'
    obtain ⟨α₁, h⟩ := G.exists_restrictA α
    exact ⟨α, α₁, h, (G.restrictA_class α α₁ h).symm⟩
  · rintro ⟨α, α₁, h, rfl⟩
    exact ⟨_, G.restrictA_class α α₁ h⟩

/-- The classes on the first piece are sums of one that extends to `M` and one in `σ₁(L₁^×)`. -/
theorem isCompl_crossA (C : SeamSplitting G) (p : ℕ) :
    IsCompl (G.unpairedA p) ((C.crossA p).map (C.sectionA p)) :=
  C.isCompl_map_sectionA p

/-- Only the components in the complements contribute to the integral over the seam. -/
theorem poincare_add (x x' : P₁.cohomologyA p) (y y' : P₂.cohomologyB q)
    (hx : G.seamA p x' ∈ G.orthogonalA p) (hy : G.seamB q y' ∈ G.orthogonalB q) :
    G.poincare q p (G.seamB q (y + y')) (G.seamA p (x + x')) =
      G.poincare q p (G.seamB q y) (G.seamA p x) := by
  simp only [BoundaryGluing.orthogonalA, BoundaryGluing.orthogonalB, Submodule.mem_iInf,
    LinearMap.mem_ker, LinearMap.flip_apply] at hx hy
  rw [map_add, map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hx, hy, hy,
    add_zero, add_zero, add_zero]

/-- **The integral over the seam is nondegenerate on the complements.** -/
theorem nondegenerate_cross (C : SeamSplitting G) (h : q + p = n) :
    (∀ x ∈ C.crossA p, (∀ y ∈ C.crossB q, G.poincare q p y x = 0) → x = 0) ∧
      ∀ y ∈ C.crossB q, (∀ x ∈ C.crossA p, G.poincare q p y x = 0) → y = 0 := by
  constructor
  · intro x hx h0
    refine Submodule.disjoint_def.1 (C.isCompl_crossA p).1 x hx ?_
    simp only [Submodule.mem_comap, BoundaryGluing.orthogonalA, Submodule.mem_iInf,
      LinearMap.mem_ker, Submodule.subtype_apply]
    intro q' y
    by_cases hq : q' + p = n
    · obtain rfl : q' = q := by omega
      obtain ⟨d, hd, u, hu, e⟩ := Submodule.mem_sup.1
        ((codisjoint_iff.1 (C.isCompl_crossB q').2).ge
          (Submodule.mem_top (x := (⟨G.seamB q' y, y, rfl⟩ : LinearMap.range (G.seamB q')))))
      obtain ⟨x', hx'⟩ := x.2
      simp only [Submodule.mem_comap, BoundaryGluing.orthogonalB, Submodule.mem_iInf,
        LinearMap.mem_ker, LinearMap.flip_apply, Submodule.subtype_apply] at hu
      have e' : G.seamB q' y = d + u := congrArg Subtype.val e.symm
      rw [e', map_add, LinearMap.add_apply, h0 d hd, zero_add]
      exact (congrArg _ hx'.symm).trans (hu p x')
    · rw [G.poincare_eq_zero hq]
      rfl
  · intro y hy h0
    refine Submodule.disjoint_def.1 (C.isCompl_crossB q).1 y hy ?_
    simp only [Submodule.mem_comap, BoundaryGluing.orthogonalB, Submodule.mem_iInf,
      LinearMap.mem_ker, LinearMap.flip_apply, Submodule.subtype_apply]
    intro p' x
    by_cases hp : q + p' = n
    · obtain rfl : p' = p := by omega
      obtain ⟨c, hc, u, hu, e⟩ := Submodule.mem_sup.1
        ((codisjoint_iff.1 (C.isCompl_crossA p').2).ge
          (Submodule.mem_top (x := (⟨G.seamA p' x, x, rfl⟩ : LinearMap.range (G.seamA p')))))
      obtain ⟨y', hy'⟩ := y.2
      simp only [Submodule.mem_comap, BoundaryGluing.orthogonalA, Submodule.mem_iInf,
        LinearMap.mem_ker, Submodule.subtype_apply] at hu
      have e' : G.seamA p' x = c + u := congrArg Subtype.val e.symm
      rw [e', map_add, h0 c hc, zero_add]
      exact (LinearMap.congr_fun (congrArg _ hy'.symm) _).trans (hu q y')
    · rw [G.poincare_eq_zero hp]
      rfl

/-- The form of the seam in the glued state is the signed Poincaré pairing of the restrictions. -/
theorem seamForm_eq_poincare (G₁ : GaugeFixing P₁) (G₂ : GaugeFixing P₂) (x : P₁.cohomologyA p)
    (y : P₂.cohomologyB q) :
    seamForm G G₁ G₂ ((n : ℤ) - 1 - q) (1 - p) (0, residualB P₂ q y) (residualA P₁ p x, 0) =
      seamSign n q p * G.poincare q p (G.seamB q y) (G.seamA p x) := by
  obtain ⟨α, rfl⟩ := classA_surjective P₁ _ x
  obtain ⟨β, rfl⟩ := classB_surjective P₂ _ y
  exact seamForm_classes.2 G G₁ G₂ α β

/-- The matrix `Λ` of the form of the seam, in bases of the complements `L₁^×` and `L₂^×`. -/
def seamMatrix (C : SeamSplitting G) (G₁ : GaugeFixing P₁) (G₂ : GaugeFixing P₂) {ι κ : Type*}
    (χ₁ : Basis ι ℝ (C.crossA p)) (χ₂ : Basis κ ℝ (C.crossB q)) : Matrix κ ι ℝ :=
  .of fun j i => seamForm G G₁ G₂ _ _ (0, residualB P₂ q (C.sectionB q (χ₂ j)))
    (residualA P₁ p (C.sectionA p (χ₁ i)), 0)

/-- The form of the seam on the complements `L₁^×` and `L₂^×`. -/
def crossForm (C : SeamSplitting G) (q p : ℕ) : C.crossB q →ₗ[ℝ] C.crossA p →ₗ[ℝ] ℝ :=
  seamSign n q p • (G.poincare q p).compl₁₂ (Submodule.subtype _ ∘ₗ (C.crossB q).subtype)
    (Submodule.subtype _ ∘ₗ (C.crossA p).subtype)

theorem isPerfPair_crossForm (C : SeamSplitting G) (h : q + p = n)
    [FiniteDimensional ℝ (C.crossA p)] [FiniteDimensional ℝ (C.crossB q)] :
    (crossForm C q p).IsPerfPair := by
  have hs : seamSign n q p ≠ 0 := by simp [seamSign]
  refine LinearMap.IsPerfPair.of_injective ((injective_iff_map_eq_zero _).2 fun d hd => ?_)
    ((injective_iff_map_eq_zero _).2 fun c hc => ?_)
  · exact Subtype.ext ((nondegenerate_cross C h).2 d d.2 fun c hc =>
      (mul_eq_zero.1 (LinearMap.congr_fun hd ⟨c, hc⟩)).resolve_left hs)
  · exact Subtype.ext ((nondegenerate_cross C h).1 c c.2 fun d hd =>
      (mul_eq_zero.1 (LinearMap.congr_fun hc ⟨d, hd⟩)).resolve_left hs)

theorem seamMatrix_apply (C : SeamSplitting G) (G₁ : GaugeFixing P₁) (G₂ : GaugeFixing P₂)
    {ι κ : Type*} (χ₁ : Basis ι ℝ (C.crossA p)) (χ₂ : Basis κ ℝ (C.crossB q)) (j : κ) (i : ι) :
    seamMatrix C G₁ G₂ χ₁ χ₂ j i = crossForm C q p (χ₂ j) (χ₁ i) := by
  rw [seamMatrix, Matrix.of_apply, seamForm_eq_poincare, C.seamA_sectionA, C.seamB_sectionB]
  rfl

/-- **The matrix `Λ` is invertible.** -/
theorem exists_inverse_seamMatrix (C : SeamSplitting G) (G₁ : GaugeFixing P₁) (G₂ : GaugeFixing P₂)
    (h : q + p = n) {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (χ₁ : Basis ι ℝ (C.crossA p)) (χ₂ : Basis κ ℝ (C.crossB q)) :
    ∃ V : Matrix ι κ ℝ,
      V * seamMatrix C G₁ G₂ χ₁ χ₂ = 1 ∧ seamMatrix C G₁ G₂ χ₁ χ₂ * V = 1 := by
  have := Module.Finite.of_basis χ₁
  have := Module.Finite.of_basis χ₂
  have := isPerfPair_crossForm C h
  obtain ⟨V, hV⟩ := exists_inverse_matrix (crossForm C q p) χ₁ χ₂
  have e : seamMatrix C G₁ G₂ χ₁ χ₂ = .of fun j i => crossForm C q p (χ₂ j) (χ₁ i) :=
    Matrix.ext fun j i => seamMatrix_apply C G₁ G₂ χ₁ χ₂ j i
  exact ⟨V, e ▸ hV⟩

end General

/-- The interval with one end in each representation has no cohomology. -/
theorem subsingleton_glued_halves (p : ℕ) :
    Subsingleton ((interval (gluedPart ∅ univ)).cohomologyA p) ∧
      Subsingleton ((interval (gluedPart ∅ univ)).cohomologyB p) := by
  have hr : (Sum.inr 0 : Ends) ∈ gluedPart ∅ univ := Or.inr ⟨Sum.inr 0, mem_univ _, rfl⟩
  have hl : (Sum.inl 0 : Ends) ∉ gluedPart ∅ univ := by
    rintro (⟨e, he, -⟩ | ⟨e, -, h⟩)
    exacts [he, nomatch h]
  have h0 : gluedPart ∅ univ ≠ univ := fun h => hl (eq_univ_iff_forall.1 h _)
  have h1 : (gluedPart ∅ univ)ᶜ ≠ univ := fun h => eq_univ_iff_forall.1 h _ hr
  rcases p with _ | _ | p
  · exact ⟨IntervalForms.subsingleton_cohomology_zero ⟨_, hr⟩,
      IntervalForms.subsingleton_cohomology_zero ⟨Sum.inl 0, hl⟩⟩
  · exact ⟨IntervalForms.subsingleton_cohomology_one h0,
      IntervalForms.subsingleton_cohomology_one h1⟩
  · exact ⟨IntervalForms.subsingleton_cohomology_of_two_le (by omega),
      IntervalForms.subsingleton_cohomology_of_two_le (by omega)⟩

/-- **Example:** an interval with `𝔹` at both ends is glued to one with `𝔸` at both ends.  The
constants `a₁` and `b₂` are paired in the common point, and nothing is left in the reduced space. -/
theorem reduced_halves (C : SeamSplitting (halves ∅ univ (notMem_empty _) (mem_univ _))) (p : ℕ) :
    BoundaryGluing.unpairedA (halves ∅ univ (notMem_empty _) (mem_univ _)) p = ⊥ ∧
      C.annihilatorA p = ⊥ ∧ C.annihilatorB p = ⊥ ∧
        BoundaryGluing.unpairedB (halves ∅ univ (notMem_empty _) (mem_univ _)) p = ⊥ := by
  have := (subsingleton_glued_halves p).1
  have := (subsingleton_glued_halves p).2
  obtain ⟨f₁⟩ := nonempty_gaugeFixing (interval ∅)
  obtain ⟨f₂⟩ := nonempty_gaugeFixing (interval univ)
  have hA := ((bijective_gluing C f₁ f₂).1 p).1.subsingleton
  have hB := ((bijective_gluing C f₁ f₂).2 p).1.subsingleton
  refine ⟨(Submodule.eq_bot_iff _).2 fun x hx => ?_, (Submodule.eq_bot_iff _).2 fun x hx => ?_,
    (Submodule.eq_bot_iff _).2 fun y hy => ?_, (Submodule.eq_bot_iff _).2 fun y hy => ?_⟩
  · exact congrArg (fun v => v.1.1) (hA.elim (⟨x, hx⟩, 0) 0)
  · exact congrArg (fun v => v.2.1) (hA.elim (0, ⟨x, hx⟩) 0)
  · exact congrArg (fun w => w.1.1) (hB.elim (⟨y, hy⟩, 0) 0)
  · exact congrArg (fun w => w.2.1) (hB.elim (0, ⟨y, hy⟩) 0)

/-- **Example:** along an empty seam nothing is matched, and all fields of the two pieces are in the
reduced space. -/
theorem reduced_eq_top {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P}
    [IsEmpty G.S] (C : SeamSplitting G) (p : ℕ) :
    G.unpairedA p = ⊤ ∧ C.annihilatorA p = ⊤ ∧ C.annihilatorB p = ⊤ ∧ G.unpairedB p = ⊤ := by
  have h0 : ∀ (p : ℕ) (x : deRhamCohomology (𝓡 n) G.S p), x = 0 := fun p x => by
    obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact congrArg _ (Subtype.ext (Subtype.ext (funext fun s => isEmptyElim s)))
  refine ⟨eq_top_iff.2 fun x _ => ?_, eq_top_iff.2 fun x _ => C.mem_annihilatorA.2 fun q y _ => ?_,
    eq_top_iff.2 fun x _ => C.mem_annihilatorB.2 fun q y _ => ?_, eq_top_iff.2 fun x _ => ?_⟩
  · rw [BoundaryGluing.unpairedA, Submodule.mem_comap, h0 p (G.seamA p x)]
    exact zero_mem _
  · rw [show y = 0 from Subtype.ext (h0 q y), map_zero, map_zero, LinearMap.zero_apply]
  · rw [show y = 0 from Subtype.ext (h0 q y), map_zero, map_zero]
  · rw [BoundaryGluing.unpairedB, Submodule.mem_comap, h0 p (G.seamB p x)]
    exact zero_mem _

/-- **Example:** an interval with `𝔹` at both ends is glued to one with `𝔸` at the seam and `𝔹` at
the other end.  The second has no residual fields, nothing is matched, and those of the first are in
the reduced space. -/
theorem reduced_halves_free
    (C : SeamSplitting (halves ∅ {Sum.inl 0} (notMem_empty _) (mem_singleton _))) (p : ℕ) :
    BoundaryGluing.unpairedA (halves ∅ {Sum.inl 0} (notMem_empty _) (mem_singleton _)) p = ⊤ ∧
      C.annihilatorB p = ⊤ := by
  let G := halves ∅ {Sum.inl 0} (notMem_empty _) (mem_singleton _)
  have h0 : ∀ p (x : LinearMap.range (G.seamA p)),
      (x : deRhamCohomology (𝓡 0) G.S p) ∈ G.orthogonalA p := fun p x => by
    simp only [BoundaryGluing.orthogonalA, Submodule.mem_iInf, LinearMap.mem_ker]
    intro q y
    rw [classB_leftEnd q y, map_zero, map_zero, LinearMap.zero_apply]
  refine ⟨eq_top_iff.2 fun x _ => h0 p ⟨_, x, rfl⟩,
    eq_top_iff.2 fun y _ => C.mem_annihilatorB.2 fun q x hx => ?_⟩
  rw [Submodule.disjoint_def.1 (C.isCompl_crossA q).1 x hx (h0 q x), map_zero, map_zero]

section Cylinders

open CylinderGluing

/-- On cylinders glued along `M` the restrictions to the seam are paired by integration over `M`. -/
theorem poincare_cylinders {n : ℕ} [NeZero n] (M : BordismB.ClosedOrientedManifold n) {p q : ℕ}
    (α : LinearMap.ker (extDerivLinear (𝓡 n) M.carrier p))
    (β : LinearMap.ker (extDerivLinear (𝓡 n) M.carrier q)) :
    (cylinders M).poincare q p
        ((cylinders M).seamB q ((bothA M).classB q (formB M β)))
        ((cylinders M).seamA p ((bothB M).classA p (formA M α))) =
      integral (𝓡 n) M.orientation (wedgeForms β.1.1 α.1.1) := by
  rw [BoundaryGluing.poincare_seam, ← pullback_formA M α, ← pullback_formB M β]
  rfl

/-- **Example:** two annuli are glued along a circle.  The field `a = dx` of the first is matched
with the constant `b` of the second there, and is not in the reduced space. -/
theorem dx_notMem_unpairedA :
    (bothB (torus 1)).classA 1 (formA _ (dx 0)) ∉ (cylinders (torus 1)).unpairedA 1 := fun h => by
  simp only [BoundaryGluing.unpairedA, BoundaryGluing.orthogonalA, Submodule.mem_comap,
    Submodule.mem_iInf, LinearMap.mem_ker] at h
  have h2 := h 0 ((bothA _).classB 0 (formB _ unitForm))
  rw [poincare_cylinders, integral_circle.2] at h2
  exact one_ne_zero h2

end Cylinders

end BVBFV.SeamSplittingSanity

namespace Supplements.SeamSplittingSanity

open scoped Manifold ContDiff
open BVBFV BVBFV.BoundaryGluingSanity BVBFV.IntervalModel BVBFV.SeamSplittingSanity
open Function Manifold Set

set_option maxSynthPendingDepth 3

section General

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P} {p q : ℕ}

/-- **The three summands on the first piece:** every class is the sum of exactly one class in
`σ₁(L₁ ∩ L₂^⊥)`, one in `σ₁(L₁^×)` and one that vanishes on the seam. -/
theorem existsUnique_summands (C : SeamSplitting G) (x : P₁.cohomologyA p) :
    ∃! v : LinearMap.range (G.seamA p) × LinearMap.range (G.seamA p) × P₁.cohomologyA p,
      (v.1 : deRhamCohomology (𝓡 n) G.S p) ∈ G.orthogonalA p ∧ v.2.1 ∈ C.crossA p ∧
        G.seamA p v.2.2 = 0 ∧ C.sectionA p v.1 + C.sectionA p v.2.1 + v.2.2 = x :=
  SeamSplitting.existsUnique_decompositionA C x

/-- **The three summands on the second piece.** -/
theorem existsUnique_summandsB (C : SeamSplitting G) (y : P₂.cohomologyB q) :
    ∃! v : LinearMap.range (G.seamB q) × LinearMap.range (G.seamB q) × P₂.cohomologyB q,
      (v.1 : deRhamCohomology (𝓡 n) G.S q) ∈ G.orthogonalB q ∧ v.2.1 ∈ C.crossB q ∧
        G.seamB q v.2.2 = 0 ∧ C.sectionB q v.1 + C.sectionB q v.2.1 + v.2.2 = y :=
  SeamSplitting.existsUnique_decompositionB C y

/-- **The space `H'` is the sum of the first summand and the third**, and `H°` is its dual: the
classes whose integrals of products are zero on the second summand. -/
theorem reduced_summands (C : SeamSplitting G) (h : q + p = n + 1) :
    (∀ x : P₁.cohomologyA p, x ∈ G.unpairedA p ↔ ∃ u : LinearMap.range (G.seamA p),
      (u : deRhamCohomology (𝓡 n) G.S p) ∈ G.orthogonalA p ∧
        ∃ k, G.seamA p k = 0 ∧ C.sectionA p u + k = x) ∧
    Bijective ((classPairing P₁ p q).compl₁₂ (C.annihilatorB q).subtype (G.unpairedA p).subtype) :=
  ⟨fun _ => SeamSplitting.mem_unpairedA_iff C,
    SeamSplitting.bijective_annihilatorB C h⟩

/-- **The same on the second piece:** `H'` is the sum of the first summand and the third, and `H°`,
the classes on which the second is zero, is its dual. -/
theorem reduced_summandsB (C : SeamSplitting G) (h : q + p = n + 1) :
    (∀ y : P₂.cohomologyB q, y ∈ G.unpairedB q ↔ ∃ u : LinearMap.range (G.seamB q),
      (u : deRhamCohomology (𝓡 n) G.S q) ∈ G.orthogonalB q ∧
        ∃ k, G.seamB q k = 0 ∧ C.sectionB q u + k = y) ∧
    Bijective ((classPairing P₂ p q).flip.compl₁₂ (C.annihilatorA p).subtype
      (G.unpairedB q).subtype) :=
  ⟨fun _ => SeamSplitting.mem_unpairedB_iff C, SeamSplitting.bijective_annihilatorA C h⟩

/-- A closed form on `M` gives its class from its restrictions to the pieces. -/
theorem isGluedA_class (α : P.closedA p) (α₁ : P₁.closedA p)
    (h : α₁.1.1 = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1) :
    IsGluedA G α₁ (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) α.1.1) (P.classA p α) := by
  refine ⟨α.1.2.1.pullback G.contMDiff_fold_inr,
    G.extDeriv_pullback_fold_inr_eq_zero α.1.2.1 (P.extDeriv_eq_zero α),
    fun z hz hzs => G.pullback_inr_aPart_eq_zero α.1.2 hz hzs, ?_, fun q β => ?_⟩
  · rw [h]
    exact (G.pullback_seam₂ α.1.1).trans (G.pullback_seam₁ α.1.1).symm
  · rw [classPairing_apply, h]
    exact G.wedgeIntegral_eq_add β.1.2.1 α.1.2.1

/-- **The extension of `a₁` is unique:** a class on `M` that is given by the representative of `a₁`
on the first piece, and by any closed form without residual part on the second, is the extension. -/
theorem eq_extensionA (f₁ : GaugeFixing P₁) (f₂ : GaugeFixing P₂) (a : G.unpairedA p)
    {θ : (x : P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ} {x : P.cohomologyA p}
    (h : IsGluedA G (f₁.repA p a) θ x)
    (h0 : ∀ k y, P₂.wedgeIntegral (f₂.repB k y).1.1 θ = 0) : x = extensionA G f₁ f₂ p a := by
  obtain ⟨θ', h', h0'⟩ := extensionA_spec f₁ f₂ a
  exact h.eq f₂ h' fun k y => (h0 k y).trans (h0' k y).symm

/-- **The extension of `b₂` is unique.** -/
theorem eq_extensionB (f₁ : GaugeFixing P₁) (f₂ : GaugeFixing P₂) (b : G.unpairedB q)
    {θ : (x : P₁.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ} {y : P.cohomologyB q}
    (h : IsGluedB G θ (f₂.repB q b) y)
    (h0 : ∀ k x, P₁.wedgeIntegral θ (f₁.repA k x).1.1 = 0) : y = extensionB G f₁ f₂ q b := by
  obtain ⟨θ', h', h0'⟩ := extensionB_spec f₁ f₂ b
  exact h.eq f₁ h' fun k x => (h0 k x).trans (h0' k x).symm

/-- **Other gauge fixings** change the class `h₁ (a₁, a₂)` by one that is extended by zero from the
second piece. -/
theorem gluing_sub (C : SeamSplitting G) (f₁ f₁' : GaugeFixing P₁) (f₂ f₂' : GaugeFixing P₂)
    (a : G.unpairedA p × C.annihilatorA p) :
    ∃ x, (C.gluing f₁ f₂).1 p a - (C.gluing f₁' f₂').1 p a = G.extendA p x := by
  obtain ⟨x, hx⟩ := G.exists_extendA_eq
    (x := (C.gluing f₁ f₂).1 p a - (C.gluing f₁' f₂').1 p a) (by
      rw [map_sub, C.restrictA_gluing, C.restrictA_gluing, sub_self])
  exact ⟨x, hx.symm⟩

/-- **The propagator extends `a₁` over the seam:** the integral of the product of a closed form on
`M` with one in the class `h₁ (a₁, a₂)` is the sum of the integrals with the representative of `a₁`
on the first piece, with its extension by the propagator on the second, and with `a₂`. -/
theorem wedgeIntegral_gluingA (C : SeamSplitting G) (f₁ : GaugeFixing P₁) (f₂ : GaugeFixing P₂)
    (v : G.unpairedA p × C.annihilatorA p) (α : P.closedA p) (α₂ : P₂.closedA p) (β : P.closedB q)
    (hα : P.classA p α = (C.gluing f₁ f₂).1 p v) (hα₂ : P₂.classA p α₂ = v.2) :
    P.wedgeIntegral β.1.1 α.1.1 =
      P₁.wedgeIntegral (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) β.1.1)
          (f₁.repA p v.1).1.1 +
        extensionIntegralA G f₂.propagator
          (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1) (f₁.repA p v.1).1.1 +
        P₂.wedgeIntegral (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) β.1.1) α₂.1.1 := by
  obtain ⟨θ, h, h0⟩ := extensionA_spec f₁ f₂ v.1
  obtain ⟨β₂, hβ⟩ := G.exists_restrictB β
  have e : extensionIntegralA G f₂.propagator β₂.1.1 (f₁.repA p v.1).1.1 =
      P₂.wedgeIntegral β₂.1.1 θ :=
    (extensionIntegralA_eq G f₂ β₂ h.1 h.2.1 h.2.2.1 h.2.2.2.1 (c := 0) fun k y =>
      (map_zero _).trans (h0 k y).symm).trans ((congrArg _ (map_zero _)).trans (sub_zero _))
  have e₁ := h.2.2.2.2 q β
  have e₂ : classPairing P p q (P.classB q β) (G.extendA p v.2) =
      P₂.wedgeIntegral β₂.1.1 α₂.1.1 := by
    rw [G.classPairing_extendA, G.restrictB_class β β₂ hβ, ← hα₂, classPairing_apply]
  rw [← hβ] at e₁ ⊢
  rw [e]
  exact (classPairing_apply P β α).symm.trans ((congrArg _ hα).trans
    ((map_add _ _ _).trans (congrArg₂ (· + ·) e₁ e₂)))

/-- **The propagator extends `b₂` over the seam:** the integral of the product of a form in the
class `h₂ (b₁, b₂)` with a closed form on `M` is the sum of the integrals with `b₁`, with the
extension of the representative of `b₂` by the propagator on the first piece, and with the
representative on the second. -/
theorem wedgeIntegral_gluingB (C : SeamSplitting G) (f₁ : GaugeFixing P₁) (f₂ : GaugeFixing P₂)
    (w : C.annihilatorB q × G.unpairedB q) (β : P.closedB q) (β₁ : P₁.closedB q) (α : P.closedA p)
    (hβ : P.classB q β = (C.gluing f₁ f₂).2 q w) (hβ₁ : P₁.classB q β₁ = w.1) :
    P.wedgeIntegral β.1.1 α.1.1 =
      P₁.wedgeIntegral β₁.1.1 (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1) +
        (extensionIntegralB G f₁.propagator (f₂.repB q w.2).1.1
            (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) α.1.1) +
          P₂.wedgeIntegral (f₂.repB q w.2).1.1
            (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) α.1.1)) := by
  obtain ⟨θ, h, h0⟩ := extensionB_spec f₁ f₂ w.2
  obtain ⟨α₁, hα⟩ := G.exists_restrictA α
  have e : extensionIntegralB G f₁.propagator (f₂.repB q w.2).1.1 α₁.1.1 =
      P₁.wedgeIntegral θ α₁.1.1 :=
    (extensionIntegralB_eq G f₁ α₁ h.1 h.2.1 h.2.2.1 h.2.2.2.1 (c := 0) fun k x =>
      (LinearMap.congr_fun (map_zero _) x).trans (h0 k x).symm).trans
        ((congrArg _ (LinearMap.congr_fun (map_zero _) _)).trans (sub_zero _))
  have e₁ := h.2.2.2.2 p α
  have e₂ : classPairing P p q (G.extendB q w.1) (P.classA p α) =
      P₁.wedgeIntegral β₁.1.1 α₁.1.1 := by
    rw [G.classPairing_extendB, G.restrictA_class α α₁ hα, ← hβ₁, classPairing_apply]
  rw [← hα] at e₁ ⊢
  rw [e]
  exact (classPairing_apply P β α).symm.trans ((congrArg (classPairing P p q · _) hβ).trans
    ((LinearMap.congr_fun (map_add _ _ _) _).trans (congrArg₂ (· + ·) e₂ e₁)))

/-- **The pairing of the residual fields of `M` is that of the reduced space:** the integral of the
product of forms in the classes `h₂ (b₁, b₂)` and `h₁ (a₁, a₂)` is the sum of those of forms in the
classes on the pieces. -/
theorem wedgeIntegral_gluing (C : SeamSplitting G) (f₁ : GaugeFixing P₁) (f₂ : GaugeFixing P₂)
    (v : G.unpairedA p × C.annihilatorA p) (w : C.annihilatorB q × G.unpairedB q) (α : P.closedA p)
    (β : P.closedB q) (α₁ : P₁.closedA p) (β₁ : P₁.closedB q) (α₂ : P₂.closedA p)
    (β₂ : P₂.closedB q) (hα : P.classA p α = (C.gluing f₁ f₂).1 p v)
    (hβ : P.classB q β = (C.gluing f₁ f₂).2 q w) (hα₁ : P₁.classA p α₁ = v.1)
    (hβ₁ : P₁.classB q β₁ = w.1) (hα₂ : P₂.classA p α₂ = v.2) (hβ₂ : P₂.classB q β₂ = w.2) :
    P.wedgeIntegral β.1.1 α.1.1 =
      P₁.wedgeIntegral β₁.1.1 α₁.1.1 + P₂.wedgeIntegral β₂.1.1 α₂.1.1 := by
  have h := C.classPairing_gluing f₁ f₂ v w
  rw [← hα, ← hβ, ← hα₁, ← hβ₁, ← hα₂, ← hβ₂] at h
  exact (classPairing_apply P β α).symm.trans (h.trans
    (congrArg₂ (· + ·) (classPairing_apply P₁ β₁ α₁) (classPairing_apply P₂ β₂ α₂)))

end General

section Constant

/-- **The intervals of the examples:** the unit interval, with the `𝔸`-representation on the part
`s` of its ends, is glued from its two halves, and sections and complements can be chosen. -/
theorem halves_apply {s₁ s₂ : Set Ends} (h₁ : Sum.inr 0 ∉ s₁) (h₂ : Sum.inl 0 ∈ s₂) :
    Nonempty (SeamSplitting (halves s₁ s₂ h₁ h₂)) ∧
      (interval s₁).aPart = s₁ ∧ (interval s₁).incl (Sum.inl 0) = (0 : unitInterval) ∧
      (interval s₁).incl (Sum.inr 0) = (1 : unitInterval) ∧ ∀ t u : unitInterval,
        ((halves s₁ s₂ h₁ h₂).fold (Sum.inl t) = u ↔ (t : ℝ) / 2 = u) ∧
        ((halves s₁ s₂ h₁ h₂).fold (Sum.inr t) = u ↔ ((t : ℝ) + 1) / 2 = u) :=
  ⟨inferInstance, rfl, rfl, rfl, fun t u =>
    ⟨Subtype.ext_iff.trans (by rw [← coe_lower]; rfl),
      Subtype.ext_iff.trans (by rw [← coe_upper]; rfl)⟩⟩

/-- **Example:** a constant function on the first interval is extended to the constant function on
the glued one. -/
theorem gluing_const (C : SeamSplitting freeGluing) (f₁ : GaugeFixing free)
    (f₂ : GaugeFixing (interval leftEnd)) (c : ℝ) (α₁ : (interval ∅).closedA 0)
    (α : (interval (gluedPart ∅ leftEnd)).closedA 0) (h₁ : ∀ x, α₁.1.1 x ![] = c)
    (h : ∀ x, α.1.1 x ![] = c) :
    ∃ hx : (interval ∅).classA 0 α₁ ∈ BoundaryGluing.unpairedA freeGluing 0,
      (C.gluing f₁ f₂).1 0 (⟨_, hx⟩, 0) = (interval (gluedPart ∅ leftEnd)).classA 0 α := by
  have hx : (interval ∅).classA 0 α₁ ∈ BoundaryGluing.unpairedA freeGluing 0 :=
    (reduced_halves_free C 0).1.ge Submodule.mem_top
  have e : BoundaryGluing.restrictA freeGluing 0 ((interval (gluedPart ∅ leftEnd)).classA 0 α) =
      (interval ∅).classA 0 α₁ :=
    BoundaryGluing.restrictA_class freeGluing α α₁ (by
      funext x
      ext v
      rw [Subsingleton.elim v ![], h₁, pullback_apply]
      exact (h _).symm.trans (congrArg _ (Subsingleton.elim _ _)))
  obtain ⟨x, hx'⟩ := BoundaryGluing.exists_extendA_eq freeGluing (p := 0)
    (x := (C.gluing f₁ f₂).1 0 (⟨_, hx⟩, 0) - (interval (gluedPart ∅ leftEnd)).classA 0 α) (by
      rw [map_sub, C.restrictA_gluing, e, sub_self])
  have : Subsingleton ((interval leftEnd).cohomologyA 0) :=
    IntervalForms.subsingleton_cohomology_zero ⟨Sum.inl 0, rfl⟩
  exact ⟨hx, by rw [← sub_eq_zero, ← hx', Subsingleton.elim x 0, map_zero]⟩

end Constant

section Cylinders

open CylinderGluing

/-- **On the two annuli the complement `L₁^×` is never zero:** the class of `dx` on the circle is
not in `L₂^⊥`. -/
theorem crossA_ne_bot (C : SeamSplitting (cylinders (torus 1))) : C.crossA 1 ≠ ⊥ := fun h => by
  have h1 := (C.isCompl_crossA 1).2
  rw [h, bot_codisjoint] at h1
  let x := (bothB (torus 1)).classA 1 (formA _ (dx 0))
  exact dx_notMem_unpairedA (h1.ge
    (Submodule.mem_top (x := (⟨_, x, rfl⟩ : LinearMap.range ((cylinders (torus 1)).seamA 1)))))

end Cylinders

end Supplements.SeamSplittingSanity

end
