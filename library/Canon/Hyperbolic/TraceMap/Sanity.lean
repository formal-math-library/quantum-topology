/-
Tests for the trace map on the space of hyperbolic structures.
-/
import Canon.Hyperbolic.TraceMap
import Canon.Hyperbolic.GeneralizedDehnSurgery.Sanity
import Canon.Lemmas.Hyperbolic.CuspHolonomyLift
import Canon.Lemmas.Hyperbolic.LiftedHolonomy
import Canon.Lemmas.Hyperbolic.PicardLift
import Canon.Lemmas.Hyperbolic.SpecialLinearConnected

/-!
# Tests for the trace map

* Lifts. Two lifts of the holonomy of a structure are equal up to sign at each element
  (`IsHolonomyLift.eq_or_eq_neg`). Continuity fixes the signs: two continuous lifts over a
  preconnected set of structures that agree, or are opposite, at one structure are so at every
  structure (`IsHolonomyLift.eq_of_isPreconnected`, `IsHolonomyLift.eq_neg_of_isPreconnected`),
  and their trace maps differ in each coordinate by a sign that does not depend on the structure
  (`traceMap_eq_or_eq_neg_of_isPreconnected`). A lift restricts to subsets of structures, with
  the same traces (`IsHolonomyLift.restrict`, `traceMap_restrict`), and the trace map does not
  change when the generators are replaced by conjugates or by their inverses
  (`traceMap_eq_of_conj`, `traceMap_eq_of_inv`). The trace map is continuous
  (`continuous_traceMap`).
* Values. At the complete structure every coordinate is `2` or `-2`
  (`traceMap_developingPair`); a coordinate is `2` or `-2` exactly when the holonomy of the
  generator is trivial or parabolic (`traceMap_eq_two_or_iff`); when the holonomy is conjugate to
  the affine map `z ↦ exp u * z + b`, as when it has complex length `u` along a geodesic, the
  coordinate is `exp (u / 2) + exp (-(u / 2))` up to sign (`traceMap_eq_or_of_forall_hol`,
  `traceMap_eq_or_of_hasAxisLengths`).
* Conjugation. Along a preconnected set of matrices `A` containing the identity, the lift of the
  structure with developing map followed by the Möbius transformation of `A` is the conjugate
  by `A` of the lift (`IsHolonomyLift.postcomp`), and the trace map does not change
  (`traceMap_postcomp`). Since `SL(2, ℂ)` is connected, this holds for all matrices `A` when the
  lifts are chosen on a set of structures that contains these
  (`IsHolonomyLift.postcomp_moebius`, `traceMap_postcomp_moebius`): the trace map depends only
  on the hyperbolic structure, whose holonomy is determined up to conjugation.
* The model of a rank two cusp. The model deformations with parameter `w` have the continuous
  lift `cuspLift` (`isHolonomyLift_cuspLift`), with trace map `exp (w a / 2) + exp (-(w a / 2))`
  at a cusp whose first generator is the translation by `a` (`traceMap_cuspLift`,
  `traceMap_cuspModel`): the value is `2` at the complete structure, every complex number is a
  value (`exists_traceMap_cuspLift_eq`), and the second generator has another trace
  (`traceMap_squareCusp`). Every continuous lift has these traces up to one sign for the whole
  family (`traceMap_cuspDeformation_eq_or`, `traceMap_cuspDeformation_forall_eq_or`) and is
  determined by its value at the complete structure (`apply_cuspDeformation_of_apply_zero`);
  the signs cannot be chosen structure by structure (`not_exists_apply_cuspDeformation_eq_neg`).
  The structure with parameter `2 π i / a` has trace `-2` and trivial holonomy at the translation
  by `a` (`hol_cuspDeformation_two_pi_I_div`).
* No lift exists when a covering transformation is not a Möbius transformation
  (`not_isHolonomyLift_of_notMem_orientationPreserving`, `not_isHolonomyLift_of_glide_mem`).
* A cusp basis of a manifold of finite volume lists its cusps (`CuspBasis.pairs`,
  `traceMap_pairs`); the six-cusped orbit space of a congruence subgroup of the Picard group has
  a lift with trace map `(2, …, 2)` at the complete structure (`exists_traceMap_picardModel`).
-/

noncomputable section

namespace Hyperbolic

namespace CompleteStructure

open Complex Matrix Topology

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
  {U : Set (DevelopingPair S.homeomorph)} {k : ℕ}
  {ρ ρ' : U → S.Γ →* SpecialLinearGroup (Fin 2) ℂ}

/-! ### Lifts of the holonomy -/

/-- Two lifts of the holonomy of one structure are equal up to sign at each element. -/
theorem IsHolonomyLift.eq_or_eq_neg (hρ : S.IsHolonomyLift ρ) (hρ' : S.IsHolonomyLift ρ') (P : U)
    (γ : S.Γ) : ρ' P γ = ρ P γ ∨ ρ' P γ = -ρ P γ :=
  eq_or_eq_neg_of_moebius_eq ((hρ'.1 P γ).trans (hρ.1 P γ).symm)

/-- **The continuity fixes the signs.** Two continuous lifts over a preconnected set of
structures that agree on an element `γ` at one structure agree on `γ` at every structure. -/
theorem IsHolonomyLift.eq_of_isPreconnected (hρ : S.IsHolonomyLift ρ) (hρ' : S.IsHolonomyLift ρ')
    (hU : IsPreconnected U) {P₀ : U} {γ : S.Γ} (h : ρ' P₀ γ = ρ P₀ γ) (P : U) :
    ρ' P γ = ρ P γ := by
  have : PreconnectedSpace U := Subtype.preconnectedSpace hU
  exact congrFun (eq_of_moebius_eq_of_apply_eq (hρ'.2 γ) (hρ.2 γ)
    (fun Q => (hρ'.1 Q γ).trans (hρ.1 Q γ).symm) h) P

/-- Two continuous lifts over a preconnected set of structures that are opposite on an element
`γ` at one structure are opposite on `γ` at every structure. -/
theorem IsHolonomyLift.eq_neg_of_isPreconnected (hρ : S.IsHolonomyLift ρ)
    (hρ' : S.IsHolonomyLift ρ') (hU : IsPreconnected U) {P₀ : U} {γ : S.Γ}
    (h : ρ' P₀ γ = -ρ P₀ γ) (P : U) : ρ' P γ = -ρ P γ := by
  have : PreconnectedSpace U := Subtype.preconnectedSpace hU
  exact congrFun (eq_of_moebius_eq_of_apply_eq (hρ'.2 γ)
    (continuous_specialLinearGroup_neg.comp (hρ.2 γ))
    (fun Q => by
      rw [Function.comp_apply, moebius_neg]
      exact (hρ'.1 Q γ).trans (hρ.1 Q γ).symm) h) P

/-- **The signs of the traces are fixed.** Two continuous lifts over a preconnected set of
structures have trace maps that differ, in each coordinate, by a sign that does not depend on
the structure. -/
theorem traceMap_eq_or_eq_neg_of_isPreconnected (hρ : S.IsHolonomyLift ρ)
    (hρ' : S.IsHolonomyLift ρ') (hU : IsPreconnected U)
    (c : Fin k → {p : S.Γ × S.Γ // S.IsCuspGenerators p.1 p.2}) (i : Fin k) :
    (∀ P, traceMap ⟨ρ', hρ'⟩ c P i = traceMap ⟨ρ, hρ⟩ c P i) ∨
      (∀ P, traceMap ⟨ρ', hρ'⟩ c P i = -traceMap ⟨ρ, hρ⟩ c P i) := by
  rcases U.eq_empty_or_nonempty with hU0 | ⟨P₀, hP₀⟩
  · exact Or.inl fun P => absurd (hU0 ▸ P.2 : P.1 ∈ (∅ : Set _)) (Set.notMem_empty _)
  · rcases hρ.eq_or_eq_neg hρ' ⟨P₀, hP₀⟩ (c i).1.1 with h | h
    · exact Or.inl fun P => by
        show Matrix.trace _ = Matrix.trace _
        rw [hρ.eq_of_isPreconnected hρ' hU h P]
    · exact Or.inr fun P => by
        show Matrix.trace _ = -Matrix.trace _
        rw [hρ.eq_neg_of_isPreconnected hρ' hU h P, Matrix.SpecialLinearGroup.coe_neg,
          Matrix.trace_neg]

/-- **Smaller sets of structures.** A continuous lift over a set `U` of structures restricts to a
continuous lift over each subset `V` of `U`, and the trace map of the restriction is the
restriction of the trace map: enlarging the set on which the lifts are chosen does not change
the traces. -/
theorem IsHolonomyLift.restrict (hρ : S.IsHolonomyLift ρ) {V : Set (DevelopingPair S.homeomorph)}
    (hVU : V ⊆ U) : S.IsHolonomyLift fun P : V => ρ ⟨P.1, hVU P.2⟩ :=
  ⟨fun P γ => hρ.1 ⟨P.1, hVU P.2⟩ γ,
    fun γ => (hρ.2 γ).comp (continuous_subtype_val.subtype_mk fun P => hVU P.2)⟩

/-- The trace map of the restriction of a lift to a smaller set of structures. -/
theorem traceMap_restrict (hρ : S.IsHolonomyLift ρ) {V : Set (DevelopingPair S.homeomorph)}
    (hVU : V ⊆ U) (c : Fin k → {p : S.Γ × S.Γ // S.IsCuspGenerators p.1 p.2}) (P : V) :
    traceMap ⟨_, hρ.restrict hVU⟩ c P = traceMap ⟨ρ, hρ⟩ c ⟨P.1, hVU P.2⟩ :=
  rfl

/-- **The trace map is continuous.** Each coordinate is the trace of a matrix that depends
continuously on the structure, so the trace map is a continuous map from the set of structures
on which the lifts are chosen to `ℂ^k`. -/
theorem continuous_traceMap (hρ : S.IsHolonomyLift ρ)
    (c : Fin k → {p : S.Γ × S.Γ // S.IsCuspGenerators p.1 p.2}) :
    Continuous (traceMap ⟨ρ, hρ⟩ c) :=
  continuous_pi fun i => (continuous_subtype_val.comp (hρ.2 (c i).1.1)).matrix_trace

/-- **Conjugate generators have the same traces.** The trace map does not change when the first
generator of each cusp is replaced by a conjugate in `Γ`: it depends only on the conjugacy
classes of these elements, as free homotopy classes of curves do. -/
theorem traceMap_eq_of_conj (hρ : S.IsHolonomyLift ρ)
    (c c' : Fin k → {p : S.Γ × S.Γ // S.IsCuspGenerators p.1 p.2}) (g : Fin k → S.Γ)
    (h : ∀ i, (c' i).1.1 = g i * (c i).1.1 * (g i)⁻¹) (P : U) :
    traceMap ⟨ρ, hρ⟩ c' P = traceMap ⟨ρ, hρ⟩ c P := by
  funext i
  show Matrix.trace _ = Matrix.trace _
  rw [h i, map_mul, map_mul, map_inv, Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
    ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_left]

/-- **Inverse generators have the same traces.** The trace map does not change when the first
generator of each cusp is replaced by its inverse: the direction of the curve does not matter. -/
theorem traceMap_eq_of_inv (hρ : S.IsHolonomyLift ρ)
    (c c' : Fin k → {p : S.Γ × S.Γ // S.IsCuspGenerators p.1 p.2})
    (h : ∀ i, (c' i).1.1 = ((c i).1.1)⁻¹) (P : U) :
    traceMap ⟨ρ, hρ⟩ c' P = traceMap ⟨ρ, hρ⟩ c P := by
  funext i
  show Matrix.trace _ = Matrix.trace _
  rw [h i, map_inv, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
    Matrix.trace_fin_two, Matrix.trace_fin_two]
  simp [add_comm]

/-! ### Values of the trace map -/

/-- The horizontal translation by `a` is the Möbius transformation of the affine map
`z ↦ z + a`. -/
theorem shift_eq_affineMatrix_smul (a : ℂ) (p : UpperHalfSpace) :
    UpperHalfSpace.shift a p = affineMatrix 0 a • p := by
  refine UpperHalfSpace.ext ?_ ?_
  · rw [affineMatrix_smul_z, Complex.exp_zero, one_mul]
    rfl
  · rw [affineMatrix_smul_t, Complex.zero_re, Real.exp_zero, one_mul]
    rfl

/-- **The trace and the normal form of the holonomy.** If the holonomy of the first generator
of the `i`-th cusp is, in a coordinate `g`, the extension of the complex affine map
`z ↦ exp u * z + b`, then the `i`-th trace is `exp (u / 2) + exp (-(u / 2))` up to sign: the sum
`λ + λ⁻¹` of the eigenvalues `λ = exp (u / 2)` and `λ⁻¹` of the matrix. -/
theorem traceMap_eq_or_of_forall_hol (hρ : S.IsHolonomyLift ρ)
    (c : Fin k → {p : S.Γ × S.Γ // S.IsCuspGenerators p.1 p.2}) (P : U) (i : Fin k)
    {g : SpecialLinearGroup (Fin 2) ℂ} {u b : ℂ}
    (h : ∀ p : UpperHalfSpace, P.1.hol (c i).1.1 (g • p) = g • affineMatrix u b • p) :
    traceMap ⟨ρ, hρ⟩ c P i = exp (u / 2) + exp (-(u / 2)) ∨
      traceMap ⟨ρ, hρ⟩ c P i = -(exp (u / 2) + exp (-(u / 2))) :=
  trace_eq_or_of_forall_moebius_smul fun p => by rw [hρ.1]; exact h p

/-- **The complete structure has traces `±2`.** At the complete structure every coordinate of
the trace map is `2` or `-2`, whatever the lift: the holonomy of a generator of the group of a
cusp is parabolic. -/
theorem traceMap_developingPair (hρ : S.IsHolonomyLift ρ)
    (c : Fin k → {p : S.Γ × S.Γ // S.IsCuspGenerators p.1 p.2}) (h : S.developingPair ∈ U)
    (i : Fin k) :
    traceMap ⟨ρ, hρ⟩ c ⟨S.developingPair, h⟩ i = 2 ∨
      traceMap ⟨ρ, hρ⟩ c ⟨S.developingPair, h⟩ i = -2 := by
  obtain ⟨g, a, b, -, hm, -, -⟩ := (c i).2
  have h1 := traceMap_eq_or_of_forall_hol hρ c ⟨S.developingPair, h⟩ i (g := g) (u := 0) (b := a)
    fun p => by rw [← shift_eq_affineMatrix_smul]; exact hm p
  rw [zero_div, neg_zero, Complex.exp_zero, one_add_one_eq_two] at h1
  exact h1

/-- **Trace `±2` means parabolic or trivial.** A coordinate of the trace map is `2` or `-2`
exactly when the holonomy of the first generator of the cusp is the identity or is parabolic,
that is, conjugate in `PSL(2, ℂ)` to the translation `z ↦ z + 1`. -/
theorem traceMap_eq_two_or_iff (hρ : S.IsHolonomyLift ρ)
    (c : Fin k → {p : S.Γ × S.Γ // S.IsCuspGenerators p.1 p.2}) (P : U) (i : Fin k) :
    (traceMap ⟨ρ, hρ⟩ c P i = 2 ∨ traceMap ⟨ρ, hρ⟩ c P i = -2) ↔
      P.1.hol (c i).1.1 = 1 ∨ ∃ A : SpecialLinearGroup (Fin 2) ℂ,
        P.1.hol (c i).1.1 = moebius A * moebius (affineMatrix 0 1) * (moebius A)⁻¹ := by
  rw [← hρ.1 P (c i).1.1]
  constructor
  · intro h
    by_cases h1 : moebius (ρ P (c i).1.1) = 1
    · exact Or.inl h1
    · exact Or.inr ((exists_moebius_eq_conj_translation_iff _).2 ⟨h1, h⟩)
  · rintro (h | h)
    · rcases (moebius_eq_one_iff _).1 h with h1 | h1
      · left
        show Matrix.trace _ = 2
        rw [h1]
        simp
      · right
        show Matrix.trace _ = -2
        rw [h1]
        simp
    · exact ((exists_moebius_eq_conj_translation_iff _).1 h).2

/-- **The trace and the complex length.** When the holonomies of the generators of the `i`-th
cusp preserve a geodesic, along which the first one has complex length `u`, the `i`-th trace is
`exp (u / 2) + exp (-(u / 2)) = 2 cosh (u / 2)` up to sign. -/
theorem traceMap_eq_or_of_hasAxisLengths (hρ : S.IsHolonomyLift ρ)
    (c : Fin k → {p : S.Γ × S.Γ // S.IsCuspGenerators p.1 p.2}) (P : U) (i : Fin k) {u v : ℂ}
    (h : HasAxisLengths (P.1.hol (c i).1.1) (P.1.hol (c i).1.2) u v) :
    traceMap ⟨ρ, hρ⟩ c P i = exp (u / 2) + exp (-(u / 2)) ∨
      traceMap ⟨ρ, hρ⟩ c P i = -(exp (u / 2) + exp (-(u / 2))) := by
  obtain ⟨g, hg⟩ := h
  refine traceMap_eq_or_of_forall_hol hρ c P i (g := g) (b := 0) fun p => ?_
  rw [(hg p).1, ← shift_axial_eq_affineMatrix_smul]
  congr 1
  exact UpperHalfSpace.ext (add_zero _).symm rfl

/-! ### Invariance under conjugation -/

/-- **The lift follows a conjugation.** Let `V` be a preconnected set of matrices of `SL(2, ℂ)`
that contains the identity, and let the structures `P.postcomp (moebius A)`, which are the
structure `P` with its developing map followed by the Möbius transformation of `A`, lie in `U`
for `A` in `V`. Then the lifted holonomy of `P.postcomp (moebius A)` is the conjugate by `A` of
the lifted holonomy of `P`. -/
theorem IsHolonomyLift.postcomp (hρ : S.IsHolonomyLift ρ) (P : U)
    {V : Set (SpecialLinearGroup (Fin 2) ℂ)} (hV : IsPreconnected V)
    (h1 : (1 : SpecialLinearGroup (Fin 2) ℂ) ∈ V)
    (hU : ∀ A ∈ V, P.1.postcomp (moebius A) ∈ U) {A : SpecialLinearGroup (Fin 2) ℂ} (hA : A ∈ V)
    (γ : S.Γ) :
    ρ ⟨P.1.postcomp (moebius A), hU A hA⟩ γ = A * ρ P γ * A⁻¹ := by
  have : PreconnectedSpace V := Subtype.preconnectedSpace hV
  have hf : Continuous fun B : V => ρ ⟨P.1.postcomp (moebius B), hU B B.2⟩ γ :=
    (hρ.2 γ).comp
      (((DevelopingPair.continuous_postcomp_moebius P.1).comp continuous_subtype_val).subtype_mk _)
  have hg : Continuous fun B : V => (B : SpecialLinearGroup (Fin 2) ℂ) * ρ P γ *
      (B : SpecialLinearGroup (Fin 2) ℂ)⁻¹ :=
    (continuous_subtype_val.mul continuous_const).mul continuous_subtype_val.inv
  have h0 : (⟨P.1.postcomp (moebius 1), hU 1 h1⟩ : U) = P :=
    Subtype.ext (by
      show P.1.postcomp (moebius 1) = P.1
      rw [map_one, DevelopingPair.postcomp_one])
  have key := eq_of_moebius_eq_of_apply_eq hf hg (fun B => by
    rw [hρ.1, map_mul, map_mul, map_inv, hρ.1]
    rfl) (t₀ := ⟨1, h1⟩) (by
    show ρ ⟨P.1.postcomp (moebius 1), hU 1 h1⟩ γ = 1 * ρ P γ * 1⁻¹
    rw [h0, one_mul, inv_one, mul_one])
  exact congrFun key ⟨A, hA⟩

/-- **The trace map is invariant under conjugation.** In the situation of
`IsHolonomyLift.postcomp` the trace map takes the same value at `P` and at
`P.postcomp (moebius A)`, two developing pairs of one hyperbolic structure whose holonomies are
conjugate by the Möbius transformation of `A`. -/
theorem traceMap_postcomp (hρ : S.IsHolonomyLift ρ) (P : U)
    {V : Set (SpecialLinearGroup (Fin 2) ℂ)} (hV : IsPreconnected V)
    (h1 : (1 : SpecialLinearGroup (Fin 2) ℂ) ∈ V)
    (hU : ∀ A ∈ V, P.1.postcomp (moebius A) ∈ U) {A : SpecialLinearGroup (Fin 2) ℂ} (hA : A ∈ V)
    (c : Fin k → {p : S.Γ × S.Γ // S.IsCuspGenerators p.1 p.2}) :
    traceMap ⟨ρ, hρ⟩ c ⟨P.1.postcomp (moebius A), hU A hA⟩ = traceMap ⟨ρ, hρ⟩ c P := by
  funext i
  show Matrix.trace _ = Matrix.trace _
  rw [hρ.postcomp P hV h1 hU hA, Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
    ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_left]

/-- **The lift follows every conjugation.** Since the group `SL(2, ℂ)` is connected: if the set
`U` contains, with `P`, the structures `P.postcomp (moebius A)` for all matrices `A` of
`SL(2, ℂ)`, then the lifted holonomy of `P.postcomp (moebius A)` is the conjugate by `A` of the
lifted holonomy of `P`. -/
theorem IsHolonomyLift.postcomp_moebius (hρ : S.IsHolonomyLift ρ) (P : U)
    (hU : ∀ A : SpecialLinearGroup (Fin 2) ℂ, P.1.postcomp (moebius A) ∈ U)
    (A : SpecialLinearGroup (Fin 2) ℂ) (γ : S.Γ) :
    ρ ⟨P.1.postcomp (moebius A), hU A⟩ γ = A * ρ P γ * A⁻¹ :=
  have := preconnectedSpace_specialLinearGroup
  hρ.postcomp P isPreconnected_univ (Set.mem_univ 1) (fun A _ => hU A) (Set.mem_univ A) γ

/-- **The trace map depends only on the hyperbolic structure.** If the set `U` contains, with
`P`, the developing pairs `P.postcomp (moebius A)` of the same hyperbolic structure for all
matrices `A` of `SL(2, ℂ)`, whose holonomies are the conjugates of the holonomy of `P`, then the
trace map takes the same value at all of them: it is a function of the point of the deformation
space, in which the holonomy is determined up to conjugation. -/
theorem traceMap_postcomp_moebius (hρ : S.IsHolonomyLift ρ) (P : U)
    (hU : ∀ A : SpecialLinearGroup (Fin 2) ℂ, P.1.postcomp (moebius A) ∈ U)
    (A : SpecialLinearGroup (Fin 2) ℂ)
    (c : Fin k → {p : S.Γ × S.Γ // S.IsCuspGenerators p.1 p.2}) :
    traceMap ⟨ρ, hρ⟩ c ⟨P.1.postcomp (moebius A), hU A⟩ = traceMap ⟨ρ, hρ⟩ c P :=
  have := preconnectedSpace_specialLinearGroup
  traceMap_postcomp hρ P isPreconnected_univ (Set.mem_univ 1) (fun A _ => hU A) (Set.mem_univ A) c

/-! ### The model deformation of a cusp -/

section Cusp

variable (hΓ : ∀ γ ∈ S.Γ, ∃ c : ℂ, IsTranslationBy γ c)

/-- The lifted holonomies of the model deformations of a cusp: at a structure with developing
map `dev` the translation by `a` is sent to the matrix `cuspHolMatrix w a`, where the parameter
`w` is read off from `dev`. -/
def cuspLift (P : Set.range (DevelopingPair.cuspDeformation hΓ)) :
    S.Γ →* SpecialLinearGroup (Fin 2) ℂ :=
  cuspHolSL hΓ (cuspParameter P.1.dev)

/-- **Example.** Let the group of `S` consist of horizontal translations, as for the model of a
rank two cusp. The holonomies of the model deformations `cuspDeformation hΓ w`, in which the
translation by `a` has the holonomy `Z ↦ exp (w a) Z + (exp (w a) - 1) / w`, have the continuous
lift `cuspLift` to `SL(2, ℂ)` over the set of all these structures. -/
theorem isHolonomyLift_cuspLift : S.IsHolonomyLift (cuspLift hΓ) := by
  refine ⟨?_, fun γ => (continuous_cuspHolSL hΓ γ).comp
    (continuous_cuspParameter_dev.comp continuous_subtype_val)⟩
  rintro ⟨_, w, rfl⟩ γ
  show moebius (cuspHolSL hΓ (cuspParameter (cuspDev w)) γ) = cuspHol hΓ w γ
  rw [cuspParameter_cuspDev, moebius_cuspHolSL]

/-- The lift `cuspLift` at the model deformation with parameter `w`. -/
theorem cuspLift_apply (w : ℂ) (γ : S.Γ) {a : ℂ} (ha : IsTranslationBy γ a) :
    cuspLift hΓ ⟨DevelopingPair.cuspDeformation hΓ w, w, rfl⟩ γ = cuspHolMatrix w a := by
  show cuspHolSL hΓ (cuspParameter (cuspDev w)) γ = _
  rw [cuspParameter_cuspDev, cuspHolSL_apply hΓ w γ ha]

/-- **Value.** For the lift `cuspLift`, the trace map at the model deformation with parameter `w`
has the `i`-th coordinate `exp (w a / 2) + exp (-(w a / 2)) = 2 cosh (w a / 2)`, where the first
generator of the `i`-th cusp is the translation by `a`. -/
theorem traceMap_cuspLift (c : Fin k → {p : S.Γ × S.Γ // S.IsCuspGenerators p.1 p.2})
    {a : Fin k → ℂ} (ha : ∀ i, IsTranslationBy (c i).1.1 (a i)) (w : ℂ) (i : Fin k) :
    traceMap ⟨cuspLift hΓ, isHolonomyLift_cuspLift hΓ⟩ c
        ⟨DevelopingPair.cuspDeformation hΓ w, w, rfl⟩ i =
      exp (w * a i / 2) + exp (-(w * a i / 2)) := by
  show Matrix.trace _ = _
  rw [cuspLift_apply hΓ w _ (ha i), trace_cuspHolMatrix]

include hΓ in
/-- Each covering transformation is the translation by its translation vector. -/
theorem isTranslationBy_shiftOf (γ : S.Γ) : IsTranslationBy γ (shiftOf γ) := by
  obtain ⟨a, ha⟩ := hΓ _ γ.2
  rw [shiftOf_eq ha]
  exact ha

/-- **Value at the complete structure.** The model deformation with parameter `0` is the
complete structure, where the holonomies of the translations are parabolic, and there the trace
map of `cuspLift` is `(2, …, 2)`. -/
theorem traceMap_cuspLift_zero (c : Fin k → {p : S.Γ × S.Γ // S.IsCuspGenerators p.1 p.2})
    (i : Fin k) :
    traceMap ⟨cuspLift hΓ, isHolonomyLift_cuspLift hΓ⟩ c
        ⟨DevelopingPair.cuspDeformation hΓ 0, 0, rfl⟩ i = 2 := by
  rw [traceMap_cuspLift hΓ c (fun j => isTranslationBy_shiftOf hΓ (c j).1.1) 0 i, zero_mul,
    zero_div, neg_zero, Complex.exp_zero, one_add_one_eq_two]

/-- **The trace varies over the whole plane.** In the model deformations the trace of the first
generator of a cusp takes every complex value, in particular all values near the value `2` of
the complete structure: the trace map is not locally constant at the complete structure. -/
theorem exists_traceMap_cuspLift_eq (c : Fin k → {p : S.Γ × S.Γ // S.IsCuspGenerators p.1 p.2})
    (i : Fin k) (τ : ℂ) :
    ∃ w : ℂ, traceMap ⟨cuspLift hΓ, isHolonomyLift_cuspLift hΓ⟩ c
      ⟨DevelopingPair.cuspDeformation hΓ w, w, rfl⟩ i = τ := by
  have ha := fun j => isTranslationBy_shiftOf hΓ (c j).1.1
  have ha0 : shiftOf ((c i).1.1 : UpperHalfSpace ≃ᵢ UpperHalfSpace) ≠ 0 := by
    intro h0
    apply (IsCuspGenerators.ne_one (c i).2).1
    apply Subtype.ext
    refine IsometryEquiv.ext fun p => ?_
    rw [ha i p, h0, add_zero]
    rfl
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (τ ^ 2 - 4)
  set lam : ℂ := (τ + s) / 2 with hlam
  have hq : lam * lam - τ * lam + 1 = 0 := by
    rw [hlam]
    linear_combination (-1 / 4 : ℂ) * hs
  have hl0 : lam ≠ 0 := by
    intro h0
    rw [h0] at hq
    simp at hq
  refine ⟨2 * Complex.log lam / shiftOf ((c i).1.1 : UpperHalfSpace ≃ᵢ UpperHalfSpace), ?_⟩
  rw [traceMap_cuspLift hΓ c ha _ i]
  have h1 : 2 * Complex.log lam / shiftOf ((c i).1.1 : UpperHalfSpace ≃ᵢ UpperHalfSpace) *
      shiftOf ((c i).1.1 : UpperHalfSpace ≃ᵢ UpperHalfSpace) / 2 = Complex.log lam := by
    field_simp
  rw [h1, Complex.exp_neg, Complex.exp_log hl0]
  field_simp
  linear_combination hq

/-- **Every lift has these traces up to sign.** For any continuous lift over the model
deformations, the `i`-th coordinate of the trace map at the model deformation with parameter `w`
is `exp (w a / 2) + exp (-(w a / 2))` up to sign, where the first generator of the `i`-th cusp
is the translation by `a`. -/
theorem traceMap_cuspDeformation_eq_or
    {ρ : Set.range (DevelopingPair.cuspDeformation hΓ) → S.Γ →* SpecialLinearGroup (Fin 2) ℂ}
    (hρ : S.IsHolonomyLift ρ) (c : Fin k → {p : S.Γ × S.Γ // S.IsCuspGenerators p.1 p.2})
    {a : Fin k → ℂ} (ha : ∀ i, IsTranslationBy (c i).1.1 (a i)) (w : ℂ) (i : Fin k) :
    traceMap ⟨ρ, hρ⟩ c ⟨DevelopingPair.cuspDeformation hΓ w, w, rfl⟩ i =
        exp (w * a i / 2) + exp (-(w * a i / 2)) ∨
      traceMap ⟨ρ, hρ⟩ c ⟨DevelopingPair.cuspDeformation hΓ w, w, rfl⟩ i =
        -(exp (w * a i / 2) + exp (-(w * a i / 2))) := by
  rw [← traceMap_cuspLift hΓ c ha w i]
  rcases (isHolonomyLift_cuspLift hΓ).eq_or_eq_neg hρ ⟨_, w, rfl⟩ (c i).1.1 with h | h
  · left
    show Matrix.trace _ = Matrix.trace _
    rw [h]
  · right
    show Matrix.trace _ = -Matrix.trace _
    rw [h, Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg]

/-- **The sign does not depend on the structure.** For any continuous lift over the model
deformations, the sign in `traceMap_cuspDeformation_eq_or` is the same for all parameters `w`:
the choice of the sign at the complete structure fixes it along the whole family. -/
theorem traceMap_cuspDeformation_forall_eq_or
    {ρ : Set.range (DevelopingPair.cuspDeformation hΓ) → S.Γ →* SpecialLinearGroup (Fin 2) ℂ}
    (hρ : S.IsHolonomyLift ρ) (c : Fin k → {p : S.Γ × S.Γ // S.IsCuspGenerators p.1 p.2})
    {a : Fin k → ℂ} (ha : ∀ i, IsTranslationBy (c i).1.1 (a i)) (i : Fin k) :
    (∀ w, traceMap ⟨ρ, hρ⟩ c ⟨DevelopingPair.cuspDeformation hΓ w, w, rfl⟩ i =
        exp (w * a i / 2) + exp (-(w * a i / 2))) ∨
      ∀ w, traceMap ⟨ρ, hρ⟩ c ⟨DevelopingPair.cuspDeformation hΓ w, w, rfl⟩ i =
        -(exp (w * a i / 2) + exp (-(w * a i / 2))) := by
  rcases traceMap_eq_or_eq_neg_of_isPreconnected (isHolonomyLift_cuspLift hΓ) hρ
    (isPreconnected_range (DevelopingPair.continuous_cuspDeformation hΓ)) c i with h | h
  · exact Or.inl fun w => by rw [h, traceMap_cuspLift hΓ c ha w i]
  · exact Or.inr fun w => by rw [h, traceMap_cuspLift hΓ c ha w i]

/-- **A lift is determined by its value at the complete structure.** A continuous lift over the
model deformations that, at the complete structure, sends the translation by `a` to the matrix
of `z ↦ z + a` with ones on the diagonal sends it to the matrix `cuspHolMatrix w a` at the
model deformation with parameter `w`. -/
theorem apply_cuspDeformation_of_apply_zero
    {ρ : Set.range (DevelopingPair.cuspDeformation hΓ) → S.Γ →* SpecialLinearGroup (Fin 2) ℂ}
    (hρ : S.IsHolonomyLift ρ) (γ : S.Γ) {a : ℂ} (ha : IsTranslationBy γ a)
    (h : ρ ⟨DevelopingPair.cuspDeformation hΓ 0, 0, rfl⟩ γ = cuspHolMatrix 0 a) (w : ℂ) :
    ρ ⟨DevelopingPair.cuspDeformation hΓ w, w, rfl⟩ γ = cuspHolMatrix w a := by
  rw [← cuspLift_apply hΓ w γ ha]
  refine (isHolonomyLift_cuspLift hΓ).eq_of_isPreconnected hρ
    (isPreconnected_range (DevelopingPair.continuous_cuspDeformation hΓ))
    (P₀ := ⟨DevelopingPair.cuspDeformation hΓ 0, 0, rfl⟩) ?_ _
  rw [h, cuspLift_apply hΓ 0 γ ha]

/-- **Non-example.** No continuous lift over the model deformations sends a translation by `a`
to `cuspHolMatrix 0 a` at the complete structure and to the opposite matrix `-cuspHolMatrix w a`
at another model deformation: the signs cannot be chosen structure by structure. -/
theorem not_exists_apply_cuspDeformation_eq_neg (γ : S.Γ) {a : ℂ} (ha : IsTranslationBy γ a)
    (w : ℂ) :
    ¬ ∃ ρ : Set.range (DevelopingPair.cuspDeformation hΓ) → S.Γ →* SpecialLinearGroup (Fin 2) ℂ,
      S.IsHolonomyLift ρ ∧
        ρ ⟨DevelopingPair.cuspDeformation hΓ 0, 0, rfl⟩ γ = cuspHolMatrix 0 a ∧
        ρ ⟨DevelopingPair.cuspDeformation hΓ w, w, rfl⟩ γ = -cuspHolMatrix w a := by
  rintro ⟨ρ, hρ, h0, hw⟩
  rw [apply_cuspDeformation_of_apply_zero hΓ hρ γ ha h0 w] at hw
  exact ne_neg_self _ hw

/-- **A structure with trace `-2` and trivial holonomy.** At the model deformation with
parameter `2 π i / a` the translation by `a ≠ 0` has trivial holonomy, as the meridian has after
a Dehn filling: the lifted holonomy has trace `-2` although the holonomy is not parabolic. -/
theorem hol_cuspDeformation_two_pi_I_div (γ : S.Γ) {a : ℂ} (ha : IsTranslationBy γ a)
    (ha0 : a ≠ 0) :
    (DevelopingPair.cuspDeformation hΓ (2 * Real.pi * I / a)).hol γ = 1 ∧
      Matrix.trace (cuspLift hΓ
        ⟨DevelopingPair.cuspDeformation hΓ (2 * Real.pi * I / a), _, rfl⟩ γ :
          Matrix (Fin 2) (Fin 2) ℂ) = -2 := by
  have h1 : 2 * Real.pi * I / a * a = 2 * Real.pi * I := div_mul_cancel₀ _ ha0
  constructor
  · rw [DevelopingPair.cuspDeformation_hol hΓ _ γ ha, cuspHolMatrix, h1]
    have h2 : expSlope (2 * Real.pi * I) = 0 := by
      have h3 := mul_expSlope (2 * Real.pi * I)
      rw [Complex.exp_two_pi_mul_I, sub_self] at h3
      exact (mul_eq_zero.1 h3).resolve_left Complex.two_pi_I_ne_zero
    rw [h2, mul_zero]
    refine IsometryEquiv.ext fun p => UpperHalfSpace.ext ?_ ?_
    · show (affineMatrix (2 * Real.pi * I) 0 • p).z = p.z
      rw [affineMatrix_smul_z, Complex.exp_two_pi_mul_I, one_mul, add_zero]
    · show (affineMatrix (2 * Real.pi * I) 0 • p).t = p.t
      rw [affineMatrix_smul_t]
      simp
  · rw [cuspLift_apply hΓ _ γ ha, trace_cuspHolMatrix, h1]
    have h2 : (2 * Real.pi * I / 2 : ℂ) = Real.pi * I := by ring
    rw [h2, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num

end Cusp

/-! ### Structures without a lift -/

/-- **Non-example.** If a covering transformation of `X` is not a Möbius transformation, as when
it reverses the orientation of `H³`, then the holonomy of the complete structure has no lift to
`SL(2, ℂ)`: there is no lift over any set that contains the complete structure. -/
theorem not_isHolonomyLift_of_notMem_orientationPreserving
    {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hγ : γ ∈ S.Γ) (h : γ ∉ orientationPreserving)
    (hU : S.developingPair ∈ U) : ¬ S.IsHolonomyLift ρ :=
  fun hρ => h ⟨ρ ⟨S.developingPair, hU⟩ ⟨γ, hγ⟩, hρ.1 _ _⟩

/-- **Non-example.** A complete structure whose group contains the glide reflection
`(z, t) ↦ (conj z + 1, t)` has no lift of the holonomy of the complete structure. -/
theorem not_isHolonomyLift_of_glide_mem (hγ : glide ∈ S.Γ) (hU : S.developingPair ∈ U) :
    ¬ S.IsHolonomyLift ρ :=
  not_isHolonomyLift_of_notMem_orientationPreserving hγ glide_notMem_orientationPreserving hU

/-! ### The model of a rank two cusp -/

section CuspModel

variable (a b : ℂ) (h : LinearIndependent ℝ ![a, b])

/-- The cusp of the model of a rank two cusp, with the translations by `a` and `b` as generators
of its group. -/
def cuspModelPair : Fin 1 → {p : (cuspModel a b h).Γ × (cuspModel a b h).Γ //
    (cuspModel a b h).IsCuspGenerators p.1 p.2} :=
  fun _ => ⟨(cuspModelMeridian a b h, cuspModelLongitude a b h),
    isCuspGenerators_of_translations (fun p => translation_apply a p)
      (fun p => translation_apply b p) h (mem_closure_cuspModelMeridian_cuspModelLongitude a b h)⟩

/-- **Example: the trace map of the model of a rank two cusp.** On the orbit space of `H³` by
the translations by `m a + n b`, the model deformation with parameter `w` has the trace
`exp (w a / 2) + exp (-(w a / 2))`: the first generator, the translation by `a`, has holonomy
`Z ↦ exp (w a) Z + (exp (w a) - 1) / w`, with eigenvalues `exp (w a / 2)` and its inverse. -/
theorem traceMap_cuspModel (w : ℂ) :
    traceMap ⟨cuspLift (exists_forall_apply_eq_of_mem_cuspModel a b h),
        isHolonomyLift_cuspLift (exists_forall_apply_eq_of_mem_cuspModel a b h)⟩
        (cuspModelPair a b h)
        ⟨DevelopingPair.cuspDeformation (exists_forall_apply_eq_of_mem_cuspModel a b h) w, w, rfl⟩
        0 = exp (w * a / 2) + exp (-(w * a / 2)) :=
  traceMap_cuspLift (exists_forall_apply_eq_of_mem_cuspModel a b h) (cuspModelPair a b h)
    (a := fun _ => a) (fun _ p => translation_apply a p) w 0

end CuspModel

/-- **The second generator has another trace.** In the model of the square cusp, with the
translations by `1` and `i` as generators, the trace map at the model deformation with
parameter `2 π i` is `-2`, the trace of the first generator, whereas the lifted holonomy of the
second generator has trace `exp π + exp (-π)`. -/
theorem traceMap_squareCusp :
    traceMap ⟨cuspLift (exists_forall_apply_eq_of_mem_cuspModel 1 I linearIndependent_real_one_I),
        isHolonomyLift_cuspLift
          (exists_forall_apply_eq_of_mem_cuspModel 1 I linearIndependent_real_one_I)⟩
        (cuspModelPair 1 I linearIndependent_real_one_I)
        ⟨DevelopingPair.cuspDeformation
          (exists_forall_apply_eq_of_mem_cuspModel 1 I linearIndependent_real_one_I)
          (2 * Real.pi * I), _, rfl⟩ 0 = -2 ∧
      Matrix.trace (cuspLift
        (exists_forall_apply_eq_of_mem_cuspModel 1 I linearIndependent_real_one_I)
        ⟨DevelopingPair.cuspDeformation
          (exists_forall_apply_eq_of_mem_cuspModel 1 I linearIndependent_real_one_I)
          (2 * Real.pi * I), _, rfl⟩
        (cuspModelLongitude 1 I linearIndependent_real_one_I) : Matrix (Fin 2) (Fin 2) ℂ) =
        (Real.exp Real.pi + Real.exp (-Real.pi) : ℝ) := by
  constructor
  · rw [traceMap_cuspModel, mul_one]
    have h2 : (2 * Real.pi * I / 2 : ℂ) = Real.pi * I := by ring
    rw [h2, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  · rw [cuspLift_apply _ _ _ (fun p => translation_apply I p), trace_cuspHolMatrix]
    have h2 : (2 * Real.pi * I * I / 2 : ℂ) = ((-Real.pi : ℝ) : ℂ) := by
      have hI : I * I = -1 := Complex.I_mul_I
      push_cast
      linear_combination (Real.pi : ℂ) * hI
    rw [h2, ← Complex.ofReal_neg, neg_neg, ← Complex.ofReal_exp, ← Complex.ofReal_exp]
    push_cast
    ring

/-! ### Cusp bases and a manifold of finite volume -/

/-- The cusps of a cusp basis of `S`, a basis of all the `k` cusps of a space whose other part is
compact, with the meridians as first generators. -/
def CuspBasis.pairs (B : S.CuspBasis k) :
    Fin k → {p : S.Γ × S.Γ // S.IsCuspGenerators p.1 p.2} :=
  fun i => ⟨(B.meridian i, B.longitude i), B.isCuspGenerators i⟩

/-- **The trace map of the source.** For a hyperbolic 3-manifold with `k` cusps, whose groups
are generated by the meridians `α i` and the longitudes `β i` of a cusp basis, the trace map
sends a structure to the traces of the lifted holonomies of the meridians. -/
theorem traceMap_pairs (hρ : S.IsHolonomyLift ρ) (B : S.CuspBasis k) (P : U) (i : Fin k) :
    traceMap ⟨ρ, hρ⟩ B.pairs P i =
      Matrix.trace (ρ P (B.meridian i) : Matrix (Fin 2) (Fin 2) ℂ) :=
  rfl

/-- **Example of finite volume.** The orbit space of `H³` by the congruence subgroup of level
`2 + i` of the Picard group, which has six cusps, has a lift of the holonomy of its complete
structure for which the trace map takes the value `(2, 2, 2, 2, 2, 2)` at the complete
structure. -/
theorem exists_traceMap_picardModel :
    ∃ (B : picardModel.CuspBasis 6)
      (ρ : ({picardModel.developingPair} : Set (DevelopingPair picardModel.homeomorph)) →
        picardModel.Γ →* SpecialLinearGroup (Fin 2) ℂ) (hρ : picardModel.IsHolonomyLift ρ),
      traceMap ⟨ρ, hρ⟩ B.pairs ⟨picardModel.developingPair, rfl⟩ = fun _ => 2 := by
  obtain ⟨ρ₀, hρ₀, htr⟩ := Picard.exists_lift_isomGamma
  refine ⟨⟨Picard.isomMeridian, Picard.isomLongitude, Picard.exists_cusp_data⟩,
    fun _ => ρ₀, ⟨?_, fun γ => continuous_const⟩, funext fun i => htr i⟩
  rintro ⟨P, hP⟩ γ
  rw [Set.mem_singleton_iff] at hP
  subst hP
  exact hρ₀ γ

end CompleteStructure

end Hyperbolic

end
