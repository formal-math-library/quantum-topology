/-
Restricted variation of local systems of rank `n`, by matrix coefficients.
-/
import Canon.Lemmas.ComplementaryLemmas.ContinuousVariation.Basic
import Canon.Models.GeneralLinearCorep

/-!
# Restricted variation for the general linear group

## Main results

* `ComplementaryLemmas.isContinuousVariation_generalLinear_iff`: a `GLₙ`-local system has restricted
  variation exactly when its matrix coefficients are continuous maps to finite-dimensional
  subspaces.
* `ComplementaryLemmas.isContinuousVariation_generalLinear_self_iff`: with coefficients in the field,
  exactly when its matrix coefficients are continuous.
-/

universe w x

open CategoryTheory AlgebraicGeometry GeneralLinearCorep
open scoped TensorProduct

noncomputable section

namespace ComplementaryLemmas

variable {K : Type} [Field K] {n : ℕ}

/-- The classes of the coordinates `x_{ij}`, `y_{ij}` generate the coordinate ring of `GLₙ`. -/
lemma adjoin_glRing : Algebra.adjoin K (Set.range fun x : Bool × Fin n × Fin n =>
    (Ideal.Quotient.mkₐ K (Ideal.span (glRel K n)) (MvPolynomial.X x) : glRing K n)) = ⊤ := by
  have h := congrArg (Subalgebra.map (Ideal.Quotient.mkₐ K (Ideal.span (glRel K n))))
    (MvPolynomial.adjoin_range_X (R := K) (σ := Bool × Fin n × Fin n))
  rw [AlgHom.map_adjoin, ← Set.range_comp, Algebra.map_top,
    (AlgHom.range_eq_top _).2 (Ideal.Quotient.mkₐ_surjective K _)] at h
  exact h

section Matrix

variable {π : Type} [Group π] {R : Type} [CommRing R] [Algebra K R]

/-- A homomorphism `π → GLₙ(R)` as a `GLₙ`-local system with coefficients in `R`. -/
abbrev matrixLocalSystem (K : Type) [Field K] [Algebra K R] (r : π →* (Matrix (Fin n) (Fin n) R)ˣ) :
    LoopGroupoid π ⥤ ActionCategory
      ((Module.generalLinearGroupFunctor K (Fin n → K)).obj (CommAlgCat.of K R)) PUnit.{1} :=
  localSystemOfHom ((glMatEquiv K n R).symm.toMonoidHom.comp r)

/-- The matrix of the monodromy of the local system of `r` is `r`. -/
lemma glMatEquiv_matrixLocalSystem (r : π →* (Matrix (Fin n) (Fin n) R)ˣ) {x : LoopGroupoid π}
    (γ : x ⟶ x) : glMatEquiv K n R ((matrixLocalSystem K r).map γ).val = r γ :=
  (glMatEquiv K n R).apply_symm_apply (r γ)

end Matrix

/-- The monodromy of the inverse of a loop. -/
lemma val_map_inv {H : Type} [Group H] {Γ : Type x} [Groupoid.{w} Γ]
    (F : Γ ⥤ ActionCategory H PUnit.{1}) {x : Γ} (γ : x ⟶ x) :
    (show H from (F.map (Groupoid.inv γ)).val) = (show H from (F.map γ).val)⁻¹ := by
  have h : (F.map γ ≫ F.map (Groupoid.inv γ)).val = (𝟙 (F.obj x) : F.obj x ⟶ F.obj x).val := by
    rw [← F.map_comp, Groupoid.comp_inv, F.map_id]
  exact eq_inv_of_mul_eq_one_left h

variable [TopologicalSpace K] [IsTopologicalRing K]

/-- The continuous maps to the line `K` are the continuous functions. -/
lemma mem_finiteContinuousMaps_self {T : Type*} [TopologicalSpace T] {o : T → K} :
    o ∈ finiteContinuousMaps K T K ↔ Continuous o := by
  refine ⟨fun h => ?_, fun h => by simpa using smul_mem_finiteContinuousMaps h (1 : K)⟩
  induction h using Submodule.span_induction with
  | mem o ho => obtain ⟨c, m, rfl⟩ := ho; exact c.continuous.smul continuous_const
  | zero => exact continuous_const
  | add o o' _ _ h h' => exact h.add h'
  | smul a o _ h => exact continuous_const.smul h

variable {Γ : Type x} [Groupoid.{w} Γ] [∀ x : Γ, TopologicalSpace (x ⟶ x)]
  (hΓ : ∀ x : Γ, Continuous fun γ : x ⟶ x => Groupoid.inv γ)

include hΓ

/-- A `GLₙ`-local system with coefficients in `R` has restricted variation exactly when its matrix
coefficients are continuous maps to finite-dimensional subspaces of `R`. -/
theorem isContinuousVariation_generalLinear_iff {R : Type} [CommRing R] [Algebra K R]
    (F : Γ ⥤ ActionCategory
      ((Module.generalLinearGroupFunctor K (Fin n → K)).obj (CommAlgCat.of K R)) PUnit.{1}) :
    IsContinuousVariation F ↔ ∀ (x : Γ) (i j : Fin n), (fun γ : x ⟶ x =>
      (glMatEquiv K n R (F.map γ).val : Matrix (Fin n) (Fin n) R) i j) ∈
        finiteContinuousMaps K (x ⟶ x) R := by
  constructor
  · intro h x i j
    have h1 := linearMap_comp_mem_finiteContinuousMaps
      (((LinearMap.proj i).comp (stdEquiv K n R).toLinearMap).restrictScalars K)
      (h (Fin n → K) (𝟙 _) x ((1 : R) ⊗ₜ Pi.single j 1))
    exact (congrArg (· ∈ finiteContinuousMaps K (x ⟶ x) R)
      (funext fun γ => glMatEquiv_apply K n R (F.map γ).val i j)).mpr h1
  · intro h
    refine isContinuousVariation_of_adjoin_eq_top (glCorep K n) adjoin_glRing ?_
    rintro x _ ⟨⟨b, i, j⟩, rfl⟩
    have he : (fun γ : x ⟶ x => (((glCorep K n).homEquiv.symm (F.map γ).val).hom
          (Ideal.Quotient.mkₐ K (Ideal.span (glRel K n)) (MvPolynomial.X (b, i, j))) : R)) =
        fun γ : x ⟶ x => (glMatEquiv K n R (F.map (if b then Groupoid.inv γ else γ)).val :
          Matrix (Fin n) (Fin n) R) i j := by
      funext γ
      change glEval K n (glMatEquiv K n R (F.map γ).val) (MvPolynomial.X _) = _
      cases b
      · simp [glEval]
      · simp only [glEval, MvPolynomial.aeval_X, if_true]
        exact congrArg (fun u : (Matrix (Fin n) (Fin n) R)ˣ => (u : Matrix (Fin n) (Fin n) R) i j)
          ((congrArg (glMatEquiv K n R) (val_map_inv F γ)).trans (map_inv _ _)).symm
    rw [he]
    cases b
    · exact h x i j
    · exact finiteContinuousMaps_comp (hΓ x) (h x i j)

/-- A `GLₙ`-local system with coefficients in the field `K` has restricted variation exactly when
its matrix coefficients are continuous. -/
theorem isContinuousVariation_generalLinear_self_iff (F : Γ ⥤ ActionCategory
      ((Module.generalLinearGroupFunctor K (Fin n → K)).obj (CommAlgCat.of K K)) PUnit.{1}) :
    IsContinuousVariation F ↔ ∀ (x : Γ) (i j : Fin n), Continuous fun γ : x ⟶ x =>
      (glMatEquiv K n K (F.map γ).val : Matrix (Fin n) (Fin n) K) i j := by
  simp only [isContinuousVariation_generalLinear_iff hΓ, mem_finiteContinuousMaps_self]

end ComplementaryLemmas
