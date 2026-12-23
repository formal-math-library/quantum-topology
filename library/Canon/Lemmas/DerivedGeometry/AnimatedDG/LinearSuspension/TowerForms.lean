import Canon.Lemmas.DerivedGeometry.AnimatedDG.CellAlgebra
import Canon.Lemmas.DerivedGeometry.AnimatedDG.FormsContraction
import Canon.Lemmas.DerivedGeometry.AnimatedDG.LinearSuspension.FormsRanges
import Canon.Lemmas.DerivedGeometry.AnimatedDG.LinearSuspension.MooreEquivalence
import Canon.Lemmas.DerivedGeometry.EtaleLift.PolynomialFibre

/-!
# Forms with coefficients in the stages of the algebra of a diagram

The cycles of degree zero of the forms with coefficients in the ground ring are the scalars, so a
map of simplicial algebras from the scalars into them is bijective in every dimension. The stages
of the tower of cells of a diagram have nothing in negative degrees, and every form with
coefficients in the algebra of the diagram has its coefficients in a stage.

* `DerivedGeometry.isMooreEquivalence_groundAlgebra`: the base of the induction over the stages.
* `DerivedGeometry.eq_zero_of_neg_diagramTower`: stages have nothing in negative degrees.
* `DerivedGeometry.exists_mapForms_embHom`: every form comes from a stage.
-/

universe u

open CategoryTheory Simplicial Opposite DirectSum CommDGAlgCat
open DerivedGeometry.CellCoordinates DerivedGeometry.EulerContraction
open scoped TensorProduct

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A closed form of degree zero on a simplex is a constant. -/
theorem PolynomialForm.exists_algebraMap_of_mem_deg_zero [Algebra ℚ k] {m : ℕ}
    {w : PolynomialForm k m} (hw : w ∈ PolynomialForm.deg k m 0) (hdw : PolynomialForm.d w = 0) :
    ∃ c : k, w = algebraMap k (PolynomialForm k m) c := by
  refine exists_algebraMap_of_weightZero 0 ((mem_weightSpace _ _).2 ?_)
  have hc : contraction (k := k) (0 : Fin (m + 1)) w = 0 := by
    have h₀ : w ∈ deg k m (-((0 : ℕ) : ℤ)) := hw
    rw [deg_neg, form, Submodule.restrictScalars_mem, ExteriorAlgebra.exteriorPower, pow_zero,
      Submodule.mem_one] at h₀
    obtain ⟨p, rfl⟩ := h₀
    exact contraction_algebraMap 0 p
  rw [Nat.cast_zero, zero_smul]
  show d (contraction (k := k) (0 : Fin (m + 1)) w) + contraction (0 : Fin (m + 1)) (d w) = 0
  rw [hc, hdw, map_zero, map_zero, add_zero]

/-- The form with coefficient one of an element of the forms with scalar coefficients. -/
def scalarForm (d : SimplexCategoryᵒᵖ) : (Level (groundAlgebra k) d).obj.carrier →ₗ[k]
    ((polynomialForms k).obj d).obj.carrier :=
  (TensorProduct.lid k _).toLinearMap ∘ₗ
    (GradedTensorProduct.of k (groundAlgebra k).obj.deg
      ((polynomialForms k).obj d).obj.deg).symm.toLinearMap

theorem scalarForm_tm (d : SimplexCategoryᵒᵖ) (a : k)
    (w : ((polynomialForms k).obj d).obj.carrier) :
    scalarForm d (tm (A := groundAlgebra k) a w) = a • w :=
  rfl

theorem tm_one_scalarForm (d : SimplexCategoryᵒᵖ) (x : (Level (groundAlgebra k) d).obj.carrier) :
    (tm (1 : (groundAlgebra k).obj.carrier) (scalarForm d x) :
      TensorCarrier (groundAlgebra k) ((polynomialForms k).obj d)) = x := by
  induction x using level_induction with
  | h0 => exact (congrArg _ (map_zero (scalarForm d))).trans (tm_zero _)
  | hadd x y hx hy =>
    exact ((congrArg _ (map_add (scalarForm d) x y)).trans (tm_add _ _ _)).trans
      (congrArg₂ (· + ·) hx hy)
  | h p q a w _ _ => rw [scalarForm_tm, tm_smul, ← smul_tm, smul_eq_mul, mul_one]

/-- The cycles of degree zero of the forms with scalar coefficients are the scalars. -/
theorem bijective_algebraMap_zeroCycles_groundAlgebra [Algebra ℚ k] (d : SimplexCategoryᵒᵖ) :
    Function.Bijective (algebraMap k (zeroCycles (Level (groundAlgebra k) d))) := by
  have hL : ∀ c : k, scalarForm d (algebraMap k (Level (groundAlgebra k) d).obj.carrier c) =
      algebraMap k (PolynomialForm k d.unop.len) c := fun c => by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, Algebra.algebraMap_eq_smul_one]
    exact congrArg (c • ·) ((scalarForm_tm d 1 1).trans (one_smul k _))
  refine ⟨fun c c' h => ?_, fun z => ?_⟩
  · have h' := congrArg (scalarForm d) (congrArg Subtype.val h)
    erw [hL, hL] at h'
    rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin d.unop.len) k),
      IsScalarTower.algebraMap_apply k (MvPolynomial (Fin d.unop.len) k) (PolynomialForm k _)] at h'
    exact MvPolynomial.C_injective _ _ (ExteriorAlgebra.algebraMap_leftInverse _ |>.injective h')
  · obtain ⟨x, hx, hdx⟩ := z
    have hw : scalarForm d x ∈ PolynomialForm.deg k d.unop.len 0 := by
      change x ∈ tensorDeg _ _ 0 at hx
      clear hdx
      induction hx using Submodule.span_induction with
      | zero => rw [map_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
      | mem x hx =>
        obtain ⟨i, j, a, b, hij, ha, hb, rfl⟩ := hx
        rw [scalarForm_tm]
        by_cases hi : i = 0
        · subst hi
          obtain rfl : j = 0 := by omega
          exact Submodule.smul_mem _ _ hb
        · rw [eq_zero_of_mem_groundDeg k hi ha, zero_smul]
          exact zero_mem _
    have hdw : PolynomialForm.d (scalarForm d x) = 0 := by
      have h := (tensorRight (groundAlgebra k) ((polynomialForms k).obj d)).hom.map_d (scalarForm d x)
      change (tm (1 : (groundAlgebra k).obj.carrier) (PolynomialForm.d (scalarForm d x)) :
          TensorCarrier (groundAlgebra k) ((polynomialForms k).obj d)) =
        (Level (groundAlgebra k) d).obj.d (tm (1 : (groundAlgebra k).obj.carrier) (scalarForm d x))
        at h
      rw [tm_one_scalarForm, hdx] at h
      have h' := congrArg (scalarForm d) h
      exact (one_smul k _).symm.trans (h'.trans (map_zero _))
    obtain ⟨c, hc⟩ := PolynomialForm.exists_algebraMap_of_mem_deg_zero hw hdw
    refine ⟨c, Subtype.ext ?_⟩
    refine (tm_one_scalarForm d _).symm.trans ?_
    erw [hL, ← hc]
    exact tm_one_scalarForm d x

/-- A map from simplicial scalars to the cycles of the forms with scalar coefficients is a Moore
equivalence. -/
theorem isMooreEquivalence_groundAlgebra [Algebra ℚ k] {A : SimplicialObject (CommAlgCat.{u} k)}
    (hA : ∀ d, Function.Bijective (algebraMap k (A.obj d)))
    (φ : A ⟶ cycleAlgebra (groundAlgebra k)) :
    IsMooreEquivalence (Functor.whiskerRight φ (additiveGroupFunctor k)) := by
  refine IsMooreEquivalence.of_bijective fun d => ?_
  have h : (φ.app d).hom ∘ algebraMap k (A.obj d) =
      algebraMap k (zeroCycles (Level (groundAlgebra k) d)) := funext (φ.app d).hom.commutes
  exact (Function.Bijective.of_comp_iff _ (hA d)).1
    (h ▸ bijective_algebraMap_zeroCycles_groundAlgebra d)

variable [Algebra ℚ k] {K : SSet.{u}} (p : K ⟶ nerve (PolynomialAlgebraCat k))

/-- The stages have nothing in negative degrees. -/
theorem eq_zero_of_neg_diagramTower (N : ℕ) :
    ∀ m : ℤ, m < 0 → ∀ a ∈ ((diagramTower p).stage N).R.obj.deg m, a = 0 := by
  induction N with
  | zero => exact groundAlgebra_deg_eq_zero
  | succ N ih => exact CellExtension.eq_zero_of_neg ((diagramTower p).cells N) ih

/-- Every element of the algebra of a diagram comes from every late enough stage. -/
theorem exists_emb_eq (a : (cellAlgebra p).obj.carrier) :
    ∃ N, ∀ N', N ≤ N' → ∃ b, (CellTower.embHom (diagramTower p) N').hom.toAlgHom b = a := by
  induction a using DirectSum.Decomposition.inductionOn (cellAlgebra p).obj.deg with
  | zero => exact ⟨0, fun _ _ => ⟨0, map_zero _⟩⟩
  | add a a' ha ha' =>
    obtain ⟨N, hN⟩ := ha
    obtain ⟨M, hM⟩ := ha'
    refine ⟨max N M, fun N' h => ?_⟩
    obtain ⟨b, hb⟩ := hN N' (le_of_max_le_left h)
    obtain ⟨b', hb'⟩ := hM N' (le_of_max_le_right h)
    exact ⟨b + b', (map_add _ b b').trans (congrArg₂ (· + ·) hb hb')⟩
  | @homogeneous i a =>
    rcases Int.eq_nat_or_neg i with ⟨m, rfl | rfl⟩
    · refine ⟨m + 1, fun N' h => ?_⟩
      exact CellTower.range_emb_mono (diagramTower p) h
        ⟨_, CellTower.emb_retract (diagramTower p) groundAlgebra_deg_eq_zero a.2⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · refine ⟨1, fun N' h => ?_⟩
        exact CellTower.range_emb_mono (diagramTower p) h
          ⟨_, CellTower.emb_retract (diagramTower p) (m := 0) groundAlgebra_deg_eq_zero
            a.2⟩
      · refine ⟨0, fun N' _ => ⟨0, ?_⟩⟩
        rw [map_zero]
        exact (CellExtension.eq_zero_of_neg (CellTower.extension (diagramTower p))
          groundAlgebra_deg_eq_zero _ (by omega) a.1 a.2).symm

/-- Every form with coefficients in the algebra of a diagram comes from every late enough
stage. -/
theorem exists_mapForms_embHom {d : SimplexCategoryᵒᵖ}
    (x : (Level (cellAlgebra p) d).obj.carrier) :
    ∃ N, ∀ N', N ≤ N' → ∃ y, mapForms (CellTower.embHom (diagramTower p) N') d y = x :=
  exists_mapForms_eq_of_exhausted (CellTower.embHom (diagramTower p)) (exists_emb_eq p) x

end DerivedGeometry

end
