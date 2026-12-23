import Canon.AlgebraicGeometry.Group.Algebraic.Structure
import Canon.Lemmas.ClassicalLanglands.BunG.Automorphism.GlobalPoints
import Canon.Lemmas.SatakeTheory.DerivedFoundations.AffineGroupPoints

/-!
# The centre of the special linear group

The sections of the centre of the group scheme `SL_n` over a scheme `Y` are the scalar matrices of
determinant one over the ring of functions on `Y`. When that ring is a domain in which `2` is not
zero, the centre of `SL₂` has exactly two sections over `Y`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra ClassicalLanglands Opposite
open scoped MonObj

namespace ComplementaryLemmas.SpecialLinearCenter

variable (k : Type u) [CommRing k] (n : ℕ)

/-- The group scheme `SL_n` over `k`. -/
abbrev group : Over (Spec (CommRingCat.of k)) :=
  (Spec (CommRingCat.of (SpecialLinearFunctions k n))).asOver (Spec (CommRingCat.of k))

variable {k n} {Y Y' : Over (Spec (CommRingCat.of k))}

variable (Y n) in
/-- The sections of `SL_n` over a scheme are the matrices of determinant one over its ring of
functions. -/
def matrix : (Y ⟶ group k n) ≃* Matrix.SpecialLinearGroup (Fin n) (globalFunctions Y) :=
  toUnits.trans ((Units.mapEquiv (globalPointsEquiv Y).symm).trans
    (MulEquiv.ofBijective SatakeTheory.DerivedFoundations.matrixOfPoint
      SatakeTheory.DerivedFoundations.bijective_matrixOfPoint))

/-- The entries of the matrix of a section. -/
theorem matrix_apply (g : WithConv (SpecialLinearFunctions k n →ₐ[k] globalFunctions Y))
    (i j : Fin n) : matrix n Y (globalPointsEquiv Y g) i j =
      g.ofConv (SpecialLinearFunctions.entry k n i j) :=
  congrArg (fun h : WithConv (SpecialLinearFunctions k n →ₐ[k] globalFunctions Y) =>
    h.ofConv (SpecialLinearFunctions.entry k n i j)) ((globalPointsEquiv Y).symm_apply_apply g)

/-- The matrix of a pullback is the pullback of the matrix. -/
theorem matrix_comp (f : Y' ⟶ Y) (g : Y ⟶ group k n) :
    matrix n Y' (f ≫ g) =
      Matrix.SpecialLinearGroup.map (globalMap f).toRingHom (matrix n Y g) := by
  obtain ⟨g, rfl⟩ := (globalPointsEquiv Y).surjective g
  ext i j
  rw [comp_globalPointsEquiv, matrix_apply]
  exact congrArg (globalMap f) (matrix_apply g i j).symm

/-- The sections of the centre are those whose matrix is central. -/
theorem mem_center_iff (g : Y ⟶ group k n) :
    g ∈ (GroupScheme.center (group k n)).obj (op Y) ↔
      matrix n Y g ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin n) (globalFunctions Y)) := by
  refine ⟨fun h => Subgroup.mem_center_iff.2 fun B => ?_, fun h Y' f b => ?_⟩
  · obtain ⟨b, rfl⟩ := (matrix n Y).surjective B
    have := (h (𝟙 Y) b).eq
    rw [Category.id_comp, Category.comp_id] at this
    rw [← map_mul, ← map_mul, this]
  · obtain ⟨r, hr, h⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 h
    have hf : matrix n Y' (f ≫ g) ∈ Subgroup.center _ := by
      refine Matrix.SpecialLinearGroup.mem_center_iff.2 ⟨globalMap f r, ?_, ?_⟩
      · rw [← map_pow, hr, map_one]
      · rw [matrix_comp]
        ext i j
        have := congrArg (globalMap f) (congrFun (congrFun h i) j)
        simp only [Matrix.scalar_apply, Matrix.diagonal_apply] at this ⊢
        refine Eq.trans ?_ this
        split_ifs
        · rfl
        · exact (map_zero (globalMap f)).symm
    refine (matrix n Y').injective ?_
    rw [map_mul, map_mul]
    exact (Subgroup.mem_center_iff.1 hf _).symm

variable (Y) in
/-- The section `-1` of `SL₂`. -/
def negOne : Y ⟶ group k 2 :=
  (matrix 2 Y).symm (-1)

/-- Pullbacks of the section `-1` are the section `-1`. -/
theorem comp_negOne (f : Y' ⟶ Y) : f ≫ negOne Y = negOne Y' := by
  refine (matrix 2 Y').injective ?_
  rw [matrix_comp, negOne, negOne, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  ext i j
  simp [Matrix.one_apply, apply_ite (globalMap f)]

/-- The section `-1` is not the unit section when `2` is not zero on `Y`. -/
theorem negOne_ne_one (h : (2 : globalFunctions Y) ≠ 0) : negOne Y ≠ 1 := by
  intro h'
  have := (matrix 2 Y).apply_symm_apply (-1)
  rw [← negOne, h', map_one] at this
  have : (1 : globalFunctions Y) = -1 := by
    simpa using congrFun (congrFun (congrArg Subtype.val this) 0) 0
  exact h (one_add_one_eq_two.symm.trans (eq_neg_iff_add_eq_zero.1 this))

/-- When the functions on `Y` are a domain, the sections of the centre of `SL₂` over `Y` are `1` and
`-1`. -/
theorem center_obj [IsDomain (globalFunctions Y)] :
    (GroupScheme.center (group k 2)).obj (op Y) = ({1, negOne Y} : Set (Y ⟶ group k 2)) := by
  refine Set.ext fun g => (mem_center_iff g).trans ?_
  rw [Matrix.SpecialLinearGroup.mem_center_iff, Set.mem_insert_iff, Set.mem_singleton_iff, negOne,
    (matrix 2 Y).eq_symm_apply, ← (matrix 2 Y).map_eq_one_iff]
  refine ⟨fun ⟨r, hr, h⟩ => ?_, fun h => ?_⟩
  · rw [Fintype.card_fin, pow_two, mul_self_eq_one_iff] at hr
    refine hr.imp (fun hr => Subtype.ext ?_) fun hr => Subtype.ext ?_
    · rw [← h, hr, map_one, Matrix.SpecialLinearGroup.coe_one]
    · rw [← h, hr, map_neg, map_one, Matrix.SpecialLinearGroup.coe_neg,
        Matrix.SpecialLinearGroup.coe_one]
  · rcases h with h | h
    · exact ⟨1, one_pow _, by rw [h, map_one, Matrix.SpecialLinearGroup.coe_one]⟩
    · exact ⟨-1, by simp, by rw [h, map_neg, map_one, Matrix.SpecialLinearGroup.coe_neg,
        Matrix.SpecialLinearGroup.coe_one]⟩

/-- Over an integral scheme over a field in which `2` is not zero the centre of `SL₂` has exactly
two sections. -/
theorem ncard_center {K : Type u} [Field K] (h : (2 : K) ≠ 0) (Z : Over (Spec (CommRingCat.of K)))
    [IsIntegral Z.left] :
    ((GroupScheme.center (group K 2)).obj (op Z) : Set (Z ⟶ group K 2)).ncard = 2 := by
  have : IsDomain (globalFunctions Z) := inferInstanceAs (IsDomain Γ(Z.left, ⊤))
  rw [center_obj, Set.ncard_pair]
  refine (negOne_ne_one fun h' => h ?_).symm
  rw [← map_ofNat (algebraMap K (globalFunctions Z)) 2] at h'
  exact (map_eq_zero _).1 h'

end ComplementaryLemmas.SpecialLinearCenter
