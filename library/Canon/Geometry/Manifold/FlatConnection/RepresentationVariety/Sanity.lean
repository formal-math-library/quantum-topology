import Canon.Geometry.Manifold.FlatConnection.RepresentationVariety
import Mathlib.Analysis.Complex.Circle
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.List
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.UnitaryGroup

open CategoryTheory Opposite
open scoped Manifold

universe u

noncomputable section

namespace FlatConnection

/-- The presentation `⟨a | a², a³⟩` (of the trivial group). -/
def twoRelators : Fin 2 → FreeGroup Unit := ![FreeGroup.of () ^ 2, FreeGroup.of () ^ 3]

/-- For a presentation with no relators (`π` free on the generators) the representation
variety is all of `G^n`. -/
theorem representationVariety_of_isEmpty {α ι G : Type*} [Group G] [IsEmpty ι]
    (r : ι → FreeGroup α) : representationVariety (G := G) r = Set.univ :=
  Set.eq_univ_of_forall fun _ => funext fun j => isEmptyElim j

/-- Every relator is imposed: `a ↦ 3 ∈ ℤ/6` kills `a²` only up to `6`, not `a³`, so it is not a
point of the representation variety of `⟨a | a², a³⟩` in `ℤ/6`. -/
theorem ofAdd_three_not_mem_twoRelators :
    (fun _ => Multiplicative.ofAdd (3 : ZMod 6)) ∉
      representationVariety (G := Multiplicative (ZMod 6)) twoRelators := by
  intro h
  have h1 : FreeGroup.lift (fun _ : Unit => Multiplicative.ofAdd (3 : ZMod 6))
      (FreeGroup.of () ^ 3) = 1 := congrFun h 1
  rw [map_pow, FreeGroup.lift_apply_of] at h1
  exact absurd h1 (by decide)

/-- The relators are evaluated at the tuple: `a ↦ 3 ∈ ℤ/6` is a point of the representation
variety of `⟨a | a²⟩`. -/
theorem ofAdd_three_mem_sq :
    (fun _ => Multiplicative.ofAdd (3 : ZMod 6)) ∈
      representationVariety (G := Multiplicative (ZMod 6)) ![FreeGroup.of () ^ 2] := by
  funext j
  fin_cases j
  change FreeGroup.lift (fun _ : Unit => Multiplicative.ofAdd (3 : ZMod 6))
    (FreeGroup.of () ^ 2) = 1
  rw [map_pow, FreeGroup.lift_apply_of]
  decide

/-- The points of the representation variety are the homomorphisms from the presented group
`⟨α | r⟩`: a tuple satisfies every relator exactly when it is the tuple of images of the
generators under a homomorphism. -/
theorem mem_representationVariety_iff_exists_hom {α ι G : Type*} [Group G]
    (r : ι → FreeGroup α) (ρ : α → G) :
    ρ ∈ representationVariety r ↔
      ∃ φ : PresentedGroup (Set.range r) →* G, ∀ a, φ (PresentedGroup.of a) = ρ a := by
  constructor
  · intro h
    have h' : ∀ w ∈ Set.range r, FreeGroup.lift ρ w = 1 := by
      rintro _ ⟨j, rfl⟩
      exact congrFun h j
    exact ⟨PresentedGroup.toGroup h', fun a ↦ PresentedGroup.toGroup.of h'⟩
  · rintro ⟨φ, hφ⟩
    funext j
    have h1 : FreeGroup.lift ρ = φ.comp (PresentedGroup.mk (Set.range r)) :=
      FreeGroup.ext_hom _ _ fun a ↦ by
        rw [FreeGroup.lift_apply_of, MonoidHom.comp_apply]
        exact (hφ a).symm
    have h2 : PresentedGroup.mk (Set.range r) (r j) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨j, rfl⟩)
    change FreeGroup.lift ρ (r j) = 1
    rw [h1, MonoidHom.comp_apply, h2, map_one]

/-- A relator is evaluated as a word, in the order written. In the permutations of `ℤ/7` take
`a = (x ↦ 2x)` and `b = (x ↦ x + 1)`, so that `a b a⁻¹ = b²`: the pair is a point of the
representation variety of the Baumslag–Solitar presentation `⟨a, b | a b a⁻¹ b⁻²⟩`, and it is
not a point for the relator read backwards, `b⁻² a⁻¹ b a`. -/
theorem mem_baumslagSolitar :
    ![List.formPerm [1, 2, 4] * List.formPerm [3, 6, 5], finRotate 7] ∈
        representationVariety (G := Equiv.Perm (Fin 7))
          (fun _ : Unit ↦ FreeGroup.of (0 : Fin 2) * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ *
            (FreeGroup.of 1)⁻¹ ^ 2) ∧
      ![List.formPerm [1, 2, 4] * List.formPerm [3, 6, 5], finRotate 7] ∉
        representationVariety (G := Equiv.Perm (Fin 7))
          (fun _ : Unit ↦ (FreeGroup.of (1 : Fin 2))⁻¹ ^ 2 * (FreeGroup.of 0)⁻¹ *
            FreeGroup.of 1 * FreeGroup.of 0) := by
  constructor
  · funext j
    change FreeGroup.lift ![_, _] _ = 1
    simp only [map_mul, map_pow, map_inv, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    decide
  · intro h
    have h1 := congrFun h ()
    change FreeGroup.lift ![_, _] _ = 1 at h1
    simp only [map_mul, map_pow, map_inv, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h1
    exact absurd h1 (by decide)

/-- The fundamental group of the torus is `⟨a, b | a b a⁻¹ b⁻¹⟩`: a pair `(A, B)` of elements of a
group `G` is a point of its representation variety exactly when `A` and `B` commute. -/
theorem mem_representationVariety_torus_iff {G : Type*} [Group G] (ρ : Fin 2 → G) :
    ρ ∈ representationVariety
        (fun _ : Unit ↦ FreeGroup.of (0 : Fin 2) * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ *
          (FreeGroup.of 1)⁻¹) ↔
      Commute (ρ 0) (ρ 1) := by
  have h : ρ ∈ representationVariety
      (fun _ : Unit ↦ FreeGroup.of (0 : Fin 2) * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ *
        (FreeGroup.of 1)⁻¹) ↔ ρ 0 * ρ 1 * (ρ 0)⁻¹ * (ρ 1)⁻¹ = 1 := by
    constructor
    · intro h
      have h1 := congrFun h ()
      change FreeGroup.lift ρ _ = 1 at h1
      simpa only [map_mul, map_inv, FreeGroup.lift_apply_of] using h1
    · intro h
      funext j
      change FreeGroup.lift ρ _ = 1
      simpa only [map_mul, map_inv, FreeGroup.lift_apply_of] using h
  rw [h, ← commutatorElement_def, commutatorElement_eq_one_iff_commute]

/-- The torus and the circle group `U(1)`, an abelian Lie group: every pair of unit complex numbers
is a point, so the representation variety is all of `U(1)²`. -/
theorem representationVariety_torus_circle :
    representationVariety (G := Circle)
        (fun _ : Unit ↦ FreeGroup.of (0 : Fin 2) * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ *
          (FreeGroup.of 1)⁻¹) = Set.univ :=
  Set.eq_univ_of_forall fun ρ ↦ (mem_representationVariety_torus_iff ρ).2 (Commute.all _ _)

/-- The elementary upper unipotent matrix of `SL(2, ℝ)`. -/
def upperUnipotent : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- The elementary lower unipotent matrix of `SL(2, ℝ)`. -/
def lowerUnipotent : Matrix.SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩

/-- The torus and the Lie group `SL(2, ℝ)`: the two elementary unipotent matrices do not commute,
so this pair is not a point of the representation variety, while a matrix paired with itself
is. -/
theorem upperUnipotent_lowerUnipotent_not_mem_torus :
    ![upperUnipotent, lowerUnipotent] ∉
        representationVariety (G := Matrix.SpecialLinearGroup (Fin 2) ℝ)
          (fun _ : Unit ↦ FreeGroup.of (0 : Fin 2) * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ *
            (FreeGroup.of 1)⁻¹) ∧
      ![upperUnipotent, upperUnipotent] ∈
        representationVariety (G := Matrix.SpecialLinearGroup (Fin 2) ℝ)
          (fun _ : Unit ↦ FreeGroup.of (0 : Fin 2) * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ *
            (FreeGroup.of 1)⁻¹) := by
  constructor
  · rw [mem_representationVariety_torus_iff]
    intro h
    have h1 : (upperUnipotent * lowerUnipotent).1 0 0 = (lowerUnipotent * upperUnipotent).1 0 0 :=
      congrArg (fun g : Matrix.SpecialLinearGroup (Fin 2) ℝ ↦ g.1 0 0) h.eq
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul] at h1
    change (!![1, 1; 0, 1] * !![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ) 0 0 =
      (!![1, 0; 1, 1] * !![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) 0 0 at h1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h1
  · rw [mem_representationVariety_torus_iff]
    exact Commute.refl _

/-- Sending a representation to the tuple of the images of the generators identifies the set of
representations of the presented group `⟨α | r⟩` in `G` with the representation variety: two
representations with the same tuple are equal, and the tuples so obtained are exactly the points
of the variety. -/
theorem injective_tuple_and_range_eq {α ι G : Type*} [Group G] (r : ι → FreeGroup α) :
    Function.Injective (fun (φ : PresentedGroup (Set.range r) →* G) (a : α) ↦
        φ (PresentedGroup.of a)) ∧
      Set.range (fun (φ : PresentedGroup (Set.range r) →* G) (a : α) ↦
        φ (PresentedGroup.of a)) = representationVariety r := by
  refine ⟨fun φ ψ h ↦ PresentedGroup.ext fun a ↦ congrFun h a, Set.ext fun ρ ↦ ?_⟩
  rw [mem_representationVariety_iff_exists_hom]
  exact ⟨fun ⟨φ, h⟩ ↦ ⟨φ, fun a ↦ congrFun h a⟩, fun ⟨φ, h⟩ ↦ ⟨φ, funext h⟩⟩

/-- The unit quaternion `i` as an element of the Lie group `SU(2)`: the matrix `diag(i, -i)`. -/
def quaternionI : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ⟨!![Complex.I, 0; 0, -Complex.I], by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    refine ⟨?_, by simp [Matrix.det_fin_two]⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose]⟩

/-- The unit quaternion `j` as an element of the Lie group `SU(2)`: the matrix with rows `(0, 1)`
and `(-1, 0)`. -/
def quaternionJ : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ⟨!![0, 1; -1, 0], by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    refine ⟨?_, by simp [Matrix.det_fin_two]⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose]⟩

/-- The Lie group `SU(2)` of the source. The unit quaternions `i` and `j` anticommute, so that
`i j i⁻¹ = j⁻¹`: the pair `(i, j)` is a point of the representation variety in `SU(2)` of the
fundamental group `⟨a, b | a b a⁻¹ b⟩` of the Klein bottle, and it is not a point of the
representation variety of the fundamental group `⟨a, b | a b a⁻¹ b⁻¹⟩` of the torus. -/
theorem quaternionI_quaternionJ_mem_kleinBottle :
    ![quaternionI, quaternionJ] ∈
        representationVariety (G := Matrix.specialUnitaryGroup (Fin 2) ℂ)
          (fun _ : Unit ↦ FreeGroup.of (0 : Fin 2) * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ *
            FreeGroup.of 1) ∧
      ![quaternionI, quaternionJ] ∉
        representationVariety (G := Matrix.specialUnitaryGroup (Fin 2) ℂ)
          (fun _ : Unit ↦ FreeGroup.of (0 : Fin 2) * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ *
            (FreeGroup.of 1)⁻¹) := by
  constructor
  · have h : quaternionJ * quaternionI * quaternionJ = quaternionI := by
      apply Subtype.ext
      change (!![0, 1; -1, 0] * !![Complex.I, 0; 0, -Complex.I] * !![0, 1; -1, 0] :
        Matrix (Fin 2) (Fin 2) ℂ) = !![Complex.I, 0; 0, -Complex.I]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have h2 : quaternionI * quaternionJ = quaternionJ⁻¹ * quaternionI := by
      rw [eq_inv_mul_iff_mul_eq, ← mul_assoc]
      exact h
    funext u
    change FreeGroup.lift ![quaternionI, quaternionJ] _ = 1
    simp only [map_mul, map_inv, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [h2]
    group
  · rw [mem_representationVariety_torus_iff]
    intro h
    have h1 : (quaternionI * quaternionJ).1 0 1 = (quaternionJ * quaternionI).1 0 1 :=
      congrArg (fun g : Matrix.specialUnitaryGroup (Fin 2) ℂ ↦ g.1 0 1) h.eq
    change (!![Complex.I, 0; 0, -Complex.I] * !![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℂ) 0 1 =
      (!![0, 1; -1, 0] * !![Complex.I, 0; 0, -Complex.I] : Matrix (Fin 2) (Fin 2) ℂ) 0 1 at h1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h1
    have h3 : (2 : ℂ) * Complex.I = 0 := by linear_combination h1
    simp at h3

end FlatConnection

namespace AlgebraicGeometry

/-- Degenerate case: on a simply connected space only the trivial representation exists, over
every base `T` (the functor of points is a point). -/
theorem representationVarietyFunctor_subsingleton (S : Type u) [TopologicalSpace S]
    [SimplyConnectedSpace S] (x : S) {B : Scheme.{u}} (G : Over B) [GrpObj G] (T : (Over B)ᵒᵖ) :
    Subsingleton ((representationVarietyFunctor S x G).obj T) := by
  constructor
  intro f g
  exact GrpCat.hom_ext (MonoidHom.ext fun γ => by rw [Subsingleton.elim γ 1, map_one, map_one])

/-- Characterisation: pulling a representation back along `T' → T` composes each `ρ(γ) : T → G`
with `T' → T`. -/
theorem representationVarietyFunctor_map_apply (S : Type u) [TopologicalSpace S] (x : S)
    {B : Scheme.{u}} (G : Over B) [GrpObj G] {T T' : (Over B)ᵒᵖ} (f : T ⟶ T')
    (ρ : (representationVarietyFunctor S x G).obj T) (γ : FundamentalGroup S x) :
    ((representationVarietyFunctor S x G).map f ρ).hom γ = f.unop ≫ ρ.hom γ :=
  rfl

open scoped CategoryTheory.MonObj in
/-- If `π₁(S, x) ≅ ℤ` (as for `S = S¹`), then `R_G(S) ≅ G` as functors of points, through
`ρ ↦ ρ(generator)`, inverse `g ↦ (n ↦ gⁿ)`. -/
theorem representationVarietyFunctor_iso_of_mulEquiv_int (S : Type u) [TopologicalSpace S] (x : S)
    (e : FundamentalGroup S x ≃* Multiplicative ℤ) {B : Scheme.{u}} (G : Over B) [GrpObj G] :
    Nonempty (representationVarietyFunctor S x G ≅ yonedaGrpObj G ⋙ forget GrpCat) :=
  ⟨NatIso.ofComponents (fun T => Equiv.toIso
    { toFun := fun ρ => ρ.hom (e.symm (Multiplicative.ofAdd 1))
      invFun := fun g => GrpCat.ofHom ((zpowersHom _ g).comp e.toMonoidHom)
      left_inv := fun (ρ : GrpCat.of (FundamentalGroup S x) ⟶ (yonedaGrpObj G).obj T) =>
        GrpCat.hom_ext (MonoidHom.ext fun γ => by
          obtain ⟨n, rfl⟩ : ∃ n : ℤ, e.symm (Multiplicative.ofAdd n) = γ :=
            ⟨(e γ).toAdd, by rw [ofAdd_toAdd, MulEquiv.symm_apply_apply]⟩
          change zpowersHom _ (ρ.hom (e.symm (.ofAdd 1))) (e (e.symm (.ofAdd n))) =
            ρ.hom (e.symm (.ofAdd n))
          rw [MulEquiv.apply_symm_apply, zpowersHom_apply, toAdd_ofAdd, ← map_zpow, ← map_zpow,
            ← ofAdd_zsmul, smul_eq_mul, mul_one])
      right_inv := fun g => by
        change (zpowersHom _ g) (e (e.symm _)) = g
        rw [MulEquiv.apply_symm_apply, zpowersHom_apply, toAdd_ofAdd, zpow_one] })
    (fun _ => rfl)⟩

end AlgebraicGeometry

namespace PuncturedTangentBundle

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] (x : PuncturedTangentBundle I M)

omit [IsManifold I 1 M] in
/-- Degenerate case, dimension `0`: a zero-dimensional model has no nonzero tangent vectors, so
`T'S` is empty. -/
theorem isEmpty_of_subsingleton [Subsingleton E] : IsEmpty (PuncturedTangentBundle I M) :=
  ⟨fun v => v.2 (Subsingleton.elim (α := E) _ _)⟩

/-- The punctured fibre at `y` lies over `y`: `proj ∘ fibreInclusion y` is constant at `y`. -/
theorem proj_comp_fibreInclusion (y : M) :
    (proj (I := I)).comp (fibreInclusion y) = ContinuousMap.const _ y :=
  rfl

end PuncturedTangentBundle
