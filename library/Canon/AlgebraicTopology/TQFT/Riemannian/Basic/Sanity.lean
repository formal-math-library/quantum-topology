import Canon.AlgebraicTopology.TQFT.Riemannian.Basic
import Canon.AlgebraicTopology.TQFT.HilbertSpaceCat.Sanity
import Canon.Geometry.Manifold.Bordism.OneDimensional.Oriented
import Canon.Geometry.Manifold.Bordism.SmoothCob.Construction.Sum
import Mathlib.Analysis.Complex.Circle

/-!
# Tests for `SigmaModelFieldTheory`

* Example: a phase for every closed manifold with a map to `X`, multiplicative in disjoint unions,
  gives a theory whose state spaces are lines.  A bordism acts by the quotient of the phases of its
  ends.
* Example: a particle on `X`, in dimension one.  A path from `x` to `y` acts by the quotient of the
  phases of `y` and `x`.
* A closed manifold with a map to the line does not cover the line.
* A connected bordism with a map to the line passes through all numbers between the values at its
  ends.
* The state space of the empty manifold is a line, so the state spaces cannot all be planes.
* A closed bordism with a map to `X` has a number as its partition function, and the number of a
  disjoint union is the product.
-/

namespace ComplementaryLemmas.SigmaModelSanity

universe u

open Set Manifold CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

/-! ### The tensor unit of Hilbert spaces -/

/-- The number `1` of the tensor unit. -/
noncomputable def one : (𝟙_ Hil.{u} : Hil.{u}) :=
  ULift.up 1

theorem eq_smul_one (z : (𝟙_ Hil.{u} : Hil.{u})) : z = (ULift.down z : ℂ) • one :=
  ULift.ext _ _ (mul_one _).symm

/-- The inverse of the left unitor is the tensor product with `1`. -/
theorem leftUnitorEquiv_symm_apply (V : Hil.{u}) (z : V) :
    (Hil.leftUnitorEquiv V).symm z = Hil.tmulL (𝟙_ Hil.{u}) V one z := by
  rw [LinearIsometryEquiv.symm_apply_eq, one, Hil.leftUnitorEquiv_tmulL, one_smul]

/-- The inverse of the right unitor is the tensor product with `1`. -/
theorem rightUnitorEquiv_symm_apply (V : Hil.{u}) (z : V) :
    (Hil.rightUnitorEquiv V).symm z = Hil.tmulL V (𝟙_ Hil.{u}) z one := by
  rw [LinearIsometryEquiv.symm_apply_eq, one, Hil.rightUnitorEquiv_tmulL, one_smul]

/-- A number moves from one factor of a tensor product of two lines to the other. -/
theorem tmulL_unit (z : (𝟙_ Hil.{u} : Hil.{u})) :
    Hil.tmulL (𝟙_ Hil.{u}) (𝟙_ Hil.{u}) one z = Hil.tmulL (𝟙_ Hil.{u}) (𝟙_ Hil.{u}) z one := by
  rw [eq_smul_one z, map_smul, map_smul]
  rfl

theorem tensorHomL_tmulL {X₁ Y₁ X₂ Y₂ : Hil.{u}} (f : X₁ →L[ℂ] Y₁) (g : X₂ →L[ℂ] Y₂)
    (x : X₁) (y : X₂) :
    Hil.tensorHomL f g (Hil.tmulL X₁ X₂ x y) = Hil.tmulL Y₁ Y₂ (f x) (g y) :=
  Hil.tensorHom_tmulL (X₁ := X₁) (Y₁ := Y₁) (X₂ := X₂) (Y₂ := Y₂) f g x y

/-- Multiplication by a phase. -/
noncomputable def turn (c : Circle) : (𝟙_ Hil.{u} : Hil.{u}) →L[ℂ] (𝟙_ Hil.{u} : Hil.{u}) :=
  (c : ℂ) • ContinuousLinearMap.id ℂ _

theorem turn_apply (c : Circle) (z : (𝟙_ Hil.{u} : Hil.{u})) : turn c z = (c : ℂ) • z :=
  rfl

theorem turn_one : turn.{u} 1 = ContinuousLinearMap.id ℂ _ := by
  rw [turn, Circle.coe_one, one_smul]

theorem turn_mul (c d : Circle) : turn.{u} (c * d) = (turn c).comp (turn d) := by
  ext1 z
  rw [ContinuousLinearMap.comp_apply, turn_apply, turn_apply, turn_apply, Circle.coe_mul, mul_smul]

theorem tensorHomL_turn (c d : Circle) (z : (𝟙_ Hil.{u} : Hil.{u})) :
    Hil.tensorHomL (turn c) (turn d) (Hil.tmulL _ _ one z) = Hil.tmulL _ _ one (turn (c * d) z) := by
  rw [tensorHomL_tmulL, turn_apply, turn_apply, turn_apply, map_smul, map_smul, map_smul,
    smul_apply, smul_smul, Circle.coe_mul, mul_comm]

/-- The tensor square of the unit is the unit. -/
noncomputable def double : (𝟙_ Hil.{u} : Hil.{u}) ≃ₗᵢ[ℂ] (𝟙_ Hil.{u} ⊗ 𝟙_ Hil.{u} : Hil.{u}) :=
  (Hil.leftUnitorEquiv _).symm

theorem double_apply (z : (𝟙_ Hil.{u} : Hil.{u})) : double z = Hil.tmulL _ _ one z :=
  leftUnitorEquiv_symm_apply _ z

theorem toCLM_double (z : (𝟙_ Hil.{u} : Hil.{u})) :
    double.toLinearIsometry.toContinuousLinearMap z = Hil.tmulL _ _ one z :=
  double_apply z

theorem associator_double (z : (𝟙_ Hil.{u} : Hil.{u})) :
    Hil.associatorEquiv _ _ _ (Hil.tensorHomL double.toLinearIsometry.toContinuousLinearMap
      (ContinuousLinearMap.id ℂ _) (double z)) =
    Hil.tensorHomL (ContinuousLinearMap.id ℂ _) double.toLinearIsometry.toContinuousLinearMap
      (double z) := by
  rw [double_apply, tensorHomL_tmulL, tensorHomL_tmulL, toCLM_double, toCLM_double,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply]
  exact Hil.associatorEquiv_tmulL _ _ _ one one z

theorem double_unit (z : (𝟙_ Hil.{u} : Hil.{u})) :
    double z = Hil.tensorHomL (ContinuousLinearMap.id ℂ _)
      (LinearIsometryEquiv.refl ℂ
        (𝟙_ Hil.{u} : Hil.{u})).symm.toLinearIsometry.toContinuousLinearMap
      ((Hil.rightUnitorEquiv _).symm z) := by
  rw [double_apply, rightUnitorEquiv_symm_apply, tensorHomL_tmulL, tmulL_unit]
  rfl

/-! ### Theories of phases -/

/-- A phase for every closed manifold with a map to `X`, multiplicative in disjoint unions. -/
structure Phase (n : ℕ) {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (X : Type*) [TopologicalSpace X]
    [ChartedSpace H X] where
  /-- The phase. -/
  phase : MappedManifold.{u} n I X → Circle
  phase_union : ∀ {A B C : MappedManifold.{u} n I X} {i : A.toManifold → C.toManifold}
    {i' : B.toManifold → C.toManifold}, MappedManifold.IsDisjointUnion i i' →
      phase C = phase A * phase B
  phase_empty : ∀ A : MappedManifold.{u} n I X, IsEmpty A.toManifold → phase A = 1

variable {n : ℕ} {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

/-- The theory of a phase: the state spaces are lines, and a bordism acts by the quotient of the
phases of its ends. -/
noncomputable def Phase.theory [IsManifold I ∞ X] (Φ : Phase.{u} n I X) : SigmaModelFieldTheory.{u} n I X where
  space _ := 𝟙_ Hil.{u}
  amplitude {A B} _ := turn (Φ.phase B / Φ.phase A)
  amplitude_congr _ := rfl
  amplitude_cylinder _ := by rw [div_self', turn_one]
  amplitude_glue _ := by rw [← turn_mul, div_mul_div_cancel]
  tensorIso _ := double
  unitIso _ _ := LinearIsometryEquiv.refl ℂ _
  amplitude_tensor h₀ h₁ _ _ _ _ z := by
    rw [double_apply, double_apply, tensorHomL_turn, Φ.phase_union h₀, Φ.phase_union h₁,
      div_mul_div_comm]
  amplitude_empty {A B} hA hB P _ z := by
    rw [Φ.phase_empty A hA, Φ.phase_empty B hB, div_self', turn_one]
    rfl
  tensorIso_comm _ _ z := by
    rw [double_apply, Hil.braidingEquiv_tmulL, tmulL_unit]
  tensorIso_assoc _ _ _ _ _ _ _ z := associator_double z
  tensorIso_unit _ _ z := double_unit z

/-- What a point of a closed manifold contributes to the phase: the phase of its image in `X`, or
the inverse if the point is negative. -/
noncomputable def charge (φ : X → Circle) (A : MappedManifold.{u} 0 I X) (y : A.toManifold) : Circle :=
  open Classical in if positiveOrientation = A.toManifold.orientation.toFun y then φ (A.map y) else
    (φ (A.map y))⁻¹

theorem charge_comp (φ : X → Circle) {A C : MappedManifold.{u} 0 I X}
    {i : A.toManifold → C.toManifold}
    (hi : A.toManifold.orientation.IsPreservedBy C.toManifold.orientation i)
    (hm : C.map ∘ i = A.map) (y : A.toManifold) : charge φ C (i y) = charge φ A y := by
  have hb (M : ClosedOrientedManifold.{u} 0) (y : M) : ∃ b : Module.Basis (Fin 0) ℝ
      (TangentSpace (𝓡 0) y), b.orientation = positiveOrientation :=
    ⟨Module.Basis.empty (EuclideanSpace ℝ (Fin 0)), Module.Basis.orientation_isEmpty _⟩
  obtain ⟨b, hb'⟩ := hb _ y
  obtain ⟨c, hc⟩ := hb _ (i y)
  have h := hi y b c fun i => i.elim0
  rw [hb', hc] at h
  rw [charge, charge, show C.map (i y) = A.map y from congrFun hm y]
  classical exact if_congr h.symm rfl rfl

/-- A particle on `X`, in dimension one: the phase of a closed manifold is the product of the
phases of its points. -/
noncomputable def particle (φ : X → Circle) : Phase.{u} 0 I X where
  phase A := ∏ᶠ y, charge φ A y
  phase_union {A B C i i'} h := by
    have hC : Finite C.toManifold :=
      have := ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0)) C.toManifold
      finite_of_compact_of_discrete
    obtain ⟨⟨hi, hi', ho, ho', hc⟩, hm, hm'⟩ := h
    have hu : range i ∪ range i' = univ := hc.sup_eq_top
    rw [← finprod_mem_univ, ← hu, finprod_mem_union hc.disjoint (toFinite _) (toFinite _),
      finprod_mem_range hi.isEmbedding.injective, finprod_mem_range hi'.isEmbedding.injective]
    simp only [charge_comp φ ho hm, charge_comp φ ho' hm']
  phase_empty A hA := finprod_of_isEmpty _

/-- The positive point, mapped to `x`. -/
noncomputable def point (x : X) : MappedManifold.{0} 0 I X where
  toManifold := ClosedOrientedManifold.signedOrientedPoint true
  map := ⟨fun _ => x, contMDiff_const⟩

theorem particle_point (φ : X → Circle) (x : X) :
    (particle (I := I) φ).phase (point x) = φ x :=
  (finprod_unique (α := EuclideanSpace ℝ (Fin 0)) (charge φ (point x))).trans (if_pos rfl)

/-- Example: on the state space of a particle a path from `x` to `y` acts by the quotient of the
phases of `y` and `x`. -/
theorem particle_amplitude [IsManifold I ∞ X] (φ : X → Circle) {x y : X}
    (P : MappedCobordism (point (I := I) x) (point y)) :
    (particle φ).theory.amplitude P = turn (φ y / φ x) := by
  change turn _ = _
  rw [particle_point, particle_point]

/-! ### Manifolds and bordisms with a map -/

/-- A closed manifold with a map to the line does not cover the line. -/
theorem not_surjective (A : MappedManifold.{0} n 𝓘(ℝ) ℝ) : ¬ Function.Surjective A.map := fun h =>
  not_compactSpace_iff.2 inferInstance
    (isCompact_univ_iff.1 (h.range_eq ▸ isCompact_range A.map.contMDiff.continuous))

/-- A connected bordism with a map to the line passes through all numbers between the values at its
ends. -/
theorem uIcc_subset_range {A B : MappedManifold.{0} 0 𝓘(ℝ) ℝ} (P : MappedCobordism A B)
    (hP : ConnectedSpace P.W) (a : A.toManifold) (b : B.toManifold) :
    uIcc (A.map a) (B.map b) ⊆ range P.map :=
  (isPreconnected_range P.map.contMDiff.continuous).ordConnected.uIcc_subset
    ⟨P.inclIn a, congrFun P.map_comp_inclIn a⟩ ⟨P.inclOut b, congrFun P.map_comp_inclOut b⟩

/-! ### The empty manifold and closed bordisms -/

/-- The empty manifold, with its only map to `X`. -/
noncomputable def void : MappedManifold.{u} n I X where
  toManifold := SmoothCob.EmptyBordism.empty n
  map := ⟨fun y => (SmoothCob.EmptyBordism.isEmpty_empty n).elim y,
    fun y => (SmoothCob.EmptyBordism.isEmpty_empty n).elim y⟩

theorem isEmpty_void : IsEmpty (void.{u} (n := n) (I := I) (X := X)).toManifold :=
  SmoothCob.EmptyBordism.isEmpty_empty n

/-- The empty manifold counts as a closed manifold with a map. -/
theorem exists_isEmpty : ∃ A : MappedManifold.{0} 0 𝓘(ℝ) ℝ, IsEmpty A.toManifold :=
  ⟨void, isEmpty_void⟩

/-- Non-example: the state spaces cannot all be planes, as that of the empty manifold is a line. -/
theorem not_plane : ¬ ∃ Z : SigmaModelFieldTheory.{0} 0 𝓘(ℝ) ℝ,
    ∀ A, Module.finrank ℂ (Z.space A) = 2 := by
  rintro ⟨Z, hZ⟩
  have h := (Z.unitIso void isEmpty_void).toLinearEquiv.finrank_eq
  rw [hZ, Hil.finrank_tensorUnit] at h
  omega

variable [IsManifold I ∞ X] (Z : SigmaModelFieldTheory.{u} n I X)

/-- The number `1` in the state space of the empty manifold. -/
noncomputable def vacuum : Z.space void :=
  (Z.unitIso void isEmpty_void).symm one

/-- The partition function of a closed bordism with a map to `X`. -/
noncomputable def partition (P : MappedCobordism (void.{u} (I := I) (X := X) (n := n)) void) : ℂ :=
  ULift.down (Z.unitIso void isEmpty_void (Z.amplitude P (vacuum Z)))

theorem amplitude_vacuum (P : MappedCobordism (void.{u} (I := I) (X := X) (n := n)) void) :
    Z.amplitude P (vacuum Z) = partition Z P • vacuum Z := by
  rw [vacuum, ← map_smul, partition, ← eq_smul_one, LinearIsometryEquiv.symm_apply_apply]
  rfl

/-- The partition function of the empty bordism is `1`. -/
theorem partition_empty {P : MappedCobordism (void.{u} (I := I) (X := X) (n := n)) void}
    (hP : IsEmpty P.W) : partition Z P = 1 := by
  rw [partition, Z.amplitude_empty isEmpty_void isEmpty_void hP, vacuum,
    LinearIsometryEquiv.apply_symm_apply]
  rfl

omit [IsManifold I ∞ X] in
/-- The empty manifold is the disjoint union of two copies of itself. -/
theorem isDisjointUnion_void : MappedManifold.IsDisjointUnion (A := void.{u} (I := I) (X := X)
    (n := n)) (B := void) (C := void) id id := by
  have := isEmpty_void.{u} (n := n) (I := I) (X := X)
  exact ⟨⟨.id, .id, isEmptyElim, isEmptyElim, disjoint_iff.2 (Subsingleton.elim _ _),
    codisjoint_iff.2 (Subsingleton.elim _ _)⟩, rfl, rfl⟩

/-- The partition function of a disjoint union is the product. -/
theorem partition_union {P Q R : MappedCobordism (void.{u} (I := I) (X := X) (n := n)) void}
    (h : R.IsDisjointUnion P Q id id id id) :
    partition Z R = partition Z P * partition Z Q := by
  have ht (z : Z.space void) : Z.tensorIso isDisjointUnion_void z =
      Hil.tmulL _ _ z (vacuum Z) := by
    rw [Z.tensorIso_unit _ isEmpty_void, rightUnitorEquiv_symm_apply, tensorHomL_tmulL]
    rfl
  have hv : Hil.tmulL _ _ (vacuum Z) (vacuum Z) ≠ 0 := by
    rw [← norm_ne_zero_iff, Hil.norm_tmulL, vacuum, LinearIsometryEquiv.norm_map, mul_self_ne_zero,
      norm_ne_zero_iff]
    exact fun h => one_ne_zero (α := ℂ) (congrArg ULift.down h)
  have key := Z.amplitude_tensor isDisjointUnion_void isDisjointUnion_void h (vacuum Z)
  rw [ht, ht, tensorHomL_tmulL, amplitude_vacuum, amplitude_vacuum, amplitude_vacuum, map_smul,
    map_smul, map_smul, smul_apply, smul_apply, smul_smul] at key
  exact (smul_left_injective ℂ hv key).trans (mul_comm _ _)

end ComplementaryLemmas.SigmaModelSanity
