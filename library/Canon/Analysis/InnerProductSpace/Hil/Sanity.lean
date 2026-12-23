import Canon.Analysis.InnerProductSpace.Hil
import Canon.Lemmas.Analysis.EllTwoSequences
import Canon.Lemmas.VonNeumann.Diagonal
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Real.Cardinality
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

/-!
# Tests for the category `Hil` of Hilbert spaces

* Objects: every Hilbert space is an object, of any dimension and separable or not; the
  sequence space `ℓ²(ℕ)` is a separable object of infinite dimension; whatever is isometric to an
  object is complete, so the finitely supported sequences are not an object.
* Morphisms: a linear map between two objects is a morphism exactly when it is bounded; an
  unbounded linear functional on `ℓ²(ℕ)` is not one. Composition and identities are those of
  maps.
* Adjoints: every morphism `f` has exactly one adjoint, with `⟪f x, y⟫ = ⟪x, f* y⟫`; taking
  adjoints reverses composition, fixes identities and is an involution.
* Isomorphisms are the bijective morphisms, and need not be isometric; the zero objects are the
  zero spaces; the coordinate projections of `ℓ²(ℕ)` are self-adjoint idempotents that are not
  isomorphisms.
-/

namespace Hil

universe u

open CategoryTheory
open scoped InnerProductSpace

/-! ### Objects -/

/-- Every complex Hilbert space is, up to an isometric isomorphism, an object of `Hil`. -/
theorem exists_linearIsometryEquiv (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : ∃ X : Hil.{u}, Nonempty (X ≃ₗᵢ[ℂ] H) :=
  ⟨⟨H⟩, ⟨LinearIsometryEquiv.refl ℂ H⟩⟩

/-- An inner product space that is isometrically isomorphic to an object of `Hil` is complete. -/
theorem completeSpace_of_linearIsometryEquiv {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (X : Hil.{u}) (e : X ≃ₗᵢ[ℂ] E) : CompleteSpace E :=
  e.symm.toIsometryEquiv.completeSpace

/-- The finitely supported sequences, with the inner product of `ℓ²(ℕ)`, are not an object of
`Hil`, even up to an isometric isomorphism: they are not complete. -/
theorem not_exists_linearIsometryEquiv_finSupp :
    ¬ ∃ X : Hil.{0}, Nonempty (X ≃ₗᵢ[ℂ] EllTwo.finSupp) := by
  rintro ⟨X, ⟨e⟩⟩
  exact EllTwo.not_completeSpace_finSupp (completeSpace_of_linearIsometryEquiv X e)

/-- The sequence space `ℓ²(ℕ)`, an object of `Hil`. -/
noncomputable abbrev ellTwo : Hil.{0} := ⟨lp (fun _ : ℕ => ℂ) 2⟩

/-- The object `ℓ²(ℕ)` is separable. -/
theorem separableSpace_ellTwo : TopologicalSpace.SeparableSpace ellTwo :=
  OperatorSeparability.separableSpace_lp ℕ

/-- The object `ℓ²(ℕ)` is not finite-dimensional. -/
theorem not_finiteDimensional_ellTwo : ¬ FiniteDimensional ℂ ellTwo :=
  EllTwo.not_finiteDimensional

/-- The space `ℂⁿ`, an object of `Hil`. -/
noncomputable def euclid (n : ℕ) : Hil.{0} := ⟨EuclideanSpace ℂ (Fin n)⟩

/-- The object `ℂⁿ` has dimension `n`. -/
theorem finrank_euclid (n : ℕ) : Module.finrank ℂ (euclid n) = n := by
  change Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = n
  rw [finrank_euclideanSpace, Fintype.card_fin]

/-- Objects of `Hil` need not be separable: `ℓ²(ℝ)` is one. -/
theorem exists_not_separableSpace : ∃ X : Hil.{0}, ¬ TopologicalSpace.SeparableSpace X :=
  ⟨⟨lp (fun _ : ℝ => ℂ) 2⟩, OperatorSeparability.not_separableSpace_lp ℝ⟩

/-! ### Morphisms -/

/-- Two morphisms with the same values are equal. -/
theorem hom_ext_apply {X Y : Hil.{u}} {f g : X ⟶ Y} (h : ∀ x, f x = g x) : f = g :=
  ContinuousLinearMap.ext h

/-- The composite of two morphisms is the composite of the maps. -/
theorem comp_apply_eq {X Y Z : Hil.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g) x = g (f x) :=
  rfl

/-- The identity morphism is the identity map. -/
theorem id_apply_eq (X : Hil.{u}) (x : X) : (𝟙 X : X ⟶ X) x = x :=
  rfl

/-- A linear map between two objects of `Hil` is (the map of) a morphism exactly when it is
bounded. -/
theorem exists_hom_iff_bounded {X Y : Hil.{u}} (φ : X →ₗ[ℂ] Y) :
    (∃ f : X ⟶ Y, ∀ x, f x = φ x) ↔ ∃ C : ℝ, ∀ x, ‖φ x‖ ≤ C * ‖x‖ := by
  constructor
  · rintro ⟨f, hf⟩
    let g : X →L[ℂ] Y := f
    refine ⟨‖g‖, fun x => ?_⟩
    rw [← hf x]
    exact g.le_opNorm x
  · rintro ⟨C, hC⟩
    exact ⟨φ.mkContinuous C hC, fun x => rfl⟩

/-- A morphism is additive and homogeneous. -/
theorem map_add_smul {X Y : Hil.{u}} (f : X ⟶ Y) (c : ℂ) (x y : X) :
    f (c • x + y) = c • f x + f y := by
  let g : X →L[ℂ] Y := f
  exact (map_add g (c • x) y).trans (congrArg (· + g y) (map_smul g c x))

/-- Some linear functional on `ℓ²(ℕ)` is not a morphism of `Hil`: it is not bounded. -/
theorem exists_linearMap_not_hom :
    ∃ φ : ellTwo →ₗ[ℂ] (⟨ℂ⟩ : Hil.{0}), ¬ ∃ f : ellTwo ⟶ (⟨ℂ⟩ : Hil.{0}), ∀ x, f x = φ x := by
  obtain ⟨φ, hφ⟩ := EllTwo.exists_linearMap_not_bounded
  exact ⟨φ, fun h => hφ ((exists_hom_iff_bounded (X := ellTwo) (Y := ⟨ℂ⟩) φ).mp h)⟩

/-- Between any two objects there is a morphism, the zero map. -/
theorem exists_hom_apply_eq_zero (X Y : Hil.{u}) : ∃ f : X ⟶ Y, ∀ x, f x = 0 :=
  ⟨(0 : X →L[ℂ] Y), fun _ => rfl⟩

/-! ### Adjoints -/

/-- The adjoint of a morphism of `Hil`, again a morphism. -/
noncomputable def adjoint {X Y : Hil.{u}} (f : X ⟶ Y) : Y ⟶ X :=
  ContinuousLinearMap.adjoint (f : X →L[ℂ] Y)

/-- The adjoint moves a morphism across the inner product. -/
theorem inner_adjoint {X Y : Hil.{u}} (f : X ⟶ Y) (x : X) (y : Y) :
    ⟪f x, y⟫_ℂ = ⟪x, adjoint f y⟫_ℂ :=
  (ContinuousLinearMap.adjoint_inner_right (f : X →L[ℂ] Y) x y).symm

/-- Every morphism of `Hil` has exactly one adjoint. -/
theorem existsUnique_adjoint {X Y : Hil.{u}} (f : X ⟶ Y) :
    ∃! g : Y ⟶ X, ∀ (x : X) (y : Y), ⟪f x, y⟫_ℂ = ⟪x, g y⟫_ℂ := by
  refine ⟨adjoint f, inner_adjoint f, fun g hg => ?_⟩
  refine hom_ext_apply fun y => ?_
  refine ext_inner_left ℂ fun x => ?_
  rw [← hg x y, inner_adjoint f x y]

/-- The adjoint of an identity is the identity. -/
theorem adjoint_id (X : Hil.{u}) : adjoint (𝟙 X) = 𝟙 X :=
  ContinuousLinearMap.adjoint_id

/-- Taking adjoints reverses composition. -/
theorem adjoint_comp {X Y Z : Hil.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    adjoint (f ≫ g) = adjoint g ≫ adjoint f :=
  ContinuousLinearMap.adjoint_comp (g : Y →L[ℂ] Z) (f : X →L[ℂ] Y)

/-- Taking adjoints is an involution. -/
theorem adjoint_adjoint {X Y : Hil.{u}} (f : X ⟶ Y) : adjoint (adjoint f) = f :=
  ContinuousLinearMap.adjoint_adjoint (f : X →L[ℂ] Y)

/-! ### Isomorphisms and zero objects -/

/-- A morphism of `Hil` is an isomorphism exactly when it is bijective: the inverse of a bounded
bijection is bounded. -/
theorem isIso_iff_bijective {X Y : Hil.{u}} (f : X ⟶ Y) : IsIso f ↔ Function.Bijective f := by
  constructor
  · intro h
    refine Function.bijective_iff_has_inverse.mpr ⟨inv f, fun x => ?_, fun y => ?_⟩
    · exact DFunLike.congr_fun (IsIso.hom_inv_id f) x
    · exact DFunLike.congr_fun (IsIso.inv_hom_id f) y
  · intro h
    let g : X →L[ℂ] Y := f
    let e : X ≃L[ℂ] Y := ContinuousLinearEquiv.ofBijective g
      (LinearMap.ker_eq_bot.mpr h.1) (LinearMap.range_eq_top.mpr h.2)
    refine ⟨⟨(e.symm : Y →L[ℂ] X), hom_ext_apply fun x => ?_, hom_ext_apply fun y => ?_⟩⟩
    · exact e.symm_apply_apply x
    · exact e.apply_symm_apply y

/-- An isomorphism of `Hil` need not preserve the norm: multiplication by `2` on `ℂ`. -/
theorem exists_isIso_not_isometry :
    ∃ (X : Hil.{0}) (f : X ⟶ X), IsIso f ∧ ¬ ∀ x, ‖f x‖ = ‖x‖ := by
  refine ⟨⟨ℂ⟩, (2 : ℂ) • ContinuousLinearMap.id ℂ ℂ, ?_, fun h => ?_⟩
  · refine (isIso_iff_bijective (X := ⟨ℂ⟩) (Y := ⟨ℂ⟩) _).mpr ⟨fun x y hxy => ?_, fun y => ?_⟩
    · have h2 : (2 : ℂ) * x = 2 * y := hxy
      exact mul_left_cancel₀ two_ne_zero h2
    · refine ⟨y / 2, ?_⟩
      change (2 : ℂ) * (y / 2) = y
      ring
  · have h1 : ‖(2 : ℂ) * 1‖ = ‖(1 : ℂ)‖ := h 1
    rw [mul_one, norm_one] at h1
    norm_num at h1

/-- The zero objects of `Hil` are the zero spaces. -/
theorem isZero_iff_subsingleton (X : Hil.{u}) : Limits.IsZero X ↔ Subsingleton X := by
  constructor
  · intro h
    refine ⟨fun x y => ?_⟩
    have h0 : 𝟙 X = (0 : X →L[ℂ] X) := h.eq_of_src _ _
    have hx : x = 0 := DFunLike.congr_fun h0 x
    have hy : y = 0 := DFunLike.congr_fun h0 y
    rw [hx, hy]
  · intro h
    refine ⟨fun Y => ⟨⟨⟨(0 : X →L[ℂ] Y)⟩, fun f => hom_ext_apply fun x => ?_⟩⟩,
      fun Y => ⟨⟨⟨(0 : Y →L[ℂ] X)⟩, fun f => hom_ext_apply fun y => ?_⟩⟩⟩
    · let g : X →L[ℂ] Y := f
      rw [Subsingleton.elim x 0]
      exact (map_zero g).trans (map_zero (0 : X →L[ℂ] Y)).symm
    · exact Subsingleton.elim _ _

/-! ### Morphisms of `ℓ²(ℕ)` -/

/-- The projection of `ℓ²(ℕ)` onto its `k`-th coordinate line, a morphism of `Hil`. -/
noncomputable def coordHom (k : ℕ) : ellTwo ⟶ ellTwo := DiagonalOperators.coordProj ℕ k

/-- The coordinate projection keeps the `k`-th coordinate of a sequence. -/
theorem coordHom_apply (k : ℕ) (x : ellTwo) :
    coordHom k x = (x : lp (fun _ : ℕ => ℂ) 2) k • EllTwo.unitVec k :=
  DiagonalOperators.coordProj_apply k x

/-- The coordinate projections are idempotent. -/
theorem coordHom_comp_self (k : ℕ) : coordHom k ≫ coordHom k = coordHom k := by
  have h := DiagonalOperators.coordProj_mul_coordProj k k
  rw [if_pos rfl] at h
  exact h

/-- The coordinate projections are their own adjoints. -/
theorem adjoint_coordHom (k : ℕ) : adjoint (coordHom k) = coordHom k := by
  have h := DiagonalOperators.star_coordProj (ι := ℕ) k
  rw [ContinuousLinearMap.star_eq_adjoint] at h
  exact h

/-- The coordinate projections are not isomorphisms: each one kills a coordinate vector. -/
theorem not_isIso_coordHom (k : ℕ) : ¬ IsIso (coordHom k) := by
  intro h
  have hinj := ((isIso_iff_bijective (coordHom k)).mp h).1
  have h0 : coordHom k (EllTwo.unitVec (k + 1)) = coordHom k 0 := by
    rw [coordHom_apply, coordHom_apply]
    have h1 : (EllTwo.unitVec (k + 1) : lp (fun _ : ℕ => ℂ) 2) k = 0 :=
      lp.single_apply_ne (E := fun _ : ℕ => ℂ) 2 (k + 1) (1 : ℂ) (by omega)
    rw [h1, zero_smul]
    simp
  have h2 : EllTwo.unitVec (k + 1) = 0 := hinj h0
  have h3 := EllTwo.norm_unitVec (k + 1)
  rw [h2, norm_zero] at h3
  exact zero_ne_one h3

end Hil
