/-
Tests for unitary topological quantum field theories.
-/
import Canon.Bordism.UnitaryTQFT
import Canon.Bordism.PartitionFunction.Sanity
import Canon.Lemmas.Bordism.HilbertForms
import Canon.Lemmas.Bordism.Dual
import Canon.Lemmas.Bordism.MonoidalApply
import Canon.Lemmas.Bordism.UnitaryUnit
import Mathlib.Analysis.Complex.Basic

/-!
# Tests for `BordismB.TQFT.IsUnitary`

* Example: the colouring theory with its standard forms `⟨f, g⟩ = ∑ c, star (f c) * g c` is
  unitary, in every dimension and for every finite set of colours (`isUnitary_colouring`,
  `form_colouring_apply`); on the module of the empty manifold, which is the scalars, the form
  is `⟨a, b⟩ = star a * b` (`form_colouring_unit`).  With two colours over the complex numbers
  and points as objects this is the qubit theory: the module of the point is of dimension `2`
  with the standard hermitian form, and reversed bordisms go to adjoint maps (`isUnitary_qubit`,
  `finrank_qubit`, `form_qubit_apply`).
* The source's consequences: the partition function of a closed manifold with the opposite
  orientation is the conjugate of its partition function (`partitionFunction_reverse`), and the
  double of a compact manifold has as value the squared norm of its vector (`IsUnitary.map_double`).
* In every unitary theory the form of the empty manifold is the standard one
  (`form_unit`), and on the vectors of compact manifolds the form of a disjoint union is
  the product of the forms of its parts (`IsUnitary.form_vector_tensor`).
* Naturality is a consequence of the adjoint axiom, and so is the first form of the axiom once the
  unit vector has norm one (`isUnitary_of_map_reverse`), which multiplying all forms by one scalar
  brings about (`exists_isUnitary_smul`); reversal is an involution, so `Z(W)` is also the adjoint of
  `Z(W*)` (`IsUnitary.map_reverse_right`).
* No positivity is asked: the standard forms of the qubit theory with the sign changed on the
  manifolds of an odd number of points (`isUnitary_signWeight`).
* What fails: the zero forms (`not_isUnitary_zero`); the negatives of the forms of a unitary theory
  (`not_isUnitary_neg`, `not_isUnitary_qubit_neg`); the standard forms of the theory of points multiplied, on the manifolds of an
  odd number of points, by `i`, which are not hermitian (`not_isUnitary_odd_I`), by `0`, which are
  degenerate (`not_isUnitary_odd_zero`), or over the integers by `2`, which are not surjective
  (`not_isUnitary_odd_two`); with the colours of the second argument turned, which are not symmetric
  (`not_isUnitary_rename`); with the sign changed on the manifolds of an odd number of points other
  than one, for which reversed bordisms do not go to adjoints (`not_isUnitary_many_neg`).
-/

namespace BordismB.UnitaryTQFTSanity

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open ClosedOrientedManifold TQFT
open scoped Manifold ContDiff TensorProduct

universe u

variable {m : ℕ}

/-! ### The colouring theory -/

section Colouring

variable (k : Type u) [CommRing k] [StarRing k] (κ : Type) [Finite κ]

/-- The colouring theory with its standard forms is unitary. -/
theorem isUnitary_colouring (m : ℕ) :
    IsUnitary (colouringTQFT k κ m) (Colouring.form k κ m) where
  symm S x y := Colouring.form_symm S x y
  bijective S := Colouring.form_bijective S
  map_ofDiffeo f hf x y := Colouring.form_map_ofDiffeo f hf x y
  map_reverse_vector W y := Colouring.form_map_reverse_vector W y
  map_reverse W x y := Colouring.form_map_reverse W x y

/-- The standard form of the colouring theory: `⟨f, g⟩ = ∑ c, star (f c) * g c`, the sum over
the colourings `c` of the manifold. -/
theorem form_colouring_apply (S : ClosedOrientedManifold m)
    [Fintype (LocallyConstant S.carrier κ)] (f g : (colouringTQFT k κ m).obj S) :
    Colouring.form k κ m S f g =
      ∑ c : LocallyConstant S.carrier κ,
        star ((f : LocallyConstant S.carrier κ → k) c) * (g : LocallyConstant S.carrier κ → k) c :=
  LinearMap.starForm_apply f g

/-- The standard form of the empty manifold, whose module the unit of the theory identifies with
the scalars, is the standard hermitian form of the scalars: `⟨a, b⟩ = star a * b`. -/
theorem form_colouring_unit (m : ℕ) (a b : k) :
    Colouring.form k κ m (empty m) ((ε (colouringTQFT k κ m).toFunctor).hom a)
      ((ε (colouringTQFT k κ m).toFunctor).hom b) = star a * b := by
  classical
  let _ : Fintype (LocallyConstant (empty m).carrier κ) := Fintype.ofFinite _
  obtain ⟨c₀, hc₀⟩ := Colouring.exists_forall_eq_empty m κ
  refine (form_colouring_apply k κ (empty m) _ _).trans ?_
  exact (Finset.sum_eq_single c₀ (fun c _ hc => absurd (hc₀ c) hc)
    (fun hc => absurd (Finset.mem_univ _) hc)).trans rfl

end Colouring

/-- The qubit theory, the colouring theory of points with two colours over the complex numbers,
is unitary. -/
theorem isUnitary_qubit : IsUnitary (colouringTQFT ℂ (Fin 2) 0) (Colouring.form ℂ (Fin 2) 0) :=
  isUnitary_colouring ℂ (Fin 2) 0

/-- The qubit theory gives the point a complex vector space of dimension `2`. -/
theorem finrank_qubit :
    Module.finrank ℂ ((colouringTQFT ℂ (Fin 2) 0).obj point) = 2 := by
  rw [TQFTSanity.finrank_colouringTQFT_obj_point, Nat.card_fin]

/-- The hermitian form of the qubit theory is the standard one: the sum over the colourings of
the products of the conjugates of the values of `f` with the values of `g`. -/
theorem form_qubit_apply (S : ClosedOrientedManifold 0)
    [Fintype (LocallyConstant S.carrier (Fin 2))] (f g : (colouringTQFT ℂ (Fin 2) 0).obj S) :
    Colouring.form ℂ (Fin 2) 0 S f g =
      ∑ c : LocallyConstant S.carrier (Fin 2),
        (starRingEnd ℂ) ((f : LocallyConstant S.carrier (Fin 2) → ℂ) c) *
          (g : LocallyConstant S.carrier (Fin 2) → ℂ) c :=
  LinearMap.starForm_apply f g

/-! ### Consequences -/

section Consequences

variable {A : Type u} [CommRing A] [StarRing A] {Z : TQFT m (ModuleCat.{u} A)}
  {h : ∀ S : ClosedOrientedManifold m, Z.obj S →ₗ⋆[A] Z.obj S →ₗ[A] A}

/-- Hermitian, non-degenerate forms for which the unit vector has norm one and reversed bordisms give
adjoints make the theory unitary: their naturality and the first form of the axiom follow. -/
theorem isUnitary_of_map_reverse
    (hsymm : ∀ (S : ClosedOrientedManifold m) (x y : Z.obj S), h S y x = star (h S x y))
    (hbij : ∀ S : ClosedOrientedManifold m, Function.Bijective (h S))
    (hunit : h (𝟙_ (ClosedOrientedManifold m)) ((ε Z.toFunctor).hom (1 : A))
      ((ε Z.toFunctor).hom (1 : A)) = 1)
    (hrev : ∀ {S T : ClosedOrientedManifold m} (W : S ⟶ T) (x : Z.obj S) (y : Z.obj T),
      h T ((Z.map W).hom x) y = h S x ((Z.map (Hom.reverse W : T ⟶ S)).hom y)) :
    IsUnitary Z h :=
  ⟨hsymm, hbij, fun f hf x y => form_map_ofDiffeo_of_map_reverse Z h hrev f hf x y,
    fun W y => map_reverse_vector_of_map_reverse Z h hunit hrev W y, hrev⟩

/-- In a unitary theory the map of a bordism is also the adjoint of the map of the reversed
bordism, on the other side. -/
theorem IsUnitary.map_reverse_right (hZ : IsUnitary Z h) {S T : ClosedOrientedManifold m}
    (W : S ⟶ T) (x : Z.obj S) (y : Z.obj T) :
    h S ((Z.map (Hom.reverse W : T ⟶ S)).hom y) x = h T y ((Z.map W).hom x) := by
  rw [hZ.symm, ← hZ.map_reverse, ← hZ.symm]

/-- In a unitary theory the form of the empty manifold, whose module is the scalars, is the standard
form `⟨a, b⟩ = star a * b`. -/
theorem form_unit (hZ : IsUnitary Z h) (a b : A) :
    h (𝟙_ (ClosedOrientedManifold m)) ((ε Z.toFunctor).hom a) ((ε Z.toFunctor).hom b) =
      star a * b :=
  hZ.form_unit a b

/-- On the vectors of compact manifolds `V` and `W` the form of a disjoint union is the product of the
forms of its parts. -/
theorem IsUnitary.form_vector_tensor (hZ : IsUnitary Z h) {S T : ClosedOrientedManifold m}
    (V : 𝟙_ (ClosedOrientedManifold m) ⟶ S) (W : 𝟙_ (ClosedOrientedManifold m) ⟶ T)
    (x : Z.obj S) (y : Z.obj T) :
    h (S ⊗ T) ((μ Z.toFunctor S T).hom ((Z.map V).hom ((ε Z.toFunctor).hom (1 : A)) ⊗ₜ[A]
        (Z.map W).hom ((ε Z.toFunctor).hom (1 : A)))) ((μ Z.toFunctor S T).hom (x ⊗ₜ[A] y)) =
      h S ((Z.map V).hom ((ε Z.toFunctor).hom (1 : A))) x *
        h T ((Z.map W).hom ((ε Z.toFunctor).hom (1 : A))) y := by
  have hcomp : ∀ {P Q R : ClosedOrientedManifold m} (f : P ⟶ Q) (g : Q ⟶ R) (v : Z.obj P),
      (Z.map (f ≫ g)).hom v = (Z.map g).hom ((Z.map f).hom v) := fun f g v =>
    congrArg (fun φ => φ.hom v) (Z.toFunctor.map_comp f g)
  have key := hZ.map_reverse_vector ((λ_ (𝟙_ (ClosedOrientedManifold m))).inv ≫ (V ⊗ₘ W))
    ((μ Z.toFunctor S T).hom (x ⊗ₜ[A] y))
  rw [Hom.reverse_comp_eq, Hom.reverse_tensorHom, Hom.reverse_leftUnitor_inv, hcomp, hcomp,
    map_leftUnitor_inv_ε_apply, map_tensorHom_μ_apply, map_tensorHom_μ_apply,
    hZ.map_reverse_vector V x, hZ.map_reverse_vector W y] at key
  refine ε_injective Z (key.symm.trans ?_)
  rw [unitors_equal, map_rightUnitor_μ_apply, ← map_smul, smul_eq_mul, mul_comm]

/-- The double of a compact manifold `W` has as value the squared norm of the vector of `W`. -/
theorem IsUnitary.map_double (hZ : IsUnitary Z h) {S : ClosedOrientedManifold m}
    (W : 𝟙_ (ClosedOrientedManifold m) ⟶ S) :
    (Z.map (W ≫ (Hom.reverse W : S ⟶ 𝟙_ (ClosedOrientedManifold m)))).hom
        ((ε Z.toFunctor).hom (1 : A)) =
      (ε Z.toFunctor).hom (h S ((Z.map W).hom ((ε Z.toFunctor).hom (1 : A)))
        ((Z.map W).hom ((ε Z.toFunctor).hom (1 : A)))) := by
  rw [← hZ.map_reverse_vector]
  exact congrArg (fun φ : Z.obj (𝟙_ (ClosedOrientedManifold m)) ⟶ _ =>
    φ.hom ((ε Z.toFunctor).hom (1 : A))) (Z.toFunctor.map_comp W (Hom.reverse W))

/-- In a unitary theory, the partition function of a closed manifold with the opposite
orientation is the conjugate of the partition function of the manifold. -/
theorem partitionFunction_reverse (hZ : IsUnitary Z h) (W : BordismB (empty m) (empty m)) :
    Z.partitionFunction W.reverse = star (Z.partitionFunction W) := by
  have key := hZ.map_reverse_vector (Hom.mk W : empty m ⟶ empty m) ((ε Z.toFunctor).hom (1 : A))
  have h₁ := PartitionFunctionSanity.map_mk_apply Z W ((ε Z.toFunctor).hom (1 : A))
  have h₂ := PartitionFunctionSanity.map_mk_apply Z W.reverse ((ε Z.toFunctor).hom (1 : A))
  rw [← map_smul, smul_eq_mul, mul_one] at h₁ h₂
  exact ε_injective Z (h₂.symm.trans (key.trans (congrArg (ε Z.toFunctor).hom
    ((congrArg (fun v => h (empty m) v ((ε Z.toFunctor).hom (1 : A))) h₁).trans
      ((hZ.form_unit _ 1).trans (mul_one _))))))

/-- Hermitian, non-degenerate forms for which reversed bordisms give adjoints become those of a
unitary theory when they are multiplied by one invertible scalar. -/
theorem exists_isUnitary_smul
    (hsymm : ∀ (S : ClosedOrientedManifold m) (x y : Z.obj S), h S y x = star (h S x y))
    (hbij : ∀ S : ClosedOrientedManifold m, Function.Bijective (h S))
    (hrev : ∀ {S T : ClosedOrientedManifold m} (W : S ⟶ T) (x : Z.obj S) (y : Z.obj T),
      h T ((Z.map W).hom x) y = h S x ((Z.map (Hom.reverse W : T ⟶ S)).hom y)) :
    ∃ c : Aˣ, IsUnitary Z fun S => (c : A) • h S := by
  set u : Z.obj (𝟙_ (ClosedOrientedManifold m)) := (ε Z.toFunctor).hom (1 : A) with hu
  obtain ⟨c, hc⟩ : IsUnit (h (𝟙_ (ClosedOrientedManifold m)) u u) := by
    obtain ⟨x₀, hx₀⟩ := (hbij (𝟙_ (ClosedOrientedManifold m))).2 (η Z.toFunctor).hom
    have hx₀u : x₀ = ((η Z.toFunctor).hom x₀ : A) • u := by
      have h₁ := congrArg (fun f : Z.obj (𝟙_ (ClosedOrientedManifold m)) ⟶ _ => f.hom x₀)
        (Functor.Monoidal.η_ε Z.toFunctor)
      change (ε Z.toFunctor).hom ((η Z.toFunctor).hom x₀) = x₀ at h₁
      rw [hu, ← map_smul, smul_eq_mul, mul_one]
      exact h₁.symm
    have h₂ : h (𝟙_ (ClosedOrientedManifold m)) x₀ u = 1 := by
      rw [hx₀]
      exact PartitionFunctionSanity.η_ε_one Z
    rw [hx₀u, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul] at h₂
    exact IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact h₂)
  have hstar : star ((c⁻¹ : Aˣ) : A) = ((c⁻¹ : Aˣ) : A) := by
    have h₁ : star c = c := Units.ext (by rw [Units.coe_star, hc, ← hsymm])
    rw [← Units.coe_star, star_inv, h₁]
  refine ⟨c⁻¹, isUnitary_of_map_reverse (fun S x y => ?_) (fun S => ?_) ?_ fun W x y => ?_⟩
  · simp only [LinearMap.smul_apply, smul_eq_mul, star_mul', hstar, hsymm S x y]
  · exact (LinearEquiv.smulOfUnit c⁻¹ : (Z.obj S →ₗ[A] A) ≃ₗ[A] _).bijective.comp (hbij S)
  · simp only [LinearMap.smul_apply, smul_eq_mul, ← hu, ← hc, Units.inv_mul]
  · simp only [LinearMap.smul_apply, hrev W x y]

/-- The negatives of the forms of a unitary theory do not make it unitary. -/
theorem not_isUnitary_neg (hA : (1 : A) ≠ -1) (hZ : IsUnitary Z h) :
    ¬ IsUnitary Z fun S => -h S := fun hZ' => by
  have h₁ := hZ.form_unit 1 1
  have h₂ := hZ'.form_unit 1 1
  rw [LinearMap.neg_apply, LinearMap.neg_apply, h₁, star_one, one_mul] at h₂
  exact hA h₂.symm

end Consequences

/-! ### What fails -/

/-- The zero forms do not make any theory unitary. -/
theorem not_isUnitary_zero {A : Type u} [CommRing A] [StarRing A] [Nontrivial A]
    (Z : TQFT m (ModuleCat.{u} A)) : ¬ IsUnitary Z fun _ => 0 := fun hZ => by
  have h₁ := hZ.form_unit 1 1
  rw [LinearMap.zero_apply, LinearMap.zero_apply, star_one, one_mul] at h₁
  exact zero_ne_one h₁

/-- The negatives of the standard forms do not make the qubit theory unitary. -/
theorem not_isUnitary_qubit_neg :
    ¬ IsUnitary (colouringTQFT ℂ (Fin 2) 0) fun S => -Colouring.form ℂ (Fin 2) 0 S :=
  not_isUnitary_neg (by norm_num) isUnitary_qubit

section Points

variable (k : Type u) [CommRing k] [StarRing k] (κ : Type) [Finite κ] [Nonempty κ]

/-- In a colouring theory of points some vector of the point has norm one. -/
theorem exists_form_point_eq_one :
    ∃ x : (colouringTQFT k κ 0).obj point, Colouring.form k κ 0 point x x = 1 := by
  classical
  obtain ⟨a⟩ := ‹Nonempty κ›
  let _ : Fintype (LocallyConstant point.carrier κ) := Fintype.ofFinite _
  refine ⟨(Pi.single (LocallyConstant.const point.carrier a) (1 : k) :
    LocallyConstant point.carrier κ → k), (form_colouring_apply k κ point _ _).trans ?_⟩
  simp [Pi.single_apply]

end Points

/-- The forms of a unitary theory need not be positive: the standard forms of the qubit theory with
the sign changed on the manifolds of an odd number of points. -/
theorem isUnitary_signWeight :
    IsUnitary (colouringTQFT ℂ (Fin 2) 0) (Colouring.parityForm (Fin 2) Colouring.signWeight) ∧
      ∃ x, Colouring.parityForm (Fin 2) Colouring.signWeight point x x = -1 := by
  refine ⟨Colouring.isUnitary_parityForm _ _ (fun p => ?_) (if_pos rfl), ?_⟩
  · unfold Colouring.signWeight
    split_ifs <;> norm_num
  · obtain ⟨x, hx⟩ := exists_form_point_eq_one ℂ (Fin 2)
    refine ⟨x, ?_⟩
    rw [Colouring.parityForm_apply, hx, pointParity_point]
    simp [Colouring.signWeight]

/-- The standard forms of the qubit theory, multiplied by `i` on the manifolds of an odd number of
points, do not make it unitary: they are not hermitian. -/
theorem not_isUnitary_odd_I :
    ¬ IsUnitary (colouringTQFT ℂ (Fin 2) 0) (Colouring.weightedForm ℂ (Fin 2) fun S =>
      if pointParity S = 0 then 1 else Complex.I) := fun hZ => by
  obtain ⟨x, hx⟩ := exists_form_point_eq_one ℂ (Fin 2)
  have h₁ := hZ.symm point x x
  rw [Colouring.weightedForm_apply, hx, pointParity_point, if_neg one_ne_zero, mul_one,
    Complex.star_def, Complex.conj_I] at h₁
  have h₂ := congrArg Complex.im h₁
  rw [Complex.neg_im, Complex.I_im] at h₂
  norm_num at h₂

/-- The standard forms of the qubit theory, with zero in their place on the manifolds of an odd number
of points, do not make it unitary: they are degenerate. -/
theorem not_isUnitary_odd_zero :
    ¬ IsUnitary (colouringTQFT ℂ (Fin 2) 0) (Colouring.weightedForm ℂ (Fin 2) fun S =>
      if pointParity S = 0 then 1 else 0) := fun hZ => by
  obtain ⟨x, hx⟩ := exists_form_point_eq_one ℂ (Fin 2)
  have h₁ : x = 0 := (hZ.bijective point).1 (LinearMap.ext fun y => by
    rw [Colouring.weightedForm_apply, Colouring.weightedForm_apply, pointParity_point,
      if_neg one_ne_zero, zero_mul, zero_mul])
  rw [h₁, map_zero] at hx
  exact zero_ne_one hx

/-- Over the integers the standard forms of the colouring theory of points, doubled on the manifolds of
an odd number of points, do not make it unitary: `x ↦ h S x ·` is injective and not surjective. -/
theorem not_isUnitary_odd_two :
    ¬ IsUnitary (colouringTQFT ℤ (Fin 2) 0) (Colouring.weightedForm ℤ (Fin 2) fun S =>
      if pointParity S = 0 then 1 else 2) := fun hZ => by
  obtain ⟨x, hx⟩ := exists_form_point_eq_one ℤ (Fin 2)
  obtain ⟨y, hy⟩ := (hZ.bijective point).2 (Colouring.form ℤ (Fin 2) 0 point x)
  have h₁ := LinearMap.congr_fun hy x
  rw [Colouring.weightedForm_apply, hx, pointParity_point, if_neg one_ne_zero] at h₁
  omega

/-- Over the integers the standard forms of the colouring theory of points with three colours, with
the colours of the second argument turned, do not make it unitary: they are not symmetric. -/
theorem not_isUnitary_rename :
    ¬ IsUnitary (colouringTQFT ℤ (Fin 3) 0) fun S => (Colouring.form ℤ (Fin 3) 0 S).compl₂
      (LinearMap.funLeft ℤ ℤ fun c : LocallyConstant S.carrier (Fin 3) =>
        c.map (finRotate 3).symm :
        (colouringTQFT ℤ (Fin 3) 0).obj S →ₗ[ℤ] (colouringTQFT ℤ (Fin 3) 0).obj S) := by
  classical
  intro hZ
  let _ : Fintype (LocallyConstant point.carrier (Fin 3)) := Fintype.ofFinite _
  let δ (i : Fin 3) : (colouringTQFT ℤ (Fin 3) 0).obj point :=
    Pi.single (LocallyConstant.const point.carrier i) (1 : ℤ)
  have key (i j : Fin 3) : (Colouring.form ℤ (Fin 3) 0 point).compl₂
      (LinearMap.funLeft ℤ ℤ fun c : LocallyConstant point.carrier (Fin 3) =>
        c.map (finRotate 3).symm :
        (colouringTQFT ℤ (Fin 3) 0).obj point →ₗ[ℤ] (colouringTQFT ℤ (Fin 3) 0).obj point)
      (δ i) (δ j) =
        if (finRotate 3).symm i = j then 1 else 0 := by
    refine Eq.trans (LinearMap.compl₂_apply ..) ?_
    refine Eq.trans (form_colouring_apply ℤ (Fin 3) point _ _) ?_
    refine Eq.trans (Finset.sum_eq_single (LocallyConstant.const point.carrier i)
      (fun c _ hc => ?off) fun h => absurd (Finset.mem_univ _) h) ?diag
    case diag =>
      change star ((Pi.single (LocallyConstant.const point.carrier i) (1 : ℤ) :
        LocallyConstant point.carrier (Fin 3) → ℤ) (LocallyConstant.const point.carrier i)) *
        (Pi.single (LocallyConstant.const point.carrier j) (1 : ℤ) :
        LocallyConstant point.carrier (Fin 3) → ℤ)
          ((LocallyConstant.const point.carrier i).map (finRotate 3).symm) = _
      rw [Pi.single_eq_same, star_one, one_mul]
      refine (Pi.single_apply _ _ _).trans (if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl)
      · exact LocallyConstant.congr_fun h (0 : EuclideanSpace ℝ (Fin 0))
      · exact LocallyConstant.ext fun _ => h
    case off =>
      change star ((Pi.single (LocallyConstant.const point.carrier i) (1 : ℤ) :
        LocallyConstant point.carrier (Fin 3) → ℤ) c) *
        (Pi.single (LocallyConstant.const point.carrier j) (1 : ℤ) :
        LocallyConstant point.carrier (Fin 3) → ℤ) (c.map (finRotate 3).symm) = 0
      rw [Pi.single_eq_of_ne hc, star_zero, zero_mul]
  have h := (key 1 0).symm.trans ((hZ.symm point (δ 0) (δ 1)).trans (congrArg star (key 0 1)))
  revert h
  decide

/-- The standard forms of the qubit theory, with the sign changed on the manifolds of an odd number of
points other than one, do not make it unitary.  The vectors of compact manifolds and their reverses are
conjugate, the number of points of a boundary being even, but the bordism from one point to three has
not the adjoint of its map as the map of its reverse. -/
theorem not_isUnitary_many_neg :
    ¬ IsUnitary (colouringTQFT ℂ (Fin 2) 0) (Colouring.weightedForm ℂ (Fin 2) fun S =>
      if pointParity S = 0 ∨ Nat.card S.carrier = 1 then 1 else -1) := fun hZ => by
  obtain ⟨x, hx⟩ := exists_form_point_eq_one ℂ (Fin 2)
  let W : point ⟶ (point ⊗ point.reverse) ⊗ point := (λ_ point).inv ≫ η_ point point.reverse ▷ point
  let V : (point ⊗ point.reverse) ⊗ point ⟶ point :=
    (α_ point point.reverse point).hom ≫ (point ◁ ε_ point point.reverse) ≫ (ρ_ point).hom
  have hWV : W ≫ V = 𝟙 point := by simp [W, V]
  set v := ((colouringTQFT ℂ (Fin 2) 0).map W).hom x with hv
  have hv₀ : v ≠ 0 := fun h₀ => by
    have h₁ : ((colouringTQFT ℂ (Fin 2) 0).map V).hom v = x := by
      have h₂ := congrArg (fun φ : point ⟶ point => ((colouringTQFT ℂ (Fin 2) 0).map φ).hom x) hWV
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at h₂
      exact h₂
    rw [h₀, map_zero] at h₁
    rw [← h₁, map_zero] at hx
    exact zero_ne_one hx
  have hcard : Nat.card ((point ⊗ point.reverse) ⊗ point : ClosedOrientedManifold 0).carrier ≠ 1 :=
    fun h₁ => by
      have := (Nat.card_eq_one_iff_unique.1 h₁).1
      exact Sum.inl_ne_inr (this.elim (Sum.inl (Sum.inl (0 : EuclideanSpace ℝ (Fin 0))))
        (Sum.inr (0 : EuclideanSpace ℝ (Fin 0))))
  have hpoint : Nat.card point.carrier = 1 := Nat.card_unique (α := EuclideanSpace ℝ (Fin 0))
  have key := hZ.map_reverse W x v
  rw [← hv, Colouring.weightedForm_apply, Colouring.weightedForm_apply, ← pointParity_eq_of_hom W,
    pointParity_point, if_neg (by simpa using hcard), if_pos (Or.inr hpoint), one_mul,
    ← Colouring.form_map_reverse, ← hv, neg_one_mul, neg_eq_self] at key
  have h₁ := Colouring.form_re_pos (Fin 2) _ v hv₀
  rw [key] at h₁
  exact lt_irrefl _ h₁

end BordismB.UnitaryTQFTSanity
