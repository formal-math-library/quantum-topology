/-
Tests for unitary field theories with positive definite forms.
-/
import Canon.Bordism.HilbertTQFT
import Canon.Bordism.UnitaryTQFT.Positive
import Canon.Lemmas.Bordism.AdjointForms
import Canon.Lemmas.Bordism.HilbertForms
import Canon.Lemmas.Bordism.TQFT
import Canon.Lemmas.Bordism.UnitaryUnit
import Mathlib.Analysis.InnerProductSpace.Defs

/-!
# Tests for `BordismB.TQFT.IsPositiveUnitary`

* Examples: the colouring theories with their standard forms; multiples of these for which the
  comparison maps are no isometries.
* The source's notion: the spaces are finite-dimensional Hilbert spaces, and the opposite
  orientation gives the adjoint.
* The other notions: with a unit vector of norm one these are the unitary theories with positive
  forms; if the comparison maps are isometries, they are those with values in Hilbert spaces and
  isometries.
* Reflection positivity: the double of a compact manifold has a value which is real and not
  negative.
* What fails: zero forms, forms which are not positive or not hermitian, and positive forms for
  which reversed bordisms do not give adjoints.
-/

noncomputable section

namespace BordismB.PositiveTQFTSanity

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open ClosedOrientedManifold TQFT
open scoped TensorProduct

variable {m : ℕ}

/-- **Real example.**  The colouring theories with their standard forms. -/
theorem isPositiveUnitary_colouring (κ : Type) [Finite κ] :
    IsPositiveUnitary (colouringTQFT ℂ κ m) (Colouring.form ℂ κ m) :=
  ⟨(Colouring.isUnitary_form κ).symm, Colouring.form_re_pos κ,
    (Colouring.isUnitary_form κ).map_reverse⟩

/-- The comparison maps need not be isometries: the standard forms of the theory of qubits, doubled
on the manifolds of an odd number of points. -/
theorem isPositiveUnitary_doubleWeight :
    IsPositiveUnitary (colouringTQFT ℂ (Fin 2) 0)
      (Colouring.parityForm (Fin 2) Colouring.doubleWeight) := by
  have hw : ∀ p, 0 < Colouring.doubleWeight p := fun p => by
    unfold Colouring.doubleWeight; split_ifs <;> norm_num
  have hu := Colouring.isUnitary_parityForm (Fin 2) Colouring.doubleWeight (fun p => (hw p).ne')
    (if_pos rfl)
  refine ⟨hu.symm, fun S x hx => ?_, hu.map_reverse⟩
  rw [Colouring.parityForm_apply, Complex.re_ofReal_mul]
  exact mul_pos (hw _) (Colouring.form_re_pos (Fin 2) S x hx)

variable {Z : TQFT m (ModuleCat.{0} ℂ)}
  {h : ∀ S : ClosedOrientedManifold m, Z.obj S →ₗ⋆[ℂ] Z.obj S →ₗ[ℂ] ℂ}

/-- The squared norms are real and not negative. -/
theorem re_nonneg_and_im_eq_zero (hZ : IsPositiveUnitary Z h) (S : ClosedOrientedManifold m)
    (x : Z.obj S) : 0 ≤ (h S x x).re ∧ (h S x x).im = 0 := by
  refine ⟨?_, ?_⟩
  · rcases eq_or_ne x 0 with rfl | hx
    · simp
    · exact (hZ.re_pos S x hx).le
  · have := congrArg Complex.im (hZ.symm S x x)
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith

/-- **The source's notion.**  Every space is a finite-dimensional Hilbert space with `h` as its
inner product, and the map of the bordism with the opposite orientation is the adjoint map. -/
theorem isPositiveUnitary_iff : IsPositiveUnitary Z h ↔
    (∀ S, Module.Finite ℂ (Z.obj S)) ∧ ∃ c : ∀ S, InnerProductSpace.Core ℂ (Z.obj S),
      (∀ (S : ClosedOrientedManifold m) (x y : Z.obj S), (c S).inner x y = h S x y) ∧
        ∀ {S T : ClosedOrientedManifold m} (W : S ⟶ T) (x : Z.obj S) (y : Z.obj T),
          (c T).inner ((Z.map W).hom x) y =
            (c S).inner x ((Z.map (Hom.reverse W : T ⟶ S)).hom y) := by
  refine ⟨fun hZ => ⟨fun S => Z.finite_obj S, fun S =>
    { inner := fun x y => h S x y
      conj_inner_symm := fun x y => (hZ.symm S y x).symm
      re_inner_nonneg := fun x => (re_nonneg_and_im_eq_zero hZ S x).1
      add_left := fun x y z => by simp
      smul_left := fun x y r => by simp
      definite := fun x hx => by
        by_contra hne
        have := hZ.re_pos S x hne
        change h S x x = 0 at hx
        rw [hx] at this
        simp at this }, fun _ _ _ => rfl, fun W x y => hZ.map_reverse W x y⟩, ?_⟩
  rintro ⟨-, c, hc, hW⟩
  refine ⟨fun S x y => ?_, fun S x hx => ?_, fun W x y => by rw [← hc, ← hc, hW]⟩
  · rw [← hc, ← hc]
    exact ((c S).conj_inner_symm y x).symm
  · rw [← hc]
    refine ((c S).re_inner_nonneg x).lt_of_ne' fun h0 => hx ((c S).definite x (Complex.ext h0 ?_))
    have := congrArg Complex.im ((c S).conj_inner_symm x x)
    simp only [Complex.conj_im] at this
    change ((c S).inner x x).im = 0
    linarith

/-- Positive forms are non-degenerate. -/
theorem bijective (hZ : IsPositiveUnitary Z h) (S : ClosedOrientedManifold m) :
    Function.Bijective (h S) := by
  have : Module.Finite ℂ (Z.obj S) := Z.finite_obj S
  have : FiniteDimensional ℝ (Z.obj S) := FiniteDimensional.complexToReal _
  have : FiniteDimensional ℝ (Z.obj S →ₗ[ℂ] ℂ) := FiniteDimensional.complexToReal _
  have hinj : Function.Injective (h S) := (injective_iff_map_eq_zero (h S)).2 fun x hx => by
    by_contra hne
    have := hZ.re_pos S x hne
    rw [hx] at this
    simp at this
  let f : Z.obj S →ₗ[ℝ] (Z.obj S →ₗ[ℂ] ℂ) :=
    { toFun := h S
      map_add' := map_add (h S)
      map_smul' := fun r x => by
        rw [← Complex.coe_smul, LinearMap.map_smulₛₗ, Complex.conj_ofReal, Complex.coe_smul,
          RingHom.id_apply] }
  refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f) ?_).1 hinj⟩
  rw [finrank_real_of_complex, finrank_real_of_complex]
  exact congrArg (2 * ·) (Subspace.dual_finrank_eq (K := ℂ) (V := Z.obj S)).symm

/-- **Atiyah's hermitian theories.**  With a unit vector of norm one, the positive unitary theories
are the unitary theories whose forms are positive. -/
theorem isUnitary_and_re_pos_iff :
    (IsUnitary Z h ∧ ∀ (S : ClosedOrientedManifold m) (x : Z.obj S), x ≠ 0 → 0 < (h S x x).re) ↔
      IsPositiveUnitary Z h ∧ h (𝟙_ (ClosedOrientedManifold m)) ((ε Z.toFunctor).hom (1 : ℂ))
        ((ε Z.toFunctor).hom (1 : ℂ)) = 1 :=
  ⟨fun ⟨hu, hp⟩ => ⟨⟨hu.symm, hp, hu.map_reverse⟩, (hu.form_unit 1 1).trans (by simp)⟩,
    fun ⟨hZ, h1⟩ => ⟨⟨hZ.symm, bijective hZ,
      fun f hf x y => form_map_ofDiffeo_of_map_reverse Z h hZ.map_reverse f hf x y,
      fun W y => map_reverse_vector_of_map_reverse Z h h1 hZ.map_reverse W y, hZ.map_reverse⟩,
      hZ.re_pos⟩⟩

/-- **Hilbert spaces and isometries.**  The unitary theories with values in Hilbert spaces are the
positive unitary theories whose comparison maps are isometries. -/
theorem isHilbertUnitary_iff : IsHilbertUnitary Z h ↔ IsPositiveUnitary Z h ∧
    (∀ (S T : ClosedOrientedManifold m) (x x' : Z.obj S) (y y' : Z.obj T),
      h (S ⊗ T) ((μ Z.toFunctor S T).hom (x ⊗ₜ[ℂ] y)) ((μ Z.toFunctor S T).hom (x' ⊗ₜ[ℂ] y')) =
        h S x x' * h T y y') ∧
    h (𝟙_ (ClosedOrientedManifold m)) ((ε Z.toFunctor).hom (1 : ℂ))
      ((ε Z.toFunctor).hom (1 : ℂ)) = 1 :=
  ⟨fun hZ => ⟨(isUnitary_and_re_pos_iff.1 ⟨hZ.toIsUnitary, hZ.re_pos⟩).1, hZ.map_μ, hZ.map_ε⟩,
    fun ⟨hZ, hμ, hε⟩ =>
      { toIsUnitary := (isUnitary_and_re_pos_iff.2 ⟨hZ, hε⟩).1
        re_pos := hZ.re_pos
        map_μ := hμ
        map_ε := hε }⟩

/-- **Reflection positivity.**  The double of a compact manifold has a value which is real and not
negative. -/
theorem reflection_positive (hZ : IsPositiveUnitary Z h) {S : ClosedOrientedManifold m}
    (W : 𝟙_ (ClosedOrientedManifold m) ⟶ S) :
    ∃ r : ℝ, 0 ≤ r ∧
      (ε Z.toFunctor ≫ Z.map (W ≫ (Hom.reverse W : S ⟶ 𝟙_ (ClosedOrientedManifold m))) ≫
        η Z.toFunctor).hom (1 : ℂ) = (r : ℂ) := by
  set u := (ε Z.toFunctor).hom (1 : ℂ) with hu
  have hu0 : u ≠ 0 := fun h0 => one_ne_zero (ε_injective Z (a₁ := (1 : ℂ)) (a₂ := 0)
    (h0.trans (map_zero (ε Z.toFunctor).hom).symm))
  set v := (Z.map W).hom u with hv
  set z := (Z.map (Hom.reverse W : S ⟶ 𝟙_ (ClosedOrientedManifold m))).hom v with hz
  set c : ℂ := (η Z.toFunctor).hom z with hc
  have hzc : z = c • u := by
    rw [hu, ← map_smul, smul_eq_mul, mul_one]
    exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (Functor.Monoidal.η_ε Z.toFunctor)) z).symm
  have hvv : h S v v = c * h _ u u := by
    rw [hv, hZ.map_reverse, ← hv, ← hz, hzc, map_smul, smul_eq_mul]
  have huu := hZ.re_pos _ u hu0
  have hui := (re_nonneg_and_im_eq_zero hZ _ u).2
  have hv0 := re_nonneg_and_im_eq_zero hZ S v
  have hre : (h S v v).re = c.re * (h _ u u).re := by rw [hvv, Complex.mul_re, hui]; ring
  have him : c.im * (h _ u u).re = 0 := by
    rw [← hv0.2, hvv, Complex.mul_im, hui]; ring
  refine ⟨c.re, nonneg_of_mul_nonneg_left (hre ▸ hv0.1) huu, ?_⟩
  have hlhs : (ε Z.toFunctor ≫ Z.map (W ≫ (Hom.reverse W : S ⟶ 𝟙_ (ClosedOrientedManifold m))) ≫
      η Z.toFunctor).hom (1 : ℂ) = c := by
    rw [Z.toFunctor.map_comp]
    rfl
  rw [hlhs]
  exact Complex.ext (by simp) (by simpa using (mul_eq_zero.1 him).resolve_right huu.ne')

/-! ### What fails -/

/-- In the theory of qubits some vector of the point is not zero. -/
theorem exists_ne_zero : ∃ x : (colouringTQFT ℂ (Fin 2) 0).obj point, x ≠ 0 :=
  ⟨(fun _ => (1 : ℂ) : LocallyConstant point.carrier (Fin 2) → ℂ), fun hx => one_ne_zero
    (congrFun (show ((fun _ => (1 : ℂ)) : LocallyConstant point.carrier (Fin 2) → ℂ) = 0 from hx)
      (LocallyConstant.const _ 0))⟩

/-- The zero forms are not positive. -/
theorem not_isPositiveUnitary_zero :
    ¬ IsPositiveUnitary (colouringTQFT ℂ (Fin 2) 0) fun _ => 0 := fun hZ => by
  obtain ⟨x, hx⟩ := exists_ne_zero
  exact lt_irrefl (0 : ℝ) (hZ.re_pos point x hx)

/-- **Not positive**: the standard forms of the theory of qubits with the sign changed on the
manifolds of an odd number of points, which make it unitary in the sense of Atiyah. -/
theorem not_isPositiveUnitary_signWeight :
    ¬ IsPositiveUnitary (colouringTQFT ℂ (Fin 2) 0)
      (Colouring.parityForm (Fin 2) Colouring.signWeight) := fun hZ => by
  obtain ⟨x, hx⟩ := exists_ne_zero
  have h1 := hZ.re_pos point x hx
  have h2 := Colouring.form_re_pos (Fin 2) point x hx
  rw [Colouring.parityForm_apply, pointParity_point] at h1
  simp [Colouring.signWeight] at h1
  linarith

/-- **Not hermitian**: `1 + i` times the standard forms, whose real parts are positive. -/
theorem not_isPositiveUnitary_one_add_I :
    ¬ IsPositiveUnitary (colouringTQFT ℂ (Fin 2) 0)
      (Colouring.weightedForm ℂ (Fin 2) fun _ => 1 + Complex.I) := fun hZ => by
  obtain ⟨x, hx⟩ := exists_ne_zero
  have h1 := (re_nonneg_and_im_eq_zero hZ point x).2
  have h2 := Colouring.form_re_pos (Fin 2) point x hx
  have h3 := (re_nonneg_and_im_eq_zero (isPositiveUnitary_colouring (Fin 2)) point x).2
  rw [Colouring.weightedForm_apply, Complex.mul_im, h3] at h1
  simp at h1
  linarith

/-- **No adjoints**: the standard forms of the theory of qubits, doubled on all manifolds but those
of one point.  The map of the bordism from one point to three has another adjoint. -/
theorem not_isPositiveUnitary_many :
    ¬ IsPositiveUnitary (colouringTQFT ℂ (Fin 2) 0) (Colouring.weightedForm ℂ (Fin 2) fun S =>
      if Nat.card S.carrier = 1 then 1 else 2) := fun hZ => by
  obtain ⟨x, hx⟩ := exists_ne_zero
  let W : point ⟶ (point ⊗ point.reverse) ⊗ point := (λ_ point).inv ≫ η_ point point.reverse ▷ point
  let V : (point ⊗ point.reverse) ⊗ point ⟶ point :=
    (α_ point point.reverse point).hom ≫ (point ◁ ε_ point point.reverse) ≫ (ρ_ point).hom
  have hWV : W ≫ V = 𝟙 point := by simp [W, V]
  set v := ((colouringTQFT ℂ (Fin 2) 0).map W).hom x with hv
  have hv0 : v ≠ 0 := fun h0 => hx <| by
    have h1 := congrArg (fun φ : point ⟶ point => ((colouringTQFT ℂ (Fin 2) 0).map φ).hom x) hWV
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] at h1
    exact h1.symm.trans ((congrArg ((colouringTQFT ℂ (Fin 2) 0).map V).hom (hv.symm.trans h0)).trans
      (map_zero _))
  have hcard : Nat.card ((point ⊗ point.reverse) ⊗ point : ClosedOrientedManifold 0).carrier ≠ 1 :=
    fun h1 => Sum.inl_ne_inr ((Nat.card_eq_one_iff_unique.1 h1).1.elim
      (Sum.inl (Sum.inl (0 : EuclideanSpace ℝ (Fin 0)))) (Sum.inr (0 : EuclideanSpace ℝ (Fin 0))))
  have hpoint : Nat.card point.carrier = 1 := Nat.card_unique (α := EuclideanSpace ℝ (Fin 0))
  have key := hZ.map_reverse W x v
  rw [← hv, Colouring.weightedForm_apply, Colouring.weightedForm_apply, if_neg hcard, if_pos hpoint,
    one_mul, ← Colouring.form_map_reverse, ← hv] at key
  have h1 := Colouring.form_re_pos (Fin 2) _ v hv0
  have h2 := congrArg Complex.re key
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at h2
  linarith

end BordismB.PositiveTQFTSanity

end
