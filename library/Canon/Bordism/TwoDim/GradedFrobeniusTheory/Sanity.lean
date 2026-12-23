/-
Tests for the two-dimensional theory of a graded commutative Frobenius algebra.
-/
import Canon.Bordism.TwoDim.FrobeniusTheory
import Canon.Bordism.TwoDim.GradedFrobeniusTheory
import Canon.Lemmas.Bordism.CircleMorphisms
import Canon.Lemmas.Bordism.GradedFrobenius

/-!
# Tests for the theory of a graded Frobenius algebra

* Values: the elementary surfaces go to the structure maps with their degrees, the empty manifold
  to `R`, a circle next to `M` to `A` tensor the value on `M`, the exchange of two circles to the
  exchange of the factors and the cylinder to the identity; forgetting the grading gives the
  theory of the ungraded algebra.
* Uniqueness up to isomorphism, by isomorphisms of degree `0`.
* When the four maps have degree `0` every bordism goes to a map of degree `0`.
* Khovanov's algebra: the hypotheses hold, the pair of pants has degree `-1` and not `0`, the
  sphere has the value `0` and the torus `2`; with the parameter `c` of Khovanov's algebra
  over `ℤ[c]` all maps have degree `0` for the trivial grading, and the sphere has the value `-c`.
* What fails: Khovanov's theory is not the theory of the same algebra with the degrees negated.
-/

namespace BordismB.GradedFrobeniusTheorySanity

open scoped TensorProduct Manifold ContDiff
open CategoryTheory MonoidalCategory TQFT HomogeneousModuleCat
open Functor.LaxMonoidal (ε μ)
open Functor.OplaxMonoidal (δ η)

universe u

/-- The inverse of a map of degree `0` between graded modules has degree `0`. -/
theorem inverse_degree_zero {R : Type u} [CommRing R] {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {P : ℤ → Submodule R M} {Q : ℤ → Submodule R N}
    (hP : DirectSum.IsInternal P) (hQ : DirectSum.IsInternal Q) {f : M →ₗ[R] N} {g : N →ₗ[R] M}
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y) (hf : f.IsHomogeneousOfDegree P Q 0) :
    g.IsHomogeneousOfDegree Q P 0 := by
  intro n y hy
  have hf' : ∀ m, ∀ v ∈ P m, f v ∈ Q m := fun m v hv => by simpa using hf m v hv
  have e : Soergel.Internal.proj Q hQ n ∘ₗ f = f ∘ₗ Soergel.Internal.proj P hP n :=
    Soergel.Internal.ext_of_isInternal P hP fun m v hv => by
      by_cases hnm : n = m
      · subst hnm
        simp [Soergel.Internal.proj_of_mem P hP hv, Soergel.Internal.proj_of_mem Q hQ (hf' _ v hv)]
      · simp [Soergel.Internal.proj_of_mem_ne P hP hnm hv,
          Soergel.Internal.proj_of_mem_ne Q hQ hnm (hf' _ v hv)]
  have h : g y = Soergel.Internal.proj P hP n (g y) := by
    have h1 := LinearMap.congr_fun e (g y)
    simp only [LinearMap.coe_comp, Function.comp_apply, hfg,
      Soergel.Internal.proj_of_mem Q hQ hy] at h1
    calc g y = g (f (Soergel.Internal.proj P hP n (g y))) := congrArg g h1
      _ = _ := hgf _
  rw [add_zero, h]
  exact Soergel.Internal.proj_mem P hP n _

/-- The chosen theory is associated to the algebra. -/
theorem gradedFrobeniusTheory_spec (R : Type u) [CommRing R] (A : Type u) [CommRing A]
    [Algebra R A] [Coalgebra R A] [FrobeniusAlgebra R A] (𝒜 : ℤ → Submodule R A)
    (h𝒜 : DirectSum.IsInternal 𝒜) (h : IsHomogeneousStructure 𝒜) :
    (gradedFrobeniusTheory R A 𝒜 h𝒜 h).IsGradedTheoryOf 𝒜 :=
  Classical.choose_spec (exists_isGradedTheoryOf R A 𝒜 h𝒜 h)

section General

variable {R : Type u} [CommRing R] {A : Type u} [CommRing A] [Algebra R A] [Coalgebra R A]
  {𝒜 : ℤ → Submodule R A} {Z : TQFT 1 (HomogeneousModuleCat R)}

/-! ### Values -/

/-- The comparison `Z ∅ ⟶ R` has degree `0`, so the empty manifold goes to `R` in degree `0`. -/
theorem counitComparison_degree_zero (h : Z.IsGradedTheoryOf 𝒜) :
    (η Z.toFunctor).hom.IsHomogeneousOfDegree (Z.obj (ClosedOrientedManifold.empty 1)).part
      (unitPart R) 0 :=
  inverse_degree_zero isInternal_unitPart (Z.obj _).isInternal
    (LinearMap.congr_fun (congrArg Hom.hom (Functor.Monoidal.ε_η Z.toFunctor)))
    (LinearMap.congr_fun (congrArg Hom.hom (Functor.Monoidal.η_ε Z.toFunctor))) h.1

/-- The comparison `Z (M ⊔ N) ⟶ Z M ⊗ Z N` has degree `0`, so a disjoint union goes to the
tensor product of the graded modules. -/
theorem comultiplicationComparison_degree_zero (h : Z.IsGradedTheoryOf 𝒜)
    (M N : ClosedOrientedManifold 1) :
    (δ Z.toFunctor M N).hom.IsHomogeneousOfDegree (Z.obj (M.sum N)).part
      (tensorPart (Z.obj M).part (Z.obj N).part) 0 :=
  inverse_degree_zero (isInternal_tensorPart (Z.obj M).isInternal (Z.obj N).isInternal)
    (Z.obj _).isInternal
    (LinearMap.congr_fun (congrArg Hom.hom (Functor.Monoidal.μ_δ Z.toFunctor M N)))
    (LinearMap.congr_fun (congrArg Hom.hom (Functor.Monoidal.δ_μ Z.toFunctor M N))) (h.2.1 M N)

/-- A union of a circle and `M` goes to `A` tensor the value on `M`, as graded modules; so a
union of `n` circles goes to `A^⊗n`. -/
theorem circle_sum (h : Z.IsGradedTheoryOf 𝒜) (M : ClosedOrientedManifold 1) :
    ∃ e : (Z.obj (circle.sum M)).carrier ≃ₗ[R] A ⊗[R] (Z.obj M).carrier,
      e.toLinearMap.IsHomogeneousOfDegree (Z.obj (circle.sum M)).part
        (tensorPart 𝒜 (Z.obj M).part) 0 ∧
      e.symm.toLinearMap.IsHomogeneousOfDegree (tensorPart 𝒜 (Z.obj M).part)
        (Z.obj (circle.sum M)).part 0 := by
  obtain ⟨-, hμ, -, φ, hφ, hφ', -⟩ := id h
  let e₁ : (Z.obj circle).carrier ⊗[R] (Z.obj M).carrier ≃ₗ[R] (Z.obj (circle.sum M)).carrier :=
    LinearEquiv.ofLinearMap (μ Z.toFunctor circle M).hom (δ Z.toFunctor circle M).hom
      (congrArg Hom.hom (Functor.Monoidal.δ_μ Z.toFunctor circle M))
      (congrArg Hom.hom (Functor.Monoidal.μ_δ Z.toFunctor circle M))
  refine ⟨e₁.symm.trans (TensorProduct.congr φ (LinearEquiv.refl R _)), ?_, ?_⟩
  · intro n x hx
    have := isHomogeneousOfDegree_map hφ LinearMap.IsHomogeneousOfDegree.id _ _
      (comultiplicationComparison_degree_zero h circle M n x hx)
    simp only [add_zero] at this ⊢
    exact this
  · intro n x hx
    have := hμ circle M _ _
      (isHomogeneousOfDegree_map hφ' LinearMap.IsHomogeneousOfDegree.id n x hx)
    simp only [add_zero] at this ⊢
    exact this

/-- The coproduct of the underlying theory on an element of the value on the circle. -/
theorem circleComul_forgetGrading (Z : TQFT 1 (HomogeneousModuleCat R))
    (x : (Z.obj circle).carrier) :
    Z.forgetGrading.circleComul x =
      (δ Z.toFunctor circle circle).hom ((Z.map (Hom.mk copants)).hom x) := by
  unfold TQFT.circleComul forgetGrading
  rw [δ_ofBraided]
  rfl

/-- The counit of the underlying theory on an element of the value on the circle. -/
theorem circleCounit_forgetGrading (Z : TQFT 1 (HomogeneousModuleCat R))
    (x : (Z.obj circle).carrier) :
    Z.forgetGrading.circleCounit x = (η Z.toFunctor).hom ((Z.map (Hom.mk cap)).hom x) := by
  unfold TQFT.circleCounit forgetGrading
  rw [η_ofBraided]
  rfl

/-- The pair of pants has the degree of the product. -/
theorem pants_degree (h : Z.IsGradedTheoryOf 𝒜) {d : ℤ}
    (hd : (LinearMap.mul' R A).IsHomogeneousOfDegree (tensorPart 𝒜 𝒜) 𝒜 d) :
    (Z.map (Hom.mk pants)).hom.IsHomogeneousOfDegree (Z.obj (circle.sum circle)).part
      (Z.obj circle).part d := by
  obtain ⟨-, -, -, φ, hφ, hφ', hh⟩ := id h
  intro n x hx
  have h1 := LinearMap.congr_fun hh.map_mul ((δ Z.toFunctor circle circle).hom x)
  change φ ((Z.map (Hom.mk pants)).hom
    (((δ Z.toFunctor circle circle) ≫ μ Z.toFunctor circle circle).hom x)) = _ at h1
  rw [Functor.Monoidal.δ_μ] at h1
  change φ ((Z.map (Hom.mk pants)).hom x) = _ at h1
  have h2 := hφ' _ _ (hd _ _ (isHomogeneousOfDegree_map hφ hφ _ _
    (comultiplicationComparison_degree_zero h circle circle n x hx)))
  simp only [add_zero] at h2
  rw [φ.eq_symm_apply.2 h1]
  exact h2

/-- The disc has the degree of the unit. -/
theorem disc_degree (h : Z.IsGradedTheoryOf 𝒜) {d : ℤ}
    (hd : (Algebra.linearMap R A).IsHomogeneousOfDegree (unitPart R) 𝒜 d) :
    (Z.map (Hom.mk disc)).hom.IsHomogeneousOfDegree
      (Z.obj (ClosedOrientedManifold.empty 1)).part (Z.obj circle).part d := by
  obtain ⟨-, -, -, φ, hφ, hφ', hh⟩ := id h
  intro n x hx
  have h1 := LinearMap.congr_fun hh.map_unit ((η Z.toFunctor).hom x)
  change φ ((Z.map (Hom.mk disc)).hom ((η Z.toFunctor ≫ ε Z.toFunctor).hom x)) = _ at h1
  rw [Functor.Monoidal.η_ε] at h1
  change φ ((Z.map (Hom.mk disc)).hom x) = _ at h1
  have h2 := hφ' _ _ (hd _ _ (counitComparison_degree_zero h n x hx))
  simp only [add_zero] at h2
  rw [φ.eq_symm_apply.2 h1]
  exact h2

/-- The reversed pair of pants has the degree of the coproduct. -/
theorem copants_degree (h : Z.IsGradedTheoryOf 𝒜) {d : ℤ}
    (hd : (Coalgebra.comul (R := R) (A := A)).IsHomogeneousOfDegree 𝒜 (tensorPart 𝒜 𝒜) d) :
    (Z.map (Hom.mk copants)).hom.IsHomogeneousOfDegree (Z.obj circle).part
      (Z.obj (circle.sum circle)).part d := by
  obtain ⟨-, hμ, -, φ, hφ, hφ', hh⟩ := id h
  intro n x hx
  have h1 := LinearMap.congr_fun hh.map_comul x
  let E := TensorProduct.congr φ φ
  have h3 : E.symm (Coalgebra.comul (R := R) (φ x)) = Z.forgetGrading.circleComul x :=
    (congrArg E.symm h1).trans (E.symm_apply_apply _)
  have h2 := hμ circle circle _ _ (isHomogeneousOfDegree_map hφ' hφ' _ _ (hd _ _ (hφ n x hx)))
  have h4 : TensorProduct.map φ.symm.toLinearMap φ.symm.toLinearMap
      (Coalgebra.comul (R := R) (φ x)) =
        (δ Z.toFunctor circle circle).hom ((Z.map (Hom.mk copants)).hom x) :=
    h3.trans (circleComul_forgetGrading Z x)
  rw [LinearEquiv.coe_coe, h4] at h2
  change ((δ Z.toFunctor circle circle ≫ μ Z.toFunctor circle circle).hom
    ((Z.map (Hom.mk copants)).hom x)) ∈ _ at h2
  rw [Functor.Monoidal.δ_μ] at h2
  simp only [add_zero] at h2
  exact h2

/-- The reversed disc has the degree of the counit. -/
theorem cap_degree (h : Z.IsGradedTheoryOf 𝒜) {d : ℤ}
    (hd : (Coalgebra.counit (R := R) (A := A)).IsHomogeneousOfDegree 𝒜 (unitPart R) d) :
    (Z.map (Hom.mk cap)).hom.IsHomogeneousOfDegree (Z.obj circle).part
      (Z.obj (ClosedOrientedManifold.empty 1)).part d := by
  obtain ⟨hε, -, -, φ, hφ, hφ', hh⟩ := id h
  intro n x hx
  have h1 : Coalgebra.counit (R := R) (φ x) =
      (η Z.toFunctor).hom ((Z.map (Hom.mk cap)).hom x) :=
    (LinearMap.congr_fun hh.map_counit x).trans (circleCounit_forgetGrading Z x)
  have h2 := hε _ _ (hd _ _ (hφ n x hx))
  rw [LinearEquiv.coe_coe, h1] at h2
  change ((η Z.toFunctor ≫ ε Z.toFunctor).hom ((Z.map (Hom.mk cap)).hom x)) ∈ _ at h2
  rw [Functor.Monoidal.η_ε] at h2
  simp only [add_zero] at h2
  exact h2

/-- If product, unit, coproduct and counit have degree `0` then so has the map of every bordism:
the theory lands in the graded modules with the maps of degree `0`. -/
theorem map_degree_zero (h : Z.IsGradedTheoryOf 𝒜)
    (h₁ : (LinearMap.mul' R A).IsHomogeneousOfDegree (tensorPart 𝒜 𝒜) 𝒜 0)
    (h₂ : (Algebra.linearMap R A).IsHomogeneousOfDegree (unitPart R) 𝒜 0)
    (h₃ : (Coalgebra.comul (R := R) (A := A)).IsHomogeneousOfDegree 𝒜 (tensorPart 𝒜 𝒜) 0)
    (h₄ : (Coalgebra.counit (R := R) (A := A)).IsHomogeneousOfDegree 𝒜 (unitPart R) 0)
    {M N : ClosedOrientedManifold 1} (W : BordismB M N) :
    (Z.map (Hom.mk W)).hom.IsHomogeneousOfDegree (Z.obj M).part (Z.obj N).part 0 := by
  induction generated W with
  | equiv e _ ih => rwa [← Hom.mk_eq_mk e]
  | glue hX _ _ ih₁ ih₂ =>
    rw [← Hom.mk_comp_mk_eq_of_isGluing hX]
    change (Z.map (Hom.mk _ ≫ Hom.mk _)).hom.IsHomogeneousOfDegree _ _ 0
    rw [Z.map_comp]
    have := ih₁.comp ih₂
    rw [add_zero] at this
    exact this
  | @sum M N M' N' W W' _ _ ih ih' =>
    have e : Z.map (Hom.mk (W.sum W')) = δ Z.toFunctor M M' ≫
        (Z.map (Hom.mk W) ⊗ₘ Z.map (Hom.mk W')) ≫ μ Z.toFunctor N N' :=
      Functor.Monoidal.map_tensor Z.toFunctor (Hom.mk W) (Hom.mk W')
    rw [e]
    have := (comultiplicationComparison_degree_zero h M M').comp
      ((isHomogeneousOfDegree_map ih ih').comp (h.2.1 N N'))
    simp only [add_zero] at this
    exact this
  | ofDiffeo f hf => exact h.2.2.1 _ _ f hf
  | disc => exact disc_degree h h₂
  | cap => exact cap_degree h h₄
  | pants => exact pants_degree h h₁
  | copants => exact copants_degree h h₃

/-- Forgetting the grading gives a theory with the algebra `A` on the circle, the notion of the
theory of an ungraded Frobenius algebra. -/
theorem hasCircleAlgebra (h : Z.IsGradedTheoryOf 𝒜) :
    Z.forgetGrading.HasCircleAlgebra A Coalgebra.counit := by
  obtain ⟨-, -, -, φ, -, -, hφ⟩ := h
  exact ⟨φ, fun x y => LinearMap.congr_fun hφ.map_mul (x ⊗ₜ[R] y),
    (LinearMap.congr_fun hφ.map_unit 1).trans (map_one (algebraMap R A)),
    fun x => (LinearMap.congr_fun hφ.map_counit x).symm⟩

/-- The coproduct of a commutative Frobenius algebra with an associated theory is
cocommutative. -/
theorem comm_comul (h : Z.IsGradedTheoryOf 𝒜) (a : A) :
    TensorProduct.comm R A A (Coalgebra.comul (R := R) a) = Coalgebra.comul (R := R) a := by
  obtain ⟨-, -, -, φ, -, -, hφ⟩ := h
  exact LinearMap.congr_fun (comm_comp_comul_of_isHom (Z := Z.forgetGrading) φ hφ) a

/-- The closed surface of genus `g` goes to `ε ((m ∘ Δ)^g (ι 1))`. -/
theorem closedSurface (h : Z.IsGradedTheoryOf 𝒜) (g : ℕ) :
    Z.forgetGrading.circleCounit
        (((Z.forgetGrading.circleMul ∘ₗ Z.forgetGrading.circleComul) ^ g)
          (Z.forgetGrading.circleUnit 1)) =
      Coalgebra.counit (((LinearMap.mul' R A ∘ₗ Coalgebra.comul) ^ g) (1 : A)) := by
  obtain ⟨-, -, -, φ, -, -, hφ⟩ := h
  rw [circleCounit_handle_pow_of_isHom (Z := Z.forgetGrading) φ hφ, Algebra.linearMap_apply,
    map_one (algebraMap R A)]

/-- The exchange of two circles goes to the exchange of the factors, without sign. -/
theorem map_braiding (Z : TQFT 1 (HomogeneousModuleCat R)) (x y : (Z.obj circle).carrier) :
    (Z.map (β_ circle circle).hom).hom ((μ Z.toFunctor circle circle).hom (x ⊗ₜ[R] y)) =
      (μ Z.toFunctor circle circle).hom (y ⊗ₜ[R] x) :=
  LinearMap.congr_fun
    (congrArg Hom.hom (Functor.LaxBraided.braided (F := Z.toFunctor) circle circle)) (x ⊗ₜ[R] y)

/-- The cylinder over the circle goes to the identity. -/
theorem map_cylinder (Z : TQFT 1 (HomogeneousModuleCat R)) (x : (Z.obj circle).carrier) :
    (Z.map (Hom.mk (cylinder circle))).hom x = x := by
  rw [show (Hom.mk (cylinder circle) : circle ⟶ circle) = 𝟙 circle from rfl, Z.map_id]
  rfl

/-! ### Uniqueness -/

/-- Any two theories associated to the same graded algebra are isomorphic as theories in graded
modules, by isomorphisms of degree `0`; so the choice in the definition is harmless. -/
theorem nonempty_iso {Z' : TQFT 1 (HomogeneousModuleCat R)} (h : Z.IsGradedTheoryOf 𝒜)
    (h' : Z'.IsGradedTheoryOf 𝒜) : Nonempty (Z ≅ Z') := by
  obtain ⟨hε, hμ, hf, φ, hφ, -, hh⟩ := id h
  obtain ⟨hε', hμ', hf', φ', -, hφ', hh'⟩ := id h'
  let ψ : (Z.forgetGrading).obj circle ≃ₗ[R] (Z'.forgetGrading).obj circle := φ.trans φ'.symm
  have hψ : FrobeniusAlgebra.IsHom Z.forgetGrading.circleMul Z.forgetGrading.circleUnit
      Z.forgetGrading.circleComul Z.forgetGrading.circleCounit Z'.forgetGrading.circleMul
      Z'.forgetGrading.circleUnit Z'.forgetGrading.circleComul Z'.forgetGrading.circleCounit
      ψ.toLinearMap := by
    refine isHom_of_linearEquiv ψ ?_ (fun x y => ?_) (fun x => ?_)
    · exact φ'.symm_apply_eq.2
        ((LinearMap.congr_fun hh.map_unit 1).trans (LinearMap.congr_fun hh'.map_unit 1).symm)
    · refine φ'.symm_apply_eq.2 ((LinearMap.congr_fun hh.map_mul (x ⊗ₜ[R] y)).trans
        (Eq.trans ?_ (LinearMap.congr_fun hh'.map_mul (ψ x ⊗ₜ[R] ψ y)).symm))
      exact (congrArg₂ (fun a b => a * b) (φ'.apply_symm_apply (φ x))
        (φ'.apply_symm_apply (φ y))).symm
    · exact (LinearMap.congr_fun hh'.map_counit (ψ x)).symm.trans
        ((congrArg _ (φ'.apply_symm_apply _)).trans (LinearMap.congr_fun hh.map_counit x))
  obtain ⟨τ, hτ, -⟩ :=
    exists_hom_of_compatible fun W => compatible_of_generated hψ (generated W)
  have hgrp := IsGroupoid.all_isIso τ
  let i := asIso τ
  let nat := τ.hom.hom
  have hmon : NatTrans.IsMonoidal nat := τ.hom.isMonoidal
  have hdeg : ∀ M, (nat.app M).hom.IsHomogeneousOfDegree (Z.obj M).part (Z'.obj M).part 0 := by
    have := connectedSpace_circle
    refine ClosedOrientedManifold.induction_on_circles
      (P := fun M => (nat.app M).hom.IsHomogeneousOfDegree (Z.obj M).part (Z'.obj M).part 0)
      circle (fun M N f hfo hM => ?_) ?_ fun N hN => ?_
    · intro n y hy
      let f' : N ⟶ M := Hom.mk (ofDiffeo f.symm (preserves_symm f hfo))
      have e : (Z.map (Hom.mk (ofDiffeo f hfo))).hom ((Z.map f').hom y) = y := by
        have hid : f' ≫ Hom.mk (ofDiffeo f hfo) = 𝟙 N :=
          (ClosedOrientedManifold.isoOfDiffeo f hfo).inv_hom_id
        change ((Z.map f' ≫ Z.map (Hom.mk (ofDiffeo f hfo))).hom y) = y
        rw [← Z.map_comp, hid, Z.map_id]
        rfl
      have h1 := LinearMap.congr_fun
        (congrArg ModuleCat.Hom.hom (nat.naturality (Hom.mk (ofDiffeo f hfo)))) ((Z.map f').hom y)
      have h2 := hf' M N f hfo _ _ (hM _ _ (hf N M f.symm (preserves_symm f hfo) n y hy))
      simp only [add_zero] at h2 ⊢
      exact (congrArg (fun z => (nat.app N).hom z) e).symm.trans h1 ▸ h2
    · intro n y hy
      have e : (ε Z.toFunctor).hom ((η Z.toFunctor).hom y) = y :=
        LinearMap.congr_fun (congrArg Hom.hom (Functor.Monoidal.η_ε Z.toFunctor)) y
      have h1 := LinearMap.congr_fun
        (congrArg ModuleCat.Hom.hom (NatTrans.IsMonoidal.unit (τ := nat)))
        ((η Z.toFunctor).hom y)
      have h2 := hε' _ _ (counitComparison_degree_zero h n y hy)
      simp only [add_zero] at h2 ⊢
      exact (congrArg (fun z => (nat.app (ClosedOrientedManifold.empty 1)).hom z) e).symm.trans
        h1 ▸ h2
    · intro n y hy
      have e : (μ Z.toFunctor circle N).hom ((δ Z.toFunctor circle N).hom y) = y :=
        LinearMap.congr_fun (congrArg Hom.hom (Functor.Monoidal.δ_μ Z.toFunctor circle N)) y
      have h1 := LinearMap.congr_fun
        (congrArg ModuleCat.Hom.hom (NatTrans.IsMonoidal.tensor (τ := nat) circle N))
        ((δ Z.toFunctor circle N).hom y)
      have hc : (nat.app circle).hom.IsHomogeneousOfDegree (Z.obj circle).part
          (Z'.obj circle).part 0 := by
        rw [hτ]
        intro m x hx
        have := hφ' _ _ (hφ m x hx)
        simp only [add_zero] at this ⊢
        exact this
      have h2 := hμ' circle N _ _ (isHomogeneousOfDegree_map hc hN _ _
        (comultiplicationComparison_degree_zero h circle N n y hy))
      simp only [add_zero] at h2 ⊢
      exact (congrArg (fun z => (nat.app (circle.sum N)).hom z) e).symm.trans h1 ▸ h2
  have e₁ : ∀ M x, ((inv τ).hom.hom.app M).hom ((nat.app M).hom x) = x := fun M =>
    LinearMap.congr_fun (congrArg (fun f : Z.forgetGrading ⟶ Z.forgetGrading =>
      (f.hom.hom.app M).hom) (IsIso.hom_inv_id τ))
  have e₂ : ∀ M x, (nat.app M).hom (((inv τ).hom.hom.app M).hom x) = x := fun M =>
    LinearMap.congr_fun (congrArg (fun f : Z'.forgetGrading ⟶ Z'.forgetGrading =>
      (f.hom.hom.app M).hom) (IsIso.inv_hom_id τ))
  have hinv : ∀ M, ((inv τ).hom.hom.app M).hom.IsHomogeneousOfDegree (Z'.obj M).part
      (Z.obj M).part 0 :=
    fun M => inverse_degree_zero (Z.obj M).isInternal (Z'.obj M).isInternal (e₁ M) (e₂ M) (hdeg M)
  exact ⟨InducedCategory.isoMk (LaxMonoidalFunctor.isoOfComponents
    (fun M => ⟨⟨(nat.app M).hom, 0, hdeg M⟩, ⟨((inv τ).hom.hom.app M).hom, 0, hinv M⟩,
      hom_ext (LinearMap.ext (e₁ M)), hom_ext (LinearMap.ext (e₂ M))⟩)
    (fun f => hom_ext (congrArg ModuleCat.Hom.hom (nat.naturality f)))
    (hom_ext (congrArg ModuleCat.Hom.hom (NatTrans.IsMonoidal.unit (τ := nat))))
    fun M N => hom_ext (congrArg ModuleCat.Hom.hom (NatTrans.IsMonoidal.tensor (τ := nat) M N)))⟩

/-- The theory of the definition is, up to isomorphism, the only associated one. -/
theorem nonempty_iso_gradedFrobeniusTheory [FrobeniusAlgebra R A] (h𝒜 : DirectSum.IsInternal 𝒜)
    (hs : IsHomogeneousStructure 𝒜) (h : Z.IsGradedTheoryOf 𝒜) :
    Nonempty (Z ≅ gradedFrobeniusTheory R A 𝒜 h𝒜 hs) :=
  nonempty_iso h (gradedFrobeniusTheory_spec R A 𝒜 h𝒜 hs)

end General

/-! ### Khovanov's algebra -/

section Khovanov

open DualNumber

/-- Khovanov's four maps are homogeneous for the grading with `1` in degree `1` and `ε` in
degree `-1`. -/
theorem isHomogeneousStructure_khovanov (R : Type u) [CommRing R] :
    letI := KhovanovB.coalgebra R
    haveI := frobeniusAlgebra_khovanov R
    IsHomogeneousStructure (khovanovGrading R) := by
  let _ := KhovanovB.coalgebra R
  have := frobeniusAlgebra_khovanov R
  obtain ⟨h1, h2, h3, h4⟩ := khovanov_homogeneous R
  refine ⟨isInternal_khovanovGrading R, ⟨-1, isHomogeneousOfDegree_tensorPart h1⟩, ⟨1, fun n r hr => ?_⟩, ⟨-1, h3⟩,
    ⟨1, fun n a ha => ?_⟩⟩
  · rcases eq_zero_or_of_mem_unitPart hr with rfl | rfl
    · rw [← mul_one r, ← smul_eq_mul, map_smul, zero_add]
      exact Submodule.smul_mem _ r h2
    · simp
  · by_cases hn : n + 1 = 0
    · simp [unitPart, hn]
    · have h5 : (Coalgebra.counit (R := R) (A := R[ε])) a = 0 := h4 n a ha hn
      rw [h5]
      exact zero_mem _

/-- Khovanov's theory: the pair of pants has degree `-1`. -/
theorem khovanov_pants_degree (R : Type u) [CommRing R] :
    letI := KhovanovB.coalgebra R
    ∀ Z : TQFT 1 (HomogeneousModuleCat R), Z.IsGradedTheoryOf (khovanovGrading R) →
      (Z.map (Hom.mk pants)).hom.IsHomogeneousOfDegree (Z.obj (circle.sum circle)).part
        (Z.obj circle).part (-1) := by
  let _ := KhovanovB.coalgebra R
  exact fun Z h =>
    pants_degree h (isHomogeneousOfDegree_tensorPart (khovanov_homogeneous R).1)

/-- Khovanov's theory does not land in the maps of degree `0`: the pair of pants has no degree
but `-1`. -/
theorem khovanov_pants_degree_unique (R : Type u) [CommRing R] [Nontrivial R] :
    letI := KhovanovB.coalgebra R
    ∀ Z : TQFT 1 (HomogeneousModuleCat R), Z.IsGradedTheoryOf (khovanovGrading R) → ∀ d,
      (Z.map (Hom.mk pants)).hom.IsHomogeneousOfDegree (Z.obj (circle.sum circle)).part
        (Z.obj circle).part d → d = -1 := by
  let _ := KhovanovB.coalgebra R
  rintro Z ⟨-, hμ, -, φ, hφ, hφ', hh⟩ d hd
  have h1 := hφ' 1 1 (one_mem_khovanovGrading R)
  have h2 := hφ _ _ (hd _ _ (hμ circle circle _ _ (tmul_mem_tensorPart h1 h1)))
  have e := LinearMap.congr_fun hh.map_mul (φ.symm 1 ⊗ₜ[R] φ.symm 1)
  change φ ((Z.map (Hom.mk pants)).hom ((μ Z.toFunctor circle circle).hom
    (φ.symm 1 ⊗ₜ[R] φ.symm 1))) = φ (φ.symm 1) * φ (φ.symm 1) at e
  rw [LinearEquiv.apply_symm_apply, mul_one] at e
  simp only [LinearEquiv.coe_coe] at h2
  rw [e] at h2
  by_contra hne
  exact one_ne_zero ((mem_khovanovGrading_iff.1 h2).1 (by omega))

/-- Khovanov's theory exists, over `ℤ[c]` for example, and gives `0` on the sphere and `2` on
the torus. -/
theorem khovanov_values (R : Type u) [CommRing R] :
    letI := KhovanovB.coalgebra R
    haveI := frobeniusAlgebra_khovanov R
    let Z := (gradedFrobeniusTheory R R[ε] (khovanovGrading R) (isInternal_khovanovGrading R)
      (isHomogeneousStructure_khovanov R)).forgetGrading
    Z.circleCounit (Z.circleUnit 1) = 0 ∧
      Z.circleCounit (Z.circleMul (Z.circleComul (Z.circleUnit 1))) = 2 := by
  let _ := KhovanovB.coalgebra R
  have := frobeniusAlgebra_khovanov R
  intro Z
  have hs := gradedFrobeniusTheory_spec R R[ε] _ (isInternal_khovanovGrading R)
    (isHomogeneousStructure_khovanov R)
  have h0 : Z.circleCounit (Z.circleUnit 1) = KhovanovB.counit R 1 := closedSurface hs 0
  have h1 : Z.circleCounit (Z.circleMul (Z.circleComul (Z.circleUnit 1))) =
      KhovanovB.counit R (LinearMap.mul' R R[ε] (KhovanovB.comul R 1)) := closedSurface hs 1
  refine ⟨h0.trans KhovanovB.counit_one, h1.trans ?_⟩
  simp [KhovanovB.comul_apply, KhovanovB.counit_apply, one_add_one_eq_two]

/-- What fails: Khovanov's theory is not associated to the same algebra with all degrees
negated. -/
theorem not_isGradedTheoryOf_neg (R : Type u) [CommRing R] [Nontrivial R] :
    letI := KhovanovB.coalgebra R
    haveI := frobeniusAlgebra_khovanov R
    ¬ (gradedFrobeniusTheory R R[ε] (khovanovGrading R) (isInternal_khovanovGrading R)
        (isHomogeneousStructure_khovanov R)).IsGradedTheoryOf
          fun i => khovanovGrading R (-i) := by
  let _ := KhovanovB.coalgebra R
  have := frobeniusAlgebra_khovanov R
  intro hneg
  have hmul : (LinearMap.mul' R R[ε]).IsHomogeneousOfDegree
      (tensorPart (fun i => khovanovGrading R (-i)) fun i => khovanovGrading R (-i))
      (fun i => khovanovGrading R (-i)) 1 := by
    refine isHomogeneousOfDegree_tensorPart fun i j a ha b hb => ?_
    rw [show -(i + j + 1) = -i + -j + -1 by omega]
    exact (khovanov_homogeneous R).1 _ _ a ha b hb
  have := khovanov_pants_degree_unique R _
    (gradedFrobeniusTheory_spec R R[ε] _ (isInternal_khovanovGrading R)
      (isHomogeneousStructure_khovanov R)) 1
    (pants_degree hneg hmul)
  omega

end Khovanov

/-! ### Khovanov's algebra with the parameter `c` -/

section Deformed

open DualNumber

variable (R : Type u) [CommRing R] (c : R)

/-- The counit `1 ↦ -c`, `X ↦ 1` of Khovanov's algebra with the parameter `c`. -/
def deformedCounit : R[ε] →ₗ[R] R :=
  TrivSqZeroExt.sndHom R R - c • (TrivSqZeroExt.fstHom R R R).toLinearMap

/-- The copairing `1 ⊗ X + X ⊗ (1 + c X)` recovers every element from the counit. -/
theorem deformed_left (a : R[ε]) :
    ∑ i : Fin 2, deformedCounit R c (a * ![(1 : R[ε]), ε] i) •
      ![(ε : R[ε]), 1 + c • ε] i = a := by
  ext <;> simp [deformedCounit, Fin.sum_univ_two]
  all_goals ring

/-- The copairing recovers every element from the counit on the other side. -/
theorem deformed_right (a : R[ε]) :
    ∑ i : Fin 2, deformedCounit R c (![(ε : R[ε]), 1 + c • ε] i * a) •
      ![(1 : R[ε]), ε] i = a := by
  ext <;> simp [deformedCounit, Fin.sum_univ_two]

/-- The coalgebra structure of Khovanov's algebra with the parameter `c`: the coproduct sends
`1` to `1 ⊗ X + X ⊗ 1 + c X ⊗ X` and `X` to `X ⊗ X`. -/
@[reducible]
noncomputable def deformedCoalgebra : Coalgebra R R[ε] :=
  Frobenius.coalgebraOfCopairing (deformedCounit R c) Finset.univ _ _ (deformed_left R c)
    (deformed_right R c)

/-- It is a Frobenius algebra. -/
theorem frobeniusAlgebra_deformed : @FrobeniusAlgebra R R[ε] _ _ _ (deformedCoalgebra R c) :=
  FrobeniusAlgebra.of_copairing _ _ _ _ _ _

/-- The module `A` in degree `0`. -/
def trivialGrading (n : ℤ) : Submodule R R[ε] := if n = 0 then ⊤ else ⊥

/-- The module in degree `0` is graded. -/
theorem isInternal_trivialGrading : DirectSum.IsInternal (trivialGrading R) := by
  refine Soergel.Internal.isInternal_of_proj _ ?_ (fun n => if n = 0 then LinearMap.id else 0)
    (fun n v hv => ?_) (fun i j hij v hv => ?_)
  · exact eq_top_iff.2 (le_iSup_of_le 0 (by simp [trivialGrading]))
  · by_cases hn : n = 0
    · simp [hn]
    · simp only [trivialGrading, hn, if_false, Submodule.mem_bot] at hv
      simp [hv]
  · by_cases hj : j = 0
    · simp [show i ≠ 0 by omega]
    · simp only [trivialGrading, hj, if_false, Submodule.mem_bot] at hv
      simp [hv]

/-- Every linear map between modules in degree `0` has degree `0`: so have the four maps. -/
theorem deformed_degree_zero :
    letI := deformedCoalgebra R c
    (LinearMap.mul' R R[ε]).IsHomogeneousOfDegree
        (tensorPart (trivialGrading R) (trivialGrading R)) (trivialGrading R) 0 ∧
      (Algebra.linearMap R R[ε]).IsHomogeneousOfDegree (unitPart R) (trivialGrading R) 0 ∧
      (Coalgebra.comul (R := R) (A := R[ε])).IsHomogeneousOfDegree (trivialGrading R)
        (tensorPart (trivialGrading R) (trivialGrading R)) 0 ∧
      (Coalgebra.counit (R := R) (A := R[ε])).IsHomogeneousOfDegree (trivialGrading R)
        (unitPart R) 0 := by
  let _ := deformedCoalgebra R c
  have hmem : ∀ x : R[ε], x ∈ trivialGrading R 0 := fun x => by simp [trivialGrading]
  have hzero : ∀ n, n ≠ 0 → ∀ a ∈ trivialGrading R n, a = 0 := fun n hn a ha => by
    simpa [trivialGrading, hn] using ha
  have htop : ∀ x, x ∈ tensorPart (trivialGrading R) (trivialGrading R) 0 := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | tmul a b => simpa using tmul_mem_tensorPart (hmem a) (hmem b)
    | add a b ha hb => exact add_mem ha hb
  refine ⟨isHomogeneousOfDegree_tensorPart fun i j a ha b hb => ?_, fun n r hr => ?_,
    fun n a ha => ?_, fun n a ha => ?_⟩
  · by_cases hi : i = 0
    · by_cases hj : j = 0
      · simp [hi, hj, hmem]
      · simp [hzero j hj b hb]
    · simp [hzero i hi a ha]
  · rcases eq_zero_or_of_mem_unitPart hr with rfl | rfl <;> simp [hmem]
  · by_cases hn : n = 0
    · rw [hn, add_zero]
      exact htop _
    · simp [hzero n hn a ha]
  · by_cases hn : n = 0
    · simp [unitPart, hn]
    · simp [hzero n hn a ha]

/-- The four maps are homogeneous. -/
theorem isHomogeneousStructure_deformed :
    letI := deformedCoalgebra R c
    haveI := frobeniusAlgebra_deformed R c
    IsHomogeneousStructure (trivialGrading R) :=
  letI := deformedCoalgebra R c
  haveI := frobeniusAlgebra_deformed R c
  ⟨isInternal_trivialGrading R, ⟨0, (deformed_degree_zero R c).1⟩, ⟨0, (deformed_degree_zero R c).2.1⟩,
    ⟨0, (deformed_degree_zero R c).2.2.1⟩, ⟨0, (deformed_degree_zero R c).2.2.2⟩⟩

/-- The example of the source, `A = ℤ[c][X]/(X²)`: the theory lands in the maps of degree `0`,
and the sphere has the value `-c` and the torus `2`. -/
theorem khovanov_parameter :
    let R := Polynomial ℤ
    let c : R := Polynomial.X
    letI := deformedCoalgebra R c
    haveI := frobeniusAlgebra_deformed R c
    let Z := gradedFrobeniusTheory R R[ε] (trivialGrading R) (isInternal_trivialGrading R)
      (isHomogeneousStructure_deformed R c)
    (∀ {M N : ClosedOrientedManifold 1} (W : BordismB M N),
      (Z.map (Hom.mk W)).hom.IsHomogeneousOfDegree (Z.obj M).part (Z.obj N).part 0) ∧
    Z.forgetGrading.circleCounit (Z.forgetGrading.circleUnit 1) = -c ∧
      Z.forgetGrading.circleCounit (Z.forgetGrading.circleMul
        (Z.forgetGrading.circleComul (Z.forgetGrading.circleUnit 1))) = 2 := by
  intro R c
  let _ := deformedCoalgebra R c
  have := frobeniusAlgebra_deformed R c
  intro Z
  have hs := gradedFrobeniusTheory_spec R R[ε] _ (isInternal_trivialGrading R)
    (isHomogeneousStructure_deformed R c)
  obtain ⟨h₁, h₂, h₃, h₄⟩ := deformed_degree_zero R c
  refine ⟨fun W => map_degree_zero hs h₁ h₂ h₃ h₄ W, (closedSurface hs 0).trans ?_,
    (closedSurface hs 1).trans ?_⟩
  · change deformedCounit R c 1 = -c
    simp [deformedCounit]
  · rw [pow_one, LinearMap.comp_apply]
    change deformedCounit R c (LinearMap.mul' R R[ε] (Coalgebra.comul (R := R) (1 : R[ε]))) = 2
    rw [FrobeniusAlgebra.comul_apply_of_copairing Finset.univ _ _ (deformed_left R c)]
    simp [deformedCounit, Fin.sum_univ_two, one_add_one_eq_two]

end Deformed

end BordismB.GradedFrobeniusTheorySanity
