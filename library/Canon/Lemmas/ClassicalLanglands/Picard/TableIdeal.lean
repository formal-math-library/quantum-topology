import Canon.Lemmas.ClassicalLanglands.Picard.DivisorInvertible
import Canon.Lemmas.ClassicalLanglands.Picard.FreeQuotient

/-!
# Ideals of tables on a smooth affine curve are invertible

For a Dedekind domain `A` of finite type over an algebraically closed field and every algebra `R`,
an ideal of `R ⊗ A` with quotient free on a given finite family is an invertible module: this
holds for the universal table, and the ideal of a table commutes with change of base. We also
pull a table back to a smaller chart.
-/

open scoped TensorProduct

universe u w

namespace ClassicalLanglands.Picard

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [Algebra k A]
  {ι : Type w} [Fintype ι] [DecidableEq ι] {b : ι → A}

namespace CoordTable

variable {R : Type u} [CommRing R] [Algebra k R] (φ : CoordTable (k := k) b R)

/-- The projection to the ideal of a table along the span of the family. -/
noncomputable def idealProjection : R ⊗[k] A →ₗ[R] φ.ideal where
  toFun x := ⟨x - ∑ i, φ.coords x i ⊗ₜ b i,
    by rw [mem_ideal, map_sub, φ.coords_sum_smul, sub_self]⟩
  map_add' x y := Subtype.ext (by
    simp only [map_add, Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib,
      Submodule.coe_add]
    abel)
  map_smul' c x := Subtype.ext (by
    simp [smul_sub, Finset.smul_sum, TensorProduct.smul_tmul'])

theorem idealProjection_apply_mem {x : R ⊗[k] A} (hx : x ∈ φ.ideal) :
    (φ.idealProjection x : R ⊗[k] A) = x := by
  simp [idealProjection, φ.mem_ideal.1 hx]

/-- Change of base preserves invertibility of the ideal of a table. -/
theorem invertible_ideal_map [Module.Invertible (R ⊗[k] A) φ.ideal] {R' : Type u} [CommRing R']
    [Algebra k R'] (f : R →ₐ[k] R') : Module.Invertible (R' ⊗[k] A) (φ.map f).ideal := by
  let F : R ⊗[k] A →ₐ[k] R' ⊗[k] A := Algebra.TensorProduct.map f (AlgHom.id k A)
  let := F.toRingHom.toAlgebra
  have hF : ∀ x, algebraMap (R ⊗[k] A) (R' ⊗[k] A) x = F x := fun _ ↦ rfl
  have hspan : (φ.map f).ideal = φ.ideal.map F := (φ.ideal_map f).symm
  let j : φ.ideal →ₗ[R ⊗[k] A] (φ.map f).ideal :=
    { toFun := fun x ↦ ⟨F x, hspan ▸ Ideal.mem_map_of_mem F x.2⟩
      map_add' := fun x y ↦ Subtype.ext (map_add F _ _)
      map_smul' := fun c x ↦ Subtype.ext (by
        change F (c * x) = c • F x
        rw [_root_.map_mul, Algebra.smul_def, hF]) }
  let e := j.liftBaseChange (R' ⊗[k] A)
  have hsurj : Function.Surjective e := by
    rintro ⟨y, hy⟩
    suffices ∃ z, (e z : R' ⊗[k] A) = y from
      let ⟨z, hz⟩ := this
      ⟨z, Subtype.ext hz⟩
    rw [hspan] at hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨1 ⊗ₜ ⟨x, hx⟩, by simp [e, j]⟩
    | zero => exact ⟨0, by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨y', rfl⟩ := hy
      obtain ⟨z', rfl⟩ := hz
      exact ⟨y' + z', by simp⟩
    | smul c y _ hy =>
      obtain ⟨y', rfl⟩ := hy
      exact ⟨c • y', by simp⟩
  -- a retraction, defined on all of `R' ⊗ A`
  let T := (R' ⊗[k] A) ⊗[R ⊗[k] A] φ.ideal
  let β : R' →ₗ[k] A →ₗ[k] T := LinearMap.mk₂ k
    (fun r a ↦ (r ⊗ₜ[k] (1 : A)) ⊗ₜ[R ⊗[k] A] (φ.idealProjection (1 ⊗ₜ a)))
    (fun r r' a ↦ by simp [TensorProduct.add_tmul])
    (fun c r a ↦ by rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul'])
    (fun r a a' ↦ by rw [TensorProduct.tmul_add, map_add, TensorProduct.tmul_add])
    (fun c r a ↦ by
      rw [TensorProduct.tmul_smul, LinearMap.map_smul_of_tower, TensorProduct.tmul_smul])
  let P := TensorProduct.lift β
  have hP : ∀ (r : R') (y : R ⊗[k] A), P ((r ⊗ₜ 1) * F y) =
      (r ⊗ₜ[k] (1 : A)) ⊗ₜ[R ⊗[k] A]
        (φ.idealProjection y) := by
    intro r y
    induction y using TensorProduct.induction_on with
    | zero =>
      simp
    | add y z hy hz =>
      rw [map_add, mul_add, map_add, hy, hz, map_add, TensorProduct.tmul_add]
    | tmul r₀ a =>
      have hsc : (r * f r₀) ⊗ₜ[k] (1 : A) = (r₀ ⊗ₜ[k] (1 : A)) • (r ⊗ₜ[k] (1 : A)) := by
        rw [Algebra.smul_def, hF]
        simp [F, mul_comm]
      change P ((r ⊗ₜ 1) * Algebra.TensorProduct.map f (AlgHom.id k A) (r₀ ⊗ₜ a)) = _
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      simp only [P, TensorProduct.lift.tmul, β, LinearMap.mk₂_apply, AlgHom.id_apply]
      rw [hsc, TensorProduct.smul_tmul]
      congr 1
      refine Subtype.ext ?_
      rw [show r₀ ⊗ₜ[k] a = r₀ • ((1 : R) ⊗ₜ[k] a) from by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul]
      simp [Algebra.smul_def]
  have hleft : ∀ z, P (e z : R' ⊗[k] A) = z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' hz hz' => simp [hz, hz']
    | tmul c x =>
      rw [show (e (c ⊗ₜ x) : R' ⊗[k] A) = c * F x from by simp [e, j]]
      induction c using TensorProduct.induction_on with
      | zero => simp
      | add c c' hc hc' => rw [add_mul, map_add, hc, hc', TensorProduct.add_tmul]
      | tmul r a =>
        have h : r ⊗ₜ[k] a = (r ⊗ₜ 1) * F (1 ⊗ₜ a) := by simp [F]
        rw [h, mul_assoc, ← _root_.map_mul, hP, show ((r ⊗ₜ[k] (1 : A)) * F (1 ⊗ₜ a)) =
          ((1 : R) ⊗ₜ[k] a) • (r ⊗ₜ[k] (1 : A)) from by rw [Algebra.smul_def, hF, mul_comm],
          TensorProduct.smul_tmul]
        congr 1
        exact Subtype.ext (φ.idealProjection_apply_mem (Ideal.mul_mem_left _ _ x.2))
  exact Module.Invertible.congr
    (LinearEquiv.ofBijective e ⟨fun z w h ↦ by rw [← hleft z, ← hleft w, h], hsurj⟩)

variable {A' : Type u} [CommRing A'] [Algebra k A'] (i : A' →ₐ[k] A) {b' : ι → A'}

/-- A table on `A` for a family coming from `A'` gives a table on `A'`. -/
def comap (h : ∀ j, i (b' j) = b j) : CoordTable (k := k) b' R where
  toLinearMap := φ.toLinearMap.comp i.toLinearMap
  map_basis j := by simp [h, φ.map_basis]
  map_mul a a' l := by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    rw [_root_.map_mul, φ.map_mul]
    simp only [_root_.map_mul, h]

/-- The ideal of a table pulled back is the inverse image of the ideal. -/
theorem ideal_comap (h : ∀ j, i (b' j) = b j) :
    (φ.comap i h).ideal = φ.ideal.comap (Algebra.TensorProduct.map (AlgHom.id k R) i) := by
  have hc : ∀ x, (φ.comap i h).coords x =
      φ.coords (Algebra.TensorProduct.map (AlgHom.id k R) i x) := fun x ↦ by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul r a => simp [coords_tmul, comap]
  ext x
  rw [Ideal.mem_comap, mem_ideal, mem_ideal, hc]

end CoordTable

section Field

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [Algebra k A]
  [IsDedekindDomain A] [Algebra.FiniteType k A] {ι : Type u} [Fintype ι] [DecidableEq ι]
  {b : ι → A} {R : Type u} [CommRing R] [Algebra k R]

/-- On a smooth affine curve the ideal of every table is an invertible module. -/
theorem CoordTable.invertible_ideal (hA : ¬ Module.Finite k A) (φ : CoordTable (k := k) b R) :
    Module.Invertible (R ⊗[k] A) φ.ideal := by
  have := CoordRing.finiteType (k := k) (b := b)
  let φ₀ := CoordRing.universalTable k b
  let I := FreeQuotient.tableEquiv b φ₀
  have : Module.Finite (CoordRing k b) ((CoordRing k b ⊗[k] A) ⧸ φ₀.ideal) :=
    Module.Finite.equiv I.equiv
  have : Module.Projective (CoordRing k b) ((CoordRing k b ⊗[k] A) ⧸ φ₀.ideal) :=
    Module.Projective.of_equiv I.equiv
  have := invertible_of_finite_projective_quotient hA φ₀.ideal
  have hφ : φ₀.map (CoordRing.lift φ) = φ :=
    (CoordRing.homEquivTable k b R).apply_symm_apply φ
  rw [← hφ]
  exact φ₀.invertible_ideal_map _

end Field

end ClassicalLanglands.Picard
