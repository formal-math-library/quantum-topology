/-
Bundles associated with torsors on the charts of a curve.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Frames.RowsBaseChange
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Divisor

/-!
# The charts of an associated bundle

For a family of torsors on a two-chart curve the sections of an associated bundle on each chart
are a finite projective module over the polynomials in the coordinate, sitting inside the
sections on the overlap as a chart: they are reached after multiplying by powers of the
coordinate.

* `ClassicalLanglands.BunG.TwoChartTorsor.shift`: multiplication by powers of the coordinate.
* `ClassicalLanglands.BunG.TwoChartTorsor.chart₀`, `ClassicalLanglands.BunG.TwoChartTorsor.chart₁`:
  the two charts.
-/

noncomputable section

open Polynomial TensorProduct
open ClassicalLanglands.DetCohomology.Lattice (IsChart)
open ClassicalLanglands.Picard (IsLocalChart TwoChartCurve exists_basis_aeval_tensor projective_trans)

universe u

namespace ClassicalLanglands.BunG

open HopfAlgebra (AffineTorsor)

/-- A finite projective module on a chart finite over the polynomials in a coordinate is a chart
of the module on the overlap. -/
theorem exists_isChart {k R A₀ B M₀ M : Type u} [Field k] [CommRing R] [Algebra k R]
    [CommRing A₀] [IsDomain A₀] [Algebra k A₀] [CommRing B] [Algebra R B]
    [AddCommGroup M₀] [Module (R ⊗[k] A₀) M₀] [Module R M₀] [IsScalarTower R (R ⊗[k] A₀) M₀]
    [Module.Finite (R ⊗[k] A₀) M₀] [Module.Projective (R ⊗[k] A₀) M₀]
    [AddCommGroup M] [Module B M] [Module R M] {t : A₀}
    (hfin : (aeval t : k[X] →ₐ[k] A₀).toRingHom.Finite) (ht : Transcendental k t)
    {r : R ⊗[k] A₀ →ₐ[R] B} {v : Bˣ} {ι : M₀ →ₗ[R] M} (h : IsLocalChart r v ι)
    (hv : r (1 ⊗ₜ t) = v) (σ : M ≃ₗ[R] M)
    (hσ : ∀ (j : ℕ) m, (σ ^ (j : ℤ)) m = (v : B) ^ j • m) :
    ∃ (_ : Module R[X] M₀) (_ : IsScalarTower R R[X] M₀),
      Module.Finite R[X] M₀ ∧ Module.Projective R[X] M₀ ∧ IsChart σ ι := by
  let := (aeval (R := R) ((1 : R) ⊗ₜ[k] t)).toRingHom.toAlgebra
  obtain ⟨d, ⟨b⟩⟩ := exists_basis_aeval_tensor hfin ht R
  have : Module.Free R[X] (R ⊗[k] A₀) := Module.Free.of_basis b
  have : Module.Finite R[X] (R ⊗[k] A₀) := Module.Finite.of_basis b
  let : Module R[X] M₀ := Module.compHom M₀ (aeval (R := R) ((1 : R) ⊗ₜ[k] t)).toRingHom
  have hsmul : ∀ (f : R[X]) (p : M₀), f • p = aeval ((1 : R) ⊗ₜ[k] t) f • p := fun _ _ ↦ rfl
  have : IsScalarTower R[X] (R ⊗[k] A₀) M₀ := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower R R[X] M₀ := IsScalarTower.of_algebraMap_smul fun a p ↦ by
    rw [hsmul, Polynomial.algebraMap_eq, aeval_C, IsScalarTower.algebraMap_smul]
  refine ⟨_, ‹_›, Module.Finite.trans (R ⊗[k] A₀) M₀, projective_trans (B := R ⊗[k] A₀),
    ⟨fun p ↦ ?_, h.injective, fun m ↦ ?_⟩⟩
  · rw [hsmul, aeval_X, h.map_smul, hv]
    simpa using (hσ 1 (ι p)).symm
  · obtain ⟨j, hj⟩ := h.exists_pow m
    exact ⟨j, by rwa [hσ]⟩

attribute [local instance] AffineTorsor.rowsModule

variable {k H R A₀ A : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing A₀] [Algebra k A₀] [CommRing A] [Algebra k A] {n : ℕ} {c : Fin n → Fin n → H}
  {P₀ : AffineTorsor k H (R ⊗[k] A₀)} {P : AffineTorsor k H (R ⊗[k] A)}
  {r : R ⊗[k] A₀ →ₐ[R] R ⊗[k] A}

variable (c) in
/-- Restriction of the sections from a chart, linear over the parameters. -/
def _root_.HopfAlgebra.AffineTorsor.Hom.rowsRestrict (f : AffineTorsor.Hom (r.restrictScalars k) P₀ P) :
    P₀.rows c →ₗ[R] P.rows c where
  toFun := f.mapRows
  map_add' := map_add f.mapRows
  map_smul' a v := (f.mapRows_smul _ v).trans
    (congrArg (fun b ↦ b • f.mapRows v) (r.commutes a))

/-- The sections of an associated bundle on a chart lie in those on the overlap as on a chart. -/
theorem _root_.HopfAlgebra.AffineTorsor.Hom.isLocalChart (f : AffineTorsor.Hom (r.restrictScalars k) P₀ P)
    (hc : FDComod.IsComatrix (k := k) c) {v : (R ⊗[k] A)ˣ} (hr : Function.Injective r)
    (ht : ∃ t, r t = v) (hpow : ∀ x, ∃ j : ℕ, (v : R ⊗[k] A) ^ j * x ∈ r.range) :
    IsLocalChart r v (f.rowsRestrict c) := by
  let : Algebra (R ⊗[k] A₀) (R ⊗[k] A) := r.toRingHom.toAlgebra
  let : Algebra (R ⊗[k] A₀) P :=
    ((algebraMap (R ⊗[k] A) P).comp r.toRingHom).toAlgebra
  have : IsScalarTower (R ⊗[k] A₀) (R ⊗[k] A) P := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let g : P₀.rows c →ₗ[R ⊗[k] A₀] P.rows c :=
    { toFun := f.mapRows
      map_add' := map_add f.mapRows
      map_smul' := fun b v ↦ (f.mapRows_smul b v).trans (algebraMap_smul (R ⊗[k] A) b _) }
  have hbij := f.bijective_liftBaseChange_rows (fun _ ↦ rfl) hc g fun _ ↦ rfl
  have : Module.Projective (R ⊗[k] A₀) (P₀.rows c) := P₀.isTorsor.projective_equivariantRows hc
  refine ⟨fun a p ↦ f.mapRows_smul a p, fun p q hpq ↦ ?_, fun m ↦ ?_, ht, hpow⟩
  · have h₁ := Module.Flat.rTensor_preserves_injective_linearMap (M := P₀.rows c)
      (Algebra.linearMap (R ⊗[k] A₀) (R ⊗[k] A)) hr
    refine (TensorProduct.lid (R ⊗[k] A₀) (P₀.rows c)).symm.injective (h₁ (hbij.1 ?_))
    simpa [g, AffineTorsor.Hom.rowsRestrict] using hpq
  · obtain ⟨z, rfl⟩ := hbij.2 m
    obtain ⟨t, ht⟩ := ht
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, 0, by simp⟩
    | tmul x p =>
      obtain ⟨j, a, ha⟩ := hpow x
      exact ⟨j, a • p, (f.mapRows_smul a p).trans ((congrArg (fun b ↦ b • f.mapRows p) ha).trans
        (by simp [g, mul_smul]))⟩
    | add x y hx hy =>
      obtain ⟨a, p, hp⟩ := hx
      obtain ⟨b, q, hq⟩ := hy
      refine ⟨a + b, t ^ b • p + t ^ a • q, ?_⟩
      have hsmul : ∀ (e : ℕ) w, f.rowsRestrict c (t ^ e • w) =
          (v : R ⊗[k] A) ^ e • f.rowsRestrict c w := fun e w ↦
        (f.mapRows_smul _ w).trans (by rw [AlgHom.restrictScalars_apply, map_pow, ht]; rfl)
      rw [map_add, map_add, hsmul, hsmul, hp, hq, smul_smul, smul_smul, smul_add, pow_add,
        mul_comm ((v : R ⊗[k] A) ^ b)]

namespace TwoChartTorsor

variable {C : TwoChartCurve k} (c) (T : TwoChartTorsor H C R)

/-- Multiplication by powers of a unit on the sections over the overlap. -/
def shift : (R ⊗[k] C.A)ˣ →* (T.P.rows c ≃ₗ[R] T.P.rows c) :=
  haveI := T.P.isScalarTower_rows (c := c)
  DistribMulAction.toModuleAut R (T.P.rows c)

/-- The value of `shift`. -/
theorem shift_apply (v : (R ⊗[k] C.A)ˣ) (x : T.P.rows c) :
    T.shift c v x = (v : R ⊗[k] C.A) • x :=
  rfl

/-- The natural powers of `shift`. -/
theorem shift_pow_apply (v : (R ⊗[k] C.A)ˣ) (j : ℕ) (x : T.P.rows c) :
    (T.shift c v ^ (j : ℤ)) x = (v : R ⊗[k] C.A) ^ j • x := by
  rw [zpow_natCast, ← map_pow, shift_apply, Units.val_pow_eq_pow_val]

variable {c}

/-- The first chart of an associated bundle. -/
theorem chart₀ (hc : FDComod.IsComatrix (k := k) c) :
    ∃ (_ : Module R[X] (T.P₀.rows c)) (_ : IsScalarTower R R[X] (T.P₀.rows c)),
      Module.Finite R[X] (T.P₀.rows c) ∧ Module.Projective R[X] (T.P₀.rows c) ∧
        IsChart (T.shift c (C.coord R)) (T.ι₀.rowsRestrict c) :=
  have := T.P₀.isScalarTower_rows (c := c)
  have : Module.Finite (R ⊗[k] C.A₀) (T.P₀.rows c) := T.P₀.isTorsor.finite_equivariantRows hc
  have : Module.Projective (R ⊗[k] C.A₀) (T.P₀.rows c) :=
    T.P₀.isTorsor.projective_equivariantRows hc
  exists_isChart C.finite₀ C.transcendental₀
    (T.ι₀.isLocalChart hc (C.res₀_injective R) ⟨_, C.res₀_tmul_t R⟩ (C.exists_pow_res₀ R))
    (C.res₀_tmul_t R) _ (T.shift_pow_apply c _)

/-- The second chart of an associated bundle. -/
theorem chart₁ (hc : FDComod.IsComatrix (k := k) c) :
    ∃ (_ : Module R[X] (T.P₁.rows c)) (_ : IsScalarTower R R[X] (T.P₁.rows c)),
      Module.Finite R[X] (T.P₁.rows c) ∧ Module.Projective R[X] (T.P₁.rows c) ∧
        IsChart (T.shift c (C.coord R)).symm (T.ι₁.rowsRestrict c) :=
  have := T.P₁.isScalarTower_rows (c := c)
  have : Module.Finite (R ⊗[k] C.A₁) (T.P₁.rows c) := T.P₁.isTorsor.finite_equivariantRows hc
  have : Module.Projective (R ⊗[k] C.A₁) (T.P₁.rows c) :=
    T.P₁.isTorsor.projective_equivariantRows hc
  have hsymm : (T.shift c (C.coord R)).symm = T.shift c (C.coord R)⁻¹ := by
    rw [map_inv]; rfl
  hsymm ▸ exists_isChart C.finite₁ C.transcendental₁
    (T.ι₁.isLocalChart hc (C.res₁_injective R) ⟨_, C.res₁_tmul_s R⟩ (C.exists_pow_res₁ R))
    (C.res₁_tmul_s R) _ (T.shift_pow_apply c _)

/-- The sections over the overlap are projective over the parameters. -/
theorem projective_overlap (hc : FDComod.IsComatrix (k := k) c) :
    Module.Projective R (T.P.rows c) :=
  have := T.P.isScalarTower_rows (c := c)
  have : Module.Projective (R ⊗[k] C.A) (T.P.rows c) := T.P.isTorsor.projective_equivariantRows hc
  projective_trans (B := R ⊗[k] C.A)

end TwoChartTorsor

end ClassicalLanglands.BunG
