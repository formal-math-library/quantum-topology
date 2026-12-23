import Canon.AlgebraicGeometry.IndScheme.LoopSpace
import Canon.Lemmas.AlgebraicGeometry.SpecDerivation
import Canon.Lemmas.ComplementaryLemmas.PeriodRing.AdicDerivation
import Mathlib.RingTheory.AdicCompletion.Completeness

/-!
# The connection of the formal disc along the curve

A vector field `ξ` on `X = Spec B` acts on `X × Spec R` as `ξ ⊗ 1`: it differentiates along `X` and
treats the functions on `Spec R` as constants. This action extends to the completion `O(D_x)` along
the graphs of `R`-points `x_i` of `X` and, by the quotient rule, to the functions on the punctured
disc. Both become `D_X`-algebras.

## Main definitions

* `AlgebraicGeometry.MeromorphicJets.discConnection`: the connection of the disc.
* `AlgebraicGeometry.MeromorphicJets.puncturedDiscConnection`: that of the punctured disc.

## Main results

* `AlgebraicGeometry.MeromorphicJets.eq_discConnection`: the connection of the disc is the only one
  that treats the functions on `Spec R` as constants.
* `AlgebraicGeometry.MeromorphicJets.eq_puncturedDiscConnection`: the same for the punctured disc.
-/

noncomputable section

universe u

open scoped TensorProduct

namespace AlgebraicGeometry

variable {k B : Type u} [CommRing k] [CommRing B] [Algebra k B]

/-- The vector field `ξ ⊗ 1` on `X × Spec R`, for a vector field `ξ` on `X = Spec B`: the derivation
of `B ⊗ R` that extends `ξ` and is zero on `R`. -/
def fieldAlong (R : Type u) [CommRing R] [Algebra k R] (ξ : Derivation k B B) :
    Derivation k (B ⊗[k] R) (B ⊗[k] R) :=
  Derivation.mk' (ξ.toLinearMap.rTensor R) fun a b => by
    induction a with
    | zero => simp
    | add a a' h h' => simp only [add_mul, map_add, h, h', smul_add, add_smul]; abel
    | tmul p q =>
      induction b with
      | zero => simp
      | add b b' h h' => simp only [mul_add, map_add, h, h', smul_add, add_smul]; abel
      | tmul p' q' => simp [TensorProduct.add_tmul, mul_comm q']

variable {R : Type u} [CommRing R] [Algebra k R]

@[simp]
theorem fieldAlong_tmul (ξ : Derivation k B B) (b : B) (r : R) :
    fieldAlong R ξ (b ⊗ₜ r) = ξ b ⊗ₜ r := rfl

theorem fieldAlong_add (ξ η : Derivation k B B) (z : B ⊗[k] R) :
    fieldAlong R (ξ + η) z = fieldAlong R ξ z + fieldAlong R η z := by
  induction z with
  | zero => simp
  | add a a' h h' => simp only [map_add, h, h']; abel
  | tmul p q => simp [TensorProduct.add_tmul]

theorem fieldAlong_smul (b : B) (ξ : Derivation k B B) (z : B ⊗[k] R) :
    fieldAlong R (b • ξ) z = b • fieldAlong R ξ z := by
  induction z with
  | zero => simp
  | add a a' h h' => simp only [map_add, h, h', smul_add]
  | tmul p q => simp [TensorProduct.smul_tmul']

theorem fieldAlong_lie (ξ η : Derivation k B B) (z : B ⊗[k] R) :
    fieldAlong R ⁅ξ, η⁆ z =
      fieldAlong R ξ (fieldAlong R η z) - fieldAlong R η (fieldAlong R ξ z) := by
  induction z with
  | zero => simp
  | add a a' h h' => simp only [map_add, h, h']; abel
  | tmul p q => simp [Derivation.commutator_apply, TensorProduct.sub_tmul]

variable (k B) in
/-- The constant `D_X`-scheme `X × Spec A₀`: the algebra `B ⊗ A₀`, with the vector fields on `X`
acting as `ξ ⊗ 1`. -/
def constantDAlgebra (A₀ : Type u) [CommRing A₀] [Algebra k A₀] :
    Algebra.DAlgebra k B (B ⊗[k] A₀) where
  conn :=
    { toFun := fun ξ => (fieldAlong A₀ ξ).toLinearMap
      map_add' := fun ξ η => LinearMap.ext (fieldAlong_add ξ η)
      map_smul' := fun b ξ => LinearMap.ext (fieldAlong_smul b ξ) }
  conn_algebraMap _ _ := rfl
  conn_mul ξ f g := ((fieldAlong A₀ ξ).leibniz f g).trans (by
    rw [smul_eq_mul, smul_eq_mul, add_comm, mul_comm g]; rfl)
  conn_lie ξ η := LinearMap.ext (fieldAlong_lie ξ η)

namespace MeromorphicJets

variable {I : Type*} [Fintype I] (x : I → B →ₐ[k] R)

/-- The vector field `ξ ⊗ 1` on the disc `D_x`: the continuous extension to the completion. -/
def discField (ξ : Derivation k B B) : Derivation k (MultiFormalDisc x) (MultiFormalDisc x) :=
  ComplementaryLemmas.adicDerivation (multiGraphIdeal x) (fieldAlong R ξ)

variable {x}

theorem discField_algebraMap (ξ : Derivation k B B) (a : B ⊗[k] R) :
    discField x ξ (algebraMap _ _ a) = algebraMap _ _ (fieldAlong R ξ a) :=
  ComplementaryLemmas.adicDerivation_of _ _ _

theorem val_discField (ξ : Derivation k B B) {z : MultiFormalDisc x} {n : ℕ} {a : B ⊗[k] R}
    (ha : z.val (n + 1) = Submodule.Quotient.mk a) :
    (discField x ξ z).val n = Submodule.Quotient.mk (fieldAlong R ξ a) :=
  congrArg (ComplementaryLemmas.adicDerivationLevel (multiGraphIdeal x) (fieldAlong R ξ) n) ha

/-- A function on the disc is a function on `X × Spec R` up to any order. -/
theorem exists_val_eq_mk (z : MultiFormalDisc x) (n : ℕ) :
    ∃ a : B ⊗[k] R, ∀ m ≤ n, z.val m = Submodule.Quotient.mk a := by
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (z.val n)
  exact ⟨a, fun m hm => (z.2 hm).symm.trans (congrArg _ ha.symm)⟩

theorem discField_add (ξ η : Derivation k B B) (z : MultiFormalDisc x) :
    discField x (ξ + η) z = discField x ξ z + discField x η z :=
  AdicCompletion.ext fun n => by
    obtain ⟨a, ha⟩ := exists_val_eq_mk z (n + 1)
    exact ((val_discField _ (ha _ le_rfl)).trans
      (congrArg Submodule.Quotient.mk (fieldAlong_add ξ η a))).trans
        (congrArg₂ (· + ·) (val_discField ξ (ha _ le_rfl)) (val_discField η (ha _ le_rfl))).symm

theorem discField_smul (b : B) (ξ : Derivation k B B) (z : MultiFormalDisc x) :
    discField x (b • ξ) z = b • discField x ξ z := by
  rw [Algebra.smul_def]
  refine AdicCompletion.ext fun n => ?_
  obtain ⟨a, ha⟩ := exists_val_eq_mk z (n + 1)
  exact ((val_discField _ (ha _ le_rfl)).trans (congrArg Submodule.Quotient.mk
    ((fieldAlong_smul b ξ a).trans (Algebra.smul_def b _)))).trans
      (congrArg (Ideal.Quotient.mk _ (b ⊗ₜ[k] (1 : R)) * ·) (val_discField ξ (ha _ le_rfl))).symm

theorem discField_lie (ξ η : Derivation k B B) (z : MultiFormalDisc x) :
    discField x ⁅ξ, η⁆ z = discField x ξ (discField x η z) - discField x η (discField x ξ z) :=
  AdicCompletion.ext fun n => by
    obtain ⟨a, ha⟩ := exists_val_eq_mk z (n + 2)
    exact ((val_discField _ (ha _ (Nat.le_succ _))).trans
      (congrArg Submodule.Quotient.mk (fieldAlong_lie ξ η a))).trans
        (congrArg₂ (· - ·) (val_discField ξ (val_discField η (ha _ le_rfl)))
          (val_discField η (val_discField ξ (ha _ le_rfl)))).symm

variable (x) in
/-- The connection of the disc `D_x` along `X`: a vector field on `X` differentiates along `X`, with
the functions on `Spec R` as constants. -/
def discConnection : Algebra.DAlgebra k B (MultiFormalDisc x) where
  conn :=
    { toFun := fun ξ => (discField x ξ).toLinearMap
      map_add' := fun ξ η => LinearMap.ext (discField_add ξ η)
      map_smul' := fun b ξ => LinearMap.ext (discField_smul b ξ) }
  conn_algebraMap ξ b := discField_algebraMap ξ (b ⊗ₜ 1)
  conn_mul ξ f g := ((discField x ξ).leibniz f g).trans (by
    rw [smul_eq_mul, smul_eq_mul, add_comm, mul_comm g]; rfl)
  conn_lie ξ η := LinearMap.ext (discField_lie ξ η)

theorem discConnection_algebraMap (ξ : Derivation k B B) (a : B ⊗[k] R) :
    (discConnection x).conn ξ (algebraMap _ _ a) = algebraMap _ _ (fieldAlong R ξ a) :=
  discField_algebraMap ξ a

variable (x) in
/-- The vector field `ξ ⊗ 1` on the punctured disc `D_x^×`, by the quotient rule. -/
def puncturedDiscField (ξ : Derivation k B B) : MultiPuncturedDisc x →+ MultiPuncturedDisc x :=
  (discField x ξ).localize (multiPoleSubmonoid x)

theorem puncturedDiscField_algebraMap (ξ : Derivation k B B) (f : MultiFormalDisc x) :
    puncturedDiscField x ξ (algebraMap _ _ f) = algebraMap _ _ (discField x ξ f) :=
  Derivation.localize_algebraMap _ _ _

theorem puncturedDiscField_mul (ξ : Derivation k B B) (f g : MultiPuncturedDisc x) :
    puncturedDiscField x ξ (f * g) = f * puncturedDiscField x ξ g + puncturedDiscField x ξ f * g :=
  Derivation.localize_mul _ _ f g

theorem puncturedDiscField_add (ξ η : Derivation k B B) (f : MultiPuncturedDisc x) :
    puncturedDiscField x (ξ + η) f = puncturedDiscField x ξ f + puncturedDiscField x η f :=
  DFunLike.congr_fun (Derivation.eq_of_leibniz (multiPoleSubmonoid x) _
    (puncturedDiscField x ξ + puncturedDiscField x η) (puncturedDiscField_mul _)
    (fun f g => by
      simp only [AddMonoidHom.add_apply, puncturedDiscField_mul]
      ring)
    fun f => by
      simp only [AddMonoidHom.add_apply, puncturedDiscField_algebraMap, discField_add, map_add]) f

theorem puncturedDiscField_smul (b : B) (ξ : Derivation k B B) (f : MultiPuncturedDisc x) :
    puncturedDiscField x (b • ξ) f = b • puncturedDiscField x ξ f :=
  DFunLike.congr_fun (Derivation.eq_of_leibniz (multiPoleSubmonoid x) _
    (b • puncturedDiscField x ξ) (puncturedDiscField_mul _)
    (fun f g => by
      simp only [AddMonoidHom.smul_apply, puncturedDiscField_mul, smul_add, mul_smul_comm,
        smul_mul_assoc])
    fun f => by
      rw [AddMonoidHom.smul_apply, puncturedDiscField_algebraMap, puncturedDiscField_algebraMap,
        discField_smul]
      exact map_smul (IsScalarTower.toAlgHom B (MultiFormalDisc x) _) b _) f

theorem puncturedDiscField_lie (ξ η : Derivation k B B) (f : MultiPuncturedDisc x) :
    puncturedDiscField x ⁅ξ, η⁆ f =
      puncturedDiscField x ξ (puncturedDiscField x η f) -
        puncturedDiscField x η (puncturedDiscField x ξ f) :=
  DFunLike.congr_fun (Derivation.eq_of_leibniz (multiPoleSubmonoid x) _
    ((puncturedDiscField x ξ).comp (puncturedDiscField x η) -
      (puncturedDiscField x η).comp (puncturedDiscField x ξ)) (puncturedDiscField_mul _)
    (fun f g => by
      simp only [AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, puncturedDiscField_mul, map_add]
      ring)
    fun f => by
      simp only [AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, puncturedDiscField_algebraMap,
        discField_lie, map_sub]) f

variable (x) in
/-- The connection of the punctured disc `D_x^×` along `X`: the extension of the connection of the
disc by the quotient rule. -/
def puncturedDiscConnection : Algebra.DAlgebra k B (MultiPuncturedDisc x) where
  conn :=
    { toFun := fun ξ =>
        { puncturedDiscField x ξ with
          map_smul' := fun c f => by
            change puncturedDiscField x ξ (c • f) = c • puncturedDiscField x ξ f
            rw [Algebra.smul_def, Algebra.smul_def, puncturedDiscField_mul,
              IsScalarTower.algebraMap_apply k (MultiFormalDisc x), puncturedDiscField_algebraMap,
              Derivation.map_algebraMap, map_zero, zero_mul, add_zero] }
      map_add' := fun ξ η => LinearMap.ext (puncturedDiscField_add ξ η)
      map_smul' := fun b ξ => LinearMap.ext (puncturedDiscField_smul b ξ) }
  conn_algebraMap ξ b := (puncturedDiscField_algebraMap ξ _).trans
    (congrArg _ ((discConnection x).conn_algebraMap ξ b))
  conn_mul ξ f g := (puncturedDiscField_mul ξ f g).trans (add_comm _ _)
  conn_lie ξ η := LinearMap.ext (puncturedDiscField_lie ξ η)

theorem puncturedDiscConnection_algebraMap (ξ : Derivation k B B) (f : MultiFormalDisc x) :
    (puncturedDiscConnection x).conn ξ (algebraMap _ _ f) =
      algebraMap _ _ ((discConnection x).conn ξ f) :=
  puncturedDiscField_algebraMap ξ f

/-- The connection of the disc is the only one that treats the functions on `Spec R` as constants,
if the ideal of the graphs is finitely generated, as it is on a smooth curve. -/
theorem eq_discConnection (hx : (multiGraphIdeal x).FG)
    (D : Algebra.DAlgebra k B (MultiFormalDisc x))
    (hD : ∀ (ξ : Derivation k B B) (r : R), D.conn ξ (algebraMap (B ⊗[k] R) _ (1 ⊗ₜ r)) = 0)
    (ξ : Derivation k B B) (z : MultiFormalDisc x) :
    D.conn ξ z = (discConnection x).conn ξ z := by
  have h₀ (a : B ⊗[k] R) : D.conn ξ (algebraMap _ _ a) =
      (discConnection x).conn ξ (algebraMap _ _ a) := by
    induction a with
    | zero => rw [map_zero, map_zero, map_zero]
    | add a a' h h' => rw [map_add, map_add, map_add, h, h']
    | tmul b r =>
      have hb : algebraMap (B ⊗[k] R) (MultiFormalDisc x) (b ⊗ₜ r) =
          algebraMap B _ b * algebraMap (B ⊗[k] R) _ (1 ⊗ₜ r) := by
        rw [IsScalarTower.algebraMap_apply B (B ⊗[k] R), ← map_mul]
        simp
      have hr : (discConnection x).conn ξ (algebraMap (B ⊗[k] R) _ (1 ⊗ₜ r)) = 0 := by
        rw [discConnection_algebraMap, fieldAlong_tmul, Derivation.map_one_eq_zero,
          TensorProduct.zero_tmul, map_zero]
      rw [hb, D.conn_mul, D.conn_algebraMap, hD, Algebra.DAlgebra.conn_mul,
        Algebra.DAlgebra.conn_algebraMap, hr]
  let E : MultiFormalDisc x →ₗ[B ⊗[k] R] MultiFormalDisc x :=
    { toFun := fun z => D.conn ξ z - (discConnection x).conn ξ z
      map_add' := fun z w => by rw [map_add, map_add]; abel
      map_smul' := fun a z => by
        rw [Algebra.smul_def, D.conn_mul, Algebra.DAlgebra.conn_mul, h₀, RingHom.id_apply,
          Algebra.smul_def]
        ring }
  refine sub_eq_zero.1 (AdicCompletion.ext fun n => ?_)
  obtain ⟨a, ha⟩ := exists_val_eq_mk z n
  have hz : z - algebraMap _ _ a ∈ (multiGraphIdeal x ^ n • ⊤ :
      Submodule (B ⊗[k] R) (MultiFormalDisc x)) := by
    rw [AdicCompletion.pow_smul_top_eq_ker_eval hx, LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact ha n le_rfl
  have hE : E (z - algebraMap _ _ a) ∈ (multiGraphIdeal x ^ n • ⊤ :
      Submodule (B ⊗[k] R) (MultiFormalDisc x)) := by
    refine Submodule.smul_mono le_rfl (le_top (a := Submodule.map E ⊤)) ?_
    rw [← Submodule.map_smul'']
    exact Submodule.mem_map_of_mem hz
  rw [map_sub, show E (algebraMap _ _ a) = 0 from sub_eq_zero.2 (h₀ a), sub_zero,
    AdicCompletion.pow_smul_top_eq_ker_eval hx] at hE
  exact hE

/-- The connection of the punctured disc is the only one that treats the functions on `Spec R` as
constants and restricts to the disc. -/
theorem eq_puncturedDiscConnection (D : Algebra.DAlgebra k B (MultiPuncturedDisc x))
    (hD : ∀ (ξ : Derivation k B B) (f : MultiFormalDisc x), D.conn ξ (algebraMap _ _ f) =
      algebraMap _ _ ((discConnection x).conn ξ f))
    (ξ : Derivation k B B) (f : MultiPuncturedDisc x) :
    D.conn ξ f = (puncturedDiscConnection x).conn ξ f :=
  DFunLike.congr_fun (Derivation.eq_of_leibniz (multiPoleSubmonoid x)
    (D.conn ξ).toAddMonoidHom ((puncturedDiscConnection x).conn ξ).toAddMonoidHom
    (fun f g => (D.conn_mul ξ f g).trans (add_comm _ _))
    (fun f g => ((puncturedDiscConnection x).conn_mul ξ f g).trans (add_comm _ _))
    fun f => (hD ξ f).trans (puncturedDiscConnection_algebraMap ξ f).symm) f

end MeromorphicJets

end AlgebraicGeometry
