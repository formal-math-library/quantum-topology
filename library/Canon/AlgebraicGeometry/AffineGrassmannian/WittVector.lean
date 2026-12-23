import Canon.AlgebraicGeometry.AffineGrassmannian.Basic
import Canon.AlgebraicGeometry.Group.Torsor
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.Analysis.Complex.Norm
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.RingTheory.WittVector.Compare


noncomputable section

open CategoryTheory WithConv HopfAlgebra
open scoped PowerSeries.WithPiTopology

universe u

instance WittVector.algebraPadicInt {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [CharP R p] :
    Algebra ℤ_[p] (WittVector p R) :=
  ((WittVector.map (ZMod.castHom dvd_rfl R)).comp (WittVector.fromPadicInt p)).toAlgebra

namespace AlgebraicGeometry

variable (p : ℕ) [Fact p.Prime] (H : Type*) [CommRing H] [HopfAlgebra ℤ_[p] H]

abbrev WittArcGroup (R : Type*) [CommRing R] [CharP R p] := Points ℤ_[p] H (WittVector p R)

abbrev WittLoopGroup (R : Type*) [CommRing R] [CharP R p] :=
  Points ℤ_[p] H (Localization.Away (p : WittVector p R))

def WittArcGroup.toWittLoopGroup (R : Type*) [CommRing R] [CharP R p] :
    WittArcGroup p H R →* WittLoopGroup p H R :=
  pointsMap ℤ_[p] H (IsScalarTower.toAlgHom ℤ_[p] (WittVector p R) _)

abbrev WittVectorAffineGrassmannian (R : Type*) [CommRing R] [CharP R p] [PerfectRing R p] :=
  WittLoopGroup p H R ⧸ (WittArcGroup.toWittLoopGroup p H R).range

section TorsorForm

open CartesianMonoidalCategory
open scoped TensorProduct MonObj

variable (H R : Type u) [CommRing H] [HopfAlgebra ℤ_[p] H] [CommRing R] [CharP R p]

abbrev WittVectorAffineGrassmannian.groupScheme : Over (Spec (.of (WittVector p R))) :=
  (Spec (.of (WittVector p R ⊗[ℤ_[p]] H))).asOver (Spec (.of (WittVector p R)))

abbrev WittVectorAffineGrassmannian.punctured : Over (Spec (.of (WittVector p R))) :=
  (Spec (.of (Localization.Away (p : WittVector p R)))).asOver (Spec (.of (WittVector p R)))

structure WittVectorAffineGrassmannian.Torsor where
  E : Over (Spec (.of (WittVector p R)))
  [act : RightActObj (WittVectorAffineGrassmannian.groupScheme p H R) E]
  isTorsor : Scheme.IsTorsor (WittVectorAffineGrassmannian.groupScheme p H R) E

attribute [instance] WittVectorAffineGrassmannian.Torsor.act

def WittVectorAffineGrassmannian.TorsorForm.Rel
    (x y : Σ E : WittVectorAffineGrassmannian.Torsor p H R,
      WittVectorAffineGrassmannian.punctured p R ⟶ E.E) : Prop :=
  ∃ f : x.1.E ≅ y.1.E, (∀ {T : Over (Spec (.of (WittVector p R)))} (e : T ⟶ x.1.E)
    (g : T ⟶ WittVectorAffineGrassmannian.groupScheme p H R),
      (lift e g ≫ RightActObj.act) ≫ f.hom = lift (e ≫ f.hom) g ≫ RightActObj.act) ∧
    x.2 ≫ f.hom = y.2

def WittVectorAffineGrassmannian.TorsorForm [PerfectRing R p] : Type (u + 1) :=
  Quot (WittVectorAffineGrassmannian.TorsorForm.Rel p H R)

def WittVectorAffineGrassmannian.pointsToHom (T : Type u) [CommRing T]
    [Algebra (WittVector p R) T] [Algebra ℤ_[p] T] [IsScalarTower ℤ_[p] (WittVector p R) T] :
    Points ℤ_[p] H T →* ((Spec (.of T)).asOver (Spec (.of (WittVector p R))) ⟶
      WittVectorAffineGrassmannian.groupScheme p H R) :=
  Spec.mapMulEquiv.toMonoidHom.comp <|
    ({ toFun f := toConv (Algebra.TensorProduct.lift (Algebra.ofId _ T) f.ofConv
          fun _ _ => .all _ _)
       map_one' := by
         apply WithConv.ofConv_injective
         refine Algebra.TensorProduct.ext' fun a h => ?_
         simp only [Algebra.TensorProduct.lift_tmul, AlgHom.convOne_apply,
           TensorProduct.counit_tmul, CommSemiring.counit_apply, Algebra.smul_def,
           Algebra.ofId_apply, IsScalarTower.algebraMap_apply ℤ_[p] (WittVector p R) T, map_mul,
           mul_comm]
       map_mul' f g := by
         apply WithConv.ofConv_injective
         refine Algebra.TensorProduct.ext' fun a h => ?_
         simp only [Algebra.TensorProduct.lift_tmul, AlgHom.convMul_apply,
           TensorProduct.comul_tmul, CommSemiring.comul_apply]
         induction Coalgebra.comul (R := ℤ_[p]) h using TensorProduct.induction_on with
         | zero => simp only [Algebra.ofId_apply, map_zero, mul_zero, TensorProduct.tmul_zero]
         | tmul x y =>
           simp only [Algebra.ofId_apply, Algebra.TensorProduct.lift_tmul, mul_left_comm,
             TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul, map_one, one_mul]
         | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, mul_add, hx, hy] } :
      WithConv (H →ₐ[ℤ_[p]] T) →*
        WithConv (WittVector p R ⊗[ℤ_[p]] H →ₐ[WittVector p R] T)).comp
    (Units.coeHom _)

def WittVectorAffineGrassmannian.trivialTorsor : WittVectorAffineGrassmannian.Torsor p H R :=
  letI : RightActObj (WittVectorAffineGrassmannian.groupScheme p H R)
      (WittVectorAffineGrassmannian.groupScheme p H R) :=
    { act := μ, act_one x := mul_one x, act_mul x g h := (mul_assoc x g h).symm }
  { E := WittVectorAffineGrassmannian.groupScheme p H R
    isTorsor := by
      have key (Λ : Over (Spec (.of (WittVector p R)))) [GrpObj Λ] :
          IsIso (lift (fst Λ Λ) μ[Λ]) := by
        have hμ : μ[Λ] = fst Λ Λ * snd Λ Λ := by
          rw [CategoryTheory.Hom.mul_def, lift_fst_snd, Category.id_comp]
        refine ⟨lift (fst Λ Λ) ((fst Λ Λ)⁻¹ * snd Λ Λ), ?_, ?_⟩
        · apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, lift_fst, lift_fst, Category.id_comp]
          · rw [Category.assoc, lift_snd, MonObj.comp_mul, GrpObj.comp_inv, lift_fst, lift_snd,
              Category.id_comp, hμ, inv_mul_cancel_left]
        · apply CartesianMonoidalCategory.hom_ext
          · rw [Category.assoc, lift_fst, lift_fst, Category.id_comp]
          · rw [Category.assoc, lift_snd, hμ, MonObj.comp_mul, lift_fst, lift_snd,
              mul_inv_cancel_left, Category.id_comp]
      refine ⟨key _, ?_⟩
      have : IsSplitEpi (WittVectorAffineGrassmannian.groupScheme p H R).hom :=
        IsSplitEpi.mk' ⟨η[WittVectorAffineGrassmannian.groupScheme p H R].left,
          Over.w η[WittVectorAffineGrassmannian.groupScheme p H R]⟩
      rw [Sieve.generate_of_singleton_isSplitEpi]
      exact Scheme.fpqcTopology.top_mem _ }

def WittVectorAffineGrassmannian.toTorsorForm [PerfectRing R p]
    (x : WittVectorAffineGrassmannian p H R) : WittVectorAffineGrassmannian.TorsorForm p H R :=
  Quotient.liftOn' x (fun g => Quot.mk _ ⟨WittVectorAffineGrassmannian.trivialTorsor p H R,
      WittVectorAffineGrassmannian.pointsToHom p H R _ g⁻¹⟩) fun g g' hg => by
    obtain ⟨a, ha⟩ := QuotientGroup.leftRel_apply.mp hg
    have huniq {T : Over (Spec (.of (WittVector p R)))}
        (f f' : T ⟶ (Spec (.of (WittVector p R))).asOver (Spec (.of (WittVector p R)))) :
        f = f' := by
      have : IsIso ((Spec (.of (WittVector p R))).asOver (Spec (.of (WittVector p R)))).hom := by
        change IsIso (Spec.map (CommRingCat.ofHom (algebraMap _ _)))
        rw [Algebra.algebraMap_self, CommRingCat.ofHom_id]
        infer_instance
      ext1
      rw [← cancel_mono ((Spec (.of (WittVector p R))).asOver (Spec (.of (WittVector p R)))).hom,
        Over.w f, Over.w f']
    let π : WittVectorAffineGrassmannian.groupScheme p H R ⟶
        (Spec (.of (WittVector p R))).asOver (Spec (.of (WittVector p R))) :=
      (Spec.map (CommRingCat.ofHom
        (Algebra.ofId (WittVector p R) (WittVector p R ⊗[ℤ_[p]] H)).toRingHom)).asOver _
    let L (c : (Spec (.of (WittVector p R))).asOver (Spec (.of (WittVector p R))) ⟶
        WittVectorAffineGrassmannian.groupScheme p H R) :
        WittVectorAffineGrassmannian.groupScheme p H R ⟶
          WittVectorAffineGrassmannian.groupScheme p H R :=
      lift (π ≫ c) (𝟙 _) ≫ μ
    have hL (c) {T} (y : T ⟶ WittVectorAffineGrassmannian.groupScheme p H R) :
        y ≫ L c = (y ≫ π ≫ c) * y := by
      rw [comp_lift_assoc, Category.comp_id]; rfl
    have hπ {T} (y : T ⟶ WittVectorAffineGrassmannian.groupScheme p H R) (m)
        (d : _ ⟶ WittVectorAffineGrassmannian.groupScheme p H R) : y ≫ π ≫ d = m ≫ d := by
      rw [← Category.assoc, huniq (y ≫ π) m]
    have hLL (c) {T} (y : T ⟶ WittVectorAffineGrassmannian.groupScheme p H R) :
        y ≫ L c ≫ L c⁻¹ = y := by
      rw [← Category.assoc, hL c⁻¹ (y ≫ L c), hL c y, hπ ((y ≫ π ≫ c) * y) (y ≫ π),
        ← Category.assoc, GrpObj.comp_inv, inv_mul_cancel_left]
    have hnat : (Spec.map (CommRingCat.ofHom (Algebra.ofId (WittVector p R)
        (Localization.Away (p : WittVector p R))).toRingHom)).asOver _ ≫
          WittVectorAffineGrassmannian.pointsToHom p H R (WittVector p R) a⁻¹ =
        WittVectorAffineGrassmannian.pointsToHom p H R _
          (WittArcGroup.toWittLoopGroup p H R a⁻¹) := by
      ext1
      simp only [WittVectorAffineGrassmannian.pointsToHom, MonoidHom.comp_apply,
        MulEquiv.coe_toMonoidHom, Units.coeHom_apply, MonoidHom.coe_mk, OneHom.coe_mk,
        Spec.mapMulEquiv, MulEquiv.coe_mk, Equiv.coe_fn_mk, Over.comp_left]
      change Spec.map _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
      change ((Algebra.ofId _ _).comp
        (Algebra.TensorProduct.lift _ _ fun _ _ => .all _ _)).toRingHom = _
      congr 1
      refine Algebra.TensorProduct.ext' fun x h => ?_
      simp only [AlgHom.comp_apply, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, map_mul]
      rfl
    refine Quot.sound ⟨⟨L (WittVectorAffineGrassmannian.pointsToHom p H R _ a⁻¹),
      L (WittVectorAffineGrassmannian.pointsToHom p H R _ a⁻¹)⁻¹, ?_, ?_⟩,
      fun (e : _ ⟶ WittVectorAffineGrassmannian.groupScheme p H R) g => ?_, ?_⟩
    · exact (Category.id_comp _).symm.trans (hLL _ (𝟙 _))
    · have h := hLL (WittVectorAffineGrassmannian.pointsToHom p H R _ a⁻¹)⁻¹ (𝟙 _)
      rw [inv_inv, Category.id_comp] at h
      exact h
    · change (e * g) ≫ L _ = (e ≫ L _) * g
      rw [hL, hL, hπ (e * g) (e ≫ π), mul_assoc, Category.assoc]
    · change WittVectorAffineGrassmannian.pointsToHom p H R _ g⁻¹ ≫ L _ =
        WittVectorAffineGrassmannian.pointsToHom p H R _ g'⁻¹
      rw [hL, hπ _ _, hnat, ← map_mul, map_inv, ha, mul_inv_rev, inv_inv, mul_inv_cancel_right]

end TorsorForm

end AlgebraicGeometry

namespace WittVector

def positiveLoopGroupGL (p r : ℕ) [Fact p.Prime] : CommRingCat.{u} ⥤ GrpCat.{u} where
  obj R := GrpCat.of (GL (Fin r) (WittVector p R))
  map f := GrpCat.ofHom (Matrix.GeneralLinearGroup.map (WittVector.map f.hom))
  map_id _ := GrpCat.ext fun _ => Units.ext <| Matrix.ext fun _ _ => WittVector.ext fun _ => rfl
  map_comp _ _ :=
    GrpCat.ext fun _ => Units.ext <| Matrix.ext fun _ _ => WittVector.ext fun _ => rfl

end WittVector

@[instance_reducible]
def LaurentSeries.indTopology (k : Type*) [CommRing k] [TopologicalSpace k] :
    TopologicalSpace (LaurentSeries k) :=
  ⨆ n : ℕ, TopologicalSpace.coinduced (fun f : PowerSeries k =>
    (HahnSeries.single (-(n : ℤ)) (1 : k) : LaurentSeries k) * HahnSeries.ofPowerSeries ℤ k f)
    inferInstance

namespace AlgebraicGeometry.AffineGrassmannian

@[instance_reducible]
def indTopology (k : Type*) [CommRing k] [TopologicalSpace k] (H : Type*) [CommRing H]
    [HopfAlgebra k H] : TopologicalSpace (AffineGrassmannian k H k) :=
  letI := LaurentSeries.indTopology k
  TopologicalSpace.coinduced QuotientGroup.mk (TopologicalSpace.induced
    (fun g : LoopGroup k H k => ((g : WithConv (H →ₐ[k] LaurentSeries k)).ofConv :
      H → LaurentSeries k)) inferInstance)

def schubertVariety (H : Type*) [CommRing H] [HopfAlgebra ℂ H]
    (μ : H →ₐc[ℂ] LaurentPolynomial ℂ) : Set (AffineGrassmannian ℂ H ℂ) :=
  @closure _ (indTopology ℂ H) (cartanOrbit ℂ H μ)

end AlgebraicGeometry.AffineGrassmannian
