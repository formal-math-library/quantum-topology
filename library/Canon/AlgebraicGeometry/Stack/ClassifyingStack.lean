import Canon.AlgebraicGeometry.Group.QuasiCoherent
import Canon.AlgebraicGeometry.Group.Action.Category
import Mathlib.RepresentationTheory.FDRep
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.RingTheory.HopfAlgebra.Convolution

universe u

noncomputable section
open CategoryTheory MonoidalCategory TensorProduct
namespace AlgebraicGeometry.AffineGroupScheme
variable (k : Type u) [Field k] (A : Type u) [CommRing A] [HopfAlgebra k A]

/-- The Galois map `P ⊗_R P → P ⊗_R (R ⊗ A)`, `p ⊗ q ↦ (p ⊗ 1) · coact(q)`.
See more: gaitsgory-outline-gl2, §3.2.1, unnumbered.
Catalogue: rt-def-classifying-stack-bg. -/
def galoisMap {R P : Type u} [CommRing R] [Algebra k R] [CommRing P] [Algebra R P]
    (coact : P →ₐ[R] P ⊗[R] (R ⊗[k] A)) : P ⊗[R] P →ₐ[R] P ⊗[R] (R ⊗[k] A) :=
  Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft coact fun _ _ => Commute.all _ _

/-- A `G`-torsor over `Spec R`, an object of `BG(Spec R)`: an fpqc `R`-algebra `O(P)` with a
comodule-algebra coaction of `G_R` for which `P ×_S G_S → P ×_S P` is an isomorphism.
See more: gaitsgory-outline-gl2, §3.2.1, unnumbered.
Catalogue: rt-def-classifying-stack-bg. -/
structure Torsor (R : Type u) [CommRing R] [Algebra k R] where
  carrier : Type u
  [commRing : CommRing carrier]
  [algebra : Algebra R carrier]
  /-- The coaction (right `G`-action). -/
  coact : carrier →ₐ[R] carrier ⊗[R] (R ⊗[k] A)
  comodule : RightComodule R (R ⊗[k] A) carrier
  comodule_coact : comodule.coact = coact.toLinearMap
  faithfullyFlat : Module.FaithfullyFlat R carrier
  bijective_galoisMap : Function.Bijective (galoisMap k A coact)
attribute [instance] Torsor.commRing Torsor.algebra

/-- A morphism `P → Q` of `G`-torsors: an equivariant `R`-algebra comorphism `O(Q) → O(P)`.
See more: gaitsgory-outline-gl2, §3.2.1, unnumbered.
Catalogue: rt-def-classifying-stack-bg. -/
@[ext]
structure Torsor.Hom {R : Type u} [CommRing R] [Algebra k R] (P Q : Torsor k A R) where
  hom : Q.carrier →ₐ[R] P.carrier
  coact_comp : P.coact.comp hom = (Algebra.TensorProduct.map hom (AlgHom.id R _)).comp Q.coact

/-- The groupoid `BG(Spec R)` of `G`-torsors over `Spec R`.
See more: gaitsgory-outline-gl2, §3.2.1, unnumbered.
Catalogue: rt-def-classifying-stack-bg. -/
instance Torsor.category (R : Type u) [CommRing R] [Algebra k R] : Category (Torsor k A R) where
  Hom P Q := Torsor.Hom k A P Q
  id P := ⟨AlgHom.id R _, by rw [Algebra.TensorProduct.map_id, AlgHom.comp_id, AlgHom.id_comp]⟩
  comp f g := ⟨f.hom.comp g.hom, by
    rw [← AlgHom.comp_assoc, f.coact_comp, AlgHom.comp_assoc, g.coact_comp, ← AlgHom.comp_assoc,
      ← Algebra.TensorProduct.map_comp, AlgHom.id_comp]⟩
  id_comp _ := Torsor.Hom.ext (AlgHom.ext fun _ => rfl)
  comp_id _ := Torsor.Hom.ext (AlgHom.ext fun _ => rfl)
  assoc _ _ _ := Torsor.Hom.ext (AlgHom.ext fun _ => rfl)

section TorsorBaseChange
variable {k A} {R : Type u} [CommRing R] [Algebra k R]

section BaseChange
variable (R' : Type u) [CommRing R'] [Algebra k R'] [Algebra R R'] [IsScalarTower k R R']

/-- `X ⊗_R Y → X' ⊗_{R'} Y'`, `x ⊗ y ↦ g x ⊗ h y`, for `R`-algebra maps into `R'`-algebras.
See more: gaitsgory-outline-gl2, §3.2.1, unnumbered.
Catalogue: rt-def-classifying-stack-bg. -/
def Torsor.tensorBaseChange {X Y X' Y' : Type u} [CommRing X] [Algebra R X] [CommRing Y]
    [Algebra R Y] [CommRing X'] [Algebra R' X'] [Algebra R X'] [IsScalarTower R R' X']
    [CommRing Y'] [Algebra R' Y'] [Algebra R Y'] [IsScalarTower R R' Y'] (g : X →ₐ[R] X')
    (h : Y →ₐ[R] Y') : X ⊗[R] Y →ₐ[R] X' ⊗[R'] Y' :=
  Algebra.TensorProduct.lift ((Algebra.TensorProduct.includeLeft (S := R)).comp g)
    ((Algebra.TensorProduct.includeRight.restrictScalars R).comp h) fun _ _ => Commute.all _ _

/-- The coaction of the base change `R' ⊗_R P`, `r ⊗ p ↦ r · (1 ⊗ p₀) ⊗ (1 ⊗ p₁)`.
See more: gaitsgory-outline-gl2, §3.2.1, unnumbered.
Catalogue: rt-def-classifying-stack-bg. -/
def Torsor.baseChangeCoact (P : Torsor k A R) :
    R' ⊗[R] P.carrier →ₐ[R'] (R' ⊗[R] P.carrier) ⊗[R'] (R' ⊗[k] A) :=
  Algebra.TensorProduct.lift (Algebra.ofId R' _)
    ((Torsor.tensorBaseChange R' Algebra.TensorProduct.includeRight
      (Algebra.TensorProduct.map (Algebra.ofId R R') (AlgHom.id k A))).comp P.coact)
    fun _ _ => Commute.all _ _

/-- The comodule structure of the base change `R' ⊗_R P` over `R' ⊗ A`.
See more: gaitsgory-outline-gl2, §3.2.1, unnumbered.
Catalogue: rt-def-classifying-stack-bg. -/
def Torsor.baseChangeComodule (P : Torsor k A R) :
    RightComodule R' (R' ⊗[k] A) (R' ⊗[R] P.carrier) where
  coact := (P.baseChangeCoact R').toLinearMap
  coassoc := by
    let bc : R ⊗[k] A →ₐ[R] R' ⊗[k] A :=
      Algebra.TensorProduct.map (Algebra.ofId R R') (AlgHom.id k A)
    let ψ : P.carrier ⊗[R] (R ⊗[k] A) →ₐ[R] (R' ⊗[R] P.carrier) ⊗[R'] (R' ⊗[k] A) :=
        Torsor.tensorBaseChange R' (Algebra.TensorProduct.includeRight
      (R := R) (A := R')) bc
    let Ψ := Torsor.tensorBaseChange R' (Algebra.TensorProduct.includeRight
      (R := R) (A := R') (B := P.carrier)) (Torsor.tensorBaseChange R' bc bc)
    have htb : ∀ {X Y X' Y' : Type u} [CommRing X] [Algebra R X] [CommRing Y]
        [Algebra R Y] [CommRing X'] [Algebra R' X'] [Algebra R X'] [IsScalarTower R R' X']
        [CommRing Y'] [Algebra R' Y'] [Algebra R Y'] [IsScalarTower R R' Y']
        (g : X →ₐ[R] X') (h : Y →ₐ[R] Y') (x : X) (y : Y),
        Torsor.tensorBaseChange R' g h (x ⊗ₜ y) = g x ⊗ₜ h y := by
      intros
      simp only [tensorBaseChange, Algebra.TensorProduct.lift_tmul, AlgHom.coe_comp,
          Function.comp_apply, Algebra.TensorProduct.includeLeft_apply,
          AlgHom.coe_restrictScalars', Algebra.TensorProduct.includeRight_apply,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    have hc : ∀ (r : R') (p : P.carrier),
        P.baseChangeCoact R' (r ⊗ₜ p) = r • ψ (P.coact p) := by
      intro r p
      simp only [baseChangeCoact, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply,
          Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
          AlgHom.coe_comp, Function.comp_apply, ψ, bc]
      exact (Algebra.smul_def r _).symm
    have hΔ : ∀ c : R ⊗[k] A, Coalgebra.comul (R := R') (bc c) =
        Torsor.tensorBaseChange R' bc bc (Coalgebra.comul (R := R) c) := by
      intro c
      induction c using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add c d hc hd => simp only [map_add, hc, hd]
      | tmul s a =>
        simp only [Algebra.TensorProduct.map_tmul, Algebra.ofId_apply, AlgHom.coe_id, id_eq,
            comul_tmul, CommSemiring.comul_apply, bc]
        induction Coalgebra.comul (R := k) a using TensorProduct.induction_on with
        | zero => simp only [tmul_zero, map_zero]
        | add c d hc hd => simp only [map_add, TensorProduct.tmul_add, hc, hd]
        | tmul a₁ a₂ => simp only [AlgebraTensorModule.tensorTensorTensorComm_tmul, htb,
            Algebra.TensorProduct.map_tmul, Algebra.ofId_apply, map_one, AlgHom.coe_id, id_eq]
    have hA : ∀ x : P.carrier ⊗[R] (R ⊗[k] A),
        TensorProduct.assoc R' _ _ _ ((P.baseChangeCoact R').toLinearMap.rTensor _ (ψ x)) =
          Ψ (TensorProduct.assoc R _ _ _ (P.coact.toLinearMap.rTensor _ x)) := by
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul q c =>
        rw [show ψ (q ⊗ₜ c) = (1 ⊗ₜ q) ⊗ₜ bc c from htb _ _ _ _]
        simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, hc, one_smul]
        induction P.coact q using TensorProduct.induction_on with
        | zero => simp only [map_zero, zero_tmul]
        | add x y hx hy => simp only [map_add, TensorProduct.add_tmul, hx, hy]
        | tmul q' c' => simp only [htb, Algebra.TensorProduct.includeRight_apply, assoc_tmul, ψ, Ψ]
    have hB : ∀ x : P.carrier ⊗[R] (R ⊗[k] A),
        (Coalgebra.comul (R := R') (A := R' ⊗[k] A)).lTensor _ (ψ x) =
          Ψ ((Coalgebra.comul (R := R) (A := R ⊗[k] A)).lTensor _ x) := by
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul q c => simp only [LinearMap.lTensor_tmul, htb, ψ, Ψ, hΔ]
    refine TensorProduct.AlgebraTensorModule.ext fun r p => ?_
    have h0 := LinearMap.congr_fun P.comodule.coassoc p
    rw [P.comodule_coact] at h0
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h0 ⊢
    rw [AlgHom.toLinearMap_apply, hc, map_smul, map_smul, map_smul, hA, hB]
    simp only [AlgHom.toLinearMap_apply] at h0
    rw [h0]
  coact_counit := by
    let bc : R ⊗[k] A →ₐ[R] R' ⊗[k] A :=
      Algebra.TensorProduct.map (Algebra.ofId R R') (AlgHom.id k A)
    let ψ : P.carrier ⊗[R] (R ⊗[k] A) →ₐ[R] (R' ⊗[R] P.carrier) ⊗[R'] (R' ⊗[k] A) :=
      Torsor.tensorBaseChange R' (Algebra.TensorProduct.includeRight (R := R) (A := R')) bc
    have hc : ∀ (r : R') (p : P.carrier),
        P.baseChangeCoact R' (r ⊗ₜ p) = r • ψ (P.coact p) := by
      intro r p
      simp only [baseChangeCoact, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply,
          Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
          AlgHom.coe_comp, Function.comp_apply, ψ, bc]
      exact (Algebra.smul_def r _).symm
    have hC : ∀ x : P.carrier ⊗[R] (R ⊗[k] A),
        TensorProduct.rid R' _ ((Coalgebra.counit (R := R') (A := R' ⊗[k] A)).lTensor _ (ψ x)) =
          (1 : R') ⊗ₜ TensorProduct.rid R _
            ((Coalgebra.counit (R := R) (A := R ⊗[k] A)).lTensor _ x) := by
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp only [map_zero, tmul_zero]
      | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
      | tmul q c =>
        induction c using TensorProduct.induction_on with
        | zero => simp only [tmul_zero, map_zero]
        | add c d hc hd => simp only [map_add, TensorProduct.tmul_add, hc, hd]
        | tmul s a =>
          simp only [tensorBaseChange, Algebra.TensorProduct.lift_tmul, AlgHom.coe_comp,
              Function.comp_apply, Algebra.TensorProduct.includeRight_apply,
              Algebra.TensorProduct.includeLeft_apply, AlgHom.coe_restrictScalars',
              Algebra.TensorProduct.map_tmul, Algebra.ofId_apply, AlgHom.coe_id, id_eq,
              Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, LinearMap.lTensor_tmul,
              counit_tmul, CommSemiring.counit_apply, tmul_smul, smul_tmul', rid_tmul,
                  algebraMap_smul, smul_assoc, ψ, bc]
          rw [smul_comm]
    refine TensorProduct.AlgebraTensorModule.ext fun r p => ?_
    have h0 := LinearMap.congr_fun P.comodule.coact_counit p
    rw [P.comodule_coact] at h0
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, AlgHom.toLinearMap_apply,
      LinearMap.id_apply] at h0 ⊢
    rw [hc, map_smul, map_smul, hC, h0, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- The base change `R' ⊗_R P` of a `G`-torsor `P` over `Spec R` along `Spec R' → Spec R`.
See more: gaitsgory-outline-gl2, §3.2.1, unnumbered.
Catalogue: rt-def-classifying-stack-bg. -/
def Torsor.algebraBaseChange (P : Torsor k A R) : Torsor k A R' where
  carrier := R' ⊗[R] P.carrier
  coact := P.baseChangeCoact R'
  comodule := P.baseChangeComodule R'
  comodule_coact := rfl
  faithfullyFlat := by
    change Module.FaithfullyFlat R' (R' ⊗[R] P.carrier)
    have := P.faithfullyFlat
    infer_instance
  bijective_galoisMap := by
    let bc : R ⊗[k] A →ₐ[R] R' ⊗[k] A :=
      Algebra.TensorProduct.map (Algebra.ofId R R') (AlgHom.id k A)
    let D := TensorProduct.AlgebraTensorModule.distribBaseChange R R' P.carrier P.carrier
    let E := TensorProduct.AlgebraTensorModule.distribBaseChange R R' P.carrier (R ⊗[k] A) ≪≫ₗ
      TensorProduct.congr (LinearEquiv.refl R' (R' ⊗[R] P.carrier))
        (TensorProduct.AlgebraTensorModule.cancelBaseChange k R R' R' A)
    let g := TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R' R')
      (LinearEquiv.ofBijective (galoisMap k A P.coact).toLinearMap P.bijective_galoisMap)
    let ψ : P.carrier ⊗[R] (R ⊗[k] A) →ₐ[R] (R' ⊗[R] P.carrier) ⊗[R'] (R' ⊗[k] A) :=
      Torsor.tensorBaseChange R' (Algebra.TensorProduct.includeRight (R := R) (A := R')) bc
    have hc : ∀ (r : R') (p : P.carrier),
        P.baseChangeCoact R' (r ⊗ₜ p) = r • ψ (P.coact p) := by
      intro r p
      simp only [baseChangeCoact, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply,
          Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
          AlgHom.coe_comp, Function.comp_apply, ψ, bc]
      exact (Algebra.smul_def r _).symm
    have hE : ∀ c : R ⊗[k] A,
        TensorProduct.AlgebraTensorModule.cancelBaseChange k R R' R' A ((1 : R') ⊗ₜ c) = bc c := by
      intro c
      induction c using TensorProduct.induction_on with
      | zero => simp only [tmul_zero, map_zero]
      | add c d hc hd => simp only [map_add, TensorProduct.tmul_add, hc, hd]
      | tmul s a =>
        rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, Algebra.TensorProduct.map_tmul,
          Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one]
        rfl
    have key : ∀ z, galoisMap k A (P.baseChangeCoact R') (D z) = E (g z) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul r y =>
        induction y using TensorProduct.induction_on with
        | zero => simp only [tmul_zero, map_zero]
        | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy]
        | tmul p q =>
          simp only [galoisMap, AlgebraTensorModule.distribBaseChange_tmul,
              Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.includeLeft_apply, hc,
              one_smul, AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply,
                  LinearEquiv.ofBijective_apply, AlgHom.toLinearMap_apply, D, g]
          induction P.coact q using TensorProduct.induction_on with
          | zero => simp only [map_zero, mul_zero, tmul_zero]
          | add x y hx hy => simp only [map_add, mul_add, TensorProduct.tmul_add, hx, hy]
          | tmul q' c =>
            simp only [tensorBaseChange, Algebra.TensorProduct.lift_tmul, AlgHom.coe_comp,
                Function.comp_apply, Algebra.TensorProduct.includeRight_apply,
                Algebra.TensorProduct.includeLeft_apply, AlgHom.coe_restrictScalars',
                Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, LinearEquiv.trans_apply,
                AlgebraTensorModule.distribBaseChange_tmul, congr_tmul, LinearEquiv.refl_apply,
                hE, ψ, E]
    have hf : ⇑(galoisMap k A (P.baseChangeCoact R')) = E ∘ g ∘ D.symm := by
      funext x
      simp only [Function.comp_apply, ← key, LinearEquiv.apply_symm_apply]
    rw [hf]
    exact E.bijective.comp (g.bijective.comp D.symm.bijective)

/-- Base change along `R → R'` on morphisms of torsors, `φ ↦ id_{R'} ⊗ φ`.
See more: gaitsgory-outline-gl2, §3.2.1, unnumbered.
Catalogue: rt-def-classifying-stack-bg. -/
def Torsor.algebraBaseChangeFunctor : Torsor k A R ⥤ Torsor k A R' where
  obj P := P.algebraBaseChange R'
  map {P Q} φ := ⟨Algebra.TensorProduct.map (AlgHom.id R' R') φ.hom, by
    let bc : R ⊗[k] A →ₐ[R] R' ⊗[k] A :=
      Algebra.TensorProduct.map (Algebra.ofId R R') (AlgHom.id k A)
    have hc : ∀ (T : Torsor k A R) (r : R') (p : T.carrier),
        T.baseChangeCoact R' (r ⊗ₜ p) = r • Torsor.tensorBaseChange R'
          (Algebra.TensorProduct.includeRight (R := R) (A := R')) bc (T.coact p) := by
      intro T r p
      simp only [baseChangeCoact, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply,
          Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
          AlgHom.coe_comp, Function.comp_apply, bc]
      exact (Algebra.smul_def r _).symm
    change (P.baseChangeCoact R').comp (Algebra.TensorProduct.map (AlgHom.id R' R') φ.hom) =
      (Algebra.TensorProduct.map (Algebra.TensorProduct.map (AlgHom.id R' R') φ.hom)
        (AlgHom.id R' (R' ⊗[k] A))).comp (Q.baseChangeCoact R')
    refine Algebra.TensorProduct.ext' fun r q => ?_
    have hφ := congrArg (fun F => F q) φ.coact_comp
    simp only [AlgHom.comp_apply] at hφ
    change P.baseChangeCoact R' (r ⊗ₜ φ.hom q) = Algebra.TensorProduct.map
      (Algebra.TensorProduct.map (AlgHom.id R' R') φ.hom) (AlgHom.id R' _)
        (Q.baseChangeCoact R' (r ⊗ₜ q))
    rw [hc, hc, hφ, map_smul]
    congr 1
    induction Q.coact q using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul q' c => simp only [tensorBaseChange, Algebra.TensorProduct.map_tmul, AlgHom.coe_id,
        id_eq, Algebra.TensorProduct.lift_tmul, AlgHom.coe_comp, Function.comp_apply,
            Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeLeft_apply,
            AlgHom.coe_restrictScalars', Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]⟩
  map_id _ := Torsor.Hom.ext Algebra.TensorProduct.map_id
  map_comp f g := Torsor.Hom.ext (Algebra.TensorProduct.map_comp (AlgHom.id R' R')
    (AlgHom.id R' R') f.hom g.hom)

end BaseChange

variable {R' : Type u} [CommRing R'] [Algebra k R']

/-- The pullback `Spec R' ×_{Spec R} P` of a `G`-torsor along `f : Spec R' → Spec R`: the
`R'`-algebra `R' ⊗_R P`, coaction `r ⊗ p ↦ r · (1 ⊗ p₀) ⊗ (1 ⊗ p₁)`; faithful flatness and
bijectivity of the Galois map are preserved (`R' ⊗_R -` of the Galois map).
See more: gaitsgory-outline-gl2, §3.2.1, unnumbered.
Catalogue: rt-def-classifying-stack-bg. -/
def Torsor.baseChange (f : R →ₐ[k] R') (P : Torsor k A R) : Torsor k A R' :=
  letI := f.toRingHom.toAlgebra
  haveI : IsScalarTower k R R' := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  P.algebraBaseChange R'

/-- The restriction functor `BG(Spec R) ⥤ BG(Spec R')` of the stack `BG` along
`f : Spec R' → Spec R`: `P ↦ R' ⊗_R P` on objects, `φ ↦ id ⊗ φ` on morphisms.
See more: gaitsgory-outline-gl2, §3.2.1, unnumbered.
Catalogue: rt-def-classifying-stack-bg. -/
def Torsor.baseChangeFunctor (f : R →ₐ[k] R') : Torsor k A R ⥤ Torsor k A R' :=
  letI := f.toRingHom.toAlgebra
  haveI : IsScalarTower k R R' := IsScalarTower.of_algebraMap_eq fun c => (f.commutes c).symm
  Torsor.algebraBaseChangeFunctor R'

end TorsorBaseChange

section ClassifyingStack
variable {k A} {R : Type u} [CommRing R] [Algebra k R]

/-- An isomorphism `P ≅ Q` of `G`-torsors from an equivariant `R`-algebra isomorphism
`e : O(Q) ≃ O(P)`; equivariance of `e⁻¹` follows from that of `e`.
See more: gaitsgory-outline-gl2, §3.2.1, unnumbered.
Catalogue: rt-def-classifying-stack-bg. -/
def Torsor.isoMk {P Q : Torsor k A R} (e : Q.carrier ≃ₐ[R] P.carrier)
    (he : P.coact.comp (e : Q.carrier →ₐ[R] P.carrier) =
      (Algebra.TensorProduct.map (e : Q.carrier →ₐ[R] P.carrier) (AlgHom.id R _)).comp
        Q.coact) :
    P ≅ Q where
  hom := ⟨e, he⟩
  inv := ⟨e.symm, by
    refine AlgHom.ext fun x => (Algebra.TensorProduct.congr e AlgEquiv.refl).injective ?_
    have hx := AlgHom.congr_fun he (e.symm x)
    simp only [AlgHom.comp_apply] at hx
    simp only [AlgHom.comp_apply, Algebra.TensorProduct.congr_apply, AlgEquiv.refl_toAlgHom]
    refine hx.symm.trans ?_
    rw [← AlgHom.comp_apply (Algebra.TensorProduct.map _ _), ← Algebra.TensorProduct.map_comp]
    simp only [AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply, AlgEquiv.comp_symm,
      AlgHom.comp_id, Algebra.TensorProduct.map_id, AlgHom.coe_id, id_eq]⟩
  hom_inv_id := Torsor.Hom.ext (AlgHom.ext fun x => e.apply_symm_apply x)
  inv_hom_id := Torsor.Hom.ext (AlgHom.ext fun x => e.symm_apply_apply x)

/-- The unitor of `BG` at a torsor, `R ⊗_R P ≅ P` (`Algebra.TensorProduct.lid`), an
equivariant isomorphism: restriction along `id : Spec R → Spec R` is the identity.
See more: gaitsgory-outline-gl2, §3.2.1, unnumbered.
Catalogue: rt-def-classifying-stack-bg. -/
def Torsor.baseChangeIdIso (P : Torsor k A R) :
    (Torsor.baseChangeFunctor (A := A) (AlgHom.id k R)).obj P ≅ P :=
  Torsor.isoMk (Algebra.TensorProduct.lid R P.carrier).symm (by
    refine AlgHom.ext fun p => ?_
    change P.baseChangeCoact R ((1 : R) ⊗ₜ p) =
      Algebra.TensorProduct.map (Algebra.TensorProduct.lid R P.carrier).symm.toAlgHom
        (AlgHom.id R _) (P.coact p)
    simp only [Torsor.baseChangeCoact, Algebra.TensorProduct.lift_tmul, map_one, one_mul,
      AlgHom.coe_comp, Function.comp_apply]
    induction P.coact p using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul q c =>
      simp only [Torsor.tensorBaseChange, Algebra.TensorProduct.lift_tmul, AlgHom.coe_comp,
        Function.comp_apply, Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.includeRight_apply, AlgHom.coe_restrictScalars',
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, Algebra.TensorProduct.map_tmul,
        AlgHom.coe_id, id_eq]
      congr 1
      induction c using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul r a => rfl)

variable {S T : Type u} [CommRing S] [Algebra k S] [CommRing T] [Algebra k T]

/-- The compositor of `BG` at a torsor, `T ⊗_R P ≅ T ⊗_S (S ⊗_R P)`
(`Algebra.TensorProduct.cancelBaseChange`), an equivariant isomorphism: restriction along
`Spec T → Spec S → Spec R` is restriction along `Spec S → Spec R`, then along `Spec T → Spec S`.
See more: gaitsgory-outline-gl2, §3.2.1, unnumbered.
Catalogue: rt-def-classifying-stack-bg. -/
def Torsor.baseChangeCompIso (f : R →ₐ[k] S) (g : S →ₐ[k] T) (P : Torsor k A R) :
    (Torsor.baseChangeFunctor (A := A) (g.comp f)).obj P ≅
      (Torsor.baseChangeFunctor g).obj ((Torsor.baseChangeFunctor f).obj P) :=
  letI := f.toRingHom.toAlgebra
  letI := g.toRingHom.toAlgebra
  letI := (g.comp f).toRingHom.toAlgebra
  haveI : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  Torsor.isoMk (Algebra.TensorProduct.cancelBaseChange R S T T P.carrier) (by
    change (P.baseChangeCoact T).comp
        (Algebra.TensorProduct.cancelBaseChange R S T T P.carrier).toAlgHom =
      (Algebra.TensorProduct.map
        (Algebra.TensorProduct.cancelBaseChange R S T T P.carrier).toAlgHom
        (AlgHom.id T _)).comp ((P.algebraBaseChange S).baseChangeCoact T)
    refine Algebra.TensorProduct.ext_ring (Algebra.TensorProduct.ext_ring
      (AlgHom.ext fun p => ?_))
    change P.baseChangeCoact T
        (Algebra.TensorProduct.cancelBaseChange R S T T P.carrier (1 ⊗ₜ (1 ⊗ₜ p))) =
      Algebra.TensorProduct.map
        (Algebra.TensorProduct.cancelBaseChange R S T T P.carrier).toAlgHom (AlgHom.id T _)
        ((P.algebraBaseChange S).baseChangeCoact T (1 ⊗ₜ (1 ⊗ₜ p)))
    have hc : ∀ {R₀ R₁ : Type u} [CommRing R₀] [Algebra k R₀] [CommRing R₁] [Algebra k R₁]
        [Algebra R₀ R₁] [IsScalarTower k R₀ R₁] (Q : Torsor k A R₀) (q : Q.carrier),
        Q.baseChangeCoact R₁ ((1 : R₁) ⊗ₜ q) = Torsor.tensorBaseChange R₁
          Algebra.TensorProduct.includeRight
          (Algebra.TensorProduct.map (Algebra.ofId R₀ R₁) (AlgHom.id k A)) (Q.coact q) := by
      intros
      simp only [Torsor.baseChangeCoact, Algebra.TensorProduct.lift_tmul, map_one, one_mul,
        AlgHom.coe_comp, Function.comp_apply]
    rw [Algebra.TensorProduct.cancelBaseChange_tmul, one_smul, hc,
      hc (P.algebraBaseChange S) ((1 : S) ⊗ₜ[R] p)]
    have h3 : (P.algebraBaseChange S).coact
        ((1 : S) ⊗ₜ[R] p : (P.algebraBaseChange S).carrier) =
        Torsor.tensorBaseChange S (X' := S ⊗[R] P.carrier) Algebra.TensorProduct.includeRight
          (Algebra.TensorProduct.map (Algebra.ofId R S) (AlgHom.id k A)) (P.coact p) := hc P p
    rw [h3]
    have key : ∀ x : P.carrier ⊗[R] (R ⊗[k] A),
        Torsor.tensorBaseChange T (X' := T ⊗[R] P.carrier) Algebra.TensorProduct.includeRight
          (Algebra.TensorProduct.map (Algebra.ofId R T) (AlgHom.id k A)) x =
        Algebra.TensorProduct.map
          (Algebra.TensorProduct.cancelBaseChange R S T T P.carrier).toAlgHom (AlgHom.id T _)
          (Torsor.tensorBaseChange T (X := S ⊗[R] P.carrier) (X' := T ⊗[S] (S ⊗[R] P.carrier))
            Algebra.TensorProduct.includeRight
            (Algebra.TensorProduct.map (Algebra.ofId S T) (AlgHom.id k A))
            (Torsor.tensorBaseChange S (X' := S ⊗[R] P.carrier)
              Algebra.TensorProduct.includeRight
              (Algebra.TensorProduct.map (Algebra.ofId R S) (AlgHom.id k A)) x)) := by
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul q c =>
        induction c using TensorProduct.induction_on with
        | zero => simp only [tmul_zero, map_zero]
        | add c d hc hd => simp only [TensorProduct.tmul_add, map_add, hc, hd]
        | tmul r a =>
          simp only [Torsor.tensorBaseChange, Algebra.TensorProduct.lift_tmul, AlgHom.coe_comp,
            Function.comp_apply, Algebra.TensorProduct.includeLeft_apply,
            Algebra.TensorProduct.includeRight_apply, AlgHom.coe_restrictScalars',
            Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
            Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq]
          congr 1
          exact ((Algebra.TensorProduct.cancelBaseChange_tmul R S T T P.carrier 1 1 q).trans
            (by rw [one_smul])).symm
    exact key _)

/-- The unitor of `BG`, `Torsor.baseChangeFunctor id ≅ 𝟭`, with components
`Torsor.baseChangeIdIso`.
See more: gaitsgory-outline-gl2, §3.2.1, unnumbered.
Catalogue: rt-def-classifying-stack-bg. -/
def Torsor.baseChangeFunctorId (R : Type u) [CommRing R] [Algebra k R] :
    Torsor.baseChangeFunctor (A := A) (AlgHom.id k R) ≅ 𝟭 _ :=
  NatIso.ofComponents Torsor.baseChangeIdIso fun _ => Torsor.Hom.ext (AlgHom.ext fun _ => rfl)

/-- The compositor of `BG`,
`Torsor.baseChangeFunctor (g ∘ f) ≅ Torsor.baseChangeFunctor f ⋙ Torsor.baseChangeFunctor g`, with
components `Torsor.baseChangeCompIso`.
See more: gaitsgory-outline-gl2, §3.2.1, unnumbered.
Catalogue: rt-def-classifying-stack-bg. -/
def Torsor.baseChangeFunctorComp (f : R →ₐ[k] S) (g : S →ₐ[k] T) :
    Torsor.baseChangeFunctor (A := A) (g.comp f) ≅
      Torsor.baseChangeFunctor f ⋙ Torsor.baseChangeFunctor g :=
  NatIso.ofComponents (Torsor.baseChangeCompIso f g) fun {P Q} φ => by
    let _ := f.toRingHom.toAlgebra
    let _ := g.toRingHom.toAlgebra
    let _ := (g.comp f).toRingHom.toAlgebra
    have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
    refine Torsor.Hom.ext ?_
    change (Algebra.TensorProduct.map (AlgHom.id T T) φ.hom).comp
        (Algebra.TensorProduct.cancelBaseChange R S T T Q.carrier).toAlgHom =
      (Algebra.TensorProduct.cancelBaseChange R S T T P.carrier).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id T T)
          (Algebra.TensorProduct.map (AlgHom.id S S) φ.hom))
    refine Algebra.TensorProduct.ext_ring (Algebra.TensorProduct.ext_ring
      (AlgHom.ext fun q => ?_))
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.map_tmul, AlgHom.coe_id,
      id_eq]
    rw [AlgEquiv.toAlgHom_apply, Algebra.TensorProduct.cancelBaseChange_tmul,
      AlgEquiv.toAlgHom_apply, Algebra.TensorProduct.cancelBaseChange_tmul]
    simp only [one_smul, Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq]

end ClassifyingStack

/-- The classifying stack `pt/G = BG` of `G = Spec A`, as a pseudofunctor on affine `k`-schemes
(`k`-algebras `R`, covariantly: `Spec R' → Spec R` is `f : R →ₐ[k] R'`) valued in categories:
`Spec R ↦ BG(Spec R) = Torsor k A R`, `f ↦ Torsor.baseChangeFunctor f` (`P ↦ R' ⊗_R P`), with
unitor `R ⊗_R P ≅ P` (`Torsor.baseChangeFunctorId`) and compositor
`R'' ⊗_R P ≅ R'' ⊗_{R'} (R' ⊗_R P)` (`Torsor.baseChangeFunctorComp`). The fpqc descent condition
and algebraicity are properties of this object, not part of it. It lives on classical (ordinary
commutative) `k`-algebras only: it is the classical truncation `cl(pt/G)` of the source's `pt/G`.
Not claimed: `pt/G` as a prestack on derived affine schemes, nor the comparison that restricts it
to this functor; renderings of `Bun_G(X)` and `LocSys_G(X)`
(`Maps(S, LocSys_G(X)) = Maps(S × X_dR, pt/G)`) that need the derived extension cannot be stated
against this declaration.
See more: gaitsgory-outline-gl2, §3.2.1, unnumbered.
Catalogue: rt-def-classifying-stack-bg. -/
def classifyingStack : Pseudofunctor (LocallyDiscrete (CommAlgCat.{u} k)) Cat.{u, u + 1} :=
  pseudofunctorOfIsLocallyDiscrete
    (fun R : LocallyDiscrete (CommAlgCat.{u} k) => Cat.of (Torsor k A R.as))
    (fun {R S : LocallyDiscrete (CommAlgCat.{u} k)} (f : R ⟶ S) =>
      (Torsor.baseChangeFunctor (A := A) f.as.hom).toCatHom)
    (fun R => Cat.Hom.isoMk (Torsor.baseChangeFunctorId (A := A) R.as))
    (fun f g => Cat.Hom.isoMk (Torsor.baseChangeFunctorComp (A := A) f.as.hom g.as.hom))
    (fun {b₀ b₁ b₂ b₃} f g h => by
      ext P : 3
      rw [Cat.eqToHom_app]
      refine Eq.trans ?_ (eqToHom_refl _ _).symm
      refine Torsor.Hom.ext ?_
      change Torsor k A b₀.as at P
      let _ := f.as.hom.toRingHom.toAlgebra
      let _ := g.as.hom.toRingHom.toAlgebra
      let _ := h.as.hom.toRingHom.toAlgebra
      let _ := (g.as.hom.comp f.as.hom).toRingHom.toAlgebra
      let _ := (h.as.hom.comp g.as.hom).toRingHom.toAlgebra
      let _ := (h.as.hom.comp (g.as.hom.comp f.as.hom)).toRingHom.toAlgebra
      have : IsScalarTower b₀.as b₁.as b₂.as := IsScalarTower.of_algebraMap_eq fun _ => rfl
      have : IsScalarTower b₁.as b₂.as b₃.as := IsScalarTower.of_algebraMap_eq fun _ => rfl
      have : IsScalarTower b₀.as b₂.as b₃.as := IsScalarTower.of_algebraMap_eq fun _ => rfl
      have : IsScalarTower b₀.as b₁.as b₃.as := IsScalarTower.of_algebraMap_eq fun _ => rfl
      change (Algebra.TensorProduct.cancelBaseChange b₀.as b₂.as b₃.as b₃.as
          P.carrier).toAlgHom.comp
          ((Algebra.TensorProduct.map (AlgHom.id b₃.as b₃.as)
            (Algebra.TensorProduct.cancelBaseChange b₀.as b₁.as b₂.as b₂.as
              P.carrier).toAlgHom).comp
          ((AlgHom.id b₃.as _).comp
          ((Algebra.TensorProduct.cancelBaseChange b₁.as b₂.as b₃.as b₃.as
              (b₁.as ⊗[b₀.as] P.carrier)).symm.toAlgHom.comp
          (Algebra.TensorProduct.cancelBaseChange b₀.as b₁.as b₃.as b₃.as
              P.carrier).symm.toAlgHom))) =
        AlgHom.id b₃.as (b₃.as ⊗[b₀.as] P.carrier)
      refine Algebra.TensorProduct.ext_ring (AlgHom.ext fun p => ?_)
      simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
        Algebra.TensorProduct.includeRight_apply, AlgHom.coe_id, id_eq,
        Algebra.TensorProduct.map_tmul, AlgEquiv.toAlgHom_apply,
        Algebra.TensorProduct.cancelBaseChange_symm_tmul,
        Algebra.TensorProduct.cancelBaseChange_tmul, one_smul])
    (fun {b₀ b₁} f => by
      ext P : 3
      rw [Cat.eqToHom_app]
      refine Eq.trans ?_ (eqToHom_refl _ _).symm
      refine Torsor.Hom.ext ?_
      change Torsor k A b₀.as at P
      let _ := f.as.hom.toRingHom.toAlgebra
      change (Algebra.TensorProduct.cancelBaseChange b₀.as b₀.as b₁.as b₁.as
          P.carrier).toAlgHom.comp
          ((Algebra.TensorProduct.map (AlgHom.id b₁.as b₁.as)
            (Algebra.TensorProduct.lid b₀.as P.carrier).symm.toAlgHom).comp (AlgHom.id b₁.as _)) =
        AlgHom.id b₁.as (b₁.as ⊗[b₀.as] P.carrier)
      refine Algebra.TensorProduct.ext_ring (AlgHom.ext fun p => ?_)
      simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
        Algebra.TensorProduct.includeRight_apply, AlgHom.coe_id, id_eq,
        Algebra.TensorProduct.map_tmul, AlgEquiv.toAlgHom_apply,
        Algebra.TensorProduct.lid_symm_apply, Algebra.TensorProduct.cancelBaseChange_tmul,
        one_smul])
    (fun {b₀ b₁} f => by
      ext P : 3
      rw [Cat.eqToHom_app]
      refine Eq.trans ?_ (eqToHom_refl _ _).symm
      refine Torsor.Hom.ext ?_
      change Torsor k A b₀.as at P
      let _ := f.as.hom.toRingHom.toAlgebra
      change (Algebra.TensorProduct.cancelBaseChange b₀.as b₁.as b₁.as b₁.as
          P.carrier).toAlgHom.comp
          ((Algebra.TensorProduct.lid b₁.as (b₁.as ⊗[b₀.as] P.carrier)).symm.toAlgHom.comp
            (AlgHom.id b₁.as _)) =
        AlgHom.id b₁.as (b₁.as ⊗[b₀.as] P.carrier)
      refine Algebra.TensorProduct.ext_ring (AlgHom.ext fun p => ?_)
      simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
        Algebra.TensorProduct.includeRight_apply, AlgHom.coe_id, id_eq,
        AlgEquiv.toAlgHom_apply, Algebra.TensorProduct.lid_symm_apply,
        Algebra.TensorProduct.cancelBaseChange_tmul, one_smul])

/-- An algebraic representation of `G = Spec A`: a finite-dimensional right `A`-comodule.
Finite dimension is a choice, read off the page's `ρ_P : Rep(G) → Vect(X)` into vector bundles
(and [DM]); it excludes the regular comodule `A` when `A` is infinite-dimensional. Dictionary: a
right comodule `π : V → V ⊗ A` gives the left action `g · v = (id ⊗ g)(π v)` of the points
`g ∈ G(R) = (A →ₐ[k] R)`, multiplied by convolution; for `R = k` it is a monoid action of the
convolution monoid `A →ₗ[k] k`. Not claimed here: the same for every `R`, nor that every
functorial linear action comes from a unique `π`.
See more: simpson-moduli-ii, §9, unnumbered.
Catalogue: rt-def-category-representations-g. -/
structure Rep where
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [module : Module k carrier]
  [finite : Module.Finite k carrier]
  /-- The coaction. -/
  comodule : RightComodule k A carrier
attribute [instance] Rep.addCommGroup Rep.module Rep.finite

/-- A morphism of representations: a `G`-equivariant linear map (commuting with coactions).
The source prints no definition of a morphism; equivariance is encoded as a comodule map
(`comm`), which is the same as intertwining `v ↦ (id ⊗ x)(π v)` for every point
`x : A →ₐ[k] R` (take `R = A`, `x = id` for the converse).
See more: simpson-moduli-ii, §9, unnumbered.
Catalogue: rt-def-category-representations-g. -/
@[ext]
structure Rep.Hom (V W : Rep k A) where
  hom : V.carrier →ₗ[k] W.carrier
  comm : W.comodule.coact ∘ₗ hom = hom.rTensor A ∘ₗ V.comodule.coact

/-- The category `Rep(G)` of finite-dimensional algebraic representations: the underlying
category only. Its tensor structure is `Rep.monoidalCategory`, its symmetric braiding
`Rep.symmetricCategory`, its `k`-linear structure `Rep.preadditive`, `Rep.linear`.
See more: simpson-moduli-ii, §9, unnumbered.
Catalogue: rt-def-category-representations-g. -/
instance Rep.category : Category (Rep k A) where
  Hom V W := Rep.Hom k A V W
  id V := ⟨LinearMap.id, by rw [LinearMap.rTensor_id, LinearMap.comp_id, LinearMap.id_comp]⟩
  comp f g := ⟨g.hom ∘ₗ f.hom, by
    rw [← LinearMap.comp_assoc, g.comm, LinearMap.comp_assoc, f.comm, LinearMap.rTensor_comp,
      LinearMap.comp_assoc]⟩
  id_comp _ := Rep.Hom.ext (LinearMap.ext fun _ => rfl)
  comp_id _ := Rep.Hom.ext (LinearMap.ext fun _ => rfl)
  assoc _ _ _ := Rep.Hom.ext (LinearMap.ext fun _ => rfl)

/-- The tensor product `f ⊗ g` of comodule maps, bundled with its equivariance for
`Bialgebra.tensorCoaction` (`f ⊗ g` is a comodule map).
See more: simpson-moduli-ii, §9, unnumbered.
Catalogue: rt-def-category-representations-g. -/
def tensorCoactionMap {X X' Y Y' : Type u} [AddCommGroup X] [Module k X]
    [AddCommGroup X'] [Module k X'] [AddCommGroup Y] [Module k Y] [AddCommGroup Y'] [Module k Y']
    {πX : X →ₗ[k] X ⊗[k] A} {πX' : X' →ₗ[k] X' ⊗[k] A} {πY : Y →ₗ[k] Y ⊗[k] A}
    {πY' : Y' →ₗ[k] Y' ⊗[k] A} {f : X →ₗ[k] X'} {g : Y →ₗ[k] Y'}
    (hf : πX' ∘ₗ f = f.rTensor A ∘ₗ πX) (hg : πY' ∘ₗ g = g.rTensor A ∘ₗ πY) :
    {h : X ⊗[k] Y →ₗ[k] X' ⊗[k] Y' //
      Bialgebra.tensorCoaction πX' πY' ∘ₗ h = h.rTensor A ∘ₗ Bialgebra.tensorCoaction πX πY} :=
  ⟨TensorProduct.map f g, by
    refine TensorProduct.ext' fun x y => ?_
    have h1 := LinearMap.congr_fun hf x
    have h2 := LinearMap.congr_fun hg y
    simp only [LinearMap.comp_apply] at h1 h2
    simp only [Bialgebra.tensorCoaction,
      LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe]
    rw [h1, h2]
    generalize πX x = s
    generalize πY y = t
    induction s using TensorProduct.induction_on with
    | zero => simp only [map_zero, zero_tmul]
    | add s s' hs hs' => simp only [map_add, TensorProduct.add_tmul, hs, hs']
    | tmul x a =>
      induction t using TensorProduct.induction_on with
      | zero => simp only [LinearMap.rTensor_tmul, map_zero, tmul_zero]
      | add t t' ht ht' => simp only [map_add, TensorProduct.tmul_add, ht, ht']
      | tmul y b =>
        simp only [LinearMap.rTensor_tmul, tensorTensorTensorComm_tmul, LinearMap.lTensor_tmul,
          LinearMap.mul'_apply, map_tmul]⟩

variable {k A}

/-- The tensor product of comodules is coassociative.
See more: simpson-moduli-ii, §9, unnumbered.
Catalogue: rt-def-category-representations-g. -/
def Rep.tensorComodule (V W : Rep k A) : RightComodule k A (V.carrier ⊗[k] W.carrier) where
  coact := Bialgebra.tensorCoaction V.comodule.coact W.comodule.coact
  coassoc := by
    refine TensorProduct.ext' fun x y => ?_
    have h1 := LinearMap.congr_fun V.comodule.coassoc x
    have h2 := LinearMap.congr_fun W.comodule.coassoc y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1 h2
    let Ψ : (V.carrier ⊗[k] (A ⊗[k] A)) ⊗[k] (W.carrier ⊗[k] (A ⊗[k] A)) →ₗ[k]
        (V.carrier ⊗[k] W.carrier) ⊗[k] (A ⊗[k] A) :=
      (LinearMap.mul' k (A ⊗[k] A)).lTensor _ ∘ₗ
        (tensorTensorTensorComm k V.carrier (A ⊗[k] A) W.carrier (A ⊗[k] A)).toLinearMap
    have L : ∀ s t, TensorProduct.assoc k _ A A
        ((Bialgebra.tensorCoaction V.comodule.coact W.comodule.coact).rTensor A
          ((LinearMap.mul' k A).lTensor _
            (tensorTensorTensorComm k V.carrier A W.carrier A (s ⊗ₜ t)))) =
        Ψ (TensorProduct.assoc k _ A A (V.comodule.coact.rTensor A s) ⊗ₜ
          TensorProduct.assoc k _ A A (W.comodule.coact.rTensor A t)) := by
      intro s t
      induction s using TensorProduct.induction_on with
      | zero => simp only [zero_tmul, map_zero]
      | add s s' hs hs' => simp only [map_add, TensorProduct.add_tmul, hs, hs']
      | tmul x a =>
        induction t using TensorProduct.induction_on with
        | zero => simp only [tmul_zero, map_zero, LinearMap.rTensor_tmul]
        | add t t' ht ht' => simp only [map_add, TensorProduct.tmul_add, ht, ht']
        | tmul y b =>
          simp only [Bialgebra.tensorCoaction, LinearMap.comp_apply, LinearEquiv.coe_coe,
            tensorTensorTensorComm_tmul, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
            LinearMap.rTensor_tmul, TensorProduct.map_tmul, Ψ]
          generalize V.comodule.coact x = s
          generalize W.comodule.coact y = t
          induction s using TensorProduct.induction_on with
          | zero => simp only [zero_tmul, map_zero]
          | add s s' hs hs' => simp only [map_add, TensorProduct.add_tmul, hs, hs']
          | tmul x a' =>
            induction t using TensorProduct.induction_on with
            | zero => simp only [tmul_zero, map_zero, zero_tmul, assoc_tmul]
            | add t t' ht ht' => simp only [map_add, TensorProduct.tmul_add, ht, ht',
                TensorProduct.add_tmul]
            | tmul y b' => simp only [tensorTensorTensorComm_tmul, LinearMap.lTensor_tmul,
                LinearMap.mul'_apply, assoc_tmul, Algebra.TensorProduct.tmul_mul_tmul]
    have R : ∀ s t, (Coalgebra.comul (R := k) (A := A)).lTensor _
        ((LinearMap.mul' k A).lTensor _
          (tensorTensorTensorComm k V.carrier A W.carrier A (s ⊗ₜ t))) =
        Ψ ((Coalgebra.comul (R := k) (A := A)).lTensor _ s ⊗ₜ
          (Coalgebra.comul (R := k) (A := A)).lTensor _ t) := by
      intro s t
      induction s using TensorProduct.induction_on with
      | zero => simp only [zero_tmul, map_zero]
      | add s s' hs hs' => simp only [map_add, TensorProduct.add_tmul, hs, hs']
      | tmul x a =>
        induction t using TensorProduct.induction_on with
        | zero => simp only [tmul_zero, map_zero, LinearMap.lTensor_tmul]
        | add t t' ht ht' => simp only [map_add, TensorProduct.tmul_add, ht, ht']
        | tmul y b =>
          simp only [tensorTensorTensorComm_tmul, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
            Bialgebra.comul_mul, Ψ, LinearMap.comp_apply, LinearEquiv.coe_coe]
    have e : Bialgebra.tensorCoaction V.comodule.coact W.comodule.coact (x ⊗ₜ y) =
        (LinearMap.mul' k A).lTensor _ (tensorTensorTensorComm k V.carrier A W.carrier A
          (V.comodule.coact x ⊗ₜ W.comodule.coact y)) := rfl
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [e, L, R, h1, h2]
  coact_counit := by
    refine TensorProduct.ext' fun x y => ?_
    have h1 := LinearMap.congr_fun V.comodule.coact_counit x
    have h2 := LinearMap.congr_fun W.comodule.coact_counit y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.id_apply] at h1 h2
    simp only [LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearMap.id_apply, Bialgebra.tensorCoaction, TensorProduct.map_tmul]
    conv_rhs => rw [← h1, ← h2]
    generalize V.comodule.coact x = s
    generalize W.comodule.coact y = t
    induction s using TensorProduct.induction_on with
    | zero => simp only [zero_tmul, map_zero]
    | add s s' hs hs' => simp only [map_add, TensorProduct.add_tmul, hs, hs']
    | tmul x a =>
      induction t using TensorProduct.induction_on with
      | zero => simp only [tmul_zero, map_zero, LinearMap.lTensor_tmul, rid_tmul]
      | add t t' ht ht' => simp only [map_add, TensorProduct.tmul_add, ht, ht']
      | tmul y b =>
        simp only [tensorTensorTensorComm_tmul, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
            Bialgebra.counit_mul, rid_tmul, tmul_smul]
        rw [← TensorProduct.smul_tmul', smul_smul, mul_comm]

variable (k A) in
/-- The unit representation `k`, coaction `c ↦ c ⊗ 1`.
See more: simpson-moduli-ii, §9, unnumbered.
Catalogue: rt-def-category-representations-g. -/
def Rep.unitComodule : RightComodule k A k where
  coact := (TensorProduct.mk k k A).flip 1
  coassoc := by ext; simp only [LinearMap.rTensor_comp_flip_mk, LinearMap.coe_comp,
      LinearEquiv.coe_coe, Function.comp_apply, LinearMap.flip_apply, mk_apply, assoc_tmul,
      LinearMap.lTensor_tmul, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
  coact_counit := by ext; simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearMap.flip_apply, mk_apply, LinearMap.lTensor_tmul, Bialgebra.counit_one, rid_tmul,
      smul_eq_mul, mul_one, LinearMap.id_coe, id_eq]

/-- A comodule map that is a linear equivalence is an isomorphism of representations.
See more: simpson-moduli-ii, §9, unnumbered.
Catalogue: rt-def-category-representations-g. -/
def Rep.isoOfLinearEquiv {V W : Rep k A} (e : V.carrier ≃ₗ[k] W.carrier)
    (h : W.comodule.coact ∘ₗ e.toLinearMap = e.toLinearMap.rTensor A ∘ₗ V.comodule.coact) :
    V ≅ W where
  hom := ⟨e.toLinearMap, h⟩
  inv := ⟨e.symm.toLinearMap, by
    refine LinearMap.ext fun w => (LinearEquiv.rTensor A e).injective ?_
    have hw := LinearMap.congr_fun h (e.symm w)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at hw
    have hs : (e.symm.toLinearMap.rTensor A) (W.comodule.coact w) =
        (LinearEquiv.rTensor A e).symm (W.comodule.coact w) := rfl
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hs, LinearEquiv.apply_symm_apply, hw]
    rfl⟩
  hom_inv_id := Rep.Hom.ext (LinearMap.ext fun v => e.symm_apply_apply v)
  inv_hom_id := Rep.Hom.ext (LinearMap.ext fun w => e.apply_symm_apply w)

/-- The tensor category `Rep(G)`: `V ⊗ W` with the coaction `π_{V ⊗ W}(v ⊗ w) = Σ (v₀ ⊗ w₀) ⊗ v₁w₁`,
unit `k` with `c ↦ c ⊗ 1`, associator and unitors those of `k`-modules. The commutativity
constraint is `Rep.symmetricCategory`; the `k`-linear structure is `Rep.linear`, with
`Rep.monoidalPreadditive` and `Rep.monoidalLinear`.
See more: simpson-moduli-ii, §9, unnumbered.
Catalogue: rt-def-category-representations-g. -/
instance Rep.monoidalCategory : MonoidalCategory (Rep k A) where
  tensorObj V W := ⟨V.carrier ⊗[k] W.carrier, V.tensorComodule W⟩
  whiskerLeft V _ _ g := ⟨TensorProduct.map LinearMap.id g.hom, (tensorCoactionMap k A
    (by rw [LinearMap.rTensor_id, LinearMap.comp_id, LinearMap.id_comp]) g.comm).2⟩
  whiskerRight f W := ⟨TensorProduct.map f.hom LinearMap.id, (tensorCoactionMap k A f.comm
    (by rw [LinearMap.rTensor_id, LinearMap.comp_id, LinearMap.id_comp])).2⟩
  tensorHom f g := ⟨TensorProduct.map f.hom g.hom, (tensorCoactionMap k A f.comm g.comm).2⟩
  tensorUnit := ⟨k, Rep.unitComodule k A⟩
  associator V W U := Rep.isoOfLinearEquiv (TensorProduct.assoc k _ _ _) (by
    show Bialgebra.tensorCoaction V.comodule.coact
        (Bialgebra.tensorCoaction W.comodule.coact U.comodule.coact) ∘ₗ
      (TensorProduct.assoc k V.carrier W.carrier U.carrier).toLinearMap =
    (TensorProduct.assoc k V.carrier W.carrier U.carrier).toLinearMap.rTensor A ∘ₗ
      Bialgebra.tensorCoaction (Bialgebra.tensorCoaction V.comodule.coact W.comodule.coact)
        U.comodule.coact
    refine TensorProduct.ext_threefold fun x y z => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_tmul]
    simp only [Bialgebra.tensorCoaction, LinearMap.comp_apply, LinearEquiv.coe_coe,
      TensorProduct.map_tmul]
    generalize V.comodule.coact x = s
    generalize W.comodule.coact y = t
    generalize U.comodule.coact z = r
    induction s using TensorProduct.induction_on with
    | zero => simp only [zero_tmul, map_zero]
    | add s s' hs hs' => simp only [map_add, TensorProduct.add_tmul, hs, hs']
    | tmul x a =>
      induction t using TensorProduct.induction_on with
      | zero => simp only [zero_tmul, map_zero, tmul_zero]
      | add t t' ht ht' => simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add,
          ht, ht']
      | tmul y b =>
        induction r using TensorProduct.induction_on with
        | zero => simp only [tmul_zero, map_zero, tensorTensorTensorComm_tmul,
            LinearMap.lTensor_tmul, LinearMap.mul'_apply]
        | add r r' hr hr' => simp only [map_add, TensorProduct.tmul_add, hr, hr']
        | tmul z c => simp only [tensorTensorTensorComm_tmul, LinearMap.lTensor_tmul,
            LinearMap.mul'_apply, mul_assoc, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
            assoc_tmul])
  leftUnitor V := Rep.isoOfLinearEquiv (TensorProduct.lid k _) (by
    show V.comodule.coact ∘ₗ (TensorProduct.lid k V.carrier).toLinearMap =
      (TensorProduct.lid k V.carrier).toLinearMap.rTensor A ∘ₗ
        Bialgebra.tensorCoaction (Rep.unitComodule k A).coact V.comodule.coact
    refine TensorProduct.ext' fun c x => ?_
    dsimp only [Rep.unitComodule]
    simp only [Bialgebra.tensorCoaction, LinearMap.comp_apply, LinearEquiv.coe_coe,
      TensorProduct.map_tmul, TensorProduct.lid_tmul, map_smul]
    generalize V.comodule.coact x = s
    induction s using TensorProduct.induction_on with
    | zero => simp only [smul_zero, LinearMap.flip_apply, mk_apply, tmul_zero, map_zero]
    | add s s' hs hs' => simp only [map_add, TensorProduct.tmul_add, smul_add, hs, hs']
    | tmul x a => simp only [smul_tmul', LinearMap.flip_apply, mk_apply,
        tensorTensorTensorComm_tmul, LinearMap.lTensor_tmul, LinearMap.mul'_apply, one_mul,
            LinearMap.rTensor_tmul, LinearEquiv.coe_coe, lid_tmul])
  rightUnitor V := Rep.isoOfLinearEquiv (TensorProduct.rid k _) (by
    show V.comodule.coact ∘ₗ (TensorProduct.rid k V.carrier).toLinearMap =
      (TensorProduct.rid k V.carrier).toLinearMap.rTensor A ∘ₗ
        Bialgebra.tensorCoaction V.comodule.coact (Rep.unitComodule k A).coact
    refine TensorProduct.ext' fun x c => ?_
    dsimp only [Rep.unitComodule]
    simp only [Bialgebra.tensorCoaction, LinearMap.comp_apply, LinearEquiv.coe_coe,
      TensorProduct.map_tmul, TensorProduct.rid_tmul, map_smul]
    generalize V.comodule.coact x = s
    induction s using TensorProduct.induction_on with
    | zero => simp only [smul_zero, LinearMap.flip_apply, mk_apply, zero_tmul, map_zero]
    | add s s' hs hs' => simp only [map_add, TensorProduct.add_tmul, smul_add, hs, hs']
    | tmul x a => simp only [smul_tmul', LinearMap.flip_apply, mk_apply,
        tensorTensorTensorComm_tmul, LinearMap.lTensor_tmul, LinearMap.mul'_apply, mul_one,
            LinearMap.rTensor_tmul, LinearEquiv.coe_coe, rid_tmul])
  tensorHom_def _ _ := Rep.Hom.ext (TensorProduct.ext' fun _ _ => rfl)
  id_tensorHom_id _ _ := Rep.Hom.ext (TensorProduct.ext' fun _ _ => rfl)
  tensorHom_comp_tensorHom _ _ _ _ := Rep.Hom.ext (TensorProduct.ext' fun _ _ => rfl)
  whiskerLeft_id _ _ := Rep.Hom.ext (TensorProduct.ext' fun _ _ => rfl)
  id_whiskerRight _ _ := Rep.Hom.ext (TensorProduct.ext' fun _ _ => rfl)
  associator_naturality _ _ _ := Rep.Hom.ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
  leftUnitor_naturality _ := Rep.Hom.ext (TensorProduct.ext' fun _ _ => by
    dsimp only [CategoryStruct.comp, Rep.category, Rep.isoOfLinearEquiv]
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, map_tmul,
        LinearMap.id_coe, id_eq, lid_tmul, map_smul])
  rightUnitor_naturality _ := Rep.Hom.ext (TensorProduct.ext' fun _ _ => by
    dsimp only [CategoryStruct.comp, Rep.category, Rep.isoOfLinearEquiv]
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, map_tmul,
        LinearMap.id_coe, id_eq, rid_tmul, map_smul])
  pentagon _ _ _ _ := Rep.Hom.ext (TensorProduct.ext_fourfold fun _ _ _ _ => by
    dsimp only [CategoryStruct.comp, Rep.category, Rep.isoOfLinearEquiv]
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe,
      TensorProduct.assoc_tmul, LinearMap.id_apply])
  triangle _ _ := Rep.Hom.ext (TensorProduct.ext_threefold fun _ _ _ => by
    dsimp only [CategoryStruct.comp, Rep.category, Rep.isoOfLinearEquiv]
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, assoc_tmul, map_tmul,
        LinearMap.id_coe, id_eq, lid_tmul, tmul_smul, rid_tmul, smul_tmul])

/-- The swap `V ⊗ W → W ⊗ V`, `v ⊗ w ↦ w ⊗ v`, is a comodule map for
`Bialgebra.tensorCoaction`: `Σ (w₀ ⊗ v₀) ⊗ w₁v₁ = Σ (w₀ ⊗ v₀) ⊗ v₁w₁` as `A` is commutative.
See more: simpson-moduli-ii, §9, unnumbered.
Catalogue: rt-def-category-representations-g. -/
theorem Rep.tensorCoaction_comm (V W : Rep k A) :
    Bialgebra.tensorCoaction W.comodule.coact V.comodule.coact ∘ₗ
        (TensorProduct.comm k V.carrier W.carrier).toLinearMap =
      (TensorProduct.comm k V.carrier W.carrier).toLinearMap.rTensor A ∘ₗ
        Bialgebra.tensorCoaction V.comodule.coact W.comodule.coact := by
  refine TensorProduct.ext' fun x y => ?_
  simp only [Bialgebra.tensorCoaction, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.comm_tmul, TensorProduct.map_tmul]
  generalize V.comodule.coact x = s
  generalize W.comodule.coact y = t
  induction s using TensorProduct.induction_on with
  | zero => simp only [zero_tmul, tmul_zero, map_zero]
  | add s s' hs hs' => simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add, hs, hs']
  | tmul x a =>
    induction t using TensorProduct.induction_on with
    | zero => simp only [zero_tmul, tmul_zero, map_zero]
    | add t t' ht ht' => simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add, ht,
        ht']
    | tmul y b =>
      simp only [tensorTensorTensorComm_tmul, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
        LinearMap.rTensor_tmul, LinearEquiv.coe_coe, comm_tmul]
      rw [mul_comm]

/-- The symmetric braiding of `Rep(G)`, the ⸤commutative⸥ structure of a tensor category:
`β_{V,W} : V ⊗ W ≅ W ⊗ V`, `v ⊗ w ↦ w ⊗ v` (`TensorProduct.comm`), a comodule map because `A`
is commutative; `β_{W,V} ∘ β_{V,W} = id`.
See more: simpson-moduli-ii, §9, unnumbered.
Catalogue: rt-def-category-representations-g. -/
instance Rep.symmetricCategory : SymmetricCategory (Rep k A) where
  braiding V W := Rep.isoOfLinearEquiv (TensorProduct.comm k _ _) (Rep.tensorCoaction_comm V W)
  braiding_naturality_right _ _ _ _ := Rep.Hom.ext (TensorProduct.ext' fun _ _ => rfl)
  braiding_naturality_left _ _ := Rep.Hom.ext (TensorProduct.ext' fun _ _ => rfl)
  hexagon_forward _ _ _ := Rep.Hom.ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
  hexagon_reverse _ _ _ := Rep.Hom.ext (TensorProduct.ext_threefold' fun _ _ _ => rfl)
  symmetry _ _ := Rep.Hom.ext (TensorProduct.ext' fun _ _ => rfl)

/-- The sum `f + g` of comodule maps (pointwise), a comodule map.
See more: simpson-moduli-ii, §9, unnumbered.
Catalogue: rt-def-category-representations-g. -/
instance Rep.Hom.instAdd (V W : Rep k A) : Add (V ⟶ W) where
  add f g := ⟨f.hom + g.hom, by
    rw [LinearMap.comp_add, f.comm, g.comm, LinearMap.rTensor_add, LinearMap.add_comp]⟩

/-- The zero comodule map.
See more: simpson-moduli-ii, §9, unnumbered.
Catalogue: rt-def-category-representations-g. -/
instance Rep.Hom.instZero (V W : Rep k A) : Zero (V ⟶ W) where
  zero := ⟨0, by rw [LinearMap.comp_zero, LinearMap.rTensor_zero, LinearMap.zero_comp]⟩

/-- The scalar multiple `c • f` of a comodule map (pointwise), a comodule map.
See more: simpson-moduli-ii, §9, unnumbered.
Catalogue: rt-def-category-representations-g. -/
instance Rep.Hom.instSMul (V W : Rep k A) : SMul k (V ⟶ W) where
  smul c f := ⟨c • f.hom, by
    rw [LinearMap.comp_smul, f.comm, LinearMap.rTensor_smul, LinearMap.smul_comp]⟩

/-- The negative `-f` of a comodule map, `(-1) • f`.
See more: simpson-moduli-ii, §9, unnumbered.
Catalogue: rt-def-category-representations-g. -/
instance Rep.Hom.instNeg (V W : Rep k A) : Neg (V ⟶ W) where
  neg f := ⟨-f.hom, by
    rw [LinearMap.comp_neg, f.comm, LinearMap.rTensor_neg, LinearMap.neg_comp]⟩

/-- The difference `f - g` of comodule maps (pointwise), a comodule map.
See more: simpson-moduli-ii, §9, unnumbered.
Catalogue: rt-def-category-representations-g. -/
instance Rep.Hom.instSub (V W : Rep k A) : Sub (V ⟶ W) where
  sub f g := ⟨f.hom - g.hom, by
    rw [LinearMap.comp_sub, f.comm, g.comm, LinearMap.rTensor_sub, LinearMap.sub_comp]⟩

/-- `n • f` for `n : ℕ`, as `(n : k) • f`.
See more: simpson-moduli-ii, §9, unnumbered.
Catalogue: rt-def-category-representations-g. -/
instance Rep.Hom.instNSMul (V W : Rep k A) : SMul ℕ (V ⟶ W) where
  smul n f := (n : k) • f

/-- `n • f` for `n : ℤ`, as `(n : k) • f`.
See more: simpson-moduli-ii, §9, unnumbered.
Catalogue: rt-def-category-representations-g. -/
instance Rep.Hom.instZSMul (V W : Rep k A) : SMul ℤ (V ⟶ W) where
  smul n f := (n : k) • f

/-- The comodule maps `V ⟶ W` are an additive group, embedded in `V →ₗ[k] W` by `hom`.
See more: simpson-moduli-ii, §9, unnumbered.
Catalogue: rt-def-category-representations-g. -/
instance Rep.Hom.instAddCommGroup (V W : Rep k A) : AddCommGroup (V ⟶ W) :=
  Function.Injective.addCommGroup (fun f : V ⟶ W => f.hom) (fun _ _ h => Rep.Hom.ext h) rfl
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun f n => Nat.cast_smul_eq_nsmul k n f.hom) (fun f n => Int.cast_smul_eq_zsmul k n f.hom)

/-- The comodule maps `V ⟶ W` are a `k`-module, embedded in `V →ₗ[k] W` by `hom`.
See more: simpson-moduli-ii, §9, unnumbered.
Catalogue: rt-def-category-representations-g. -/
instance Rep.Hom.instModule (V W : Rep k A) : Module k (V ⟶ W) :=
  Function.Injective.module k
    ({ toFun := fun f : V ⟶ W => f.hom, map_zero' := rfl, map_add' := fun _ _ => rfl } :
      (V ⟶ W) →+ (V.carrier →ₗ[k] W.carrier))
    (fun _ _ h => Rep.Hom.ext h) (fun _ _ => rfl)

/-- `Rep(G)` is preadditive: comodule maps add pointwise and composition is biadditive.
See more: simpson-moduli-ii, §9, unnumbered.
Catalogue: rt-def-category-representations-g. -/
instance Rep.preadditive : Preadditive (Rep k A) where
  add_comp _ _ _ _ _ g := Rep.Hom.ext (LinearMap.ext fun _ => map_add g.hom _ _)
  comp_add _ _ _ _ _ _ := Rep.Hom.ext (LinearMap.ext fun _ => rfl)

/-- `Rep(G)` is `k`-linear, the ⸤C-linear⸥ structure of a tensor category: comodule maps form a
`k`-module and composition is `k`-bilinear.
See more: simpson-moduli-ii, §9, unnumbered.
Catalogue: rt-def-category-representations-g. -/
instance Rep.linear : Linear k (Rep k A) where
  smul_comp _ _ _ c _ g := Rep.Hom.ext (LinearMap.ext fun _ => map_smul g.hom c _)
  comp_smul _ _ _ _ _ _ := Rep.Hom.ext (LinearMap.ext fun _ => rfl)

/-- The tensor product of `Rep(G)` is additive in each variable.
See more: simpson-moduli-ii, §9, unnumbered.
Catalogue: rt-def-category-representations-g. -/
instance Rep.monoidalPreadditive : MonoidalPreadditive (Rep k A) where
  whiskerLeft_zero := Rep.Hom.ext (TensorProduct.ext' fun x _ => by
    change x ⊗ₜ[k] 0 = 0
    exact tmul_zero _ _)
  zero_whiskerRight := Rep.Hom.ext (TensorProduct.ext' fun _ y => by
    change 0 ⊗ₜ[k] y = 0
    exact zero_tmul _ _)
  whiskerLeft_add f g := Rep.Hom.ext (TensorProduct.ext' fun x y => by
    change x ⊗ₜ[k] (f.hom y + g.hom y) = x ⊗ₜ[k] f.hom y + x ⊗ₜ[k] g.hom y
    exact tmul_add _ _ _)
  add_whiskerRight f g := Rep.Hom.ext (TensorProduct.ext' fun x y => by
    change (f.hom x + g.hom x) ⊗ₜ[k] y = f.hom x ⊗ₜ[k] y + g.hom x ⊗ₜ[k] y
    exact add_tmul _ _ _)

/-- The tensor product of `Rep(G)` is `k`-linear in each variable.
See more: simpson-moduli-ii, §9, unnumbered.
Catalogue: rt-def-category-representations-g. -/
instance Rep.monoidalLinear : MonoidalLinear k (Rep k A) where
  whiskerLeft_smul _ _ _ c f := Rep.Hom.ext (TensorProduct.ext' fun x y => by
    change x ⊗ₜ[k] (c • f.hom y) = c • (x ⊗ₜ[k] f.hom y)
    exact tmul_smul _ _ _)
  smul_whiskerRight c _ _ f _ := Rep.Hom.ext (TensorProduct.ext' fun x y => by
    change (c • f.hom x) ⊗ₜ[k] y = c • (f.hom x ⊗ₜ[k] y)
    exact smul_tmul' _ _ _)

/-- A continuous representation of `Γ` (`ᴸG^geo`, `ᴸG^T`) algebraic on `Ĝ` along a homomorphism
`ι : Ĝ(E) →* Γ` (`Ĝ(E) = WithConv (A →ₐ[E] E)`, the convolution group `AlgHom.convGroup`): matrix
coefficients are continuous, and `ρ(ι x) v = (id ⊗ x)(π v)` for a comodule `π` on `V`.
See more: zhu-intro-affine-grassmannians, §5.5, unnumbered (p. 78).
Catalogue: rt-def-categories-rep-c-q-rep-c-q-mixed-continuous-algebraic-repres. -/
def IsContinuousAlgebraic [TopologicalSpace k] {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    (ι : WithConv (A →ₐ[k] k) →* Γ) (V : FDRep k Γ) : Prop :=
  (∀ (f : Module.Dual k V) (v : V), Continuous fun g => f (V.ρ g v)) ∧
    ∃ c : RightComodule k A V, ∀ (x : A →ₐ[k] k) (v : V),
      V.ρ (ι (WithConv.toConv x)) v = TensorProduct.rid k V (x.toLinearMap.lTensor V (c.coact v))

/-- The category `Rep^c_E(Γ)` of continuous representations algebraic on `Ĝ`, full in `FDRep E Γ`.
See more: zhu-intro-affine-grassmannians, §5.5, unnumbered (p. 78).
Catalogue: rt-def-categories-rep-c-q-rep-c-q-mixed-continuous-algebraic-repres. -/
abbrev ContinuousAlgebraicRep [TopologicalSpace k] {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    (ι : WithConv (A →ₐ[k] k) →* Γ) : Type (u + 1) :=
  ObjectProperty.FullSubcategory (IsContinuousAlgebraic ι)
variable (B : Type u) [CommRing B] [Algebra k B]

variable (k A) in
/-- The `H`-action on `X`, `H = Spec A`, as a right `A`-comodule algebra `B = Γ(X, O)`:
a right comodule whose coaction `B → B ⊗ A` is unital and multiplicative.
See more: bezrukavnikov-two-realizations-affine-hecke, §4.2.1, unnumbered.
Catalogue: rt-def-category-coh-fr-free-equivariant-sheaves. -/
structure RightComoduleAlgebra extends RightComodule k A B where
  coact_one : coact 1 = 1
  coact_mul (a b : B) : coact (a * b) = coact a * coact b

/-- The diagonal `H`-coaction on `V ⊗ O = B ⊗ V`, `B = Γ(X, O)`.
See more: bezrukavnikov-two-realizations-affine-hecke, §4.2.1, unnumbered.
Catalogue: rt-def-category-coh-fr-free-equivariant-sheaves. -/
def Rep.freeCoact (πB : RightComodule k A B) (V : Rep k A) :
    B ⊗[k] V.carrier →ₗ[k] (B ⊗[k] V.carrier) ⊗[k] A :=
  Bialgebra.tensorCoaction πB.coact V.comodule.coact

/-- An object `V ⊗ O` of `Coh^H_fr(X)`, `H = Spec A` acting on `X`, `Γ(X, O) = B`.
See more: bezrukavnikov-two-realizations-affine-hecke, §4.2.1, unnumbered.
Catalogue: rt-def-category-coh-fr-free-equivariant-sheaves. -/
structure FreeEquivariantSheaf (πB : RightComoduleAlgebra k A B) where
  rep : Rep k A

/-- A morphism `V₁ ⊗ O → V₂ ⊗ O` of `H`-equivariant sheaves: `B`-linear and `H`-equivariant.
See more: bezrukavnikov-two-realizations-affine-hecke, §4.2.1, unnumbered.
Catalogue: rt-def-category-coh-fr-free-equivariant-sheaves. -/
@[ext]
structure FreeEquivariantSheaf.Hom {πB : RightComoduleAlgebra k A B}
    (V W : FreeEquivariantSheaf B πB) where
  hom : B ⊗[k] V.rep.carrier →ₗ[k] B ⊗[k] W.rep.carrier
  linear (b : B) (x : B ⊗[k] V.rep.carrier) : hom (b • x) = b • hom x
  comm : W.rep.freeCoact B πB.toRightComodule ∘ₗ hom =
    hom.rTensor A ∘ₗ V.rep.freeCoact B πB.toRightComodule

/-- The category `Coh^H_fr(X)` of free `H`-equivariant sheaves.
See more: bezrukavnikov-two-realizations-affine-hecke, §4.2.1, unnumbered.
Catalogue: rt-def-category-coh-fr-free-equivariant-sheaves. -/
instance FreeEquivariantSheaf.category (πB : RightComoduleAlgebra k A B) :
    Category (FreeEquivariantSheaf B πB) where
  Hom V W := FreeEquivariantSheaf.Hom B V W
  id V := ⟨LinearMap.id, fun _ _ => rfl, by
    rw [LinearMap.rTensor_id, LinearMap.comp_id, LinearMap.id_comp]⟩
  comp f g := ⟨g.hom ∘ₗ f.hom, fun b x => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, f.linear, g.linear], by
    rw [← LinearMap.comp_assoc, g.comm, LinearMap.comp_assoc, f.comm, LinearMap.rTensor_comp,
      LinearMap.comp_assoc]⟩
  id_comp _ := FreeEquivariantSheaf.Hom.ext (LinearMap.ext fun _ => rfl)
  comp_id _ := FreeEquivariantSheaf.Hom.ext (LinearMap.ext fun _ => rfl)
  assoc _ _ _ := FreeEquivariantSheaf.Hom.ext (LinearMap.ext fun _ => rfl)

variable {B}

section Monoidal
variable (X Y : Type u) [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]

variable (B) in
/-- The product of trivial bundles, `(b ⊗ x) ⊗ (c ⊗ y) ↦ bc ⊗ (x ⊗ y)`.
See more: bezrukavnikov-two-realizations-affine-hecke, §4.2.1, unnumbered.
Catalogue: rt-def-category-coh-fr-free-equivariant-sheaves. -/
def FreeEquivariantSheaf.mulTensor : (B ⊗[k] X) ⊗[k] (B ⊗[k] Y) →ₗ[k] B ⊗[k] (X ⊗[k] Y) :=
  (LinearMap.mul' k B).rTensor _ ∘ₗ (tensorTensorTensorComm k B X B Y).toLinearMap

variable (B) in
/-- `b ⊗ (x ⊗ y) ↦ (b ⊗ x) ⊗ (1 ⊗ y)`.
See more: bezrukavnikov-two-realizations-affine-hecke, §4.2.1, unnumbered.
Catalogue: rt-def-category-coh-fr-free-equivariant-sheaves. -/
def FreeEquivariantSheaf.splitTensor : B ⊗[k] (X ⊗[k] Y) →ₗ[k] (B ⊗[k] X) ⊗[k] (B ⊗[k] Y) :=
  (tensorTensorTensorComm k B B X Y).toLinearMap ∘ₗ ((TensorProduct.mk k B B).flip 1).rTensor _

end Monoidal

variable {πB : RightComoduleAlgebra k A B}

/-- The tensor product `f ⊗ g : (V₁ ⊗ V₂) ⊗ O → (W₁ ⊗ W₂) ⊗ O` of morphisms of free
sheaves, `b ⊗ (v₁ ⊗ v₂) ↦ f(b ⊗ v₁) · g(1 ⊗ v₂)`.
See more: bezrukavnikov-two-realizations-affine-hecke, §4.2.1, unnumbered.
Catalogue: rt-def-category-coh-fr-free-equivariant-sheaves. -/
def FreeEquivariantSheaf.tensorHom {V₁ W₁ V₂ W₂ : FreeEquivariantSheaf B πB} (f : V₁ ⟶ W₁)
    (g : V₂ ⟶ W₂) :
    (⟨V₁.rep ⊗ V₂.rep⟩ : FreeEquivariantSheaf B πB) ⟶ ⟨W₁.rep ⊗ W₂.rep⟩ where
  hom := mulTensor B _ _ ∘ₗ TensorProduct.map f.hom g.hom ∘ₗ splitTensor B _ _
  linear b x := by
    have hsl : ∀ {X Y : Type u} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
        (b : B) (u : B ⊗[k] X) (t : B ⊗[k] Y),
        mulTensor B X Y ((b • u) ⊗ₜ t) = b • mulTensor B X Y (u ⊗ₜ t) := by
      intro X Y _ _ _ _ b u t
      induction u using TensorProduct.induction_on with
      | zero => simp only [smul_zero, zero_tmul, map_zero]
      | add u u' hu hu' => simp only [smul_add, TensorProduct.add_tmul, map_add, hu, hu']
      | tmul c x =>
        induction t using TensorProduct.induction_on with
        | zero => simp only [tmul_zero, map_zero, smul_zero]
        | add t t' ht ht' => simp only [smul_add, TensorProduct.tmul_add, map_add, ht, ht']
        | tmul d y => simp only [mulTensor, smul_tmul', smul_eq_mul, LinearMap.coe_comp,
            LinearEquiv.coe_coe, Function.comp_apply, tensorTensorTensorComm_tmul,
            LinearMap.rTensor_tmul, LinearMap.mul'_apply, mul_assoc]
    induction x using TensorProduct.induction_on with
    | zero => simp only [smul_zero, map_zero]
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
    | tmul c v =>
      induction v using TensorProduct.induction_on with
      | zero => simp only [tmul_zero, smul_zero, map_zero]
      | add v w hv hw => simp only [TensorProduct.tmul_add, smul_add, map_add, hv, hw]
      | tmul v w =>
        have hb : (b * c) ⊗ₜ[k] v = b • (c ⊗ₜ[k] v) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul]
        rw [TensorProduct.smul_tmul', smul_eq_mul]
        simp only [splitTensor, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.rTensor_tmul,
          LinearMap.flip_apply, TensorProduct.mk_apply, tensorTensorTensorComm_tmul,
          TensorProduct.map_tmul]
        rw [hb, f.linear, hsl]
  comm := by
    have hsplit : ∀ {X Y : Type u} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
        (πX : X →ₗ[k] X ⊗[k] A) (πY : Y →ₗ[k] Y ⊗[k] A),
        Bialgebra.tensorCoaction (Bialgebra.tensorCoaction πB.coact πX)
            (Bialgebra.tensorCoaction πB.coact πY) ∘ₗ splitTensor B X Y =
          (splitTensor B X Y).rTensor A ∘ₗ
            Bialgebra.tensorCoaction πB.coact (Bialgebra.tensorCoaction πX πY) := by
      intro X Y _ _ _ _ πX πY
      refine TensorProduct.ext_threefold' fun b x y => ?_
      simp only [splitTensor, Bialgebra.tensorCoaction, LinearMap.comp_apply, LinearEquiv.coe_coe,
        TensorProduct.map_tmul, LinearMap.rTensor_tmul, LinearMap.flip_apply,
        TensorProduct.mk_apply,
        tensorTensorTensorComm_tmul, πB.coact_one, Algebra.TensorProduct.one_def]
      generalize πB.coact b = β
      generalize πX x = s
      generalize πY y = t
      induction β using TensorProduct.induction_on with
      | zero => simp only [zero_tmul, map_zero]
      | add β β' hβ hβ' => simp only [map_add, TensorProduct.add_tmul, hβ, hβ']
      | tmul b a =>
        induction s using TensorProduct.induction_on with
        | zero => simp only [tmul_zero, map_zero, zero_tmul]
        | add s s' hs hs' => simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add,
            hs, hs']
        | tmul x c =>
          induction t using TensorProduct.induction_on with
          | zero => simp only [tensorTensorTensorComm_tmul, LinearMap.lTensor_tmul,
              LinearMap.mul'_apply, tmul_zero, map_zero]
          | add t t' ht ht' => simp only [map_add, TensorProduct.tmul_add,
              ht, ht']
          | tmul y d => simp only [tensorTensorTensorComm_tmul, LinearMap.lTensor_tmul,
              LinearMap.mul'_apply, one_mul, mul_assoc, LinearMap.rTensor_tmul,
              LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, LinearMap.flip_apply,
              mk_apply]
    have hmul : ∀ {X Y : Type u} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
        (πX : X →ₗ[k] X ⊗[k] A) (πY : Y →ₗ[k] Y ⊗[k] A),
        Bialgebra.tensorCoaction πB.coact (Bialgebra.tensorCoaction πX πY) ∘ₗ mulTensor B X Y =
          (mulTensor B X Y).rTensor A ∘ₗ Bialgebra.tensorCoaction
            (Bialgebra.tensorCoaction πB.coact πX) (Bialgebra.tensorCoaction πB.coact πY) := by
      intro X Y _ _ _ _ πX πY
      refine TensorProduct.ext_fourfold' fun b x c y => ?_
      simp only [mulTensor, Bialgebra.tensorCoaction, LinearMap.comp_apply, LinearEquiv.coe_coe,
        TensorProduct.map_tmul, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
        tensorTensorTensorComm_tmul, πB.coact_mul]
      generalize πB.coact b = β
      generalize πB.coact c = γ
      generalize πX x = s
      generalize πY y = t
      induction β using TensorProduct.induction_on with
      | zero => simp only [zero_mul, zero_tmul, map_zero]
      | add β β' hβ hβ' => simp only [map_add, add_mul, TensorProduct.add_tmul, hβ, hβ']
      | tmul b a =>
        induction γ using TensorProduct.induction_on with
        | zero => simp only [mul_zero, zero_tmul, map_zero, tmul_zero]
        | add γ γ' hγ hγ' => simp only [map_add, mul_add, TensorProduct.add_tmul,
            TensorProduct.tmul_add, hγ, hγ']
        | tmul c a' =>
          induction s using TensorProduct.induction_on with
          | zero => simp only [Algebra.TensorProduct.tmul_mul_tmul, zero_tmul, map_zero, tmul_zero]
          | add s s' hs hs' => simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add,
              hs, hs']
          | tmul x e =>
            induction t using TensorProduct.induction_on with
            | zero => simp only [Algebra.TensorProduct.tmul_mul_tmul, tmul_zero, map_zero,
                tensorTensorTensorComm_tmul, LinearMap.lTensor_tmul, LinearMap.mul'_apply]
            | add t t' ht ht' => simp only [map_add, TensorProduct.tmul_add,
                ht, ht']
            | tmul y e' => simp only [Algebra.TensorProduct.tmul_mul_tmul,
                tensorTensorTensorComm_tmul, LinearMap.lTensor_tmul, LinearMap.mul'_apply,
                    mul_left_comm, mul_comm, LinearMap.rTensor_tmul, LinearMap.coe_comp,
                    LinearEquiv.coe_coe, Function.comp_apply]
    refine LinearMap.ext fun x => ?_
    have e1 := LinearMap.congr_fun (hsplit V₁.rep.comodule.coact
      V₂.rep.comodule.coact) x
    have e2 := LinearMap.congr_fun (tensorCoactionMap k A f.comm g.comm).2
      (splitTensor B _ _ x)
    have e3 := LinearMap.congr_fun (hmul W₁.rep.comodule.coact
      W₂.rep.comodule.coact) (TensorProduct.map f.hom g.hom (splitTensor B _ _ x))
    simp only [LinearMap.comp_apply] at e1 e2 e3 ⊢
    rw [LinearMap.rTensor_comp, LinearMap.rTensor_comp]
    simp only [LinearMap.comp_apply]
    exact e3.trans (congrArg ((mulTensor B _ _).rTensor A)
      (e2.trans (congrArg ((TensorProduct.map f.hom g.hom).rTensor A) e1)))

/-- A comodule map `φ : V₁ → V₂` gives `id ⊗ φ : V₁ ⊗ O → V₂ ⊗ O`.
See more: bezrukavnikov-two-realizations-affine-hecke, §4.2.1, unnumbered.
Catalogue: rt-def-category-coh-fr-free-equivariant-sheaves. -/
def FreeEquivariantSheaf.homOfLinearMap {V W : Rep k A} (φ : V.carrier →ₗ[k] W.carrier)
    (h : W.comodule.coact ∘ₗ φ = φ.rTensor A ∘ₗ V.comodule.coact) :
    (⟨V⟩ : FreeEquivariantSheaf B πB) ⟶ ⟨W⟩ where
  hom := φ.lTensor B
  linear b x := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [smul_zero, map_zero]
    | tmul c v => simp only [smul_tmul', smul_eq_mul, LinearMap.lTensor_tmul]
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  comm := (tensorCoactionMap k A
    (by rw [LinearMap.rTensor_id, LinearMap.comp_id, LinearMap.id_comp]) h).2

/-- A comodule isomorphism `e : V₁ ≅ V₂` gives `id ⊗ e : V₁ ⊗ O ≅ V₂ ⊗ O`.
See more: bezrukavnikov-two-realizations-affine-hecke, §4.2.1, unnumbered.
Catalogue: rt-def-category-coh-fr-free-equivariant-sheaves. -/
def FreeEquivariantSheaf.isoOfLinearEquiv (V W : Rep k A) (e : V.carrier ≃ₗ[k] W.carrier)
    (h : W.comodule.coact ∘ₗ e.toLinearMap = e.toLinearMap.rTensor A ∘ₗ V.comodule.coact) :
    (⟨V⟩ : FreeEquivariantSheaf B πB) ≅ ⟨W⟩ where
  hom := homOfLinearMap e.toLinearMap h
  inv := homOfLinearMap e.symm.toLinearMap (Rep.isoOfLinearEquiv e h).inv.comm
  hom_inv_id := FreeEquivariantSheaf.Hom.ext (TensorProduct.ext' fun b v => by
    change e.symm.toLinearMap.lTensor B (e.toLinearMap.lTensor B (b ⊗ₜ v)) = b ⊗ₜ v
    simp only [LinearMap.lTensor_tmul, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply])
  inv_hom_id := FreeEquivariantSheaf.Hom.ext (TensorProduct.ext' fun b v => by
    change e.toLinearMap.lTensor B (e.symm.toLinearMap.lTensor B (b ⊗ₜ v)) = b ⊗ₜ v
    simp only [LinearMap.lTensor_tmul, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply])

/-- The underlying map of `isoOfLinearEquiv V W e h` is `id_B ⊗ e`.
See more: bezrukavnikov-two-realizations-affine-hecke, §4.2.1, unnumbered.
Catalogue: rt-def-category-coh-fr-free-equivariant-sheaves. -/
theorem FreeEquivariantSheaf.isoOfLinearEquiv_hom_hom (V W : Rep k A)
    (e : V.carrier ≃ₗ[k] W.carrier)
    (h : W.comodule.coact ∘ₗ e.toLinearMap = e.toLinearMap.rTensor A ∘ₗ V.comodule.coact) :
    (isoOfLinearEquiv (πB := πB) V W e h).hom.hom = e.toLinearMap.lTensor B := rfl

/-- The tensor product bifunctor `⊗ : Coh^H_fr(X) × Coh^H_fr(X) ⥤ Coh^H_fr(X)`,
`(V₁ ⊗ O, V₂ ⊗ O) ↦ (V₁ ⊗ V₂) ⊗ O`, `(f, g) ↦ f ⊗ g`.
See more: bezrukavnikov-two-realizations-affine-hecke, §4.2.1, unnumbered.
Catalogue: rt-def-category-coh-fr-free-equivariant-sheaves. -/
def FreeEquivariantSheaf.tensorFunctor :
    FreeEquivariantSheaf B πB × FreeEquivariantSheaf B πB ⥤ FreeEquivariantSheaf B πB where
  obj V := ⟨V.1.rep ⊗ V.2.rep⟩
  map f := tensorHom f.1 f.2
  map_id V := FreeEquivariantSheaf.Hom.ext (TensorProduct.ext_threefold' fun b v w => by
    change mulTensor B _ _ ((b ⊗ₜ[k] v) ⊗ₜ[k] ((1 : B) ⊗ₜ[k] w)) = b ⊗ₜ[k] (v ⊗ₜ[k] w)
    simp only [mulTensor, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        tensorTensorTensorComm_tmul, LinearMap.rTensor_tmul, LinearMap.mul'_apply, mul_one])
  map_comp f g := by
    have htm : ∀ {V₁ W₁ V₂ W₂ : FreeEquivariantSheaf B πB} (f : V₁ ⟶ W₁) (g : V₂ ⟶ W₂) (b : B)
        (v : V₁.rep.carrier) (w : V₂.rep.carrier), (tensorHom f g).hom (b ⊗ₜ (v ⊗ₜ w)) =
          mulTensor B _ _ (f.hom (b ⊗ₜ v) ⊗ₜ g.hom ((1 : B) ⊗ₜ w)) := fun _ _ _ _ _ => rfl
    have hsl : ∀ {X Y : Type u} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
        (b : B) (u : B ⊗[k] X) (t : B ⊗[k] Y),
        mulTensor B X Y ((b • u) ⊗ₜ t) = b • mulTensor B X Y (u ⊗ₜ t) := by
      intro X Y _ _ _ _ b u t
      induction u using TensorProduct.induction_on with
      | zero => simp only [smul_zero, zero_tmul, map_zero]
      | add u u' hu hu' => simp only [smul_add, TensorProduct.add_tmul, map_add, hu, hu']
      | tmul c x =>
        induction t using TensorProduct.induction_on with
        | zero => simp only [tmul_zero, map_zero, smul_zero]
        | add t t' ht ht' => simp only [smul_add, TensorProduct.tmul_add, map_add, ht, ht']
        | tmul d y => simp only [mulTensor, smul_tmul', smul_eq_mul, LinearMap.coe_comp,
            LinearEquiv.coe_coe, Function.comp_apply, tensorTensorTensorComm_tmul,
            LinearMap.rTensor_tmul, LinearMap.mul'_apply, mul_assoc]
    have hsr : ∀ {X Y : Type u} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
        (b : B) (u : B ⊗[k] X) (t : B ⊗[k] Y),
        mulTensor B X Y (u ⊗ₜ (b • t)) = b • mulTensor B X Y (u ⊗ₜ t) := by
      intro X Y _ _ _ _ b u t
      induction u using TensorProduct.induction_on with
      | zero => simp only [zero_tmul, map_zero, smul_zero]
      | add u u' hu hu' => simp only [smul_add, TensorProduct.add_tmul, map_add, hu, hu']
      | tmul c x =>
        induction t using TensorProduct.induction_on with
        | zero => simp only [smul_zero, tmul_zero, map_zero]
        | add t t' ht ht' => simp only [smul_add, TensorProduct.tmul_add, map_add, ht, ht']
        | tmul d y => simp only [mulTensor, smul_tmul', smul_eq_mul, LinearMap.coe_comp,
            LinearEquiv.coe_coe, Function.comp_apply, tensorTensorTensorComm_tmul,
            LinearMap.rTensor_tmul, LinearMap.mul'_apply, mul_left_comm]
    have hmt : ∀ {V₁ W₁ V₂ W₂ : FreeEquivariantSheaf B πB} (f : V₁ ⟶ W₁) (g : V₂ ⟶ W₂)
        (u : B ⊗[k] V₁.rep.carrier) (t : B ⊗[k] V₂.rep.carrier),
        (tensorHom f g).hom (mulTensor B _ _ (u ⊗ₜ t)) = mulTensor B _ _ (f.hom u ⊗ₜ g.hom t) := by
      intro V₁ W₁ V₂ W₂ f g u t
      induction u using TensorProduct.induction_on with
      | zero => simp only [zero_tmul, map_zero]
      | add u u' hu hu' => simp only [TensorProduct.add_tmul, map_add, hu, hu']
      | tmul b v =>
        induction t using TensorProduct.induction_on with
        | zero => simp only [tmul_zero, map_zero]
        | add t t' ht ht' => simp only [TensorProduct.tmul_add, map_add, ht, ht']
        | tmul c w =>
          have hb : b ⊗ₜ[k] v = b • ((1 : B) ⊗ₜ[k] v) := by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          have hc : c ⊗ₜ[k] w = c • ((1 : B) ⊗ₜ[k] w) := by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          have hbc : (b * c) ⊗ₜ[k] v = (b * c) • ((1 : B) ⊗ₜ[k] v) := by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          have hm : mulTensor B V₁.rep.carrier V₂.rep.carrier ((b ⊗ₜ[k] v) ⊗ₜ[k] (c ⊗ₜ[k] w)) =
              (b * c) ⊗ₜ[k] (v ⊗ₜ[k] w) := by
            simp only [mulTensor, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
                tensorTensorTensorComm_tmul, LinearMap.rTensor_tmul, LinearMap.mul'_apply]
          rw [hm, htm f g, hbc, f.linear, hsl]
          conv_rhs => rw [hb, hc, f.linear, g.linear, hsl, hsr,
            smul_smul]
    exact FreeEquivariantSheaf.Hom.ext (TensorProduct.ext_threefold' fun b v w => by
      change _ = (tensorHom g.1 g.2).hom ((tensorHom f.1 f.2).hom _)
      rw [htm, htm, hmt]
      rfl)

/-- The tensor category `Coh^H_fr(X)`: `(V₁ ⊗ O) ⊗ (V₂ ⊗ O) = (V₁ ⊗ V₂) ⊗ O`, unit `O = k ⊗ O`,
associator and unitors those of `Rep(H)` tensored with `O`.
See more: bezrukavnikov-two-realizations-affine-hecke, §4.2.1, unnumbered.
Catalogue: rt-def-category-coh-fr-free-equivariant-sheaves. -/
instance FreeEquivariantSheaf.monoidalCategory :
    MonoidalCategory (FreeEquivariantSheaf B πB) where
  tensorObj V W := ⟨V.rep ⊗ W.rep⟩
  whiskerLeft V _ _ g := tensorHom (𝟙 V) g
  whiskerRight f W := tensorHom f (𝟙 W)
  tensorHom f g := tensorHom f g
  tensorUnit := ⟨𝟙_ (Rep k A)⟩
  associator V W U :=
    isoOfLinearEquiv _ _ (TensorProduct.assoc k _ _ _) (α_ V.rep W.rep U.rep).hom.comm
  leftUnitor V := isoOfLinearEquiv _ _ (TensorProduct.lid k _) (λ_ V.rep).hom.comm
  rightUnitor V := isoOfLinearEquiv _ _ (TensorProduct.rid k _) (ρ_ V.rep).hom.comm
  tensorHom_def {X₁ Y₁ X₂ Y₂} f g := by
    have h := (tensorFunctor (πB := πB)).map_comp (X := (X₁, X₂)) (Y := (Y₁, X₂))
      (Z := (Y₁, Y₂)) (f, 𝟙 X₂) (𝟙 Y₁, g)
    rw [prod_comp, Category.comp_id, Category.id_comp] at h
    exact h
  id_tensorHom_id V W := (tensorFunctor (πB := πB)).map_id (V, W)
  tensorHom_comp_tensorHom {X₁ Y₁ Z₁ X₂ Y₂ Z₂} f₁ f₂ g₁ g₂ :=
    ((tensorFunctor (πB := πB)).map_comp (X := (X₁, X₂)) (Y := (Y₁, Y₂)) (Z := (Z₁, Z₂))
      (f₁, f₂) (g₁, g₂)).symm
  whiskerLeft_id V W := (tensorFunctor (πB := πB)).map_id (V, W)
  id_whiskerRight V W := (tensorFunctor (πB := πB)).map_id (V, W)
  associator_naturality f₁ f₂ f₃ := by
    have hext : ∀ {V W : FreeEquivariantSheaf B πB} {f g : V ⟶ W},
        f.hom ∘ₗ TensorProduct.mk k B V.rep.carrier 1 =
          g.hom ∘ₗ TensorProduct.mk k B V.rep.carrier 1 → f = g := by
      intro V W f g h
      refine FreeEquivariantSheaf.Hom.ext (TensorProduct.ext' fun b v => ?_)
      have hv := LinearMap.congr_fun h v
      simp only [LinearMap.comp_apply, TensorProduct.mk_apply] at hv
      have hb : b ⊗ₜ[k] v = b • ((1 : B) ⊗ₜ[k] v) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hb, f.linear, g.linear, hv]
    have hassoc : ∀ {X Y Z : Type u} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
        [AddCommGroup Z] [Module k Z] (u : B ⊗[k] X) (t : B ⊗[k] Y) (r : B ⊗[k] Z),
        (TensorProduct.assoc k X Y Z).toLinearMap.lTensor B
            (mulTensor B _ _ (mulTensor B _ _ (u ⊗ₜ t) ⊗ₜ r)) =
          mulTensor B _ _ (u ⊗ₜ mulTensor B _ _ (t ⊗ₜ r)) := by
      intro X Y Z _ _ _ _ _ _ u t r
      induction u using TensorProduct.induction_on with
      | zero => simp only [zero_tmul, map_zero]
      | add u u' hu hu' => simp only [TensorProduct.add_tmul, map_add, hu, hu']
      | tmul b x =>
        induction t using TensorProduct.induction_on with
        | zero => simp only [tmul_zero, map_zero, zero_tmul]
        | add t t' ht ht' => simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add,
            ht, ht']
        | tmul c y =>
          induction r using TensorProduct.induction_on with
          | zero => simp only [tmul_zero, map_zero]
          | add r r' hr hr' => simp only [TensorProduct.tmul_add, map_add, hr, hr']
          | tmul d z => simp only [mulTensor, LinearMap.coe_comp, LinearEquiv.coe_coe,
              Function.comp_apply, tensorTensorTensorComm_tmul, LinearMap.rTensor_tmul,
              LinearMap.mul'_apply, mul_assoc, LinearMap.lTensor_tmul, assoc_tmul]
    exact hext (TensorProduct.ext_threefold fun x y z => by
      simp only [LinearMap.comp_apply]
      exact hassoc _ _ _)
  leftUnitor_naturality {V W} f := by
    have hext : ∀ {V W : FreeEquivariantSheaf B πB} {f g : V ⟶ W},
        f.hom ∘ₗ TensorProduct.mk k B V.rep.carrier 1 =
          g.hom ∘ₗ TensorProduct.mk k B V.rep.carrier 1 → f = g := by
      intro V W f g h
      refine FreeEquivariantSheaf.Hom.ext (TensorProduct.ext' fun b v => ?_)
      have hv := LinearMap.congr_fun h v
      simp only [LinearMap.comp_apply, TensorProduct.mk_apply] at hv
      have hb : b ⊗ₜ[k] v = b • ((1 : B) ⊗ₜ[k] v) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hb, f.linear, g.linear, hv]
    have hlid : ∀ {X : Type u} [AddCommGroup X] [Module k X] (b : B) (c : k) (u : B ⊗[k] X),
        (TensorProduct.lid k X).toLinearMap.lTensor B (mulTensor B _ _ ((b ⊗ₜ c) ⊗ₜ u)) =
          c • b • u := by
      intro X _ _ b c u
      induction u using TensorProduct.induction_on with
      | zero => simp only [tmul_zero, map_zero, smul_zero]
      | add u u' hu hu' => simp only [TensorProduct.tmul_add, map_add, hu, hu', smul_add]
      | tmul d x =>
        simp only [mulTensor, LinearMap.comp_apply, LinearEquiv.coe_coe,
            tensorTensorTensorComm_tmul,
          LinearMap.rTensor_tmul, LinearMap.mul'_apply, LinearMap.lTensor_tmul,
          TensorProduct.lid_tmul]
        simp only [TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_eq_mul]
    exact hext (TensorProduct.ext' fun c x => by
      change (TensorProduct.lid k W.rep.carrier).toLinearMap.lTensor B
          (mulTensor B k W.rep.carrier (((1 : B) ⊗ₜ[k] (c : k)) ⊗ₜ[k] f.hom ((1 : B) ⊗ₜ[k] x))) =
        f.hom ((TensorProduct.lid k V.rep.carrier).toLinearMap.lTensor B
          ((1 : B) ⊗ₜ[k] ((c : k) ⊗ₜ[k] x)))
      rw [hlid, LinearMap.lTensor_tmul, LinearEquiv.coe_coe, TensorProduct.lid_tmul,
        TensorProduct.tmul_smul, LinearMap.map_smul_of_tower, one_smul])
  rightUnitor_naturality {V W} f := by
    have hext : ∀ {V W : FreeEquivariantSheaf B πB} {f g : V ⟶ W},
        f.hom ∘ₗ TensorProduct.mk k B V.rep.carrier 1 =
          g.hom ∘ₗ TensorProduct.mk k B V.rep.carrier 1 → f = g := by
      intro V W f g h
      refine FreeEquivariantSheaf.Hom.ext (TensorProduct.ext' fun b v => ?_)
      have hv := LinearMap.congr_fun h v
      simp only [LinearMap.comp_apply, TensorProduct.mk_apply] at hv
      have hb : b ⊗ₜ[k] v = b • ((1 : B) ⊗ₜ[k] v) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hb, f.linear, g.linear, hv]
    have hrid : ∀ {X : Type u} [AddCommGroup X] [Module k X] (u : B ⊗[k] X) (c : k),
        (TensorProduct.rid k X).toLinearMap.lTensor B (mulTensor B _ _ (u ⊗ₜ ((1 : B) ⊗ₜ c))) =
          c • u := by
      intro X _ _ u c
      induction u using TensorProduct.induction_on with
      | zero => simp only [zero_tmul, map_zero, smul_zero]
      | add u u' hu hu' => simp only [TensorProduct.add_tmul, map_add, hu, hu', smul_add]
      | tmul d x =>
        simp only [mulTensor, LinearMap.comp_apply, LinearEquiv.coe_coe,
            tensorTensorTensorComm_tmul,
          LinearMap.rTensor_tmul, LinearMap.mul'_apply, LinearMap.lTensor_tmul,
          TensorProduct.rid_tmul,
          mul_one]
        rw [TensorProduct.tmul_smul]
    exact hext (TensorProduct.ext' fun x c => by
      change (TensorProduct.rid k W.rep.carrier).toLinearMap.lTensor B
          (mulTensor B W.rep.carrier k (f.hom ((1 : B) ⊗ₜ[k] x) ⊗ₜ[k] ((1 : B) ⊗ₜ[k] (c : k)))) =
        f.hom ((TensorProduct.rid k V.rep.carrier).toLinearMap.lTensor B
          ((1 : B) ⊗ₜ[k] (x ⊗ₜ[k] (c : k))))
      rw [hrid, LinearMap.lTensor_tmul, LinearEquiv.coe_coe, TensorProduct.rid_tmul,
        TensorProduct.tmul_smul, LinearMap.map_smul_of_tower])
  pentagon W X Y Z := by
    have htm : ∀ {V₁ W₁ V₂ W₂ : FreeEquivariantSheaf B πB} (f : V₁ ⟶ W₁) (g : V₂ ⟶ W₂) (b : B)
        (v : V₁.rep.carrier) (w : V₂.rep.carrier), (tensorHom f g).hom (b ⊗ₜ (v ⊗ₜ w)) =
          mulTensor B _ _ (f.hom (b ⊗ₜ v) ⊗ₜ g.hom ((1 : B) ⊗ₜ w)) := fun _ _ _ _ _ => rfl
    have hl : ∀ {V₁ W₁ V₂ W₂ : FreeEquivariantSheaf B πB} (f : V₁ ⟶ W₁) (g : V₂ ⟶ W₂)
        {φ : V₁.rep.carrier →ₗ[k] W₁.rep.carrier} {ψ : V₂.rep.carrier →ₗ[k] W₂.rep.carrier},
        f.hom = φ.lTensor B → g.hom = ψ.lTensor B →
          (tensorHom f g).hom = (TensorProduct.map φ ψ).lTensor B := by
      intro V₁ W₁ V₂ W₂ f g φ ψ hf hg
      refine TensorProduct.ext_threefold' fun b v w => ?_
      rw [htm f g, hf, hg]
      simp only [mulTensor, LinearMap.lTensor_tmul, LinearMap.coe_comp, LinearEquiv.coe_coe,
          Function.comp_apply, tensorTensorTensorComm_tmul, LinearMap.rTensor_tmul,
          LinearMap.mul'_apply, mul_one, map_tmul]
    refine FreeEquivariantSheaf.Hom.ext ?_
    dsimp only [CategoryStruct.comp, FreeEquivariantSheaf.category]
    erw [hl (𝟙 W) _ (LinearMap.lTensor_id _ _).symm (isoOfLinearEquiv_hom_hom _ _ _ _),
      hl _ (𝟙 Z) (isoOfLinearEquiv_hom_hom _ _ _ _) (LinearMap.lTensor_id _ _).symm]
    dsimp only [isoOfLinearEquiv, homOfLinearMap]
    rw [← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp, ← LinearMap.lTensor_comp]
    exact congrArg (LinearMap.lTensor B)
      (congrArg Rep.Hom.hom (MonoidalCategory.pentagon W.rep X.rep Y.rep Z.rep))
  triangle X Y := by
    have htm : ∀ {V₁ W₁ V₂ W₂ : FreeEquivariantSheaf B πB} (f : V₁ ⟶ W₁) (g : V₂ ⟶ W₂) (b : B)
        (v : V₁.rep.carrier) (w : V₂.rep.carrier), (tensorHom f g).hom (b ⊗ₜ (v ⊗ₜ w)) =
          mulTensor B _ _ (f.hom (b ⊗ₜ v) ⊗ₜ g.hom ((1 : B) ⊗ₜ w)) := fun _ _ _ _ _ => rfl
    have hl : ∀ {V₁ W₁ V₂ W₂ : FreeEquivariantSheaf B πB} (f : V₁ ⟶ W₁) (g : V₂ ⟶ W₂)
        {φ : V₁.rep.carrier →ₗ[k] W₁.rep.carrier} {ψ : V₂.rep.carrier →ₗ[k] W₂.rep.carrier},
        f.hom = φ.lTensor B → g.hom = ψ.lTensor B →
          (tensorHom f g).hom = (TensorProduct.map φ ψ).lTensor B := by
      intro V₁ W₁ V₂ W₂ f g φ ψ hf hg
      refine TensorProduct.ext_threefold' fun b v w => ?_
      rw [htm f g, hf, hg]
      simp only [mulTensor, LinearMap.lTensor_tmul, LinearMap.coe_comp, LinearEquiv.coe_coe,
          Function.comp_apply, tensorTensorTensorComm_tmul, LinearMap.rTensor_tmul,
          LinearMap.mul'_apply, mul_one, map_tmul]
    refine FreeEquivariantSheaf.Hom.ext ?_
    dsimp only [CategoryStruct.comp, FreeEquivariantSheaf.category]
    erw [hl (𝟙 X) _ (LinearMap.lTensor_id _ _).symm (isoOfLinearEquiv_hom_hom _ _ _ _),
      hl _ (𝟙 Y) (isoOfLinearEquiv_hom_hom _ _ _ _) (LinearMap.lTensor_id _ _).symm,
      isoOfLinearEquiv_hom_hom, ← LinearMap.lTensor_comp]
    exact congrArg (LinearMap.lTensor B)
      (congrArg Rep.Hom.hom (MonoidalCategory.triangle X.rep Y.rep))

end AlgebraicGeometry.AffineGroupScheme
