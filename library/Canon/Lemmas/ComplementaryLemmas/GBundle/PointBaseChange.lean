import Canon.AlgebraicGeometry.FarguesFontaine.PhiBundle.BaseChange
import Canon.AlgebraicGeometry.FarguesFontaine.PhiBundle.Point

/-!
# Base change of bundles with trivial underlying torsor

The base change from `R` to `A` of the tensor functor `V ↦ R ⊗ V` of a point `c` of `G(R)` is the
tensor functor `V ↦ A ⊗ V` of the image of `c` in `G(A)`.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct Published2.GroupFunctor

noncomputable section

namespace ComplementaryLemmas

variable {E : Type u} [CommRing E] {R A : Type u} [CommRing R] [CommRing A] [Algebra E R]
  [Algebra E A] [Algebra R A] [IsScalarTower E R A] {σ : R ≃ₐ[E] R} {τ : A ≃ₐ[E] A}
  (h : ∀ r : R, τ (algebraMap R A r) = algebraMap R A (σ r)) {G : CommAlgCat.{u} E ⥤ GrpCat.{u}}
  (c : G.obj (CommAlgCat.of E R))

theorem cancelBaseChange_one_tmul {V : Type u} [AddCommGroup V] [Module E V] (y : R ⊗[E] V) :
    AlgebraTensorModule.cancelBaseChange E R A A V (1 ⊗ₜ y) =
      (IsScalarTower.toAlgHom E R A).toLinearMap.rTensor V y := by
  induction y using TensorProduct.induction_on with
  | zero => simp only [tmul_zero, map_zero]
  | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
  | tmul r v =>
    rw [AlgebraTensorModule.cancelBaseChange_tmul, Algebra.smul_def, mul_one]
    rfl

variable (A) in
/-- The image of a point of `G(R)` in `G(A)`. -/
abbrev pointImage : G.obj (CommAlgCat.of E A) :=
  (G.map (CommAlgCat.ofHom (IsScalarTower.toAlgHom E R A))).hom c

theorem cancelBaseChange_tmul_act (V : Rep G) (a : A) (r : R) (v : V) :
    AlgebraTensorModule.cancelBaseChange E R A A V
        (a ⊗ₜ V.act (CommAlgCat.of E R) c (r ⊗ₜ v)) =
      (algebraMap R A r * a) • V.act (CommAlgCat.of E A) (pointImage A c) (1 ⊗ₜ v) := by
  have hr : r ⊗ₜ[E] v = r • ((1 : R) ⊗ₜ[E] v) := by rw [smul_tmul', smul_eq_mul, mul_one]
  have ha : ∀ y : R ⊗[E] V, (r • a) ⊗ₜ[R] y = (algebraMap R A r * a) • ((1 : A) ⊗ₜ[R] y) :=
    fun y => by rw [smul_tmul', smul_eq_mul, mul_one, Algebra.smul_def]
  rw [hr, map_smul, ← smul_tmul, ha, map_smul, cancelBaseChange_one_tmul,
    V.act_map (CommAlgCat.ofHom (IsScalarTower.toAlgHom E R A)) c v]
  rfl

include h in
theorem cancelBaseChange_frob (V : Rep G) {Φ : A ⊗[R] (R ⊗[E] V) ≃+ A ⊗[R] (R ⊗[E] V)}
    (hΦ : ∀ a y, Φ (a ⊗ₜ y) = τ a ⊗ₜ pointFrobenius σ c V y) (x : A ⊗[R] (R ⊗[E] V)) :
    AlgebraTensorModule.cancelBaseChange E R A A V (Φ x) =
      pointFrobenius τ (pointImage A c) V (AlgebraTensorModule.cancelBaseChange E R A A V x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a y =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [tmul_zero, map_zero]
    | add y z hy hz => simp only [tmul_add, map_add, hy, hz]
    | tmul r v =>
      have hv : (r • a) ⊗ₜ[E] v = (r • a) • ((1 : A) ⊗ₜ[E] v) := by
        rw [smul_tmul', smul_eq_mul, mul_one]
      rw [hΦ, pointFrobenius_apply, frobeniusTensor_tmul, cancelBaseChange_tmul_act,
        AlgebraTensorModule.cancelBaseChange_tmul, pointFrobenius_apply, hv, frobeniusTensor_smul,
        map_smul, frobeniusTensor_tmul, map_one, Algebra.smul_def, map_mul, h]

omit [Algebra E A] [IsScalarTower E R A] in
theorem hom_ext_one_tmul_one_tmul {V : Type u} {M : Type*} [AddCommGroup V] [Module E V]
    [AddCommGroup M] [Module A M] {f g : A ⊗[R] (R ⊗[E] V) →ₗ[A] M}
    (hfg : ∀ v, f (1 ⊗ₜ (1 ⊗ₜ v)) = g (1 ⊗ₜ (1 ⊗ₜ v))) : f = g := by
  refine hom_ext_one_tmul fun y => ?_
  induction y using TensorProduct.induction_on with
  | zero => simp only [tmul_zero, map_zero]
  | add y z hy hz => simp only [tmul_add, map_add, hy, hz]
  | tmul r v =>
    have hr : (1 : A) ⊗ₜ[R] (r ⊗ₜ[E] v) = algebraMap R A r • ((1 : A) ⊗ₜ[R] ((1 : R) ⊗ₜ[E] v)) := by
      rw [algebraMap_smul, ← tmul_smul, smul_tmul', smul_eq_mul, mul_one]
    rw [hr, map_smul, map_smul, hfg]

/-- The isomorphism `A ⊗ (R ⊗ V) ≅ A ⊗ V` of tensor functors. -/
def pointBaseChange : pointBundle σ c ⋙ PhiBundle.baseChange h ≅ pointBundle τ (pointImage A c) :=
  NatIso.ofComponents (fun V => PhiBundle.isoOfLinearEquiv
    (AlgebraTensorModule.cancelBaseChange E R A A V.obj)
    (cancelBaseChange_frob h c V.obj fun _ _ => rfl))
    fun _ => PhiBundle.hom_ext (hom_ext_one_tmul_one_tmul fun _ => rfl)

instance : (pointBaseChange h c).hom.IsMonoidal where
  unit := PhiBundle.hom_ext (LinearMap.ext_ring (by
    change ((1 : R) • (1 : A)) ⊗ₜ[E] (1 : E) = (1 : A) ⊗ₜ[E] (1 : E)
    rw [one_smul]))
  tensor V W := PhiBundle.hom_ext (TensorProduct.ext (hom_ext_one_tmul_one_tmul fun v =>
    hom_ext_one_tmul_one_tmul fun w => by
      change (((1 : R) * 1) • ((1 : A) * 1)) ⊗ₜ[E] (v ⊗ₜ[E] w) =
        (((1 : R) • (1 : A)) * ((1 : R) • (1 : A))) ⊗ₜ[E] (v ⊗ₜ[E] w)
      rw [mul_one, one_smul, one_smul]))

end ComplementaryLemmas
