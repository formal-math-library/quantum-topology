import Canon.AlgebraicGeometry.FarguesFontaine.PhiAlgebra
import Canon.AlgebraicGeometry.FarguesFontaine.PhiBundle.BaseChange

/-!
# Pull-back of vector bundles between Fargues–Fontaine curves

A map of rings with Frobenius gives the base change functor of `φ`-modules. This file compares the
base changes along the identity and along composites with the identity and with the composites.
-/

universe w u

open CategoryTheory MonoidalCategory TensorProduct

noncomputable section

namespace ComplementaryLemmas.PhiBundle

variable {E : Type w} [CommRing E] {R A B : PhiAlgebra.{w, u} E}

/-- The base change of `φ`-modules along a map of algebras with Frobenius. -/
def pullback (f : R ⟶ A) : PhiBundle R.frob ⥤ PhiBundle A.frob :=
  letI := f.toAlgHom.toRingHom.toAlgebra
  baseChange f.frob_apply

instance (f : R ⟶ A) : (pullback f).Monoidal :=
  letI := f.toAlgHom.toRingHom.toAlgebra
  inferInstanceAs (baseChange f.frob_apply).Monoidal

/-- The element `a ⊗ x` of a base change. -/
def pullbackTMul (f : R ⟶ A) {M : PhiBundle R.frob} (a : A.ring) (x : M.carrier) :
    ((pullback f).obj M).carrier :=
  letI := f.toAlgHom.toRingHom.toAlgebra
  (a ⊗ₜ[R.ring] x : A.ring ⊗[R.ring] M.carrier)

theorem smul_pullbackTMul (f : R ⟶ A) {M : PhiBundle R.frob} (a b : A.ring) (x : M.carrier) :
    a • pullbackTMul f b x = pullbackTMul f (a * b) x := rfl

theorem pullback_map_tmul (f : R ⟶ A) {M N : PhiBundle R.frob} (φ : M ⟶ N) (a : A.ring)
    (x : M.carrier) : Hom.toLinearMap ((pullback f).map φ) (pullbackTMul f a x) =
      pullbackTMul f a (Hom.toLinearMap φ x) := rfl

theorem pullback_μ (f : R ⟶ A) (M N : PhiBundle R.frob) (a b : A.ring) (x : M.carrier)
    (y : N.carrier) : Hom.toLinearMap (Functor.LaxMonoidal.μ (pullback f) M N)
      (pullbackTMul f a x ⊗ₜ pullbackTMul f b y) =
    pullbackTMul f (M := tensor M N) (a * b) (x ⊗ₜ y) :=
  letI := f.toAlgHom.toRingHom.toAlgebra
  Published2.GroupFunctor.baseMul_tmul a b x y

theorem pullback_induction {f : R ⟶ A} {M : PhiBundle R.frob}
    {P : ((pullback f).obj M).carrier → Prop} (y : ((pullback f).obj M).carrier)
    (tmul : ∀ a x, P (pullbackTMul f a x)) (add : ∀ x y, P x → P y → P (x + y)) : P y := by
  let := f.toAlgHom.toRingHom.toAlgebra
  have h : pullbackTMul f (0 : A.ring) (0 : M.carrier) = 0 := TensorProduct.zero_tmul _ _
  exact TensorProduct.induction_on (motive := P) y (h ▸ tmul 0 0) tmul add

/-- Maps out of a base change agree when they agree on the elements `1 ⊗ x`. -/
theorem pullback_hom_ext {f : R ⟶ A} {M : PhiBundle R.frob} {N : PhiBundle A.frob}
    {φ ψ : (pullback f).obj M ⟶ N}
    (h : ∀ x, Hom.toLinearMap φ (pullbackTMul f 1 x) = Hom.toLinearMap ψ (pullbackTMul f 1 x)) :
    φ = ψ := by
  refine hom_ext (LinearMap.ext fun y => ?_)
  induction y using pullback_induction with
  | tmul a x =>
    have e : pullbackTMul f a x = a • pullbackTMul f 1 x := by rw [smul_pullbackTMul, mul_one]
    rw [e, map_smul, map_smul, h]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Maps out of a tensor product of base changes agree when they agree on the elements
`(1 ⊗ x) ⊗ (1 ⊗ y)`. -/
theorem tensor_pullback_hom_ext {f : R ⟶ A} {M N : PhiBundle R.frob} {P : PhiBundle A.frob}
    {φ ψ : (pullback f).obj M ⊗ (pullback f).obj N ⟶ P}
    (h : ∀ x y, Hom.toLinearMap φ (pullbackTMul f 1 x ⊗ₜ pullbackTMul f 1 y) =
      Hom.toLinearMap ψ (pullbackTMul f 1 x ⊗ₜ pullbackTMul f 1 y)) : φ = ψ := by
  refine hom_ext (TensorProduct.ext' fun s t => ?_)
  induction s using pullback_induction with
  | add s s' hs hs' => rw [add_tmul, map_add, map_add, hs, hs']
  | tmul a x =>
    induction t using pullback_induction with
    | add t t' ht ht' => rw [tmul_add, map_add, map_add, ht, ht']
    | tmul b y =>
      have e (c : A.ring) {M : PhiBundle R.frob} (z : M.carrier) :
          pullbackTMul f c z = c • pullbackTMul f 1 z := by rw [smul_pullbackTMul, mul_one]
      rw [e a, e b, TensorProduct.smul_tmul_smul, map_smul, map_smul, h]

/-- A linear equivalence from a base change that commutes with Frobenius on the elements `a ⊗ x`. -/
def isoOfPullback {f : R ⟶ A} {M : PhiBundle R.frob} {N : PhiBundle A.frob}
    (e : ((pullback f).obj M).carrier ≃ₗ[A.ring] N.carrier)
    (he : ∀ a x, e (pullbackTMul f (A.frob a) (M.phi.frob x)) =
      N.phi.frob (e (pullbackTMul f a x))) : (pullback f).obj M ≅ N :=
  isoOfLinearEquiv e fun y => by
    induction y using pullback_induction with
    | tmul a x => exact he a x
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- The base change along the identity is the identity. -/
def pullbackId (R : PhiAlgebra.{w, u} E) : pullback (𝟙 R) ≅ 𝟭 (PhiBundle R.frob) :=
  NatIso.ofComponents (fun M => isoOfPullback (f := 𝟙 R) (TensorProduct.lid R.ring M.carrier)
    fun a x => (M.phi.frob_smul a x).symm) fun φ => pullback_hom_ext fun x =>
      ((Hom.toLinearMap φ).map_smul 1 x).symm

theorem pullbackId_tmul {M : PhiBundle R.frob} (a : R.ring) (x : M.carrier) :
    Hom.toLinearMap ((pullbackId R).hom.app M) (pullbackTMul (𝟙 R) a x) = a • x := rfl

instance (R : PhiAlgebra.{w, u} E) : NatTrans.IsMonoidal (pullbackId R).hom where
  unit := hom_ext (LinearMap.ext_ring (one_smul R.ring (1 : R.ring) :))
  tensor M N := tensor_pullback_hom_ext fun x y => by
    change Hom.toLinearMap ((pullbackId R).hom.app (tensor M N))
        (Hom.toLinearMap (Functor.LaxMonoidal.μ (pullback (𝟙 R)) M N)
          (pullbackTMul (𝟙 R) 1 x ⊗ₜ pullbackTMul (𝟙 R) 1 y)) =
      ((1 : R.ring) • x) ⊗ₜ ((1 : R.ring) • y)
    rw [pullback_μ, pullbackId_tmul, mul_one, one_smul, one_smul, one_smul]

/-- The base change along a composite is the composite of the base changes. -/
def pullbackComp (f : R ⟶ A) (g : A ⟶ B) : pullback (f ≫ g) ≅ pullback f ⋙ pullback g :=
  letI := f.toAlgHom.toRingHom.toAlgebra
  letI := g.toAlgHom.toRingHom.toAlgebra
  letI := (f ≫ g).toAlgHom.toRingHom.toAlgebra
  haveI : IsScalarTower R.ring A.ring B.ring := .of_algebraMap_eq fun _ => rfl
  NatIso.ofComponents (fun M => isoOfPullback (f := f ≫ g) (N := (pullback f ⋙ pullback g).obj M)
    (AlgebraTensorModule.cancelBaseChange R.ring A.ring B.ring B.ring M.carrier).symm
    fun a x => congrArg (pullbackTMul g (B.frob a))
      (congrArg (fun b => pullbackTMul f b (M.phi.frob x)) (map_one A.frob).symm))
    fun _ => pullback_hom_ext fun _ => rfl

theorem pullbackComp_tmul (f : R ⟶ A) (g : A ⟶ B) {M : PhiBundle R.frob} (b : B.ring)
    (x : M.carrier) : Hom.toLinearMap ((pullbackComp f g).hom.app M) (pullbackTMul (f ≫ g) b x) =
      pullbackTMul g b (pullbackTMul f 1 x) := rfl

theorem pullbackComp_inv_tmul (f : R ⟶ A) (g : A ⟶ B) {M : PhiBundle R.frob} (b : B.ring)
    (x : M.carrier) : Hom.toLinearMap ((pullbackComp f g).inv.app M)
      (pullbackTMul g b (pullbackTMul f 1 x)) = pullbackTMul (f ≫ g) b x :=
  LinearMap.congr_fun (congrArg Hom.toLinearMap ((pullbackComp f g).hom_inv_id_app M))
    (pullbackTMul (f ≫ g) b x)

instance (f : R ⟶ A) (g : A ⟶ B) : NatTrans.IsMonoidal (pullbackComp f g).hom where
  unit := hom_ext (LinearMap.ext_ring rfl)
  tensor M N := tensor_pullback_hom_ext fun x y => by
    change Hom.toLinearMap ((pullbackComp f g).hom.app (tensor M N))
        (Hom.toLinearMap (Functor.LaxMonoidal.μ (pullback (f ≫ g)) M N)
          (pullbackTMul (f ≫ g) 1 x ⊗ₜ pullbackTMul (f ≫ g) 1 y)) =
      Hom.toLinearMap ((pullback g).map (Functor.LaxMonoidal.μ (pullback f) M N))
        (Hom.toLinearMap (Functor.LaxMonoidal.μ (pullback g) _ _)
          (pullbackTMul g 1 (pullbackTMul f 1 x) ⊗ₜ pullbackTMul g 1 (pullbackTMul f 1 y)))
    rw [pullback_μ, pullback_μ, pullback_map_tmul, pullback_μ, pullbackComp_tmul, mul_one, mul_one]

end ComplementaryLemmas.PhiBundle
