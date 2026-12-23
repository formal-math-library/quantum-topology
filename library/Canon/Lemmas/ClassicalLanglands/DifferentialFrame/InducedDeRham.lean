import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.InducedTwist
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Spencer
import Canon.Lemmas.ClassicalLanglands.Koszul.Polynomial
import Mathlib.Algebra.Category.Grp.Colimits

/-!
# The de Rham complex of an induced module tensored with a flat connection

Let `D` be a ring with a differential frame over `R`, `N` an `R`-module with a flat connection in
the frame and `Q` a complex of `R`-modules. The operators of the tensor connection on the complex
`(D ⊗ Q) ⊗ N` have an iterated cone, the de Rham complex in the frame. It resolves `Q ⊗ N`, by a
map that is natural in `Q`. This is the local form of the formula for the Fourier transform of an
induced module.

## Main results

* `DifferentialFrame.twistDeRhamAug`: the augmentation.
* `DifferentialFrame.quasiIso_twistDeRhamAug`: it is a quasi-isomorphism.
-/

noncomputable section

open CategoryTheory Limits TensorProduct

universe u

namespace DifferentialFrame

variable {R D : Type u} [CommRing R] [Ring D] {n : ℕ} (Φ : DifferentialFrame R D n)

/-- A linear map induces an additive map of induced modules. -/
def inducedLeftAddMap {Q Q' : Type u} [AddCommGroup Q] [Module R Q] [AddCommGroup Q'] [Module R Q']
    (f : Q →ₗ[R] Q') : Φ.InducedLeft Q →+ Φ.InducedLeft Q' :=
  (LinearMap.lTensor Φ.RightModule f).toAddMonoidHom

/-- The map of induced modules commutes with the operators. -/
theorem inducedLeftAddMap_smul {Q Q' : Type u} [AddCommGroup Q] [Module R Q] [AddCommGroup Q']
    [Module R Q'] (f : Q →ₗ[R] Q') (P : D) (e : Φ.InducedLeft Q) :
    Φ.inducedLeftAddMap f (P • e) = P • Φ.inducedLeftAddMap f e := by
  induction e using TensorProduct.induction_on with
  | zero =>
    change Φ.inducedLeftAddMap f (P • (0 : Φ.InducedLeft Q)) =
      P • Φ.inducedLeftAddMap f (0 : Φ.InducedLeft Q)
    rw [smul_zero, map_zero, smul_zero]
  | tmul T q => rfl
  | add x y hx hy =>
    let x' : Φ.InducedLeft Q := x
    let y' : Φ.InducedLeft Q := y
    change Φ.inducedLeftAddMap f (P • (x' + y')) = P • Φ.inducedLeftAddMap f (x' + y')
    rw [smul_add, map_add, map_add, smul_add]
    exact congrArg₂ (· + ·) hx hy

/-- A linear map induces one of induced modules, linear over the left action of the functions. -/
def inducedLeftMap {Q Q' : Type u} [AddCommGroup Q] [Module R Q] [AddCommGroup Q'] [Module R Q']
    (f : Q →ₗ[R] Q') : Φ.InducedLeft Q →ₗ[R] Φ.InducedLeft Q' where
  toFun := Φ.inducedLeftAddMap f
  map_add' := map_add (Φ.inducedLeftAddMap f)
  map_smul' r e := Φ.inducedLeftAddMap_smul f (Φ.coeff r) e

variable {N : Type u} [AddCommGroup N] [Module R N] {nabla : Fin n → N →+ N}

variable (N) in
/-- The twist of the induced modules, as a functor to abelian groups. -/
def twistInducedFunctor : ModuleCat.{u} R ⥤ AddCommGrpCat.{u} where
  obj Q := AddCommGrpCat.of (Φ.InducedLeft Q ⊗[R] N)
  map f := AddCommGrpCat.ofHom (LinearMap.rTensor N (Φ.inducedLeftMap f.hom)).toAddMonoidHom
  map_id Q := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x => by
    induction x using TensorProduct.induction_on with
    | zero => exact map_zero _
    | tmul e s =>
      exact congrArg (· ⊗ₜ[R] s) (DFunLike.congr_fun (LinearMap.lTensor_id Φ.RightModule Q) e)
    | add x y hx hy => exact (map_add _ x y).trans (congrArg₂ (· + ·) hx hy)
  map_comp {X Y Z} f g := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x => by
    induction x using TensorProduct.induction_on with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | tmul e s =>
      exact congrArg (· ⊗ₜ[R] s)
        (LinearMap.lTensor_comp_apply (M := Φ.RightModule) (g := g.hom) (f := f.hom) e)
    | add x y hx hy =>
      exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)

variable (N) in
/-- Tensoring with `N`, as a functor to abelian groups. -/
def twistBaseFunctor : ModuleCat.{u} R ⥤ AddCommGrpCat.{u} where
  obj Q := AddCommGrpCat.of (Q ⊗[R] N)
  map f := AddCommGrpCat.ofHom (LinearMap.rTensor N f.hom).toAddMonoidHom
  map_id Q := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x =>
    DFunLike.congr_fun (LinearMap.rTensor_id N Q) x
  map_comp f g := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x =>
    LinearMap.rTensor_comp_apply (M := N) (g := g.hom) (f := f.hom) x

instance : (Φ.twistInducedFunctor N).Additive where
  map_add {X Y f g} := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x => by
    induction x using TensorProduct.induction_on with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | tmul e s =>
      change (Φ.inducedLeftMap (f + g).hom e) ⊗ₜ[R] s =
        (Φ.inducedLeftMap f.hom e) ⊗ₜ[R] s + (Φ.inducedLeftMap g.hom e) ⊗ₜ[R] s
      rw [← add_tmul]
      exact congrArg (· ⊗ₜ[R] s)
        (DFunLike.congr_fun (LinearMap.lTensor_add Φ.RightModule f.hom g.hom) e)
    | add x y hx hy =>
      exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)

instance : (twistBaseFunctor (R := R) N).Additive where
  map_add {X Y f g} := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x =>
    DFunLike.congr_fun (LinearMap.rTensor_add N f.hom g.hom) x

variable (hleib : ∀ i (r : R) (s : N), nabla i (r • s) = Φ.der i r • s + r • nabla i s)
  (hcomm : ∀ i j (s : N), nabla i (nabla j s) = nabla j (nabla i s))

/-- The tensor connection as a natural transformation. -/
def twistOpNat (i : Fin n) : Φ.twistInducedFunctor N ⟶ Φ.twistInducedFunctor N where
  app Q := AddCommGrpCat.ofHom (Φ.tensorOp hleib (Φ.inducedLeft_smul Q) i)
  naturality X Y f := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x => by
    induction x using TensorProduct.induction_on with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | tmul e s =>
      change Φ.tensorOp hleib (Φ.inducedLeft_smul Y) i (Φ.inducedLeftMap f.hom e ⊗ₜ[R] s) =
        LinearMap.rTensor N (Φ.inducedLeftMap f.hom)
          (Φ.tensorOp hleib (Φ.inducedLeft_smul X) i (e ⊗ₜ[R] s))
      rw [tensorOp_tmul, tensorOp_tmul, map_add]
      change _ = (Φ.inducedLeftMap f.hom (Φ.op i • e)) ⊗ₜ[R] s + _
      congr 1
      congr 1
      exact (Φ.inducedLeftAddMap_smul f.hom (Φ.op i) e).symm
    | add x y hx hy =>
      exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)

/-- The monomials of the tensor connection are natural. -/
theorem tensorMonomial_naturality {X Y : ModuleCat.{u} R} (f : X ⟶ Y) (α : Fin n →₀ ℕ)
    (x : Φ.InducedLeft X ⊗[R] N) :
    Φ.tensorMonomial hleib hcomm Y (Multiplicative.ofAdd α)
        ((Φ.twistInducedFunctor N).map f x) =
      (Φ.twistInducedFunctor N).map f
        (Φ.tensorMonomial hleib hcomm X (Multiplicative.ofAdd α) x) := by
  induction α using Finsupp.induction_linear generalizing x with
  | zero => rw [ofAdd_zero, map_one, map_one]; rfl
  | add g h hg hh =>
    rw [ofAdd_add, map_mul, map_mul]
    exact (congrArg _ (hh x)).trans (hg _)
  | single i b =>
    induction b generalizing x with
    | zero => rw [Finsupp.single_zero, ofAdd_zero, map_one, map_one]; rfl
    | succ b ih =>
      rw [add_comm b, Finsupp.single_add, ofAdd_add, map_mul, map_mul]
      refine (congrArg _ (ih x)).trans ?_
      refine (Φ.tensorMonomial_single hleib hcomm Y i _).trans ?_
      refine Eq.trans ?_
        (congrArg _ (Φ.tensorMonomial_single hleib hcomm X i _).symm)
      exact ConcreteCategory.congr_hom ((Φ.twistOpNat hleib i).naturality f) _

/-- The summand of an exponent as a natural transformation. -/
def twistInjNat (a : Fin n → ℕ) : twistBaseFunctor N ⟶ Φ.twistInducedFunctor N where
  app Q := AddCommGrpCat.ofHom
    (Φ.twistInj hleib hcomm Q (Finsupp.equivFunOnFinite.symm a))
  naturality X Y f := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x => by
    induction x using TensorProduct.induction_on with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | tmul q s =>
      exact (Φ.tensorMonomial_naturality hleib hcomm f _ (Φ.inducedGen q ⊗ₜ[R] s))
    | add x y hx hy =>
      exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)

/-- The twist of an induced module is the coproduct of the summands of the exponents. -/
def isColimitTwistInj (Q : ModuleCat.{u} R) :
    IsColimit (Cofan.mk ((Φ.twistInducedFunctor N).obj Q)
      fun a => (Φ.twistInjNat hleib hcomm a).app Q) :=
  let b := Φ.inducedTwistEquiv hleib hcomm Q
  Cofan.IsColimit.mk _
    (fun s => AddCommGrpCat.ofHom ((Finsupp.liftAddHom fun α : Fin n →₀ ℕ =>
      (s.inj (Finsupp.equivFunOnFinite α)).hom).comp b.toAddMonoidHom))
    (fun s a => AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x => by
      have h : b (Φ.twistInj hleib hcomm Q (Finsupp.equivFunOnFinite.symm a) x) =
          Finsupp.single (Finsupp.equivFunOnFinite.symm a) x :=
        (b.symm_apply_eq.1 (Finsupp.liftAddHom_apply_single _ _ _)).symm
      refine (congrArg _ h).trans ((Finsupp.liftAddHom_apply_single _ _ _).trans ?_)
      rw [Equiv.apply_symm_apply])
    (fun s f hf => AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x => by
      obtain ⟨y, rfl⟩ := b.symm.surjective x
      change f.hom (b.symm y) = (Finsupp.liftAddHom fun α =>
        (s.inj (Finsupp.equivFunOnFinite α)).hom) (b (b.symm y))
      rw [b.apply_symm_apply]
      revert y
      refine DFunLike.congr_fun (Finsupp.addHom_ext
        (f := f.hom.comp b.symm.toAddMonoidHom)
        (g := Finsupp.liftAddHom fun α => (s.inj (Finsupp.equivFunOnFinite α)).hom) fun α m => ?_)
      refine Eq.trans ?_ (Finsupp.liftAddHom_apply_single _ _ _).symm
      rw [← hf (Finsupp.equivFunOnFinite α)]
      refine congrArg (fun t => f.hom t) ?_
      refine (Finsupp.liftAddHom_apply_single _ _ _).trans ?_
      exact congrArg (fun β => Φ.twistInj hleib hcomm Q β m) (Equiv.symm_apply_apply _ α).symm)

/-- The coefficient of exponent zero as a natural transformation. -/
def twistAugNat : Φ.twistInducedFunctor N ⟶ twistBaseFunctor N where
  app Q := AddCommGrpCat.ofHom
    ((Finsupp.applyAddHom (0 : Fin n →₀ ℕ)).comp
      (Φ.inducedTwistEquiv hleib hcomm Q).toAddMonoidHom)
  naturality X Y f := by
    refine Cofan.IsColimit.hom_ext (Φ.isColimitTwistInj hleib hcomm X) _ _ fun a => ?_
    refine AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x => ?_
    change (Φ.inducedTwistEquiv hleib hcomm Y
        ((Φ.twistInducedFunctor N).map f ((Φ.twistInjNat hleib hcomm a).app X x))) 0 =
      (twistBaseFunctor N).map f ((Φ.inducedTwistEquiv hleib hcomm X
        (Φ.twistInj hleib hcomm X (Finsupp.equivFunOnFinite.symm a) x)) 0)
    refine (congrArg (fun t => (Φ.inducedTwistEquiv hleib hcomm Y t) 0)
      (ConcreteCategory.congr_hom ((Φ.twistInjNat hleib hcomm a).naturality f) x).symm).trans ?_
    refine Eq.trans ?_ (congrArg (fun t => (twistBaseFunctor N).map f t)
      (DFunLike.congr_fun (Φ.inducedTwistEquiv_twistInj hleib hcomm X _ x) 0).symm)
    refine (DFunLike.congr_fun (Φ.inducedTwistEquiv_twistInj hleib hcomm Y _ _) 0).trans ?_
    by_cases h : Finsupp.equivFunOnFinite.symm a = 0
    · rw [h]
      exact Finsupp.single_eq_same.trans
        (congrArg (fun t => (twistBaseFunctor N).map f t) Finsupp.single_eq_same).symm
    · exact (Finsupp.single_eq_of_ne (Ne.symm h)).trans
        ((congrArg (fun t => (twistBaseFunctor N).map f t)
          (Finsupp.single_eq_of_ne (Ne.symm h))).trans (map_zero _)).symm

variable (K : CochainComplex (ModuleCat.{u} R) ℤ)

/-- The twist of the induced complex. -/
abbrev twistInducedComplex : CochainComplex AddCommGrpCat.{u} ℤ :=
  ((Φ.twistInducedFunctor N).mapHomologicalComplex _).obj K

/-- The tensor connection on the twist of the induced complex. -/
def twistOp (i : Fin n) : Φ.twistInducedComplex (N := N) K ⟶ Φ.twistInducedComplex (N := N) K :=
  (NatTrans.mapHomologicalComplex (Φ.twistOpNat hleib i) _).app K

include hcomm in
/-- The operators on the twist of the induced complex commute. -/
theorem twistOp_comm (i j : Fin n) :
    Φ.twistOp hleib K i ≫ Φ.twistOp hleib K j = Φ.twistOp hleib K j ≫ Φ.twistOp hleib K i :=
  HomologicalComplex.hom_ext _ _ fun p => AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x =>
    Φ.tensorOp_commute hleib hcomm (Φ.inducedLeft_smul (K.X p)) j i x

/-- The coefficient of exponent zero of the complex. -/
def twistAug : Φ.twistInducedComplex (N := N) K ⟶
    ((twistBaseFunctor N).mapHomologicalComplex _).obj K :=
  (NatTrans.mapHomologicalComplex (Φ.twistAugNat hleib hcomm) _).app K

/-- The coefficient of exponent zero kills the operators. -/
theorem twistOp_twistAug (i : Fin n) : Φ.twistOp hleib K i ≫ Φ.twistAug hleib hcomm K = 0 :=
  HomologicalComplex.hom_ext _ _ fun p => AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x => by
    change (Φ.inducedTwistEquiv hleib hcomm (K.X p) (Φ.tensorOp hleib (Φ.inducedLeft_smul (K.X p)) i x)) 0 = 0
    refine (DFunLike.congr_fun (Φ.inducedTwistEquiv_tensorOp hleib hcomm (K.X p) i x) 0).trans ?_
    refine Finsupp.mapDomain_of_notMem_range _ _ ?_
    rintro ⟨β, hβ⟩
    simpa using DFunLike.congr_fun hβ i

/-- The augmentation of the de Rham complex of the twist of an induced complex. -/
def twistDeRhamAug :
    CochainComplex.iteratedCone n (Φ.twistInducedComplex (N := N) K) (Φ.twistOp hleib K)
        (Φ.twistOp_comm hleib hcomm K) ⟶
      ((twistBaseFunctor N).mapHomologicalComplex _).obj K :=
  CochainComplex.iteratedConeAug n _ _ (Φ.twistAug hleib hcomm K)
    (Φ.twistOp_twistAug hleib hcomm K)

attribute [local instance] CochainComplex.hasExponentCoproducts

/-- The de Rham complex of the twist of an induced complex resolves the tensor product with `N`. -/
theorem quasiIso_twistDeRhamAug : QuasiIso (Φ.twistDeRhamAug hleib hcomm K) := by
  let M := ((twistBaseFunctor (R := R) N).mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  let j : (Fin n → ℕ) → (M ⟶ Φ.twistInducedComplex (N := N) K) := fun a =>
    (NatTrans.mapHomologicalComplex (Φ.twistInjNat hleib hcomm a) _).app K
  let hc : IsColimit (Cofan.mk (Φ.twistInducedComplex (N := N) K) j) :=
    HomologicalComplex.isColimitOfEval _ _ fun p =>
      (isColimitMapCoconeCofanMkEquiv (HomologicalComplex.eval _ _ p) _ _).symm
        (Φ.isColimitTwistInj hleib hcomm (K.X p))
  let e : polyObj M n ≅ Φ.twistInducedComplex (N := N) K :=
    (coproductIsCoproduct _).coconePointUniqueUpToIso hc
  have hι : ∀ a, Sigma.ι (fun _ : Fin n → ℕ => M) a ≫ e.hom = j a := fun a =>
    IsColimit.comp_coconePointUniqueUpToIso_hom (coproductIsCoproduct _) hc ⟨a⟩
  have he : ∀ i, polyVar M n i ≫ e.hom = e.hom ≫ Φ.twistOp hleib K i := fun i => by
    refine Sigma.hom_ext _ _ fun a => ?_
    rw [ι_polyVar_assoc, hι, reassoc_of% hι a]
    refine HomologicalComplex.hom_ext _ _ fun p => AddCommGrpCat.hom_ext <|
      AddMonoidHom.ext fun x => ?_
    change Φ.tensorMonomial hleib hcomm (K.X p) _ (Φ.twistBase (K.X p) x) =
      Φ.tensorOp hleib (Φ.inducedLeft_smul (K.X p)) i (Φ.tensorMonomial hleib hcomm (K.X p) _ (Φ.twistBase (K.X p) x))
    rw [← Φ.tensorMonomial_single hleib hcomm]
    change _ = (Φ.tensorMonomial hleib hcomm (K.X p) _ * Φ.tensorMonomial hleib hcomm (K.X p) _) _
    rw [← map_mul, ← ofAdd_add]
    refine congrArg (fun β => Φ.tensorMonomial hleib hcomm (K.X p) (Multiplicative.ofAdd β) _) ?_
    refine Finsupp.ext fun l => ?_
    simp [Finsupp.single_eq_pi_single, add_comm]
  have ha : e.hom ≫ Φ.twistAug hleib hcomm K = CochainComplex.polyAug M n := by
    refine CochainComplex.eq_polyAug M n _ (fun i => ?_) ?_
    · rw [reassoc_of% he i, Φ.twistOp_twistAug hleib hcomm K i, comp_zero]
    · rw [reassoc_of% hι 0]
      refine HomologicalComplex.hom_ext _ _ fun p => AddCommGrpCat.hom_ext <|
        AddMonoidHom.ext fun x => ?_
      change (Φ.inducedTwistEquiv hleib hcomm (K.X p) (Φ.twistInj hleib hcomm _ _ x)) 0 = x
      rw [show Finsupp.equivFunOnFinite.symm (0 : Fin n → ℕ) = 0 from Finsupp.ext fun _ => rfl]
      exact (DFunLike.congr_fun (Φ.inducedTwistEquiv_twistInj hleib hcomm (K.X p) 0 x) 0).trans
        Finsupp.single_eq_same
  have key := CochainComplex.iteratedConeMap_aug n (polyVar M n) (Φ.twistOp hleib K)
    (polyVar_comm M n) (Φ.twistOp_comm hleib hcomm K) e.hom he (Φ.twistAug hleib hcomm K)
    (Φ.twistOp_twistAug hleib hcomm K)
  have := CochainComplex.quasiIso_koszulAug M n
  have hk : QuasiIso (CochainComplex.iteratedConeMap n (polyVar M n) (Φ.twistOp hleib K)
      (polyVar_comm M n) (Φ.twistOp_comm hleib hcomm K) e.hom he ≫
        Φ.twistDeRhamAug hleib hcomm K) := by
    rw [twistDeRhamAug, key, CochainComplex.iteratedConeAug_congr n _ _ ha]
    exact this
  have := CochainComplex.quasiIso_iteratedConeMap n (polyVar M n) (Φ.twistOp hleib K)
    (polyVar_comm M n) (Φ.twistOp_comm hleib hcomm K) e.hom he inferInstance
  exact quasiIso_of_comp_left
    (CochainComplex.iteratedConeMap n (polyVar M n) (Φ.twistOp hleib K)
      (polyVar_comm M n) (Φ.twistOp_comm hleib hcomm K) e.hom he) _

end DifferentialFrame

end
