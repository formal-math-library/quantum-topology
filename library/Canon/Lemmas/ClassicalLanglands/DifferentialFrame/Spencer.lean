import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Induced
import Canon.Lemmas.ClassicalLanglands.Koszul.Resolution
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Limits

/-!
# The Spencer resolution over a ring of differential operators with a frame

For a complex `M` of modules over a ring `D` with a differential frame, the iterated cone of the
Spencer endomorphisms of the induced complex `D ⊗[R] M` resolves `M`. So induced complexes
generate the derived category of `D` as a triangulated category, without coproducts or retracts.

## Main results

* `DifferentialFrame.quasiIso_spencerAug`: the resolution.
* `DifferentialFrame.prop_Q_of_induced`: generation.
-/

noncomputable section

open CategoryTheory Limits TensorProduct

universe w u

namespace DifferentialFrame

variable {R D : Type u} [CommRing R] [Ring D] {n : ℕ} (Φ : DifferentialFrame R D n)

/-- A module over the operators as a module over the functions. -/
@[implicit_reducible]
def coeffModule (X : ModuleCat.{u} D) : Module R X :=
  Module.compHom X Φ.coeff

/-- Functions act through the operators of order zero. -/
theorem coeffModule_smul (X : ModuleCat.{u} D) :
    letI := Φ.coeffModule X
    ∀ (r : R) (m : X), Φ.coeff r • m = r • m :=
  fun _ _ => rfl

/-- Induction from the underlying module over the functions, as a functor. -/
def inducedFunctor : ModuleCat.{u} D ⥤ ModuleCat.{u} D where
  obj X :=
    letI := Φ.coeffModule X
    ModuleCat.of D (Φ.Induced X)
  map {X Y} f :=
    letI := Φ.coeffModule X
    letI := Φ.coeffModule Y
    letI l : Φ.Induced X →ₗ[R] Φ.Induced Y := LinearMap.lTensor Φ.RightModule
      { toFun := fun x => f.hom x
        map_add' := map_add f.hom
        map_smul' := fun r x => f.hom.map_smul (Φ.coeff r) x }
    ModuleCat.ofHom
      { toFun := l
        map_add' := map_add l
        map_smul' := fun P x => by
          induction x using TensorProduct.induction_on with
          | zero => simp
          | tmul Q m => rfl
          | add x y hx hy =>
            simp only [RingHom.id_apply] at hx hy ⊢
            rw [smul_add, map_add, map_add, hx, hy, smul_add] }
  map_id X := by
    let := Φ.coeffModule X
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    exact DFunLike.congr_fun (LinearMap.lTensor_id Φ.RightModule X) x
  map_comp {X Y Z} f g := by
    let := Φ.coeffModule X
    let := Φ.coeffModule Y
    let := Φ.coeffModule Z
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    exact LinearMap.lTensor_comp_apply (M := Φ.RightModule)
      (g := { toFun := fun y => g.hom y
              map_add' := map_add g.hom
              map_smul' := fun r y => g.hom.map_smul (Φ.coeff r) y })
      (f := { toFun := fun y => f.hom y
              map_add' := map_add f.hom
              map_smul' := fun r y => f.hom.map_smul (Φ.coeff r) y }) x

instance : Φ.inducedFunctor.Additive where
  map_add {X Y f g} := by
    let := Φ.coeffModule X
    let := Φ.coeffModule Y
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    induction x using TensorProduct.induction_on with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | tmul P m => exact tmul_add P (f.hom m) (g.hom m)
    | add x y hx hy =>
      exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)

/-- The Spencer endomorphism as a natural transformation. -/
def spencerNat (i : Fin n) : Φ.inducedFunctor ⟶ Φ.inducedFunctor where
  app X :=
    letI := Φ.coeffModule X
    ModuleCat.ofHom (Φ.spencerEnd X (Φ.coeffModule_smul _) i)
  naturality X Y f := by
    let := Φ.coeffModule X
    let := Φ.coeffModule Y
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    induction x using TensorProduct.induction_on with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | tmul P m =>
      obtain ⟨P, rfl⟩ := Φ.toRight.surjective P
      change Φ.toRight (P * Φ.op i) ⊗ₜ[R] f.hom m - Φ.toRight P ⊗ₜ[R] (Φ.op i • f.hom m) =
        (Φ.inducedFunctor.map f).hom
          (Φ.toRight (P * Φ.op i) ⊗ₜ[R] m - Φ.toRight P ⊗ₜ[R] (Φ.op i • m))
      rw [← f.hom.map_smul]
      refine Eq.trans ?_ (map_sub (Φ.inducedFunctor.map f).hom _ _).symm
      rfl
    | add x y hx hy =>
      exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)

/-- The action map as a natural transformation. -/
def actionNat : Φ.inducedFunctor ⟶ 𝟭 (ModuleCat.{u} D) where
  app X :=
    letI := Φ.coeffModule X
    ModuleCat.ofHom (Φ.actionMap X (Φ.coeffModule_smul X))
  naturality X Y f := by
    let := Φ.coeffModule X
    let := Φ.coeffModule Y
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    induction x using TensorProduct.induction_on with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | tmul P m => exact (f.hom.map_smul (Φ.toRight.symm P) m).symm
    | add x y hx hy =>
      exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)

/-- The forgetful functor to abelian groups. -/
abbrev forgetGrp (D : Type u) [Ring D] : ModuleCat.{u} D ⥤ AddCommGrpCat.{u} :=
  forget₂ _ _

/-- The lifts of the frame acting on the underlying group. -/
def negOpNat (i : Fin n) : forgetGrp D ⟶ forgetGrp D where
  app X := AddCommGrpCat.ofHom (-DistribSMul.toAddMonoidHom X (Φ.op i))
  naturality X Y f := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun (m : X) => by
    change -(Φ.op i • f.hom m) = f.hom (-(Φ.op i • m))
    rw [map_neg, map_smul]

/-- The summand of an exponent in the induced module. -/
def inducedInj (a : Fin n → ℕ) : forgetGrp D ⟶ Φ.inducedFunctor ⋙ forgetGrp D where
  app X :=
    letI := Φ.coeffModule X
    AddCommGrpCat.ofHom (TensorProduct.mk R Φ.RightModule X
      (Φ.toRight (Φ.opMonomial (Finsupp.equivFunOnFinite.symm a)))).toAddMonoidHom
  naturality _ _ _ := rfl

/-- The induced module is the coproduct of the summands of the exponents. -/
def isColimitInducedInj (X : ModuleCat.{u} D) :
    IsColimit (Cofan.mk ((forgetGrp D).obj (Φ.inducedFunctor.obj X))
      fun a => (Φ.inducedInj a).app X) :=
  letI := Φ.coeffModule X
  let b := AddEquiv.ofBijective _ (Φ.bijective_tmul_opMonomial X)
  have hb : ∀ a (m : X), b (Finsupp.single (Finsupp.equivFunOnFinite.symm a) m) =
      (Φ.inducedInj a).app X m := fun a m => Finsupp.liftAddHom_apply_single _ _ _
  Cofan.IsColimit.mk _
    (fun s => AddCommGrpCat.ofHom ((Finsupp.liftAddHom fun α : Fin n →₀ ℕ =>
      (s.inj (Finsupp.equivFunOnFinite α)).hom).comp b.symm.toAddMonoidHom))
    (fun s a => AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun (m : X) => by
      refine (congrArg _ (b.symm_apply_eq.2 (hb a m).symm)).trans
        ((Finsupp.liftAddHom_apply_single _ _ _).trans ?_)
      rw [Equiv.apply_symm_apply])
    (fun s f hf => AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x => by
      obtain ⟨y, rfl⟩ := b.surjective x
      change f.hom (b y) = (Finsupp.liftAddHom fun α =>
        (s.inj (Finsupp.equivFunOnFinite α)).hom) (b.symm (b y))
      rw [b.symm_apply_apply]
      revert y
      refine DFunLike.congr_fun (Finsupp.addHom_ext
        (f := f.hom.comp b.toAddMonoidHom)
        (g := Finsupp.liftAddHom fun α => (s.inj (Finsupp.equivFunOnFinite α)).hom) fun α m => ?_)
      refine Eq.trans ?_ (Finsupp.liftAddHom_apply_single _ _ _).symm
      rw [← hf (Finsupp.equivFunOnFinite α)]
      refine congrArg (fun t => f.hom t) ?_
      exact (congrArg (fun β => b (Finsupp.single β m))
        (Equiv.symm_apply_apply _ α).symm).trans (hb _ m))

variable (M : CochainComplex (ModuleCat.{u} D) ℤ)

/-- The complex induced from a complex. -/
abbrev inducedComplex : CochainComplex (ModuleCat.{u} D) ℤ :=
  (Φ.inducedFunctor.mapHomologicalComplex _).obj M

/-- The Spencer endomorphisms of the induced complex. -/
def spencerMap (i : Fin n) : Φ.inducedComplex M ⟶ Φ.inducedComplex M :=
  (NatTrans.mapHomologicalComplex (Φ.spencerNat i) _).app M

/-- The Spencer endomorphisms of the induced complex commute. -/
theorem spencerMap_comm (i j : Fin n) :
    Φ.spencerMap M i ≫ Φ.spencerMap M j = Φ.spencerMap M j ≫ Φ.spencerMap M i :=
  HomologicalComplex.hom_ext _ _ fun p => ModuleCat.hom_ext <| by
    let := Φ.coeffModule (M.X p)
    exact Φ.spencerEnd_comm (M.X p) (Φ.coeffModule_smul _) j i

/-- The action map of a complex out of the induced one. -/
def spencerAction : Φ.inducedComplex M ⟶ M :=
  { f := fun p => Φ.actionNat.app (M.X p)
    comm' := fun p q _ => (Φ.actionNat.naturality (M.d p q)).symm }

/-- The action map kills the Spencer endomorphisms. -/
theorem spencerMap_action (i : Fin n) : Φ.spencerMap M i ≫ Φ.spencerAction M = 0 :=
  HomologicalComplex.hom_ext _ _ fun p => ModuleCat.hom_ext <| by
    let := Φ.coeffModule (M.X p)
    exact Φ.actionMap_comp_spencerEnd (M.X p) (Φ.coeffModule_smul _) i

/-- The Spencer resolution. -/
def spencerAug : CochainComplex.iteratedCone n (Φ.inducedComplex M) (Φ.spencerMap M)
    (Φ.spencerMap_comm M) ⟶ M :=
  CochainComplex.iteratedConeAug n _ (Φ.spencerMap_comm M) (Φ.spencerAction M)
    (Φ.spencerMap_action M)

/-- The underlying complex of groups of `M`. -/
abbrev grpComplex : CochainComplex AddCommGrpCat.{u} ℤ :=
  ((forgetGrp D).mapHomologicalComplex _).obj M

/-- The summand of an exponent in the induced complex. -/
def inducedComplexInj (a : Fin n → ℕ) : grpComplex M ⟶ grpComplex (Φ.inducedComplex M) :=
  { f := fun p => (Φ.inducedInj a).app (M.X p)
    comm' := fun p q _ => ((Φ.inducedInj a).naturality (M.d p q)).symm }

/-- The induced complex is the coproduct of the summands of the exponents. -/
def isColimitInducedComplexInj :
    IsColimit (Cofan.mk (grpComplex (Φ.inducedComplex M)) (Φ.inducedComplexInj M)) :=
  HomologicalComplex.isColimitOfEval _ _ fun p =>
    (isColimitMapCoconeCofanMkEquiv (HomologicalComplex.eval _ _ p) _ _).symm
      (Φ.isColimitInducedInj (M.X p))

attribute [local instance] CochainComplex.hasExponentCoproducts

/-- The induced complex of groups as a polynomial object. -/
def inducedPolyIso : grpComplex (Φ.inducedComplex M) ≅ polyObj (grpComplex M) n :=
  (Φ.isColimitInducedComplexInj M).coconePointUniqueUpToIso (coproductIsCoproduct _)

/-- The twist of the variables of the induced complex. -/
def spencerTwist (i : Fin n) : grpComplex M ⟶ grpComplex M :=
  { f := fun p => (Φ.negOpNat i).app (M.X p)
    comm' := fun p q _ => ((Φ.negOpNat i).naturality (M.d p q)).symm }

/-- The iterated cone of the Spencer endomorphisms resolves the complex. -/
theorem quasiIso_spencerAug : QuasiIso (Φ.spencerAug M) := by
  have hinj : ∀ a, Sigma.ι (fun _ : Fin n → ℕ => grpComplex M) a ≫ (Φ.inducedPolyIso M).inv =
      Φ.inducedComplexInj M a := fun a =>
    IsColimit.comp_coconePointUniqueUpToIso_inv (Φ.isColimitInducedComplexInj M)
      (coproductIsCoproduct _) ⟨a⟩
  refine CochainComplex.quasiIso_iteratedConeAug_of_twisted (forgetGrp D) _ _ _ _
    (Φ.spencerTwist M) (Φ.inducedPolyIso M) (fun i j => ?_) (fun i => ?_) ?_
  · refine HomologicalComplex.hom_ext _ _ fun p => AddCommGrpCat.hom_ext <|
      AddMonoidHom.ext fun (m : M.X p) => ?_
    change -(Φ.op j • -(Φ.op i • m)) = -(Φ.op i • -(Φ.op j • m))
    rw [smul_neg, smul_neg, smul_smul, smul_smul, (Φ.op_commute i j).eq]
  · rw [← cancel_epi (Φ.inducedPolyIso M).inv, (Φ.inducedPolyIso M).inv_hom_id_assoc,
      ← cancel_mono (Φ.inducedPolyIso M).inv]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    refine Sigma.hom_ext _ _ fun a => ?_
    rw [reassoc_of% hinj a]
    simp only [polyTwistVar, Preadditive.add_comp, Preadditive.comp_add, ι_polyVar_assoc,
      ι_polyCoeff_assoc, hinj]
    refine HomologicalComplex.hom_ext _ _ fun p => AddCommGrpCat.hom_ext <|
      AddMonoidHom.ext fun (m : M.X p) => ?_
    let := Φ.coeffModule (M.X p)
    change Φ.spencerEnd (M.X p) (Φ.coeffModule_smul _) i (Φ.toRight _ ⊗ₜ[R] m) =
      Φ.toRight (Φ.opMonomial (Finsupp.equivFunOnFinite.symm (a + Pi.single i 1))) ⊗ₜ[R] m +
        Φ.toRight (Φ.opMonomial (Finsupp.equivFunOnFinite.symm a)) ⊗ₜ[R] (-(Φ.op i • m))
    rw [spencerEnd_tmul, tmul_neg, ← sub_eq_add_neg, ← opMonomial_single, ← opMonomial_add]
    congr 4
    refine Finsupp.ext fun l => ?_
    simp [Finsupp.single_eq_pi_single]
  · rw [reassoc_of% hinj 0]
    refine HomologicalComplex.hom_ext _ _ fun p => AddCommGrpCat.hom_ext <|
      AddMonoidHom.ext fun (m : M.X p) => ?_
    let := Φ.coeffModule (M.X p)
    change Φ.actionMap (M.X p) (Φ.coeffModule_smul _) (Φ.toRight _ ⊗ₜ[R] m) = m
    rw [actionMap_tmul, show Finsupp.equivFunOnFinite.symm (0 : Fin n → ℕ) = 0 from
      Finsupp.ext fun _ => rfl, opMonomial_zero, one_smul]

/-- A triangulated property that contains the induced complex contains the complex. -/
theorem prop_Q_of_induced [HasDerivedCategory.{w} (ModuleCat.{u} D)]
    (P : ObjectProperty (DerivedCategory (ModuleCat.{u} D))) [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] (h : P (DerivedCategory.Q.obj (Φ.inducedComplex M))) :
    P (DerivedCategory.Q.obj M) := by
  have : IsIso (DerivedCategory.Q.map (Φ.spencerAug M)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso (C := ModuleCat.{u} D) _).2 (Φ.quasiIso_spencerAug M)
  exact P.prop_of_iso (asIso (DerivedCategory.Q.map (Φ.spencerAug M)))
    (CochainComplex.prop_Q_iteratedCone P n _ _ h)

end DifferentialFrame

end
