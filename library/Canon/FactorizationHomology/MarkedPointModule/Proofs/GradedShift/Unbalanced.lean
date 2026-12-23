/-
A braided module category over the graded vector spaces without a balancing.
-/
import Canon.FactorizationHomology.MarkedPointModule.Proofs.GradedShift.Presentable
import Canon.FactorizationHomology.MarkedPointModule.Proofs.GradedShift.Shift
import Canon.Lemmas.PrTensor.Tensor

/-!
# A braided module category without a balancing

The graded vector spaces act on the vector spaces with an automorphism `t`, by forgetting the
degrees.  With the monodromy `t ^ d` on degree `d` these are a braided module category.  For a line
`a` of degree `1` there is an isomorphism `W ⟶ W ⊙ a`, so the values of a balancing at `W` and at
`W ⊙ a` agree, and `t` is the scalar by which the twist acts on `a`.  As there are automorphisms `t`
that are no scalars, there is no balancing, whichever the twist.

* `GradedShift.ungraded`: the vector spaces with an automorphism.
* `GradedShift.ungradedMonodromy`: the braided module category.
* `FactorizationHomology.exists_forall_not_isBalancedBy`: it has no balancing.
-/

open CategoryTheory Limits MonoidalCategory MonoidalRightAction QuantumGroup TensorProduct
  FurtherNotions.ModuliAlgebra BraidedDualizability.RigidField
open scoped MonoidAlgebra

noncomputable section

namespace FactorizationHomology

namespace GradedShift

attribute [local instance] gradedBraided

/-- The graded vector spaces act on the vector spaces, by forgetting the degrees. -/
@[instance_reducible]
def vectorAction : MonoidalRightAction Graded (ModuleCat.{0} ℂ) where
  actionObj m a := ModuleCat.of ℂ (m ⊗[ℂ] a.obj.V)
  actionHomLeft f a := ModuleCat.ofHom (f.hom.rTensor a.obj.V)
  actionHomRight m _ _ g := ModuleCat.ofHom ((lin g).lTensor m)
  actionHom f g := ModuleCat.ofHom (TensorProduct.map f.hom (lin g))
  actionAssocIso m a b := (TensorProduct.assoc ℂ m a.obj.V b.obj.V).symm.toModuleIso
  actionUnitIso m := (TensorProduct.rid ℂ m).toModuleIso
  actionHom_def _ _ := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  actionHomRight_id _ _ := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  id_actionHomLeft _ _ := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  actionHom_comp _ _ _ _ := ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  actionAssocIso_hom_naturality _ _ _ :=
    ModuleCat.hom_ext (TensorProduct.ext_threefold' fun _ _ _ => rfl)
  actionUnitIso_hom_naturality f :=
    ModuleCat.hom_ext (TensorProduct.ext' fun x c => f.hom.map_smul c x)
  actionHomRight_whiskerRight _ _ _ :=
    ModuleCat.hom_ext (TensorProduct.ext_threefold' fun _ _ _ => rfl)
  whiskerRight_actionHomLeft _ _ _ _ _ :=
    ModuleCat.hom_ext (TensorProduct.ext_threefold' fun _ _ _ => rfl)
  actionHom_associator _ _ _ _ := ModuleCat.hom_ext (TensorProduct.ext (LinearMap.ext fun _ =>
    TensorProduct.ext_threefold fun _ _ _ => rfl))
  actionHom_leftUnitor _ _ := ModuleCat.hom_ext (TensorProduct.ext_threefold' fun x (c : ℂ) y =>
    (TensorProduct.smul_tmul c x y).symm)
  actionHom_rightUnitor _ _ := ModuleCat.hom_ext (TensorProduct.ext_threefold' fun x y (c : ℂ) =>
    TensorProduct.tmul_smul c x y)

attribute [local instance] vectorAction PrTensorLemmas.isLocallyPresentable_moduleCat

theorem isCocontinuousLinear_actionLeft (m : ModuleCat.{0} ℂ) :
    PrTensor.IsCocontinuousLinear ℂ (actionLeft Graded m) :=
  have := preservesColimits_underlying (ReductiveDatum.torus ℤ) ℂ 1
  have := PrTensor.preservesColimits_tensorLeft_moduleCat ℂ m
  ⟨⟨ModuleCat.hom_ext (LinearMap.lTensor_add m _ _)⟩,
    ⟨fun _ z => ModuleCat.hom_ext (LinearMap.lTensor_smul m z _)⟩,
    preservesColimits_of_natIso
      (Iso.refl (underlying (ReductiveDatum.torus ℤ) ℂ 1 ⋙ tensorLeft m))⟩

theorem isCocontinuousLinear_actionRight (a : Graded) :
    PrTensor.IsCocontinuousLinear ℂ (actionRight (ModuleCat.{0} ℂ) a) :=
  have := PrTensor.preservesColimits_tensorRight_moduleCat ℂ (ModuleCat.of ℂ a.obj.V)
  ⟨⟨ModuleCat.hom_ext (LinearMap.rTensor_add _ _ _)⟩,
    ⟨fun _ z => ModuleCat.hom_ext (LinearMap.rTensor_smul _ z _)⟩,
    preservesColimits_of_natIso (Iso.refl (tensorRight (ModuleCat.of ℂ a.obj.V)))⟩

/-- The vector spaces with an automorphism, as a locally presentable linear category. -/
abbrev ungraded : Pr.{0, 0, 1} ℂ :=
  ⟨Loops ⥤ ModuleCat.{0} ℂ⟩

/-- The graded vector spaces act on the vector spaces with an automorphism, by forgetting the
degrees. -/
@[instance_reducible]
def ungradedAction : MonoidalRightAction Graded (Loops ⥤ ModuleCat.{0} ℂ) :=
  pointwiseRight Loops Graded (ModuleCat.{0} ℂ)

attribute [local instance] ungradedAction

theorem isRightModuleCategory_ungraded : Pr.IsRightModuleCategory ℂ graded ungraded := by
  have h1 (W : Loops ⥤ ModuleCat.{0} ℂ) : PrTensor.IsCocontinuousLinear ℂ
      ((curriedAction Graded (Loops ⥤ ModuleCat.{0} ℂ)).flip.obj W) :=
    isCocontinuousLinear_pointwise_fixed (k := ℂ) Loops _ (fun j => actionLeft Graded (W.obj j))
      (fun j => isCocontinuousLinear_actionLeft (W.obj j))
      (fun _ => Iso.refl _) fun j _ _ f => ((Category.id_comp _).trans (Category.comp_id _)).symm
  have h2 (a : Graded) : PrTensor.IsCocontinuousLinear ℂ
      ((curriedAction Graded (Loops ⥤ ModuleCat.{0} ℂ)).obj a) :=
    isCocontinuousLinear_pointwise (k := ℂ) Loops _ (fun _ => actionRight (ModuleCat.{0} ℂ) a)
      (fun _ => isCocontinuousLinear_actionRight a) (fun _ => Iso.refl _)
      fun j _ _ f => ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact ⟨⟨fun W => ⟨(h1 W).1, (h1 W).2.1, (h1 W).2.2⟩,
    fun a => ⟨(h2 a).1, (h2 a).2.1, (h2 a).2.2⟩⟩⟩

/-- The vector spaces in degree `0`. -/
def concentrated : ModuleCat.{0} ℂ ⥤ Graded where
  obj m := inDegree 0 m
  map f := outOfDegree f.hom fun _ => mem_weight_inDegree _

/-- The functor that forgets the degrees of the graded vector spaces with an automorphism. -/
abbrev forgetDegrees : (Loops ⥤ Graded) ⥤ Loops ⥤ ModuleCat.{0} ℂ :=
  (Functor.whiskeringRight Loops Graded (ModuleCat.{0} ℂ)).obj
    (underlying (ReductiveDatum.torus ℤ) ℂ 1)

/-- The monodromy: the power of the automorphism by the degree of the acting vector. -/
def ungradedLoop (W : Loops ⥤ ModuleCat.{0} ℂ) (a : Graded) : W ⊙ᵣ a ≅ W ⊙ᵣ a :=
  forgetDegrees.mapIso (letI := loopsAction; loopIso (W ⋙ concentrated) a)

theorem ungradedLoop_tmul (W : Loops ⥤ ModuleCat.{0} ℂ) (a : Graded) (j : Loops) (v : W.obj j)
    {n : ℤ} {x : a.obj.V} (hx : x ∈ a.obj.weight n) :
    ((ungradedLoop W a).hom.app j).hom (v ⊗ₜ[ℂ] x : W.obj j ⊗[ℂ] a.obj.V) =
      ((W.map (loop n j)).hom v ⊗ₜ[ℂ] x : W.obj j ⊗[ℂ] a.obj.V) :=
  letI := loopsAction
  lin_loopIso (W ⋙ concentrated) a j v hx

/-- The monodromy of a graded vector space with an automorphism does not depend on its degrees. -/
theorem ungradedLoop_action (W : Loops ⥤ ModuleCat.{0} ℂ) (a b : Graded) :
    (ungradedLoop (W ⊙ᵣ a) b).hom =
      forgetDegrees.map (letI := loopsAction; (loopIso ((W ⋙ concentrated) ⊙ᵣ a) b).hom) :=
  NatTrans.ext (funext fun j => ModuleCat.hom_ext (TensorProduct.ext (LinearMap.ext fun v =>
    b.obj.linearMap_ext fun _ _ hx => (ungradedLoop_tmul (W ⊙ᵣ a) b j v hx).trans
      (letI := loopsAction; (lin_loopIso ((W ⋙ concentrated) ⊙ᵣ a) b j v hx).symm))))

/-- The braided module category of vector spaces with an automorphism. -/
def ungradedMonodromy : TensorCat.BraidedModuleCategory Graded (Loops ⥤ ModuleCat.{0} ℂ) where
  aut := ungradedLoop
  aut_naturality f g := congrArg forgetDegrees.map
    (letI := loopsAction; loopIso_naturality (Functor.whiskerRight f concentrated) g)
  aut_action W a b := (ungradedLoop_action W a b).trans (congrArg forgetDegrees.map
    (letI := loopsAction; monodromy.aut_action (W ⋙ concentrated) a b))
  aut_tensor W a b := by
    rw [ungradedLoop_action]
    exact congrArg forgetDegrees.map
      (letI := loopsAction; monodromy.aut_tensor (W ⋙ concentrated) a b)

theorem not_isBalancedBy_ungradedMonodromy (θ : 𝟭 Graded ≅ 𝟭 Graded)
    (φ : 𝟭 (Loops ⥤ ModuleCat.{0} ℂ) ≅ 𝟭 (Loops ⥤ ModuleCat.{0} ℂ)) :
    ¬ ungradedMonodromy.IsBalancedBy θ φ := by
  rintro ⟨-, h⟩
  let W : Loops ⥤ ModuleCat.{0} ℂ := forgetDegrees.obj (inZero.obj regular)
  let ι : W ⟶ W ⊙ᵣ line 1 :=
    { app := fun j => ModuleCat.ofHom ((TensorProduct.mk ℂ (W.obj j) (line 1).obj.V).flip
        (lineVector 1))
      naturality := fun _ _ _ => rfl }
  let u : W.obj base := (1 : ℂ[Multiplicative ℤ])
  let v : W.obj base := ((φ.inv.app W).app base).hom u
  let c : ℂ := lin (θ.inv.app (line 1)) (lineVector 1)
  have hv : ((φ.hom.app W).app base).hom v = u :=
    LinearMap.congr_fun (congrArg (fun f : W ⟶ W => (f.app base).hom) (φ.inv_hom_id_app W)) u
  have h1 : ((φ.hom.app (W ⊙ᵣ line 1)).app base).hom ((ι.app base).hom v) =
      (ι.app base).hom (((φ.hom.app W).app base).hom v) :=
    LinearMap.congr_fun (congrArg (fun f : W ⟶ W ⊙ᵣ line 1 => (f.app base).hom)
      (φ.hom.naturality ι)) v
  have h2 : ((φ.hom.app (W ⊙ᵣ line 1)).app base).hom ((ι.app base).hom v) =
      ((W.map (loop 1 base)).hom (((φ.hom.app W).app base).hom v) ⊗ₜ[ℂ] c : W.obj base ⊗[ℂ] ℂ) :=
    (LinearMap.congr_fun (congrArg (fun f : W ⊙ᵣ line 1 ⟶ W ⊙ᵣ line 1 => (f.app base).hom)
      (h W (line 1))) ((ι.app base).hom v)).trans
        (ungradedLoop_tmul W (line 1) base _ (mem_weight_inDegree _))
  rw [hv] at h1 h2
  have h3 : (1 : ℂ) • (1 : ℂ[Multiplicative ℤ]) =
      c • (translation regular 1).hom (1 : ℂ[Multiplicative ℤ]) :=
    congrArg (TensorProduct.rid ℂ (W.obj base)) (h1.symm.trans h2)
  rw [translation_regular] at h3
  have := congrArg (fun x => x.coeff (Multiplicative.ofAdd 0)) h3
  simp at this

end GradedShift

open GradedShift

attribute [local instance] gradedBraided

/-- **Some braided module categories have no balancing**: over the graded vector spaces there is one
without balancing automorphism over any twist. -/
theorem exists_forall_not_isBalancedBy :
    ∃ (𝕄 : Pr.{0, 0, 1} ℂ) (_ : MonoidalRightAction Graded 𝕄.carrier)
      (_ : Pr.IsRightModuleCategory ℂ graded 𝕄)
      (E : TensorCat.BraidedModuleCategory Graded 𝕄.carrier),
      ∀ (θ : 𝟭 Graded ≅ 𝟭 Graded) (φ : 𝟭 𝕄.carrier ≅ 𝟭 𝕄.carrier), ¬ E.IsBalancedBy θ φ :=
  ⟨ungraded, ungradedAction, isRightModuleCategory_ungraded, ungradedMonodromy,
    not_isBalancedBy_ungradedMonodromy⟩

end FactorizationHomology
