import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Twist
import Canon.Lemmas.DerivedGeometry.DG.MultilinearBaseChange

/-!
# Multilinear maps out of extensions of scalars

A multilinear map out of complexes of comodules into a module over an algebra under `R` extends in
exactly one way to the extensions of scalars to `R`.

## Main results

* `DerivedGeometry.exists_multilinearMap_baseChange`: extension along a base change, into any
  module.
* `DerivedGeometry.ComoduleComplex.extend`, with `extend_apply` and `eq_extend`.
-/

universe u v

open CategoryTheory DerivedGeometry.Koszul

namespace DerivedGeometry

section baseChange

variable {k : Type v} [CommRing k] {A A' B : CommDGAlgCat.{u} k} {p : ℕ}
  (M : Fin p → SemifreeModule A.obj) {S : Finset (Fin p)} {N : DGModule B.obj}
  (a : A.obj ⟶ A'.obj) (φ' : A'.obj ⟶ B.obj)

/-- A multilinear map over a composite extends to the base changes along the first map. -/
theorem exists_multilinearMap_baseChange
    (F : MultilinearMap (a ≫ φ') (fun i => (M i).toDGModule) S N) :
    ∃ G : MultilinearMap φ' (fun i => ((M i).baseChange a).toDGModule) S N,
      ∀ x, G.toFun (baseChangeElements M a x) = F.toFun x := by
  have agree : ∀ (f : (∀ i, (((M i).baseChange a).toDGModule).Homog) → N.carrier),
      IsGradedMultilinear φ' (fun i => ((M i).baseChange a).toDGModule) S N 0 0 f →
      (∀ i : Gens M S, f (genTuple (M := fun j => (M j).baseChange a) (S := S) i) =
        F.toFun (genTuple i)) →
      ∀ x, f (baseChangeElements M a x) = F.toFun x := by
    intro f hf hfw x
    have hpre : IsGradedMultilinear (a ≫ φ') (fun i => (M i).toDGModule) S N 0 0
        fun x => f (baseChangeElements M a x) :=
      hf.precomp (χ := a) (M' := fun i => (M i).toDGModule)
        (fun i => show ((M i).toDGModule).carrier →+ ((M i).baseChange a).toDGModule.carrier from
          (M i).toBaseChange a) (fun i => (M i).toBaseChange_mem a)
        fun i => (M i).toBaseChange_smul a
    exact sub_eq_zero.1 ((hpre.sub F.isGradedMultilinear).eq_zero (fun i => sub_eq_zero.2
      ((congrArg f (baseChangeElements_genTuple M a i)).trans (hfw i))) x)
  obtain ⟨G, hG⟩ := exists_multilinearMap (M := fun j => (M j).baseChange a) φ' S N
    (fun i => F.toFun (genTuple (M := M) i))
    (fun i => by
      have h := F.mem' (genTuple (M := M) i)
      have e := sum_degree_genTuple (M := M) (S := S) i
      exact (congrArg (fun z => F.toFun (genTuple (M := M) i) ∈ N.deg z) e).mp h)
    (fun f hf hfw i => by
      refine (F.d_apply' _).trans (Finset.sum_congr rfl fun c _ => ?_)
      have hgen := baseChangeElements_genTuple M a i
      refine congrArg₂ (fun (z : ℤ) (v : N.carrier) => z • v) ?_ ?_
      · exact congrArg (fun e => ((before S c e).negOnePow : ℤ))
          (funext fun e => congrArg DGModule.Homog.degree (congrFun hgen e))
      · refine (agree f hf hfw _).symm.trans (congrArg f ((mapTuple_slot _ _ _ c _).trans ?_))
        refine congrArg₂ (fun T z => DGModule.slot T c z) hgen ?_
        refine (DGModule.Homog.ext ?_ ?_).trans
          (congrArg DGModule.Homog.boundary (congrFun hgen c))
        · rfl
        · exact (M c).toBaseChange_d a _)
  exact ⟨G, agree G.toFun G.isGradedMultilinear hG⟩

end baseChange

noncomputable section

namespace ComoduleComplex

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]
  {p : ℕ} {M : Fin p → ComoduleComplex k H} {S : Finset (Fin p)} {R : CommAlgCat.{u} k}
  {B : CommDGAlgCat.{u} k} {N : DGModule B.obj}

variable (R) in
/-- A tuple of elements of complexes of comodules, in their extensions of scalars. -/
def extensionTuple (x : ∀ a, (M a).toDGModule.Homog) (a : Fin p) : ((M a).extension R).Homog :=
  ⟨(x a).degree, (M a).toExtension R (x a).val, (M a).toExtension_mem R (x a).mem⟩

/-- The isomorphism to the model, on a tuple of elements. -/
abbrev modelTuple (x : ∀ a, (M a).toDGModule.Homog) : ∀ a, (M a).model.toDGModule.Homog :=
  mapTuple (M' := fun a => (M a).toDGModule) (M := fun a => (M a).model.toDGModule)
    (fun a => (M a).toModel.toLinearMap.toAddMonoidHom) (fun a => (M a).toModel_mem) x

theorem baseChangeElements_modelTuple (x : ∀ a, (M a).toDGModule.Homog) :
    baseChangeElements (fun a => (M a).model) (unitMap R) (modelTuple x) = extensionTuple R x :=
  funext fun a => DGModule.Homog.ext rfl ((M a).toExtension_eq R (x a).val).symm

variable {ψ : (CommDGAlgCat.ofAlgebra k R).obj ⟶ B.obj}
  {φ : (groundAlgebra k).obj ⟶ B.obj}
  (F : MultilinearMap φ (fun a => (M a).toDGModule) S N)

variable (ψ) in
/-- A multilinear map out of complexes, read on the models. -/
theorem exists_onModel :
    ∃ G : MultilinearMap (unitMap R ≫ ψ) (fun a => (M a).model.toDGModule) S N,
      ∀ x, G.toFun (modelTuple x) = F.toFun x := by
  obtain rfl : φ = unitMap R ≫ ψ := congrArg (·.hom)
    (groundAlgebra_hom_ext (A := B) (ObjectProperty.homMk φ) (ObjectProperty.homMk _))
  let L : ∀ a, (M a).model.toDGModule.carrier →+ (M a).toDGModule.carrier := fun a =>
    (M a).toModel.symm.toLinearMap.toAddMonoidHom
  have hL : ∀ (a : Fin p) {n : ℤ} {u : (M a).model.toDGModule.carrier},
      u ∈ (M a).model.toDGModule.deg n → L a u ∈ (M a).toDGModule.deg n :=
    fun a => (M a).toModel_symm_mem
  have hpre := F.isGradedMultilinear.precomp (χ := 𝟙 (groundAlgebra k).obj)
    (M' := fun a => (M a).model.toDGModule) L hL
    fun a r u => ((M a).toModel.symm.map_smul r u)
  rw [Category.id_comp] at hpre
  refine ⟨hpre.toMultilinearMap fun y => ?_, fun x => congrArg F.toFun ?_⟩
  · refine (F.d_apply' _).trans (Finset.sum_congr rfl fun c _ => ?_)
    refine congrArg₂ (fun (z : ℤ) (v : N.carrier) => z • v) rfl (congrArg F.toFun ?_)
    refine Eq.trans ?_ (mapTuple_slot L hL y c _).symm
    refine congrArg (DGModule.slot _ c) (DGModule.Homog.ext rfl ?_)
    refine (M c).toModel.injective ?_
    change (M c).toModel ((M c).diff ((M c).toModel.symm (y c).val)) =
      (M c).toModel ((M c).toModel.symm ((M c).model.toDGModule.d (y c).val))
    exact ((M c).toModel_diff _).trans
      ((congrArg (M c).model.toDGModule.d ((M c).toModel.apply_symm_apply _)).trans
        ((M c).toModel.apply_symm_apply _).symm)
  · exact funext fun a => DGModule.Homog.ext rfl ((M a).toModel.symm_apply_apply _)

variable (ψ) in
/-- A multilinear map into a module over an algebra under `R` extends to the extensions. -/
theorem exists_extend :
    ∃ G : MultilinearMap ψ (fun a => (M a).extension R) S N,
      ∀ x, G.toFun (extensionTuple R x) = F.toFun x := by
  obtain ⟨F', hF'⟩ := exists_onModel ψ F
  obtain ⟨G, hG⟩ := exists_multilinearMap_baseChange (fun a => (M a).model) (unitMap R) ψ F'
  exact ⟨G, fun x => by rw [← baseChangeElements_modelTuple, hG, hF']⟩

variable (ψ) in
/-- The extension of a multilinear map to the extensions of scalars. -/
def extend : MultilinearMap ψ (fun a => (M a).extension R) S N :=
  (exists_extend ψ F).choose

theorem extend_apply (x : ∀ a, (M a).toDGModule.Homog) :
    (extend ψ F).toFun (extensionTuple R x) = F.toFun x :=
  (exists_extend ψ F).choose_spec x

variable {F}

/-- The extension is the only one. -/
theorem eq_extend {G : MultilinearMap ψ (fun a => (M a).extension R) S N}
    (hG : ∀ x, G.toFun (extensionTuple R x) = F.toFun x) : G = extend ψ F := by
  refine multilinearMap_baseChange_ext (fun a => (M a).model) fun y => ?_
  let x : ∀ a, (M a).toDGModule.Homog := fun a =>
    ⟨(y a).degree, (M a).toModel.symm (y a).val, (M a).toModel_symm_mem (y a).mem⟩
  have hy : modelTuple x = y :=
    funext fun a => DGModule.Homog.ext rfl ((M a).toModel.apply_symm_apply _)
  rw [← hy, baseChangeElements_modelTuple, hG, extend_apply]

end ComoduleComplex

end

end DerivedGeometry
