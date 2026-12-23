import Canon.Lemmas.ClassicalLanglands.DerivedTensor.InducedIso
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.StalkTorTensor
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Stalks of tensor products over the constants

For a bimodule `B` over the constant presheaf of a field, the stalk of `B ⊗_k N` is, as a module
over the stalk of the rings acting from the left, a sum of copies of the stalk of `B`. Hence for a
bimodule `T'` along `g : Y ⟶ Z` the stalks of `T' ⊗ (Q ⊗_k N)`, also after sheafification, are sums
of copies of the stalks of `T'`.

## Main results

* `ClassicalLanglands.RelativeBimodule.exists_constTensorStalkEquiv`.
* `ClassicalLanglands.RelativeBimodule.exists_sheafTensorInducedStalkIso`.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite

universe u

namespace ClassicalLanglands.RelativeBimodule

open DerivedTensor (ringStalk ringGerm stalkObj moduleGerm moduleStalk stalkScalar)

variable {Y Z : TopCat.{u}} {g : Y ⟶ Z} {k : Type u} [Field k]

section Constants

variable {R : (Opens Y)ᵒᵖ ⥤ RingCat.{u}} (B : RelativeBimodule g R (constRing Z k))

/-- A constant, in the stalk of the constant presheaf. -/
abbrev constStalk (z : Z) : k →+* ringStalk (constRing Z k) z :=
  stalkScalar (𝟙 (constRing Z k)) z

lemma ringGerm_const {z : Z} {V : Opens Z} (hz : z ∈ V) (c : (constRing Z k).obj (op V)) :
    ringGerm (constRing Z k) z V hz c = constStalk (k := k) z c :=
  DerivedTensor.ringGerm_scalar (𝟙 (constRing Z k)) hz c

lemma exists_constStalk_eq (z : Z) (r : ringStalk (constRing Z k) z) :
    ∃ c : k, constStalk (k := k) z c = r := by
  obtain ⟨V, hz, c, rfl⟩ := DerivedTensor.exists_ringGerm_eq r
  exact ⟨c, (ringGerm_const hz c).symm⟩

variable (N : PresheafOfModules.{u} (constRing Z k)) (y : Y)

/-- The stalk of `N` over the constants. -/
abbrev constModuleStalk (z : Z) : Module k (stalkObj N z) :=
  Module.compHom _ (constStalk (k := k) z)

/-- The pairing with one element of the stalk of `N`, linear over the stalk of `R`. -/
def pairLinear (n : stalkObj N (g y)) :
    stalkObj B.carrier y →ₗ[ringStalk R y] stalkObj (B.tensor.obj N) y where
  toFun t := B.stalkPairing y N n t
  map_add' t t' := map_add (B.stalkPairing y N n) t t'
  map_smul' s t := by
    obtain ⟨U, hy, s, t, rfl, rfl⟩ := DerivedTensor.exists_germ_pair s t
    obtain ⟨V, hV, m, rfl⟩ := DerivedTensor.exists_moduleGerm_eq n
    let W : Opens Y := U ⊓ (Opens.map g).obj V
    have hyW : y ∈ W := ⟨hy, hV⟩
    rw [RingHom.id_apply, ← DerivedTensor.moduleGerm_smul]
    refine (B.stalkPairing_germ N hV (homOfLE (inf_le_left : W ≤ U)) ⟨V, inf_le_right⟩ (𝟙 V) hyW m
      (s • t)).trans ?_
    refine Eq.trans ?_ (congrArg (fun z => ringGerm R y U hy s • z)
      (B.stalkPairing_germ N hV (homOfLE (inf_le_left : W ≤ U)) ⟨V, inf_le_right⟩ (𝟙 V) hyW m
        t).symm)
    rw [← DerivedTensor.ringGerm_res (inf_le_left : W ≤ U) hyW s]
    refine Eq.trans ?_ (DerivedTensor.moduleGerm_smul (M := B.tensor.obj N) hyW _ _)
    refine congrArg (B.tensorGerm N W y hyW) ?_
    rw [B.res_smul]
    exact (B.smul_tmul _ _ _ _).symm

lemma stalkTensorEquiv_pairing (n : stalkObj N (g y)) (t : B.RightStalk y) :
    B.stalkTensorEquiv y N (B.stalkPairing y N n t) = B.stalkTmul t n :=
  (B.stalkTensorEquiv y N).apply_symm_apply (B.stalkTmul t n)

/-- The stalk of `B ⊗_k N` is a sum of copies of the stalk of `B`. -/
theorem exists_constTensorStalkEquiv :
    ∃ ι : Type u, Nonempty
      ((ι →₀ stalkObj B.carrier y) ≃ₗ[ringStalk R y] stalkObj (B.tensor.obj N) y) := by
  classical
  let := constModuleStalk N (g y)
  let b := Module.Basis.ofVectorSpace k (stalkObj N (g y))
  let ι := Module.Basis.ofVectorSpaceIndex k (stalkObj N (g y))
  refine ⟨ι, ⟨LinearEquiv.ofBijective (Finsupp.lsum ℕ fun i : ι => B.pairLinear N y (b i)) ?_⟩⟩
  let e := B.stalkTensorEquiv y N
  let Φ : (ι →₀ B.RightStalk y) →+ B.StalkTensorObj y (stalkObj N (g y)) :=
    Finsupp.liftAddHom fun i => AddMonoidHom.flip B.stalkTmul (b i)
  let σ : k →+* ringStalk (constRing Z k) (g y) := constStalk (g y)
  have hσ : ∀ t : B.RightStalk y, MulOpposite.op (σ 0) • t = 0 := fun t => by
    rw [map_zero, MulOpposite.op_zero, zero_smul]
  let pairing : B.RightStalk y →+ stalkObj N (g y) →+ ι →₀ B.RightStalk y :=
    AddMonoidHom.mk' (fun t => AddMonoidHom.mk'
        (fun n => Finsupp.mapRange (fun c => MulOpposite.op (σ c) • t) (hσ t) (b.repr n))
        fun n n' => Finsupp.ext fun i => by
          simp only [map_add, Finsupp.mapRange_apply, Finsupp.add_apply, MulOpposite.op_add,
            add_smul])
      fun t t' => AddMonoidHom.ext fun n => Finsupp.ext fun i => by
        simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, Finsupp.mapRange_apply,
          Finsupp.add_apply, smul_add]
  let Ψ : B.StalkTensorObj y (stalkObj N (g y)) →+ ι →₀ B.RightStalk y :=
    B.stalkTensorLift pairing fun t r n => Finsupp.ext fun i => by
      obtain ⟨c, rfl⟩ := exists_constStalk_eq (k := k) (g y) r
      change MulOpposite.op (σ (b.repr n i)) • MulOpposite.op (σ c) • t =
        MulOpposite.op (σ (b.repr (c • n) i)) • t
      rw [smul_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, MulOpposite.op_mul]
  have hΨ : ∀ c, Ψ (Φ c) = c := DFunLike.congr_fun (Finsupp.addHom_ext
    (f := Ψ.comp Φ) (g := AddMonoidHom.id _) fun i t => by
      refine (congrArg Ψ (Finsupp.liftAddHom_apply_single _ i t)).trans ?_
      change Finsupp.mapRange (fun c => MulOpposite.op (σ c) • t) (hσ t) (b.repr (b i)) = _
      rw [b.repr_self, Finsupp.mapRange_single, map_one, MulOpposite.op_one, one_smul]
      rfl)
  have hΦ : ∀ z, Φ (Ψ z) = z := DFunLike.congr_fun (B.stalkTensor_ext
    (φ := Φ.comp Ψ) (ψ := AddMonoidHom.id _) fun t n => by
      change Φ (pairing t n) = B.stalkTmul t n
      conv_rhs => rw [← b.linearCombination_repr n, Finsupp.linearCombination_apply,
        Finsupp.sum, map_sum]
      change Φ (Finsupp.mapRange (fun c => MulOpposite.op (σ c) • t) (hσ t) (b.repr n)) = _
      rw [Finsupp.liftAddHom_apply, Finsupp.sum_of_support_subset _ Finsupp.support_mapRange _
        fun i _ => map_zero _]
      exact Finset.sum_congr rfl fun i _ => B.stalkTmul_smul t (σ (b.repr n i)) (b i))
  have key : ∀ c : ι →₀ stalkObj B.carrier y,
      e ((Finsupp.lsum ℕ fun i : ι => B.pairLinear N y (b i)) c) = Φ c :=
    DFunLike.congr_fun (Finsupp.addHom_ext
      (f := e.toAddMonoidHom.comp (Finsupp.lsum ℕ fun i : ι => B.pairLinear N y (b i)).toAddMonoidHom)
      (g := Φ) fun i t => by
        refine (congrArg e (Finsupp.lsum_single ℕ (fun i : ι => B.pairLinear N y (b i)) i t)).trans
          ((B.stalkTensorEquiv_pairing N y (b i) t).trans ?_)
        exact (Finsupp.liftAddHom_apply_single
          (fun i => AddMonoidHom.flip B.stalkTmul (b i)) i t).symm)
  refine ⟨fun c c' h => ?_, fun z => ⟨Ψ (e z), e.injective ((key _).trans (hΦ (e z)))⟩⟩
  exact (hΨ c).symm.trans ((congrArg Ψ ((key c).symm.trans ((congrArg e h).trans (key c')))).trans
    (hΨ c'))

end Constants

section Induced

variable {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {Q : Sheaf (Opens.grothendieckTopology Z) RingCat.{u}}

/-- The unit of sheafification, on stalks. -/
theorem isIso_moduleStalk_unit (P : PresheafOfModules.{u} R.obj) (y : Y) :
    IsIso ((moduleStalk R.obj y).map
      ((PresheafOfModules.sheafificationAdjunction.{u} (𝟙 R.obj)).unit.app P)) := by
  have := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso y AddCommGrpCat.{u} P.presheaf
  have h := ConcreteCategory.bijective_of_isIso
    ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y).map
      (CategoryTheory.toSheafify (Opens.grothendieckTopology Y) P.presheaf))
  refine (ConcreteCategory.isIso_iff_bijective _).2 ?_
  rw [← PresheafOfModules.toPresheaf_map_sheafificationAdjunction_unit_app (𝟙 R.obj) P] at h
  exact h

/-- Sheafification does not change the module structure on stalks. -/
def sheafifiedModuleStalkIso (P : PresheafOfModules.{u} R.obj) (y : Y) :
    (moduleStalk R.obj y).obj P ≅ (moduleStalk R.obj y).obj
      ((SheafOfModules.forget R).obj ((PresheafOfModules.sheafification (𝟙 R.obj)).obj P)) :=
  have := isIso_moduleStalk_unit P y
  asIso ((moduleStalk R.obj y).map
      ((PresheafOfModules.sheafificationAdjunction.{u} (𝟙 R.obj)).unit.app P)) ≪≫
    (moduleStalk R.obj y).mapIso (Iso.refl _)

/-- The stalk of `T' ⊗ (Q ⊗_k N)` is a sum of copies of the stalk of `T'`. -/
theorem exists_sheafTensorInducedStalkIso (β : constRing Z k ⟶ Q.obj)
    (T' : RelativeBimodule g R.obj Q.obj) (N : PresheafOfModules.{u} Q.obj) (y : Y) :
    ∃ ι : Type u, Nonempty ((moduleStalk R.obj y).obj
        ((SheafOfModules.forget R).obj (T'.sheafTensor.obj ((induced β).obj N))) ≅
      ModuleCat.of (ringStalk R.obj y) (ι →₀ stalkObj T'.carrier y)) := by
  obtain ⟨ι, ⟨e⟩⟩ := exists_constTensorStalkEquiv (DerivedTensor.restrictAct β T')
    ((PresheafOfModules.restrictScalars β).obj N) y
  exact ⟨ι, ⟨(sheafifiedModuleStalkIso (T'.tensor.obj ((induced β).obj N)) y).symm ≪≫
    (moduleStalk R.obj y).mapIso ((DerivedTensor.tensorInducedIso β T').app N).symm ≪≫
    e.toModuleIso.symm⟩⟩

end Induced

end ClassicalLanglands.RelativeBimodule
