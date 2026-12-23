import Canon.Lemmas.ClassicalLanglands.Connection.FrameDerivative
import Canon.Lemmas.ClassicalLanglands.Connection.ProductFunctions

/-!
# Frame derivatives form a torsor under tuples of functions

Adding to commuting derivatives along an invariant frame of an abelian variety a tuple of functions
of the base gives commuting derivatives again. The action is simply transitive, as all global
functions on `A × T` come from `T`, and it commutes with pullback.

## Main results

* `ClassicalLanglands.FrameDerivative.translate`: the action.
* `ClassicalLanglands.FrameDerivative.bijective_translate`: it is simply transitive.
* `ClassicalLanglands.IsPullbackDerivative.translate`: it is natural.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite
  TopologicalSpace DerivedGeometry

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{u}} {M : X.Modules}

/-- A function killing an invertible module is zero. -/
theorem IsInvertible.eq_zero_of_smul_eq_zero (hM : M.IsInvertible) (f : Γ(X, ⊤))
    (h : ∀ (W : X.Opens) (s : Γ(M, W)),
      X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op f • s = 0) : f = 0 := by
  choose U hxU e he using fun x => hM.exists_isGenerator x
  refine X.sheaf.eq_of_locally_eq' U ⊤ (fun x => homOfLE le_top)
    (fun x _ => Opens.mem_iSup.2 ⟨x, hxU x⟩) f 0 fun x => ?_
  change X.presheaf.map (homOfLE (le_top : U x ≤ ⊤)).op f =
    X.presheaf.map (homOfLE (le_top : U x ≤ ⊤)).op 0
  rw [map_zero]
  refine (he x (U x) le_rfl).1 ?_
  simp only [res_self, zero_smul]
  exact h _ _

end AlgebraicGeometry.Scheme.Modules

namespace ClassicalLanglands

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {A B T T' : Over (Spec (CommRingCat.of k))} [GrpObj A]
  {F : InvariantFrame A} {N : (A ⊗ T).left.Modules}

omit [GrpObj A] in
/-- A global function of `T` on the whole product, restricted. -/
theorem map_pullGlobal {W W' : (A ⊗ T).left.Opens} (h : W' ≤ W) (c : Γ(T.left, ⊤)) :
    (A ⊗ T).left.presheaf.map (homOfLE h).op (pullGlobal W c) = pullGlobal W' c :=
  ConcreteCategory.congr_hom (Scheme.Hom.appLE_map (snd A T).left _ (homOfLE h).op) c

/-- Commuting derivatives plus a tuple of functions of `T`. -/
def FrameDerivative.translate (a : FrameDerivative F N) (θ : Fin F.rank → Γ(T.left, ⊤)) :
    FrameDerivative F N where
  op i W := a.op i W + DistribSMul.toAddMonoidHom Γ(N, W) (pullGlobal W (θ i))
  isDerivativeAlong i := by
    have h := (a.isDerivativeAlong i).add_smul (pullGlobal (⊤ : (A ⊗ T).left.Opens) (θ i))
    simp only [map_pullGlobal] at h
    exact h
  comm i j W s := by
    have hD : ∀ i j, globalDerivation (F.lift T i) W (pullGlobal W (θ j)) = 0 := fun i j =>
      (F.isLiftedField_lift T i).snd _ (θ j)
    simp only [AddMonoidHom.add_apply, DistribSMul.toAddMonoidHom_apply, map_add,
      (a.isDerivativeAlong _).smul, hD, zero_smul, zero_add, a.comm i j,
      smul_comm (pullGlobal W (θ i)) (pullGlobal W (θ j))]
    abel

/-- The value of translated derivatives. -/
theorem FrameDerivative.translate_apply (a : FrameDerivative F N)
    (θ : Fin F.rank → Γ(T.left, ⊤)) (i : Fin F.rank) (W : (A ⊗ T).left.Opens) (s : Γ(N, W)) :
    (a.translate θ).op i W s = a.op i W s + pullGlobal W (θ i) • s :=
  rfl

/-- Translation of derivatives of an invertible module is simply transitive. -/
theorem FrameDerivative.bijective_translate [IsAlgClosed k] [IsAbelianVariety A]
    (hN : Scheme.Modules.IsInvertible N) (a : FrameDerivative F N) :
    Function.Bijective a.translate := by
  have hfun : Function.Bijective (pullGlobal (⊤ : (A ⊗ T).left.Opens)) := by
    have h := IsAbelianVariety.bijective_app_snd (A := A) T ⊤
    rw [Scheme.Hom.app_eq_appLE] at h
    exact h
  refine ⟨fun θ θ' h => funext fun i => hfun.1 (sub_eq_zero.1 ?_), fun a' => ?_⟩
  · refine hN.eq_zero_of_smul_eq_zero _ fun W s => ?_
    rw [map_sub, map_pullGlobal, map_pullGlobal, sub_smul, sub_eq_zero]
    have e := congrArg (fun b : FrameDerivative F N => b.op i W s) h
    simpa only [FrameDerivative.translate_apply, add_right_inj] using e
  · have hdiff : ∀ i, ∃ c : Γ(T.left, ⊤), ∀ (W : (A ⊗ T).left.Opens) (s : Γ(N, W)),
        a'.op i W s - a.op i W s = pullGlobal W c • s := fun i => by
      obtain ⟨f, hf⟩ := (a'.isDerivativeAlong i).exists_sub_eq hN (a.isDerivativeAlong i)
      obtain ⟨c, rfl⟩ := hfun.2 f
      exact ⟨c, fun W s => (hf W s).trans (by rw [map_pullGlobal])⟩
    choose c hc using hdiff
    refine ⟨c, FrameDerivative.ext (funext fun i => funext fun W => AddMonoidHom.ext fun s => ?_)⟩
    rw [FrameDerivative.translate_apply, ← hc, add_sub_cancel]

variable {M : (A ⊗ B).left.Modules} {y : T ⟶ B} {y' : T' ⟶ B}

/-- Translation commutes with pullback. -/
theorem IsPullbackDerivative.translate (hM : Scheme.Modules.IsInvertible M) {f : T' ⟶ T}
    {hf : f ≫ y = y'}
    {a : FrameDerivative F ((Scheme.Modules.pullback (A ◁ y).left).obj M)}
    {a' : FrameDerivative F ((Scheme.Modules.pullback (A ◁ y').left).obj M)}
    (h : IsPullbackDerivative f hf a a') (θ : Fin F.rank → Γ(T.left, ⊤)) :
    IsPullbackDerivative f hf (a.translate θ) (a'.translate fun i => f.left.appTop (θ i)) := by
  intro i U e he c hc
  let s := Scheme.Modules.pullbackSectionHom (A ◁ y).left M (le_refl ((A ◁ y).left ⁻¹ᵁ U)) e
  obtain ⟨c₀, hc₀⟩ := exists_eq_smul_pulledSection hM a i he
  have hg := isGenerator_pulledSection hM y he
  have hcc : c = c₀ + pullGlobal _ (θ i) := by
    refine (hg _ le_rfl).1 ?_
    simp only [Scheme.Modules.res_self]
    rw [← hc, FrameDerivative.translate_apply, hc₀, add_smul]
  rw [FrameDerivative.translate_apply, h i U e he c₀ hc₀, hcc, ← add_smul, map_add]
  congr 2
  have e₁ : (A ◁ f).left ≫ (snd A T).left = (snd A T').left ≫ f.left := by
    rw [← Over.comp_left, ← Over.comp_left, whiskerLeft_snd]
  change ((f.left.appTop ≫ (snd A T').left.appLE ⊤ _ _) (θ i)) =
    ((snd A T).left.appLE ⊤ _ _ ≫ (A ◁ f).left.appLE _ _ _) (θ i)
  simp only [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE, e₁]
  exact ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE (snd A T').left f.left ⊤
    (f.left ⁻¹ᵁ ⊤) _ _ _) _

end ClassicalLanglands

end
