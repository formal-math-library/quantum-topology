/-
Module objects over the algebra object of a subfactor.
-/
import Canon.Subfactor.EvenPartAlgebra
import Mathlib.CategoryTheory.Monoidal.Mod

/-!
# Module objects over the algebra object of a subfactor

A subfactor `N ⊂ M` gives an algebra object `M` in a tensor category of bimodules over `N`.  The
left module objects over it are the bimodules with a left action of `M` and a right action of `N`:
a module structure on a bimodule `X` over `N` is the same as an extension of the left action of `N`
on `X` to an action of `M` that commutes with the right action.

* `Checks.SubfactorModules.exists_modObj_iff`: for a subalgebra `N` of an algebra `M`.
* `Checks.SubfactorModules.exists_modObj_evenPart_iff`: for a subfactor of finite index.
-/

namespace Checks.SubfactorModules

open CategoryTheory MonoidalCategory TensorProduct MulOpposite ModuleCat.Algebra Subfactor

universe w u

variable {k : Type w} [CommRing k] {M : Type u} [Ring M] [Algebra k M] {N : Subalgebra k M}

/-- The module structures over `M` on a bimodule `X` over `N`, in all bimodules. -/
theorem exists_hom_iff (X : BimodCatB k N) (act : M → X.toModuleCat → X.toModuleCat) :
    (∃ g : inclusionBimodule N ⊗ X ⟶ X,
        (∀ m x, g.hom (bimodTensor.tmul (inclusionBimodule.equiv N m) x) = act m x) ∧
        inclusionBimodule.unit N ▷ X ≫ g = (λ_ X).hom ∧
        inclusionBimodule.mul N ▷ X ≫ g =
          (α_ (inclusionBimodule N) (inclusionBimodule N) X).hom ≫
            inclusionBimodule N ◁ g ≫ g) ↔
      (∀ m m' x, act (m + m') x = act m x + act m' x) ∧
      (∀ m x x', act m (x + x') = act m x + act m x') ∧
      (∀ m m' x, act (m * m') x = act m (act m' x)) ∧
      (∀ (a : N) x, act a x = (a ⊗ₜ[k] (1 : Nᵐᵒᵖ)) • x) ∧
      ∀ m (b : N) x, act m (((1 : N) ⊗ₜ[k] op b) • x) = ((1 : N) ⊗ₜ[k] op b) • act m x := by
  have h2 : ∀ m m' (x : X.toModuleCat), (inclusionBimodule.mul N ▷ X).hom
      (bimodTensor.tmul (bimodTensor.tmul (inclusionBimodule.equiv N m)
        (inclusionBimodule.equiv N m')) x) =
        bimodTensor.tmul (inclusionBimodule.equiv N (m * m')) x := fun m m' x =>
    (BimodCatB.tensorHom_tmul (inclusionBimodule.mul N) (𝟙 X) _ x).trans
      (congrArg (bimodTensor.tmul · x) (inclusionBimodule.mul_tmul N m m'))
  have h3 : ∀ (g : inclusionBimodule N ⊗ X ⟶ X) m m' (x : X.toModuleCat),
      (inclusionBimodule N ◁ g).hom ((α_ (inclusionBimodule N) (inclusionBimodule N)
        X).hom.hom (bimodTensor.tmul (bimodTensor.tmul (inclusionBimodule.equiv N m)
          (inclusionBimodule.equiv N m')) x)) = bimodTensor.tmul (inclusionBimodule.equiv N m)
            (g.hom (bimodTensor.tmul (inclusionBimodule.equiv N m') x)) := fun g m m' x => by
    rw [BimodCatB.associator_hom_tmul]
    exact BimodCatB.tensorHom_tmul (𝟙 (inclusionBimodule N)) g _ _
  have h4 : ∀ (a : N) (x : X.toModuleCat), (inclusionBimodule.unit N ▷ X).hom
      (bimodTensor.tmul (regularBimod.equiv k N a) x) =
        bimodTensor.tmul (inclusionBimodule.equiv N (a : M)) x := fun a x =>
    BimodCatB.tensorHom_tmul (inclusionBimodule.unit N) (𝟙 X) _ x
  constructor
  · rintro ⟨g, hg, hone, hmul⟩
    obtain ⟨f, hf⟩ : ∃ f : bimodTensor (A := N) (B := N) (C := N)
        (inclusionBimodule N).toModuleCat X.toModuleCat ⟶ X.toModuleCat,
        ∀ m x, f.hom (bimodTensor.tmul (inclusionBimodule.equiv N m) x) = act m x := ⟨g, hg⟩
    refine ⟨fun m m' x => ?_, fun m x x' => ?_, fun m m' x => ?_, fun a x => ?_, fun m b x => ?_⟩
    · rw [← hf, ← hf, ← hf, map_add, bimodTensor.add_tmul, map_add]
    · rw [← hf, ← hf, ← hf, bimodTensor.tmul_add, map_add]
    · rw [← hg, ← hg, ← h2, ← hg, ← h3]
      exact congrArg (fun t : (inclusionBimodule N ⊗ inclusionBimodule N) ⊗ X ⟶ X => t.hom
        (bimodTensor.tmul (bimodTensor.tmul (inclusionBimodule.equiv N m)
          (inclusionBimodule.equiv N m')) x)) hmul
    · rw [← hg, ← h4, ← BimodCatB.leftUnitor_hom_tmul]
      exact congrArg (fun t : 𝟙_ (BimodCatB k N) ⊗ X ⟶ X => t.hom
        (bimodTensor.tmul (regularBimod.equiv k N a) x)) hone
    · rw [← hf, ← hf, ← bimodTensor.right_smul_tmul, map_smul]
  · rintro ⟨hadd, hadd', hmul, hone, hright⟩
    have hsmul : ∀ (c : k) m x, act (c • m) x = c • act m x := fun c m x => by
      have h := hone (algebraMap k N c) (act m x)
      rw [← hmul, Subalgebra.coe_algebraMap, ← Algebra.smul_def] at h
      rw [h, bimodTensor.base_smul_def, Algebra.TensorProduct.algebraMap_apply]
    have hsmul' : ∀ (c : k) m x, act m (c • x) = c • act m x := fun c m x => by
      have h : algebraMap k (N ⊗[k] Nᵐᵒᵖ) c = (1 : N) ⊗ₜ[k] op (algebraMap k N c) :=
        Algebra.TensorProduct.algebraMap_apply' c
      rw [bimodTensor.base_smul_def, bimodTensor.base_smul_def, h, hright]
    let F : (inclusionBimodule N).toModuleCat →ₗ[k] X.toModuleCat →ₗ[k] X.toModuleCat :=
      LinearMap.mk₂ k (fun y x => act ((inclusionBimodule.equiv N).symm y) x)
        (fun y y' x => by rw [map_add, hadd])
        (fun c y x => by rw [inclusionBimodule.equiv_symm_base_smul, hsmul])
        (fun y x x' => hadd' _ x x') (fun c y x => hsmul' c _ x)
    have hF : ∀ y x, F y x = act ((inclusionBimodule.equiv N).symm y) x := fun _ _ => rfl
    have hb : ∀ (y : (inclusionBimodule N).toModuleCat) (b : N) (x : X.toModuleCat),
        F (((1 : N) ⊗ₜ[k] op b) • y) x = F y ((b ⊗ₜ[k] (1 : Nᵐᵒᵖ)) • x) := fun y b x => by
      rw [hF, hF, inclusionBimodule.equiv_symm_smul, OneMemClass.coe_one, one_mul, unop_op, hmul,
        hone]
    have hac : ∀ (a : N) (c : Nᵐᵒᵖ) (y : (inclusionBimodule N).toModuleCat) (x : X.toModuleCat),
        F ((a ⊗ₜ[k] (1 : Nᵐᵒᵖ)) • y) (((1 : N) ⊗ₜ[k] c) • x) = (a ⊗ₜ[k] c) • F y x :=
      fun a c y x => by
        obtain ⟨b, rfl⟩ := op_surjective c
        rw [hF, hF, inclusionBimodule.equiv_symm_smul, unop_one, OneMemClass.coe_one, mul_one,
          hmul, hright, hone, ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    let f : bimodTensor (A := N) (B := N) (C := N) (inclusionBimodule N).toModuleCat
        X.toModuleCat ⟶ X.toModuleCat :=
      bimodTensor.homMk (A := N) (B := N) (C := N) (bimodTensor.liftK F hb) fun a c y x =>
        (bimodTensor.liftK_tmul F hb _ _).trans ((hac a c y x).trans
          (congrArg ((a ⊗ₜ[k] c) • ·) (bimodTensor.liftK_tmul F hb y x).symm))
    have hf : ∀ m x, f.hom (bimodTensor.tmul (inclusionBimodule.equiv N m) x) = act m x :=
      fun m x => by
        refine (bimodTensor.liftK_tmul F hb _ _).trans ?_
        rw [hF, AddEquiv.symm_apply_apply]
    refine ⟨f, hf, ?_, ?_⟩
    · refine bimodTensor.hom_ext (A := N) (B := N) (C := N) fun a x => ?_
      obtain ⟨a, rfl⟩ := (regularBimod.equiv k N).surjective a
      refine (congrArg f.hom (h4 a x)).trans ((hf _ _).trans ?_)
      rw [hone]
      exact (BimodCatB.leftUnitor_hom_tmul X a x).symm
    · refine bimodTensor.hom_ext₃ (A := N) (B := N) (C := N) (D := N)
        (inclusionBimodule N).toModuleCat (inclusionBimodule N).toModuleCat X.toModuleCat
        fun y z x => ?_
      obtain ⟨m, rfl⟩ := (inclusionBimodule.equiv N).surjective y
      obtain ⟨m', rfl⟩ := (inclusionBimodule.equiv N).surjective z
      refine (congrArg f.hom (h2 m m' x)).trans ((hf _ _).trans ?_)
      rw [hmul, ← hf m' x, ← hf m]
      exact (congrArg f.hom (h3 f m m' x)).symm

/-- **Left module objects over the algebra object `M`** are the bimodules with a left action of `M`
and a right action of `N`: the module structures on an even bimodule `X` over `N` are the
extensions of the left action of `N` on `X` to an action of `M` that commutes with the right
action. -/
theorem exists_modObj_iff (X : EvenBimod N) (act : M → X.obj.toModuleCat → X.obj.toModuleCat) :
    (∃ h : ModObj (EvenBimod.algebra N).X X, ∀ m x,
        h.smul.hom.hom (bimodTensor.tmul (inclusionBimodule.equiv N m) x) = act m x) ↔
      (∀ m m' x, act (m + m') x = act m x + act m' x) ∧
      (∀ m x x', act m (x + x') = act m x + act m x') ∧
      (∀ m m' x, act (m * m') x = act m (act m' x)) ∧
      (∀ (a : N) x, act a x = (a ⊗ₜ[k] (1 : Nᵐᵒᵖ)) • x) ∧
      ∀ m (b : N) x, act m (((1 : N) ⊗ₜ[k] op b) • x) = ((1 : N) ⊗ₜ[k] op b) • act m x := by
  refine Iff.trans ⟨?_, ?_⟩ (exists_hom_iff X.obj act)
  · rintro ⟨h, hact⟩
    exact ⟨h.smul.hom, hact, congrArg InducedCategory.Hom.hom h.one_smul,
      congrArg InducedCategory.Hom.hom h.mul_smul⟩
  · rintro ⟨g, hg, h1, h2⟩
    exact ⟨{ smul := ObjectProperty.homMk g
             one_smul := ObjectProperty.hom_ext _ h1
             mul_smul := ObjectProperty.hom_ext _ h2 }, hg⟩

set_option maxSynthPendingDepth 3 in
/-- The same for the algebra object of a subfactor `N ≤ M` of finite index. -/
theorem exists_modObj_evenPart_iff {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N M : VonNeumannAlgebra H) (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hNM : N ≤ M) (hfin : VonNeumannAlgebra.jonesIndex N M ≠ ⊤) (X : EvenPart N M hN hM hNM hfin)
    (act : M.toSubalgebra → X.obj.toModuleCat → X.obj.toModuleCat) :
    (∃ h : ModObj (EvenPart.algebra N M hN hM hNM hfin).X X, ∀ m x,
        h.smul.hom.hom (bimodTensor.tmul (inclusionBimodule.equiv
          (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) m) x) = act m x) ↔
      (∀ m m' x, act (m + m') x = act m x + act m' x) ∧
      (∀ m x x', act m (x + x') = act m x + act m x') ∧
      (∀ m m' x, act (m * m') x = act m (act m' x)) ∧
      (∀ (a : Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) x, act a x =
        (a ⊗ₜ[ℂ] (1 : (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra)ᵐᵒᵖ)) • x) ∧
      ∀ m (b : Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) x,
        act m (((1 : Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) ⊗ₜ[ℂ] op b) • x) =
          ((1 : Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) ⊗ₜ[ℂ] op b) • act m x :=
  exists_modObj_iff (N := Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) X act

end Checks.SubfactorModules
