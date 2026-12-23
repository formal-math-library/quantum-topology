import Canon.ClassicalLanglands.Curve.CupProduct
import Canon.ClassicalLanglands.Curve.Evaluation

/-!
# Maps of tensor products on products of sections

The maps out of tensor products of modules, on the product of two sections; in particular the
evaluation twisted by a module, after the product with a section on either side.

## Main results

* `CurveBridge.dualEvalTwist_app_tmul`, `CurveBridge.sectionTensor_app`,
  `CurveBridge.tensorSection_app`.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite MonoidalCategory

noncomputable section

namespace ClassicalLanglands.CurveBridge

open Scheme.Modules (Presheaves sheafify toSheafify sheafifyLift sectionRes resRing functionals
  tmul tensorObj tensorMap tensorDesc dual dualEvalTwist)

variable {X : Scheme.{u}}

/-- The extension of a map to the associated sheaf restricts to the map. -/
theorem sheafifyLift_app {P : Presheaves X} {M : X.Modules} (φ : P ⟶ M.val)
    (U : (Opens X)ᵒᵖ) (x : P.obj U) :
    (sheafifyLift φ).app U.unop ((toSheafify P).app U x) = φ.app U x := by
  have h : toSheafify P ≫ (sheafifyLift φ).val = φ := by
    let e := _root_.PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj) (P := P) (F := M)
    let adj := _root_.PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
    exact ((adj.homEquiv_naturality_right (𝟙 (sheafify P)) (sheafifyLift φ)).symm.trans
      (congrArg (adj.homEquiv P M) (Category.id_comp (sheafifyLift φ)))).trans
        (e.apply_symm_apply φ)
  exact ConcreteCategory.congr_hom (congrArg (fun ψ ↦ ψ.app U) h) x

/-- A map out of a tensor product given by bilinear maps, on a product of sections. -/
theorem tensorDesc_app_tmul {M N Q : X.Modules}
    (b : ∀ U : X.Opens, Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U) →ₗ[Γ(X, U)] Γ(Q, U))
    (hb : ∀ (U V : X.Opens) (h : V ≤ U) m n,
      sectionRes Q h (b U m n) = b V (sectionRes M h m) (sectionRes N h n))
    {U : X.Opens} (m : Γ(M, U)) (n : Γ(N, U)) :
    (tensorDesc b hb).app U (tmul m n) = b U m n :=
  sheafifyLift_app (P := MonoidalCategory.tensorObj (C := Presheaves X) M.val N.val) _ (op U)
    (m ⊗ₜ[Γ(X, U)] n)

/-- The product of two maps, on a product of sections. -/
theorem tensorMap_app_tmul {M M' N N' : X.Modules} (φ : M ⟶ M') (ψ : N ⟶ N') {U : X.Opens}
    (m : Γ(M, U)) (n : Γ(N, U)) :
    (tensorMap φ ψ).app U (tmul m n) = tmul (φ.app U m) (ψ.app U n) := by
  let adj := _root_.PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
  have h := adj.unit.naturality (MonoidalCategory.tensorHom (C := Presheaves X) φ.val ψ.val)
  exact (ConcreteCategory.congr_hom (congrArg (fun θ : MonoidalCategory.tensorObj
      (C := Presheaves X) M.val N.val ⟶ (tensorObj M' N').val ↦ θ.app (op U)) h)
    (m ⊗ₜ[Γ(X, U)] n)).symm

/-- The twisted evaluation on a product of sections: `m ⊗ (φ ⊗ w) ↦ φ(m) w`. -/
theorem dualEvalTwist_app_tmul (E W : X.Modules) {U : X.Opens} (m : Γ(E, U))
    (φ : functionals E U) (w : Γ(W, U)) :
    (dualEvalTwist E W).app U (tmul m (tmul (φ : Γ(dual E, U)) w)) =
      φ.1 ⟨U, le_rfl⟩ m • w := by
  change (Scheme.Modules.localHomEval E W).app U
    ((tensorMap (𝟙 E) (Scheme.Modules.dualTensorToLocalHom E W)).app U _) = _
  refine (congrArg _ (tensorMap_app_tmul _ _ m _)).trans ?_
  refine (congrArg (fun x ↦ (Scheme.Modules.localHomEval E W).app U (tmul m x))
    (tensorDesc_app_tmul _ _ (show Γ(dual E, U) from φ) w)).trans ?_
  refine (tensorDesc_app_tmul _ _ m _).trans ?_
  change φ.1 ⟨U, le_rfl⟩ m • sectionRes W le_rfl w = _
  refine congrArg (φ.1 ⟨U, le_rfl⟩ m • ·) ?_
  exact ConcreteCategory.congr_hom (W.presheaf.map_id (op U)) w

/-- The product with a global section on the left, on sections. -/
theorem sectionTensor_app {E : X.Modules} (s : Γ(E, ⊤)) (F : X.Modules) {U : X.Opens}
    (t : Γ(F, U)) :
    (Scheme.Modules.sectionTensor s F).app U t = tmul (sectionRes E le_top s) t :=
  rfl

/-- The product with a global section on the right, on sections. -/
theorem tensorSection_app (F : X.Modules) {E : X.Modules} (s : Γ(E, ⊤)) {U : X.Opens}
    (t : Γ(F, U)) :
    (Scheme.Modules.tensorSection F s).app U t = tmul t (sectionRes E le_top s) :=
  rfl

end ClassicalLanglands.CurveBridge

end
