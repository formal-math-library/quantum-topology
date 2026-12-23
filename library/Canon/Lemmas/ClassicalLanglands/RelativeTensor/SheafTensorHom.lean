import Canon.ClassicalLanglands.DModule.Resolution

/-!
# Maps out of the sheaf tensor product with a bimodule

Let `T` be a bimodule relative to `f : X ⟶ Y` and `M` a presheaf of modules on `Y`. A natural
balanced family of maps `T(U) × M(V) → G(U)`, for a sheaf of modules `G` on `X`, extends to the
sheaf `T ⊗ M`.

## Main results

* `ClassicalLanglands.RelativeBimodule.exists_sheafTensor_hom`.
-/

universe u

noncomputable section

open CategoryTheory TopologicalSpace Opposite

namespace ClassicalLanglands.RelativeBimodule

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} (T : RelativeBimodule f S.obj R.obj)
  {M : PresheafOfModules.{u} R.obj}

/-- The class of `t ⊗ m` in the sheaf tensor product. -/
def sheafTmul {U : Opens X} (V : Nhds f U) (t : T.carrier.obj (op U)) (m : M.obj (op V.1)) :
    (T.sheafTensor.obj M).val.obj (op U) :=
  (toSheafify (Opens.grothendieckTopology X) (T.tensorObj M).presheaf).app (op U) (T.tmul V t m)

/-- A natural balanced family of maps extends to the sheaf tensor product. -/
theorem exists_sheafTensor_hom (G : SheafOfModules.{u} S)
    (φ : ∀ (U : Opens X) (V : Nhds f U),
      T.carrier.obj (op U) →+ M.obj (op V.1) →+ G.val.obj (op U))
    (hS : ∀ U V (s : S.obj.obj (op U)) t m, φ U V (s • t) m = s • φ U V t m)
    (hR : ∀ U V r t m, φ U V (T.act V.2 (MulOpposite.op r) t) m = φ U V t (r • m))
    (hV : ∀ U (V V' : Nhds f U) (j : V'.1 ⟶ V.1) t m, φ U V t m = φ U V' t (M.map j.op m))
    (hU : ∀ (U U' : Opens X) (i : U' ⟶ U) (V : Nhds f U) t m,
      G.val.map i.op (φ U V t m) = φ U' (nhdsMap i V) (T.res i t) m) :
    ∃ ψ : T.sheafTensor.obj M ⟶ G, ∀ (U : Opens X) (V : Nhds f U) t m,
      ψ.val.app (op U) (T.sheafTmul V t m) = φ U V t m := by
  let g (U : Opens X) : T.TensorObj M U →ₗ[S.obj.obj (op U)] G.val.obj (op U) :=
    T.lift (RingHom.id (S.obj.obj (op U))) (φ U) (hS U) (hR U) (hV U)
  have hg (U V t m) : g U (T.tmul V t m) = φ U V t m :=
    T.lift_tmul (RingHom.id (S.obj.obj (op U))) (φ U) (hS U) (hR U) (hV U) V t m
  let γ : T.tensorObj M ⟶ G.val := PresheafOfModules.homMk
    { app U := AddCommGrpCat.ofHom (g U.unop).toAddMonoidHom
      naturality U U' i := by
        ext x
        exact DFunLike.congr_fun (T.tensor_ext (φ := (g U'.unop).toAddMonoidHom.comp
            (T.restrict i.unop).toAddMonoidHom)
          (ψ := (G.val.presheaf.map i).hom.comp (g U.unop).toAddMonoidHom) fun V t m =>
            ((congrArg (g U'.unop) (T.restrict_tmul i.unop V t m)).trans (hg _ _ _ _)).trans
              ((hU _ _ i.unop V t m).symm.trans
                (congrArg (G.val.presheaf.map i) (hg U.unop V t m).symm))) x }
    fun U s x => (g U.unop).map_smul s x
  let e := PresheafOfModules.sheafificationHomEquiv (𝟙 S.obj) (P := T.tensorObj M) (F := G)
  refine ⟨e.symm γ, fun U V t m => ?_⟩
  have h := (PresheafOfModules.toPresheaf_map_sheafificationHomEquiv_def (𝟙 S.obj)
    (e.symm γ)).symm.trans
      (congrArg (PresheafOfModules.toPresheaf S.obj).map (e.apply_symm_apply γ))
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app h (op U)) (T.tmul V t m)).trans (hg U V t m)

end ClassicalLanglands.RelativeBimodule
