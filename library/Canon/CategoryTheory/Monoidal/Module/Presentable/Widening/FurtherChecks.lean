import Canon.CategoryTheory.Monoidal.Module.Presentable

universe w v u

namespace CategoryTheory.Pr

open MonoidalCategory MonoidalCategory.MonoidalLeftAction Functor.LaxLeftLinear
  Functor.OplaxLeftLinear

variable {k : Type w} [CommRing k] {A M N : Pr.{w, v, u} k} [MonoidalCategory A]
  [IsTensorCategory k A] [MonoidalLeftAction A M] [MonoidalLeftAction A N]
  [IsLeftModuleCategory k A M] [IsLeftModuleCategory k A N]

theorem LeftModuleFunctor.exists_natIso_δₗ (F : LeftModuleFunctor A M N) :
    ∃ e : ∀ a : A, (MonoidalLeftAction.curriedAction A M).obj a ⋙ F.functor ≅
        F.functor ⋙ (MonoidalLeftAction.curriedAction A N).obj a,
      (∀ (a : A) (m : M), (e a).hom.app m = δₗ F.functor a m ∧
        (e a).inv.app m = μₗ F.functor a m) ∧
      (∀ {a a' : A} (f : a ⟶ a') (m : M),
        F.functor.map (f ⊵ₗ m) ≫ (e a').hom.app m = (e a).hom.app m ≫ f ⊵ₗ F.functor.obj m) ∧
      (∀ (a a' : A) (m : M),
        (e (a ⊗ a')).hom.app m ≫ (αₗ a a' (F.functor.obj m)).hom =
          F.functor.map (αₗ a a' m).hom ≫ (e a).hom.app (a' ⊙ₗ m) ≫
            a ⊴ₗ (e a').hom.app m) ∧
      (∀ m : M,
        (e (𝟙_ A)).hom.app m ≫ (λₗ (F.functor.obj m)).hom = F.functor.map (λₗ m).hom) :=
  ⟨fun a => NatIso.ofComponents (fun m => (Functor.LeftLinear.μₗIso F.functor a m).symm)
      (fun g => δₗ_naturality_right F.functor a g),
    fun _ _ => ⟨rfl, rfl⟩, fun f m => δₗ_naturality_left F.functor f m,
    fun a a' m => δₗ_associativity F.functor a a' m,
    fun m => δₗ_unitality_hom F.functor m⟩

end CategoryTheory.Pr
