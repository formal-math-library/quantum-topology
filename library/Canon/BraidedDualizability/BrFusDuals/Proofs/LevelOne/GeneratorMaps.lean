/-
Centered bimodule functors out of the product of two objects, compared at a generator.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.TwoCells.Balance
import Canon.BraidedDualizability.BrFusDuals.Proofs.TwoCells.Criterion

/-!
# Functors out of a centered bimodule category with a generator

On centered bimodule categories from the product `W` of `X` and `Y.bop` the centering determines
the left action on pairs, which are dense. So a natural transformation between centered functors
that commutes with the right lineators commutes with the left ones, and if the source is free of
rank one on the right, two centered functors with isomorphic values at the generator are
isomorphic.

* `BraidedDualizability.LevelOne.isBimoduleTransformation_of_right`: the transformations.
* `BraidedDualizability.LevelOne.nonempty_iso_of_obj_generator`: the functors.
-/

universe u

namespace BraidedDualizability.LevelOne

open CategoryTheory MonoidalCategory PrTensor

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

section Generator

variable {K M N : Type (u + 1)} [Category.{u} K] [MonoidalCategory K] [Category.{u} M]
  [MonoidalRightAction K M] [Category.{u} N] [MonoidalRightAction K N]

/-- Right linear functors out of a module category free of rank one with isomorphic values at
the generator have a natural isomorphism that commutes with the lineators. -/
theorem exists_natIso_of_obj_generator (x : M)
    [(MonoidalRightAction.actionLeft K x).IsEquivalence] (F G : M ⥤ N) [F.RightLinear K]
    [G.RightLinear K] (i : F.obj x ≅ G.obj x) :
    ∃ t : F ≅ G, ∀ (m : M) (d : K),
      δᵣ F m d ≫ t.hom.app m ⊵ᵣ d = t.hom.app (m ⊙ᵣ d) ≫ δᵣ G m d := by
  let E := MonoidalRightAction.actionLeft K x
  let τ : E ⋙ F ≅ E ⋙ G := NatIso.ofComponents
    (fun d => (Functor.RightLinear.μᵣIso F x d).symm ≪≫
      (MonoidalRightAction.actionRight N d).mapIso i ≪≫ Functor.RightLinear.μᵣIso G x d)
    (fun {d d'} f => by
      change F.map (x ⊴ᵣ f) ≫ δᵣ F x d' ≫ i.hom ⊵ᵣ d' ≫ μᵣ G x d' =
        (δᵣ F x d ≫ i.hom ⊵ᵣ d ≫ μᵣ G x d) ≫ G.map (x ⊴ᵣ f)
      rw [δᵣ_naturality_right_assoc, Category.assoc, Category.assoc,
        MonoidalRightAction.action_exchange_assoc, μᵣ_naturality_right])
  let W : Functor.FullyFaithful ((Functor.whiskeringLeft K M N).obj E) :=
    Functor.FullyFaithful.ofFullyFaithful _
  let t : F ≅ G := W.preimageIso τ
  have ht : ∀ d, t.hom.app (x ⊙ᵣ d) = δᵣ F x d ≫ i.hom ⊵ᵣ d ≫ μᵣ G x d := fun d =>
    congrArg (fun s => s.app d) (W.map_preimage τ.hom)
  refine ⟨t, fun m d => ?_⟩
  let e : E.obj (E.objPreimage m) ≅ m := E.objObjPreimageIso m
  let a := E.objPreimage m
  have hbase : δᵣ F (x ⊙ᵣ a) d ≫ t.hom.app (x ⊙ᵣ a) ⊵ᵣ d =
      t.hom.app ((x ⊙ᵣ a) ⊙ᵣ d) ≫ δᵣ G (x ⊙ᵣ a) d := by
    have hn := t.hom.naturality (αᵣ x a d).hom
    rw [ht (a ⊗ d)] at hn
    have hF := δᵣ_associativity F x a d
    have hG := δᵣ_associativity G x a d
    rw [← cancel_epi (F.map (αᵣ x a d).hom), reassoc_of% hn,
      ← cancel_mono (δᵣ G x a ⊵ᵣ d)]
    simp only [Category.assoc]
    rw [← hG, ← MonoidalRightAction.comp_actionHomLeft, ht a, Category.assoc, Category.assoc,
      Functor.RightLinear.μᵣ_comp_δᵣ, Category.comp_id, MonoidalRightAction.comp_actionHomLeft,
      ← reassoc_of% hF, Functor.RightLinear.μᵣ_comp_δᵣ_assoc]
    simp
  have h₁ : F.map (e.hom ⊵ᵣ d) ≫ t.hom.app (m ⊙ᵣ d) =
      t.hom.app (E.obj a ⊙ᵣ d) ≫ G.map (e.hom ⊵ᵣ d) := t.hom.naturality (e.hom ⊵ᵣ d)
  have h₂ : F.map e.hom ≫ t.hom.app m = t.hom.app (E.obj a) ≫ G.map e.hom :=
    t.hom.naturality e.hom
  rw [← cancel_epi (F.map (e.hom ⊵ᵣ d)), reassoc_of% h₁, δᵣ_naturality_left,
    δᵣ_naturality_left_assoc, ← MonoidalRightAction.comp_actionHomLeft, h₂,
    MonoidalRightAction.comp_actionHomLeft]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) hbase).trans (Category.assoc _ _ _))

end Generator

variable {k : Type u} [Field k] {X Y W : BrTensCat k} {π : BrTensCat.Product X Y.bop W}
  {D : CentralAlg X Y} {M N : CenteredBimod (TwoCells.productAlg π) D}

/-- A natural transformation between centered functors out of a centered bimodule category over
the product that commutes with the right lineators is a bimodule transformation. -/
theorem isBimoduleTransformation_of_right (F G : M ⟶ N)
    (t : F.toHom.toBimoduleFunctor.toFunctor ⟶ G.toHom.toBimoduleFunctor.toFunctor)
    (h : ∀ (m : M.carrier) (d : D.carrier),
      δᵣ F.toHom.toBimoduleFunctor.toFunctor m d ≫ t.app m ⊵ᵣ d =
        t.app (m ⊙ᵣ d) ≫ δᵣ (C := D.carrier) G.toHom.toBimoduleFunctor.toFunctor m d) :
    TensorCat.IsBimoduleTransformation (TwoCells.productAlg π).carrier D.carrier t := by
  refine ⟨fun w m => ?_, h⟩
  let F₀ := F.toHom.toBimoduleFunctor.toFunctor
  let G₀ := G.toHom.toBimoduleFunctor.toFunctor
  have hF : IsCocontinuousLinear k F₀ := ⟨F.toHom.toBimoduleFunctor.isRightExactLinear.1,
    F.toHom.toBimoduleFunctor.isRightExactLinear.2.1, F.toHom.preservesColimits⟩
  have := N.toBimodCatB.isLocallyPresentable
  let γ : MonoidalLeftAction.actionRight (TwoCells.productAlg π).carrier m ⋙ F₀ ⟶
      MonoidalLeftAction.actionRight (TwoCells.productAlg π).carrier (G₀.obj m) :=
    { app := fun a => δₗ F₀ a m ≫ a ⊴ₗ t.app m
      naturality := fun a b f => by
        change F₀.map (f ⊵ₗ m) ≫ δₗ F₀ b m ≫ b ⊴ₗ t.app m =
          (δₗ F₀ a m ≫ a ⊴ₗ t.app m) ≫ f ⊵ₗ G₀.obj m
        rw [δₗ_naturality_left_assoc, Category.assoc, MonoidalLeftAction.action_exchange] }
  let γ' : MonoidalLeftAction.actionRight (TwoCells.productAlg π).carrier m ⋙ F₀ ⟶
      MonoidalLeftAction.actionRight (TwoCells.productAlg π).carrier (G₀.obj m) :=
    { app := fun a => t.app (a ⊙ₗ m) ≫ δₗ G₀ a m
      naturality := fun a b f => by
        change F₀.map (f ⊵ₗ m) ≫ t.app (b ⊙ₗ m) ≫ δₗ G₀ b m =
          (t.app (a ⊙ₗ m) ≫ δₗ G₀ a m) ≫ f ⊵ₗ G₀.obj m
        rw [t.naturality_assoc, δₗ_naturality_left, Category.assoc] }
  refine congrArg (fun s => s.app w) ((TwoCells.isCocontDense_pairs π).natTrans_ext
    ((M.toBimodCatB.leftAction_bilinear.2 m).comp k hF)
    (N.toBimodCatB.leftAction_bilinear.2 (G₀.obj m)) (γ := γ) (γ' := γ') fun p => ?_)
  let c := ((TwoCells.productAlg π).functor.obj p).1
  change δₗ F₀ c m ≫ c ⊴ₗ t.app m = t.app (c ⊙ₗ m) ≫ δₗ G₀ c m
  have hn : c ⊴ₗ t.app m ≫ (N.centering p (G₀.obj m)).hom =
      (N.centering p (F₀.obj m)).hom ≫ t.app m ⊵ᵣ (D.functor.obj p).1 := by
    have h' := N.centering_naturality (𝟙 p) (t.app m)
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Center.id_f,
      Center.id_f, MonoidalLeftAction.id_actionHom, MonoidalRightAction.actionHom_id] at h'
    exact h'
  rw [← cancel_mono (N.centering p (G₀.obj m)).hom, Category.assoc, hn,
    ← reassoc_of% (F.centering_comm p m), Category.assoc, ← G.centering_comm p m, h,
    t.naturality_assoc]

/-- Two centered functors out of a centered bimodule category over the product that is free of
rank one on the right are isomorphic as soon as their values at the generator are. -/
theorem nonempty_iso_of_obj_generator (x : M.carrier)
    [(MonoidalRightAction.actionLeft D.carrier x).IsEquivalence] (F G : M ⟶ N)
    (i : F.toHom.toBimoduleFunctor.toFunctor.obj x ≅
      G.toHom.toBimoduleFunctor.toFunctor.obj x) : Nonempty (F ≅ G) := by
  obtain ⟨t, ht⟩ := exists_natIso_of_obj_generator (K := D.carrier) x
    F.toHom.toBimoduleFunctor.toFunctor
    G.toHom.toBimoduleFunctor.toFunctor i
  let η : F ⟶ G := ⟨t.hom, isBimoduleTransformation_of_right F G t.hom ht⟩
  have : IsIso η := TwoCells.isIso_of_isIso_app η fun m => inferInstanceAs (IsIso (t.hom.app m))
  exact ⟨asIso η⟩

end BraidedDualizability.LevelOne
