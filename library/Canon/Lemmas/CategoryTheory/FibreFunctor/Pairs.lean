/-
Two identifications of a category with representations over one fibre functor.
-/
import Canon.Lemmas.CategoryTheory.FibreFunctor.InfinitesimalAutomorphism
import Canon.Lemmas.CategoryTheory.FibreFunctor.Representations

/-!
# Two identifications of a category with representations

Let `F` be a monoidal functor to finite-dimensional vector spaces, and let each of two commutative
bialgebras `B` and `B'` have a monoidal equivalence from its representations to the source of `F`,
together with a monoidal isomorphism to the forgetful functor.  Then `B` and `B'` are isomorphic, so
that an endomorphism of `F` that acts as a functional of `B'` acts as its pull-back to `B`.

## Main results

* `CategoryTheory.FibreFunctor.exists_functional_act_eq`, `CategoryTheory.FibreFunctor.act_iff`:
  endomorphisms of `F` are functionals on the coend, and how they act.
* `CategoryTheory.FibreFunctor.bijective_of_isEquivalence`: the map to the coend is bijective.
* `CategoryTheory.FibreFunctor.exists_bialgEquiv_act_iff`: the isomorphism.
-/

universe w v u t s

open CategoryTheory MonoidalCategory TensorProduct

namespace CategoryTheory.FibreFunctor

noncomputable section

section

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] (F : C ⥤ ModuleCat.{w} k)
  [∀ X, Module.Finite k (F.obj X)]

/-- An endomorphism of `F` is the action of a functional on the coend. -/
theorem exists_functional_act_eq (N : F ⟶ F) : ∃ l : CoendCoalgebra F →ₗ[k] k,
    ∀ (X : C) (v : F.obj X), FDComod.act l (comoduleObj F X) v = (N.app X).hom v := by
  let g : ∀ X, Module.Dual k (F.obj X) →ₗ[k] F.obj X →ₗ[k] k := fun X =>
    (LinearMap.id : Module.Dual k (F.obj X) →ₗ[k] _).compl₂ (N.app X).hom
  refine ⟨coendLift F g fun X Y f η v => congrArg η (LinearMap.congr_fun
    (congrArg ModuleCat.Hom.hom (N.naturality f)) v).symm, fun X v => ?_⟩
  refine Module.eval_apply_injective k (V := F.obj X) (LinearMap.ext fun ξ => ?_)
  exact (apply_act_comoduleObj F _ X ξ v).trans (coendLift_coendMk F g _ X ξ v)

variable {B : Type t} [CommRing B] [Bialgebra k B] {S : FDComod k B ⥤ C}
  (β : S ⋙ F ≅ FDComod.forgetModule) (f : B →ₗc[k] CoendCoalgebra F)
  (hf : ∀ (V : FDComod k B) (ψ : CoendCoalgebra F →ₗ[k] k) (x : F.obj (S.obj V)),
    overEquiv F β V (FDComod.act ψ (comoduleObj F (S.obj V)) x) =
      FDComod.act (ψ ∘ₗ f.toLinearMap) V (overEquiv F β V x))

include hf in
/-- The endomorphism given by a functional of the coend acts as its restriction. -/
theorem act_iff {N : F ⟶ F} {l : CoendCoalgebra F →ₗ[k] k} {ξ : B →ₗ[k] k}
    (hl : ∀ (X : C) (v : F.obj X), FDComod.act l (comoduleObj F X) v = (N.app X).hom v) :
    (∀ V, N.app (S.obj V) ≫ β.hom.app V = β.hom.app V ≫ ModuleCat.ofHom (FDComod.act ξ V)) ↔
      ∀ b, l (f b) = ξ b := by
  refine ⟨fun h b => LinearMap.congr_fun (comp_eq_of_act F β f hf l ξ fun V x => ?_) b,
    fun h V => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)⟩
  · exact (congrArg (overEquiv F β V) (hl _ x)).trans
      (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (h V)) x)
  · exact (congrArg (overEquiv F β V) (hl _ x).symm).trans ((hf V l x).trans
      (congrArg (fun q => FDComod.act q V (overEquiv F β V x)) (LinearMap.ext h)))

include hf in
/-- **The map to the coend is bijective** when the functor is an equivalence. -/
theorem bijective_of_isEquivalence [S.IsEquivalence] : Function.Bijective f := by
  constructor
  · refine (injective_iff_map_eq_zero f).2 fun b hb =>
      (Module.forall_dual_apply_eq_zero_iff k b).1 fun ψ => ?_
    let a : FDComod.forgetModule (k := k) (A := B) ⟶ FDComod.forgetModule :=
      { app := fun V => ModuleCat.ofHom (FDComod.act ψ V)
        naturality := fun V V' g => ModuleCat.hom_ext (FDComod.act_comm ψ g).symm }
    let θ : S ⋙ F ⟶ S ⋙ F := β.hom ≫ a ≫ β.inv
    obtain ⟨l, hl⟩ := exists_functional_act_eq F
      (((Functor.whiskeringLeft _ _ _).obj S).preimage θ)
    have hS := ((Functor.whiskeringLeft _ _ _).obj S).map_preimage θ
    have h := comp_eq_of_act F β f hf l ψ fun V x => by
      refine (congrArg (overEquiv F β V) ((hl (S.obj V) x).trans
        (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (NatTrans.congr_app hS V)) x))).trans ?_
      exact (overEquiv F β V).apply_symm_apply _
    rw [← h]
    exact (congrArg l hb).trans (map_zero l)
  · refine LinearMap.range_eq_top.1 (not_lt_top_iff.1 fun h => ?_)
    obtain ⟨l, hl, hlf⟩ := Submodule.exists_le_ker_of_lt_top _ h
    have h0 : l ∘ₗ f.toLinearMap = 0 := LinearMap.ext fun b => hlf ⟨b, rfl⟩
    refine hl (coend_functional_ext F fun X v => ?_)
    let e := S.objObjPreimageIso X
    have hv : (F.map e.hom).hom ((F.map e.inv).hom v) = v :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (F.mapIso e).inv_hom_id) v
    have h1 : FDComod.act l (comoduleObj F (S.obj (S.objPreimage X))) ((F.map e.inv).hom v) = 0 :=
      (overEquiv F β _).injective ((hf _ l _).trans
        ((congrArg (fun q => FDComod.act q _ _) h0).trans
          ((LinearMap.congr_fun (FDComod.act_zero _) _).trans (map_zero (overEquiv F β _)).symm)))
    refine (congrArg (FDComod.act l (comoduleObj F X)) hv).symm.trans ((LinearMap.congr_fun
      (FDComod.act_comm l ((toComodule F).map e.hom)) ((F.map e.inv).hom v)).symm.trans ?_)
    exact ((congrArg (F.map e.hom).hom h1).trans (map_zero _)).trans
      ((LinearMap.congr_fun (FDComod.act_zero (comoduleObj F X)) v).trans
        (LinearMap.zero_apply _)).symm

end

section

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] (F : C ⥤ ModuleCat.{w} k)
  {B : Type t} [CommRing B] [Bialgebra k B] {S : FDComod k B ⥤ C} [S.IsEquivalence]
  (β : S ⋙ F ≅ FDComod.forgetModule)

include β in
/-- A functor that lies under an equivalence from representations has finite-dimensional values. -/
theorem finite_obj (X : C) : Module.Finite k (F.obj X) :=
  have : Module.Finite k (FDComod.forgetModule.obj (S.objPreimage X)) :=
    (S.objPreimage X).isFinite
  Module.Finite.equiv ((β.app (S.objPreimage X)).toLinearEquiv.symm.trans
    (F.mapIso (S.objObjPreimageIso X)).toLinearEquiv)

variable [MonoidalCategory C] [F.Monoidal] {B' : Type s} [CommRing B'] [Bialgebra k B']
  {S' : FDComod k B' ⥤ C} [S'.IsEquivalence] (β' : S' ⋙ F ≅ FDComod.forgetModule) [S.Monoidal]
  [S'.Monoidal] [β.hom.IsMonoidal] [β'.hom.IsMonoidal]

/-- **Two identifications over one fibre functor** differ by an isomorphism of the bialgebras, for
which endomorphisms of the functor act as corresponding functionals. -/
theorem exists_bialgEquiv_act_iff : ∃ φ : B ≃ₐc[k] B', ∀ (N : F ⟶ F) (ξ : B →ₗ[k] k)
    (ξ' : B' →ₗ[k] k), (∀ b, ξ b = ξ' (φ b)) →
      ((∀ V, N.app (S.obj V) ≫ β.hom.app V = β.hom.app V ≫ ModuleCat.ofHom (FDComod.act ξ V)) ↔
        ∀ V, N.app (S'.obj V) ≫ β'.hom.app V =
          β'.hom.app V ≫ ModuleCat.ofHom (FDComod.act ξ' V)) := by
  have := finite_obj F β
  obtain ⟨f, hf⟩ := exists_bialgHom_act_eq F β
  obtain ⟨f', hf'⟩ := exists_bialgHom_act_eq F β'
  let u := BialgEquiv.ofBijective f (bijective_of_isEquivalence F β f.toCoalgHom hf)
  let u' := BialgEquiv.ofBijective f' (bijective_of_isEquivalence F β' f'.toCoalgHom hf')
  refine ⟨u.trans u'.symm, fun N ξ ξ' hξ => ?_⟩
  obtain ⟨l, hl⟩ := exists_functional_act_eq F N
  have key : ∀ b, f' ((u.trans u'.symm) b) = f b := fun b => u'.apply_symm_apply (f b)
  rw [act_iff F β f.toCoalgHom hf hl, act_iff F β' f'.toCoalgHom hf' hl]
  refine ⟨fun h b => ?_, fun h b => ?_⟩
  · obtain ⟨b, rfl⟩ := EquivLike.surjective (u.trans u'.symm) b
    exact (congrArg l (key b)).trans ((h b).trans (hξ b))
  · exact (congrArg l (key b)).symm.trans ((h _).trans (hξ b).symm)

end

end

end CategoryTheory.FibreFunctor
