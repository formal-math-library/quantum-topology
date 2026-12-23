import Canon.AlgebraicGeometry.FarguesFontaine.BunG.Lisse.CompactSupport
import Mathlib.Topology.Sheaves.Forget
import Mathlib.Topology.Sheaves.SheafOfFunctions

/-!
# The constant sheaf on a discrete space and its sections with compact support

On a discrete space `Z` the constant sheaf `k` is the sheaf of all functions with values in `k`. Its
sections with compact support are the functions with finite support, and their linear dual are all
functions.

## Main results

* `ComplementaryLemmas.BorelMoore.linearDualIso`: the linear dual of the sections with compact support.
* `ComplementaryLemmas.BorelMoore.nonempty_rightDerivedFunctorPlus_single_iso`: the value of a derived
  functor at an injective object.
* `ComplementaryLemmas.BorelMoore.nonempty_dualComplex_single_iso`: the dual of an object in degree `n`
  lies in degree `-n`.
-/

universe w u

open CategoryTheory Limits MonoidalCategory TopologicalSpace Opposite

namespace ComplementaryLemmas.BorelMoore

section

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] (G : C ⥤ D) [G.Additive] [EnoughInjectives C]

/-- At an injective object `A` in degree `n` the derived functor `RG` has the value `G(A)`, in
degree `n`. -/
theorem nonempty_rightDerivedFunctorPlus_single_iso (A : C) [hA : Injective A] (n : ℤ) :
    Nonempty (DerivedCategory.Plus.ι.obj
      (G.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C n).obj A)) ≅
        DerivedCategory.Q.obj ((HomologicalComplex.single D (.up ℤ) n).obj (G.obj A))) := by
  let L : CochainComplex.Plus (InjectiveObject C) :=
    ⟨(HomologicalComplex.single _ (.up ℤ) n).obj ⟨A, hA⟩, ⟨n, inferInstance⟩⟩
  let X := (HomotopyCategory.Plus.quotient C).obj
    ((InjectiveObject.ι C).mapCochainComplexPlus.obj L)
  let e := (HomologicalComplex.singleMapHomologicalComplex (InjectiveObject.ι C) (.up ℤ) n).app
    ⟨A, hA⟩
  let e' : (DerivedCategory.Plus.singleFunctor C n).obj A ≅ DerivedCategory.Plus.Qh.obj X :=
    DerivedCategory.Plus.ι.preimageIso
      ((DerivedCategory.singleFunctorIsoCompQ C n).app A ≪≫ DerivedCategory.Q.mapIso e.symm ≪≫
        (DerivedCategory.quotientCompQhIso C).symm.app _)
  exact ⟨DerivedCategory.Plus.ι.mapIso (G.rightDerivedFunctorPlus.mapIso e' ≪≫
    (asIso (G.rightDerivedFunctorPlusUnit.app X)).symm) ≪≫
      (DerivedCategory.quotientCompQhIso D).app _ ≪≫
        DerivedCategory.Q.mapIso ((G.mapHomologicalComplex _).mapIso e ≪≫
          (HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) n).app A)⟩

end

/-- The opposite of an object in degree `n` is the object of the opposite category in
degree `-n`. -/
theorem nonempty_opEquivalence_single_iso {C : Type*} [Category* C] [Abelian C] (A : C) {n m : ℤ}
    (h : n + m = 0) :
    Nonempty ((CochainComplex.opEquivalence C).functor.obj
      (op ((HomologicalComplex.single C (.up ℤ) n).obj A)) ≅
        (HomologicalComplex.single Cᵒᵖ (.up ℤ) m).obj (op A)) := by
  obtain rfl : n = -m := by omega
  have h (i : ℤ) (hi : i ≠ m) : IsZero (((CochainComplex.opEquivalence C).functor.obj
      (op ((HomologicalComplex.single C (.up ℤ) (-m)).obj A))).X i) :=
    (HomologicalComplex.isZero_single_obj_X (.up ℤ) (-m) A (-i) fun h => hi (neg_injective h)).op
  refine ⟨HomologicalComplex.Hom.isoOfComponents (fun i => if hi : i = m then ?_ else
    (h i hi).iso (HomologicalComplex.isZero_single_obj_X (.up ℤ) m (op A) i hi)) fun i j hij => ?_⟩
  · subst hi
    exact (HomologicalComplex.singleObjXSelf (.up ℤ) (-i) A).symm.op ≪≫
      (HomologicalComplex.singleObjXSelf (.up ℤ) i (op A)).symm
  · by_cases hi : i = m
    · have hj : j ≠ m := by
        rintro rfl
        simp [hi] at hij
      exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) m (op A) j hj).eq_of_tgt _ _
    · exact (h i hi).eq_of_src _ _

variable (Z : TopCat.{u}) (k : Type u) [Field k]

/-- The linear dual of a functor in degree `n` lies in degree `-n`. -/
theorem nonempty_dualComplex_single_iso {J : Type u} [Category.{u} J] (F : J ⥤ ModuleCat.{u} k)
    {n m : ℤ} (h : n + m = 0) :
    Nonempty (dualComplex ((HomologicalComplex.single _ (.up ℤ) n).obj F) ≅
      (HomologicalComplex.single _ (.up ℤ) m).obj ((linearDual k J).obj (op F))) :=
  ⟨((linearDual k J).mapHomologicalComplex _).mapIso (nonempty_opEquivalence_single_iso F h).some ≪≫
    (HomologicalComplex.singleMapHomologicalComplex (linearDual k J) (.up ℤ) m).app (op F)⟩

/-- The sheaf of all functions with values in `k`. On a discrete space it is the constant sheaf. -/
def functions : TopCat.Sheaf (ModuleCat.{u} k) Z :=
  ⟨{ obj U := ModuleCat.of k (U.unop → k)
     map i := ModuleCat.ofHom (LinearMap.funLeft k k fun x => ⟨x.1, i.unop.le x.2⟩) },
    (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget (ModuleCat.{u} k)) _).2
      (TopCat.Presheaf.toType_isSheaf Z k)⟩

variable {Z}

/-- The inclusion of `U` in the whole space. -/
abbrev toTop (U : Opens Z) : U → (⊤ : Opens Z) := fun x => ⟨x.1, trivial⟩

/-- The inclusion of `U` in the whole space is injective. -/
theorem toTop_injective (U : Opens Z) : Function.Injective (toTop U) := fun _ _ h =>
  Subtype.ext (congrArg (fun y : (⊤ : Opens Z) => y.1) h)

variable [DiscreteTopology Z]

/-- On a discrete space a function with finite support in `U` is a section with compact support. -/
theorem mapDomain_toTop_mem (U : Opens Z) (f : U →₀ k) :
    (⇑(f.mapDomain (toTop U)) : (⊤ : Opens Z) → k) ∈
      compactSupport ((sections Z k).obj (functions Z k)) U := by
  refine ⟨Subtype.val '' (f.support : Set U), fun _ ⟨x, _, h⟩ => h ▸ x.2,
    (f.support.finite_toSet.image _).isCompact, fun x hx => ⟨⟨{x}, isOpen_discrete _⟩, rfl, ?_⟩⟩
  refine funext fun y => ?_
  obtain ⟨y, rfl⟩ := y
  change f.mapDomain (toTop U) ⟨y, trivial⟩ = 0
  by_cases hy : y ∈ U
  · rw [show (⟨y, trivial⟩ : (⊤ : Opens Z)) = toTop U ⟨y, hy⟩ from rfl,
      Finsupp.mapDomain_apply (toTop_injective U)]
    by_contra h
    exact hx ⟨⟨y, hy⟩, Finsupp.mem_support_iff.2 h, rfl⟩
  · exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨z, hz⟩ =>
      hy ((show z.1 = y from congrArg (fun w : (⊤ : Opens Z) => w.1) hz) ▸ z.2)

/-- The functions with finite support, as sections with compact support. -/
noncomputable def finsuppMap (U : Opens Z) :
    (U →₀ k) →ₗ[k] compactSupport ((sections Z k).obj (functions Z k)) U :=
  LinearMap.codRestrict _ (M := U →₀ k)
    (Finsupp.lcoeFun ∘ₗ Finsupp.lmapDomain k k (toTop U)) (mapDomain_toTop_mem k U)

/-- On a discrete space the sections with compact support of the constant sheaf are the functions
with finite support. -/
theorem bijective_finsuppMap (U : Opens Z) : Function.Bijective (finsuppMap k U) := by
  refine ⟨fun f g h => Finsupp.mapDomain_injective (toTop_injective U)
    (DFunLike.coe_injective (congrArg Subtype.val h)), fun ⟨s, C, hCU, hC, hs⟩ => ?_⟩
  have h0 (x : (⊤ : Opens Z)) (hx : x.1 ∉ C) : (show (⊤ : Opens Z) → k from s) x = 0 := by
    obtain ⟨W, hxW, hW⟩ := hs x hx
    exact congrFun hW ⟨x.1, hxW⟩
  refine ⟨Finsupp.ofSupportFinite (fun x : U => (show (⊤ : Opens Z) → k from s) (toTop U x))
    ((hC.finite_of_discrete.preimage (Subtype.val_injective.injOn)).subset fun x hx => ?_),
    Subtype.ext (funext fun x => ?_)⟩
  · by_contra h
    exact hx (h0 (toTop U x) h)
  · change Finsupp.mapDomain (toTop U) _ x = (show (⊤ : Opens Z) → k from s) x
    by_cases hx : x.1 ∈ U
    · exact Finsupp.mapDomain_apply (toTop_injective U) _ (⟨x.1, hx⟩ : U)
    · rw [h0 x fun h => hx (hCU h)]
      exact Finsupp.mapDomain_of_notMem_range _ _ fun ⟨z, hz⟩ =>
        hx ((congrArg Subtype.val hz) ▸ z.2)

/-- On a discrete space the linear dual of the sections with compact support of the constant sheaf
are the sections of the constant sheaf. -/
noncomputable def linearDualIso :
    (linearDual k (Opens Z)).obj (op ((compactSections Z k).obj (functions Z k))) ≅
      (sections Z k).obj (functions Z k) :=
  NatIso.ofComponents (fun U =>
    (ModuleCat.homLinearEquiv.trans ((LinearEquiv.ofBijective (finsuppMap k U.unop)
      (bijective_finsuppMap k U.unop)).symm.congrLeft k k |>.trans
        (Finsupp.llift k k k U.unop).symm)).toModuleIso) fun {U V} i => by
    refine ModuleCat.hom_ext (LinearMap.ext fun ℓ => funext fun x => ?_)
    let ℓ' : ModuleCat.of k (compactSupport ((sections Z k).obj (functions Z k)) U.unop) ⟶
      𝟙_ (ModuleCat.{u} k) := ℓ
    refine congrArg (ModuleCat.Hom.hom ℓ') (Subtype.ext (congrArg DFunLike.coe
      (a₁ := Finsupp.mapDomain (toTop V.unop) (Finsupp.single x 1))
      (a₂ := Finsupp.mapDomain (toTop U.unop) (Finsupp.single ⟨x.1, i.unop.le x.2⟩ 1)) ?_))
    rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single]

end ComplementaryLemmas.BorelMoore
