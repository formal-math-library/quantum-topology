import Canon.CategoryTheory.Monoidal.Tannakian.Reconstruction
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.Data.Int.Order.Units
import Mathlib.FieldTheory.KrullTopology
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.Bialgebra.SymmetricAlgebra
import Mathlib.RepresentationTheory.Tannaka

universe w v u

open CategoryTheory MonoidalCategory Limits TensorProduct

namespace CategoryTheory

/-- `Vect_k` itself satisfies (**), through the identity functor. -/
theorem hasExactFaithfulFunctorToVect_moduleCat (k : Type w) [Field k] :
    HasExactFaithfulFunctorToVect.{w} k (ModuleCat.{w} k) :=
  ⟨𝟭 _, inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- Degenerate case: the zero category (modules over the zero ring, `k`-linear through
`k → 0`) satisfies (**), through restriction of scalars along `k → 0`, which is `k`-linear,
faithful and has adjoints on both sides. -/
theorem hasExactFaithfulFunctorToVect_moduleCat_punit (k : Type w) [Field k] :
    HasExactFaithfulFunctorToVect k (ModuleCat.{w} PUnit.{w + 1}) :=
  let f : k →+* PUnit.{w + 1} := (Algebra.ofId k PUnit.{w + 1}).toRingHom
  ⟨ModuleCat.restrictScalars f, inferInstanceAs
    ((ModuleCat.restrictScalars (Algebra.ofId k PUnit.{w + 1}).toRingHom).Linear k),
    inferInstance,
    have := (ModuleCat.extendRestrictScalarsAdj f).rightAdjoint_preservesLimits
    inferInstance,
    (ModuleCat.restrictCoextendScalarsAdj f).leftAdjoint_preservesColimits⟩

/-- A category satisfying (**) has exact filtered colimits (AB5): a faithful exact functor
reflects finite limits, and it carries filtered colimits in `C` to filtered colimits of vector
spaces, which are exact. Without faithfulness the zero functor would witness (**) for every
`k`-linear abelian category, including ones whose filtered colimits are not exact, such as
`(Vect_k)ᵒᵖ`. -/
theorem ab5_of_hasExactFaithfulFunctorToVect {k : Type w} [Field k] {C : Type u}
    [Category.{v} C] [Abelian C] [Linear k C] [HasFilteredColimits C]
    (h : HasExactFaithfulFunctorToVect k C) : AB5 C := by
  obtain ⟨F, -, hF, hlim, hcolim⟩ := h
  have (J : Type v) [SmallCategory J] [IsFiltered J] :
      HasExactColimitsOfShape J (ModuleCat.{v} k) :=
    HasExactColimitsOfShape.domain_of_functor J (forget₂ (ModuleCat.{v} k) AddCommGrpCat.{v})
  have : F.ReflectsIsomorphisms := inferInstance
  have : ReflectsFiniteLimits F := reflectsFiniteLimits_of_reflectsIsomorphisms F
  exact ⟨fun J _ _ => HasExactColimitsOfShape.domain_of_functor J F⟩

namespace FiberFunctorOver

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

/-- An element of the Tannaka group fixes the unit: `ε ≫ α_𝟙 = ε` (the automorphism is
monoidal, not merely natural). -/
theorem tannakaGroup_unit (ω : FiberFunctorOver k k C) (R : Type w) [CommRing R] [Algebra k R]
    (α : ω.TannakaGroup R) :
    Functor.LaxMonoidal.ε (ω.baseChange R).toFunctor ≫ α.hom.hom.app (𝟙_ C) =
      Functor.LaxMonoidal.ε (ω.baseChange R).toFunctor :=
  α.hom.isMonoidal.unit

/-- An element of the Tannaka group is compatible with tensor products:
`α_{X ⊗ Y} ∘ μ = μ ∘ (α_X ⊗ α_Y)`. -/
theorem tannakaGroup_tensor (ω : FiberFunctorOver k k C) (R : Type w) [CommRing R]
    [Algebra k R] (α : ω.TannakaGroup R) (X Y : C) :
    Functor.LaxMonoidal.μ (ω.baseChange R).toFunctor X Y ≫ α.hom.hom.app (X ⊗ Y) =
      (α.hom.hom.app X ⊗ₘ α.hom.hom.app Y) ≫
        Functor.LaxMonoidal.μ (ω.baseChange R).toFunctor X Y :=
  α.hom.isMonoidal.tensor X Y

/-- The identity fibre functor on finite-dimensional `k`-spaces. -/
noncomputable def idFiber (k : Type w) [Field k] : FiberFunctorOver k k (FGModuleCat.{w} k) :=
  FiberFunctorOver.mk (𝟭 _) (by intros; simp)

open ChangeOfRings in
/-- Test (degenerate case): the Tannaka group of `Vect_k` with the identity fibre functor is
trivial, over every `k`-algebra `R`. -/
theorem tannakaGroup_idFiber_subsingleton (R : Type w) [CommRing R] [Algebra k R] :
    Subsingleton ((idFiber k).TannakaGroup R) := by
  unfold FiberFunctorOver.TannakaGroup
  have key : ∀ a : Aut ((idFiber k).baseChange R), a.hom = 𝟙 _ := by
    intro a
    apply LaxMonoidalFunctor.hom_ext
    ext X : 2
    let τ := a.hom.hom
    have hu := NatTrans.IsMonoidal.unit (τ := τ)
    have hu1 : (τ.app (𝟙_ _)).hom ((1 : R) ⊗ₜ[k, algebraMap k R] (1 : k)) =
        (1 : R) ⊗ₜ[k, algebraMap k R] (1 : k) :=
      congrArg (fun f => f.hom (1 : R)) hu
    apply ModuleCat.ExtendScalars.hom_ext
    intro v
    let fv : 𝟙_ (FGModuleCat.{w} k) ⟶ X :=
      ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.toSpanSingleton k X v))
    have hm : (((idFiber k).baseChange R).map fv).hom
        ((1 : R) ⊗ₜ[k, algebraMap k R] (1 : k)) = (1 : R) ⊗ₜ[k, algebraMap k R] v :=
      congrArg (fun m => (1 : R) ⊗ₜ[k, algebraMap k R] m) (one_smul k v)
    have hn : (τ.app X).hom ((((idFiber k).baseChange R).map fv).hom
        ((1 : R) ⊗ₜ[k, algebraMap k R] (1 : k))) =
        (((idFiber k).baseChange R).map fv).hom
          ((τ.app (𝟙_ _)).hom ((1 : R) ⊗ₜ[k, algebraMap k R] (1 : k))) :=
      congrArg (fun f => f.hom ((1 : R) ⊗ₜ[k, algebraMap k R] (1 : k))) (τ.naturality fv)
    exact (congrArg (τ.app X).hom hm.symm).trans
      (hn.trans ((congrArg (((idFiber k).baseChange R).map fv).hom hu1).trans hm))
  exact ⟨fun a b => Iso.ext ((key a).trans (key b).symm)⟩

section FDRep

variable (k : Type u) [Field k] (G : Type u) [Group G]

/-- The forgetful fibre functor `FDRep k G ⥤ FGModuleCat k` of finite-dimensional
representations. -/
noncomputable def fdRepFiber : FiberFunctorOver k k (FDRep k G) where
  toFunctor := forget₂ (FDRep k G) (FGModuleCat k)
  braided := inferInstanceAs (Action.forget _ _).Braided
  map_smul _ _ := rfl
  preservesFiniteLimits := inferInstanceAs (PreservesFiniteLimits (Action.forget _ _))
  preservesFiniteColimits := inferInstanceAs (PreservesFiniteColimits (Action.forget _ _))

set_option backward.isDefEq.respectTransparency false in
/-- Post-composition of lax monoidal functors to `FGModuleCat k` with the base change
`FGModuleCat k ⥤ ModuleCat k`, `V ↦ k ⊗_k V`. -/
noncomputable def postcompBaseChange {C : Type*} [Category C] [MonoidalCategory C] :
    LaxMonoidalFunctor C (FGModuleCat.{u} k) ⥤ LaxMonoidalFunctor C (ModuleCat.{u} k) where
  obj F := LaxMonoidalFunctor.of
    (F.toFunctor ⋙ (ModuleCat.isFG.{u} k).ι ⋙ ModuleCat.extendScalars (algebraMap k k))
  map τ := LaxMonoidalFunctor.homMk (Functor.whiskerRight τ.hom
      ((ModuleCat.isFG.{u} k).ι ⋙ ModuleCat.extendScalars (algebraMap k k)))
  map_id F := by
    ext X : 3
    exact ((ModuleCat.isFG.{u} k).ι ⋙ ModuleCat.extendScalars (algebraMap k k)).map_id _
  map_comp τ τ' := by
    ext X : 3
    exact ((ModuleCat.isFG.{u} k).ι ⋙ ModuleCat.extendScalars (algebraMap k k)).map_comp _ _

set_option backward.isDefEq.respectTransparency false in
/-- Post-composition with `V ↦ k ⊗_k V` is surjective on monoidal automorphisms: the composite
`FGModuleCat k ⥤ ModuleCat k` is fully faithful and strong monoidal, so every monoidal
automorphism of `F ⋙ (k ⊗_k -)` is the image of a monoidal automorphism of `F`. -/
theorem postcompBaseChange_mapAut_surjective {C : Type*} [Category C] [MonoidalCategory C]
    (F : LaxMonoidalFunctor C (FGModuleCat.{u} k)) :
    Function.Surjective ((postcompBaseChange k).mapAut F) := by
  intro β
  let L : FGModuleCat.{u} k ⥤ ModuleCat.{u} k :=
    (ModuleCat.isFG.{u} k).ι ⋙ ModuleCat.extendScalars (algebraMap k k)
  have : (ModuleCat.extendScalars (algebraMap k k)).Full :=
    Functor.Full.of_iso (ModuleCat.extendScalarsId k).symm
  have : (ModuleCat.extendScalars (algebraMap k k)).Faithful :=
    Functor.Faithful.of_iso (ModuleCat.extendScalarsId k).symm
  let hL : L.FullyFaithful := Functor.FullyFaithful.ofFullyFaithful L
  let b : ∀ X, L.obj (F.obj X) ≅ L.obj (F.obj X) := fun X =>
    { hom := β.hom.hom.app X
      inv := β.inv.hom.app X
      hom_inv_id := congrArg (fun γ => NatTrans.app (LaxMonoidalFunctor.Hom.hom γ) X)
        β.hom_inv_id
      inv_hom_id := congrArg (fun γ => NatTrans.app (LaxMonoidalFunctor.Hom.hom γ) X)
        β.inv_hom_id }
  have he : ∀ X, L.map (hL.preimageIso (b X)).hom = β.hom.hom.app X := fun X =>
    hL.map_preimage (β.hom.hom.app X)
  refine ⟨LaxMonoidalFunctor.isoOfComponents (fun X => hL.preimageIso (b X)) (fun f => ?_) ?_
    (fun X Y => ?_), ?_⟩
  · apply L.map_injective
    rw [L.map_comp, L.map_comp, he, he]
    exact β.hom.hom.naturality f
  · apply L.map_injective
    rw [L.map_comp, he, ← cancel_epi (Functor.LaxMonoidal.ε L), ← Category.assoc,
      ← Functor.LaxMonoidal.comp_ε]
    exact β.hom.isMonoidal.unit
  · apply L.map_injective
    rw [← cancel_epi (Functor.LaxMonoidal.μ L _ _), L.map_comp, L.map_comp, he,
      ← Category.assoc, ← Functor.LaxMonoidal.comp_μ]
    refine (β.hom.isMonoidal.tensor X Y).trans ?_
    rw [← he, ← he, ← Functor.LaxMonoidal.μ_natural_assoc]
    rfl
  apply Iso.ext
  apply LaxMonoidalFunctor.hom_ext
  ext X : 2
  exact he X

/-- Test (Remark 2.5.7, the finite-group case): for a finite group `G`, the pro-algebraic
completion of `G` is `G`, so the Tannaka group of `(FDRep k G, forget)` at `R = k` is `G`
(Mathlib's `TannakaDuality.FiniteGroup.equiv`, transported along `k ⊗_k -`). -/
theorem nonempty_mulEquiv_tannakaGroup_fdRepFiber [Finite G] :
    Nonempty (G ≃* (fdRepFiber k G).TannakaGroup k) :=
  ⟨(TannakaDuality.FiniteGroup.equiv k G).trans (MulEquiv.ofBijective
    ((postcompBaseChange k).mapAut (TannakaDuality.FiniteGroup.forget k G))
    ⟨fun α β h => by
      apply Iso.ext
      apply LaxMonoidalFunctor.hom_ext
      ext X : 2
      have hX := congrArg (fun γ => γ.hom.hom.app X) h
      have : (ModuleCat.extendScalars (algebraMap k k)).Faithful :=
        Functor.Faithful.of_iso (ModuleCat.extendScalarsId k).symm
      exact ((ModuleCat.isFG.{u} k).ι ⋙ ModuleCat.extendScalars (algebraMap k k)).map_injective
        hX,
      postcompBaseChange_mapAut_surjective k _⟩)⟩

end FDRep

end FiberFunctorOver

end CategoryTheory

namespace LanglandsDual

variable {E : Type u} [CommRing E]

/-- `R^ι` with its projections is a product in `CommAlgCat E`. -/
def isLimitPowFan (ι : Type u) (R : Type u) [CommRing R] [Algebra E R] :
    IsLimit (Fan.mk (CommAlgCat.of E (ι → R))
      fun i => CommAlgCat.ofHom (Pi.evalAlgHom E (fun _ => R) i)) :=
  Fan.IsLimit.mk _ (fun s => CommAlgCat.ofHom (AlgHom.pi fun i => (s.proj i).hom))
    (fun _ _ => rfl)
    (fun _ _ hm => CommAlgCat.hom_ext (AlgHom.ext fun x => funext fun i =>
      congrArg (fun g => CommAlgCat.Hom.hom g x) (hm i)))

/-- `R × S` with its projections is a binary product in `CommAlgCat E`. -/
def isLimitProdFan (R S : Type u) [CommRing R] [Algebra E R] [CommRing S] [Algebra E S] :
    IsLimit (BinaryFan.mk (CommAlgCat.ofHom (AlgHom.fst E R S))
      (CommAlgCat.ofHom (AlgHom.snd E R S))) :=
  BinaryFan.IsLimit.mk _ (fun f g => CommAlgCat.ofHom (f.hom.prod g.hom)) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ _ h₁ h₂ => CommAlgCat.hom_ext (AlgHom.ext fun x =>
      Prod.ext (congrArg (fun g => CommAlgCat.Hom.hom g x) h₁)
        (congrArg (fun g => CommAlgCat.Hom.hom g x) h₂)))

variable {N : CommAlgCat.{u} E ⥤ GrpCat.{u}}

/-- A group functor preserving finite products in Mathlib's sense (`PreservesFiniteProducts`)
satisfies `IsProductPreserving`: `N(R^ι) → N(R)^ι` and `N(R × S) → N(R) × N(S)` are bijective. -/
theorem isProductPreserving_of_preservesFiniteProducts [PreservesFiniteProducts N] :
    IsProductPreserving N where
  bijective_pi ι _ R _ _ := by
    have hc := isLimitOfPreserves (forget GrpCat.{u}) (isLimitOfPreserves N (isLimitPowFan ι R))
    have h := (Types.isLimit_iff _).1 ⟨hc⟩
    have hs : ∀ f : ι → N.obj (.of E R), (fun j : Discrete ι => f j.as) ∈
        (((Discrete.functor fun _ : ι => CommAlgCat.of E R) ⋙ N) ⋙ forget GrpCat).sections := by
      intro f j j' g
      obtain rfl := Discrete.ext (Discrete.eq_of_hom g)
      rw [Subsingleton.elim g (𝟙 _), CategoryTheory.Functor.map_id]
      rfl
    refine ⟨fun x y hxy => ?_, fun f => ?_⟩
    · obtain ⟨z, -, hz⟩ := h _ (hs fun i => (N.map (CommAlgCat.ofHom
        (Pi.evalAlgHom E (fun _ => R) i))).hom x)
      exact (hz x fun j => rfl).trans (hz y fun j => (congrFun hxy j.as).symm).symm
    · obtain ⟨z, hz, -⟩ := h _ (hs f)
      exact ⟨z, funext fun i => hz ⟨i⟩⟩
  bijective_prod R S _ _ _ _ := by
    have hc := isLimitOfPreserves (forget GrpCat.{u}) (isLimitOfPreserves N (isLimitProdFan R S))
    have h := (Types.isLimit_iff _).1 ⟨hc⟩
    let sec : N.obj (.of E R) → N.obj (.of E S) → ∀ j : Discrete WalkingPair,
        ((pair (CommAlgCat.of E R) (CommAlgCat.of E S) ⋙ N) ⋙ forget GrpCat).obj j :=
      fun a b j => match j with
        | ⟨.left⟩ => a
        | ⟨.right⟩ => b
    have hs : ∀ a b, sec a b ∈
        ((pair (CommAlgCat.of E R) (CommAlgCat.of E S) ⋙ N) ⋙ forget GrpCat).sections := by
      intro a b j j' g
      obtain rfl := Discrete.ext (Discrete.eq_of_hom g)
      rw [Subsingleton.elim g (𝟙 _), CategoryTheory.Functor.map_id]
      rfl
    refine ⟨fun x y hxy => ?_, fun ab => ?_⟩
    · obtain ⟨z, -, hz⟩ := h _ (hs ((N.map (CommAlgCat.ofHom (AlgHom.fst E R S))).hom x)
        ((N.map (CommAlgCat.ofHom (AlgHom.snd E R S))).hom x))
      refine (hz x (by rintro ⟨⟨⟩⟩ <;> rfl)).trans (hz y ?_).symm
      rintro ⟨⟨⟩⟩
      exacts [(congrArg Prod.fst hxy).symm, (congrArg Prod.snd hxy).symm]
    · obtain ⟨z, hz, -⟩ := h _ (hs ab.1 ab.2)
      exact ⟨z, Prod.ext (hz ⟨.left⟩) (hz ⟨.right⟩)⟩

/-- `IsProductPreserving N` implies Mathlib's `PreservesFiniteProducts N`: binary products
`R × S` and the terminal algebra `E^∅ = 0` are preserved, and these generate finite products. -/
theorem preservesFiniteProducts_of_isProductPreserving (hN : IsProductPreserving N) :
    PreservesFiniteProducts N := by
  have : PreservesLimitsOfShape (Discrete WalkingPair) N := ⟨fun {K} => by
    have : PreservesLimit (pair (K.obj ⟨.left⟩) (K.obj ⟨.right⟩)) N := by
      refine preservesLimit_of_preserves_limit_cone
        (isLimitProdFan (K.obj ⟨.left⟩) (K.obj ⟨.right⟩)) ?_
      refine isLimitOfReflects (forget GrpCat.{u}) ((Types.isLimit_iff _).2 ?_).some
      intro s hs
      obtain ⟨x, hx⟩ := (hN.bijective_prod _ _).2 (s ⟨.left⟩, s ⟨.right⟩)
      refine ⟨x, ?_, fun y hy => (hN.bijective_prod _ _).1 ?_⟩
      · rintro ⟨⟨⟩⟩
        exacts [congrArg Prod.fst hx, congrArg Prod.snd hx]
      · exact (Prod.ext (hy ⟨.left⟩) (hy ⟨.right⟩)).trans hx.symm
    exact preservesLimit_of_iso_diagram N (diagramIsoPair K).symm⟩
  have : PreservesLimit (Functor.empty.{0} (CommAlgCat.{u} E)) N := by
    let T := CommAlgCat.of E (PEmpty.{u + 1} → E)
    have hT : IsTerminal T := IsTerminal.ofUniqueHom
      (fun _ => CommAlgCat.ofHom (AlgHom.pi fun i => i.elim))
      (fun _ _ => CommAlgCat.hom_ext (AlgHom.ext fun _ => funext fun i => i.elim))
    refine preservesLimit_of_preserves_limit_cone hT ((isLimitMapConeEmptyConeEquiv N T).symm ?_)
    have : Subsingleton (N.obj T) := (hN.bijective_pi PEmpty E).1.subsingleton
    exact IsTerminal.ofUniqueHom (fun _ => 1) (fun _ _ => GrpCat.ext fun _ => Subsingleton.elim _ _)
  have := preservesLimitsOfShape_pempty_of_preservesTerminal N
  exact PreservesFiniteProducts.of_preserves_binary_and_terminal N

/-- Agreement: `IsProductPreserving N` (the concrete hypothesis of `lGroup`) is Mathlib's
`Limits.PreservesFiniteProducts N` (`CommAlgCat E` has all limits). -/
theorem isProductPreserving_iff_preservesFiniteProducts :
    IsProductPreserving N ↔ PreservesFiniteProducts N :=
  ⟨preservesFiniteProducts_of_isProductPreserving, fun _ =>
    isProductPreserving_of_preservesFiniteProducts⟩

section

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
  [T2Space Γ] [TotallyDisconnectedSpace Γ] (a : AlgebraicAction Γ N) (hN : IsProductPreserving N)

omit [CompactSpace Γ] [T2Space Γ] [TotallyDisconnectedSpace Γ] in
/-- A constant point `γ` of the pro-constant group acts on `Ĝ^T(R)` by `act_alg(γ)`. -/
theorem AlgebraicAction.proConstSMul_const {R : Type u} [CommRing R] [Algebra E R] (γ : Γ)
    (n : N.obj (.of E R)) :
    a.proConstSMul hN R (ContinuousMap.const _ γ) n =
      ((a.toMonoidHom γ).hom.app (.of E R)).hom n := by
  show hN.piecewise (ProConstant.fiberSum E (a.reduce _)) _ = _
  rw [ProConstant.fiberSum_eq_evalAlgHom E (q₀ := (γ : a.FiniteQuotient)) (fun _ => rfl),
    hN.piecewise_evalAlgHom]
  rfl

/-- In `ᴸG^T(R) = Ĝ^T(R) ⋊ Γ(R)`, conjugation by a constant `γ ∈ Γ` acts on `Ĝ^T(R)` by
`act_alg(γ)`. -/
theorem lGroup_conj (R : CommAlgCat.{u} E) (γ : Γ) (n : N.obj R) :
    (SemidirectProduct.inr (ContinuousMap.const _ γ) * SemidirectProduct.inl n *
        SemidirectProduct.inr (ContinuousMap.const _ γ)⁻¹ : (a.lGroup hN).obj R) =
      SemidirectProduct.inl ((a.toMonoidHom γ).hom.app R n) :=
  (SemidirectProduct.inl_aut _ n).symm.trans
    (congrArg SemidirectProduct.inl (a.proConstSMul_const hN γ n))

/-- `ᴸG^T` takes products of algebras to products of groups:
`ᴸG^T(R₁ × R₂) ≃* ᴸG^T(R₁) × ᴸG^T(R₂)` (it is the functor of points of a group scheme; a constant
`Γ` factor fails this, `Spec(R₁ × R₂)` having two components). -/
theorem nonempty_lGroup_prod (R₁ R₂ : Type u) [CommRing R₁] [Algebra E R₁] [CommRing R₂]
    [Algebra E R₂] :
    Nonempty ((a.lGroup hN).obj (.of E (R₁ × R₂)) ≃*
      (a.lGroup hN).obj (.of E R₁) × (a.lGroup hN).obj (.of E R₂)) := by
  let φ := MonoidHom.prod ((a.lGroup hN).map (CommAlgCat.ofHom (AlgHom.fst E R₁ R₂))).hom
    ((a.lGroup hN).map (CommAlgCat.ofHom (AlgHom.snd E R₁ R₂))).hom
  have hinl : ∀ q : PrimeSpectrum R₁, PrimeSpectrum.comap (AlgHom.fst E R₁ R₂ : R₁ × R₂ →+* R₁) q
      = (PrimeSpectrum.primeSpectrumProd R₁ R₂).symm (Sum.inl q) := fun q =>
    (PrimeSpectrum.primeSpectrumProd_symm_inl q).symm
  have hinr : ∀ q : PrimeSpectrum R₂, PrimeSpectrum.comap (AlgHom.snd E R₁ R₂ : R₁ × R₂ →+* R₂) q
      = (PrimeSpectrum.primeSpectrumProd R₁ R₂).symm (Sum.inr q) := fun q =>
    (PrimeSpectrum.primeSpectrumProd_symm_inr q).symm
  refine ⟨MulEquiv.ofBijective φ ⟨fun x y hxy => ?_, ?_⟩⟩
  · have h1 := congrArg Prod.fst hxy
    have h2 := congrArg Prod.snd hxy
    refine SemidirectProduct.ext ?_ ?_
    · exact (hN.bijective_prod R₁ R₂).1
        (Prod.ext (congrArg SemidirectProduct.left h1) (congrArg SemidirectProduct.left h2))
    · ext p
      obtain ⟨q, rfl⟩ := (PrimeSpectrum.primeSpectrumProd R₁ R₂).symm.surjective p
      rcases q with q | q
      · rw [← hinl]
        exact congrArg (fun c : C(PrimeSpectrum R₁, Γ) => c q) (congrArg SemidirectProduct.right h1)
      · rw [← hinr]
        exact congrArg (fun c : C(PrimeSpectrum R₂, Γ) => c q) (congrArg SemidirectProduct.right h2)
  · rintro ⟨x₁, x₂⟩
    obtain ⟨n, hn⟩ := (hN.bijective_prod R₁ R₂).2 (x₁.left, x₂.left)
    let c : C(PrimeSpectrum (R₁ × R₂), Γ) :=
      ⟨fun p => Sum.elim x₁.right x₂.right (PrimeSpectrum.primeSpectrumProd R₁ R₂ p),
        (continuous_sumElim.2 ⟨x₁.right.continuous, x₂.right.continuous⟩).comp
          PrimeSpectrum.primeSpectrumProdHomeo.continuous⟩
    refine ⟨⟨n, c⟩, Prod.ext (SemidirectProduct.ext ?_ ?_) (SemidirectProduct.ext ?_ ?_)⟩
    · exact congrArg Prod.fst hn
    · ext q
      show c (PrimeSpectrum.comap (AlgHom.fst E R₁ R₂ : R₁ × R₂ →+* R₁) q) = x₁.right q
      rw [hinl]
      simp [c]
    · exact congrArg Prod.snd hn
    · ext q
      show c (PrimeSpectrum.comap (AlgHom.snd E R₁ R₂ : R₁ × R₂ →+* R₂) q) = x₂.right q
      rw [hinr]
      simp [c]

end

/-- The trivial action of the trivial group. -/
def trivialAction (N : CommAlgCat.{u} E ⥤ GrpCat.{u}) :
    AlgebraicAction (PUnit.{u + 1}) N where
  toMonoidHom := 1
  finiteIndex_ker := by rw [MonoidHom.ker_one]; infer_instance
  isOpen_ker := by rw [MonoidHom.ker_one, Subgroup.coe_top]; exact isOpen_univ

/-- Degenerate case: for the trivial Galois group, `ᴸG^T = Ĝ^T` (every point of `ᴸG^T` comes
from `Ĝ^T`). -/
theorem lGroup_trivial_surjective (hN : IsProductPreserving N) (R : CommAlgCat.{u} E) :
    Function.Surjective
      (fun n : N.obj R => (SemidirectProduct.inl n : ((trivialAction N).lGroup hN).obj R)) := by
  intro x
  refine ⟨SemidirectProduct.left x, ?_⟩
  exact SemidirectProduct.ext rfl (ContinuousMap.ext fun _ => Subsingleton.elim _ _)

/-- The multiplicative group `𝔾ₘ` over `K`, as its functor of points `R ↦ Rˣ`. -/
def gmFunctor (K : Type u) [CommRing K] : CommAlgCat.{u} K ⥤ GrpCat.{u} where
  obj R := GrpCat.of Rˣ
  map f := GrpCat.ofHom (Units.map (f.hom : _ →* _))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `𝔾ₘ` preserves finite products: `(R^ι)ˣ ≃ (Rˣ)^ι` and `(R × S)ˣ ≃ Rˣ × Sˣ`. -/
theorem isProductPreserving_gmFunctor (K : Type u) [CommRing K] :
    IsProductPreserving (gmFunctor K) where
  bijective_pi ι _ R _ _ := (MulEquiv.piUnits (M := fun _ : ι => R)).bijective
  bijective_prod R S _ _ _ _ := (MulEquiv.prodUnits (M := R) (N := S)).bijective

/-- Inhabitant: `𝔾ₘ` over `ℂ` (the dual torus `Ĝ^T` of `U(1)`) preserves finite products. -/
theorem isProductPreserving_gmFunctor_complex : IsProductPreserving (gmFunctor ℂ) :=
  isProductPreserving_gmFunctor ℂ

/-- The power map `x ↦ x ^ n` on `Rˣ` for `n ∈ ℤˣ = {±1}`, an automorphism (it is its own
inverse). -/
def unitsPow (M : Type*) [CommMonoid M] (n : ℤˣ) : Mˣ ≃* Mˣ where
  toFun x := x ^ (n : ℤ)
  invFun x := x ^ (n : ℤ)
  left_inv x := by
    simp only [← zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one]
  right_inv x := by
    simp only [← zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one]
  map_mul' x y := mul_zpow x y _

/-- The natural automorphism `x ↦ x ^ n` of `𝔾ₘ`, for `n ∈ ℤˣ`. -/
def gmPow (K : Type u) [CommRing K] (n : ℤˣ) : Aut (gmFunctor K) :=
  NatIso.ofComponents (fun R => (unitsPow R n).toGrpIso) fun {X Y} f => by
    ext (x : (X : Type u)ˣ)
    exact (map_zpow (Units.map (f.hom : (X : Type u) →+* Y).toMonoidHom) x (n : ℤ)).symm

/-- `n ↦ (x ↦ x ^ n)`, the action of `ℤˣ` on `𝔾ₘ` (`-1` acting by inversion). -/
def gmPowHom (K : Type u) [CommRing K] : ℤˣ →* Aut (gmFunctor K) where
  toFun := gmPow K
  map_one' := by
    ext R x
    exact zpow_one x
  map_mul' m n := by
    ext R x
    show x ^ ((m * n : ℤˣ) : ℤ) = (x ^ (n : ℤ)) ^ (m : ℤ)
    rw [Units.val_mul, mul_comm, zpow_mul]

/-- Complex conjugation is not the identity of `ℂ` over `ℝ`. -/
theorem conjAe_ne_one : (Complex.conjAe : ℂ ≃ₐ[ℝ] ℂ) ≠ 1 := fun h => by
  have := congrArg (fun e : ℂ ≃ₐ[ℝ] ℂ => e Complex.I) h
  simp [Complex.ext_iff] at this
  norm_num at this

/-- Every element of `Gal(ℂ/ℝ)` is the identity or complex conjugation. -/
theorem eq_one_or_eq_conjAe (σ : ℂ ≃ₐ[ℝ] ℂ) : σ = 1 ∨ σ = Complex.conjAe := by
  rcases Complex.real_algHom_eq_id_or_conj σ.toAlgHom with h | h
  · exact Or.inl (AlgEquiv.ext fun z => AlgHom.congr_fun h z)
  · exact Or.inr (AlgEquiv.ext fun z => AlgHom.congr_fun h z)

open Classical in
/-- The sign of `σ ∈ Gal(ℂ/ℝ)`: `1` for the identity, `-1` for complex conjugation. -/
noncomputable def galSign : (ℂ ≃ₐ[ℝ] ℂ) →* ℤˣ where
  toFun σ := if σ = 1 then 1 else -1
  map_one' := if_pos rfl
  map_mul' σ τ := by
    have hcc : Complex.conjAe * Complex.conjAe = (1 : ℂ ≃ₐ[ℝ] ℂ) :=
      AlgEquiv.ext fun z => by simp [AlgEquiv.mul_apply]
    rcases eq_one_or_eq_conjAe σ with rfl | rfl <;> rcases eq_one_or_eq_conjAe τ with rfl | rfl <;>
      simp [conjAe_ne_one, hcc]

/-- The algebraic action of `Γ = Gal(ℂ/ℝ)` (Krull topology, here discrete) on `Ĝ^T = 𝔾ₘ` over
`ℂ` by inversion through complex conjugation: the action `act_alg` of the non-split torus `U(1)`
over `ℝ`, whose `ᴸG^T = 𝔾ₘ ⋊ Gal(ℂ/ℝ)` is the L-group of `U(1)`. -/
noncomputable def galAction : AlgebraicAction (ℂ ≃ₐ[ℝ] ℂ) (gmFunctor ℂ) where
  toMonoidHom := (gmPowHom ℂ).comp galSign
  finiteIndex_ker := Subgroup.finiteIndex_of_finite
  isOpen_ker := isOpen_discrete _

/-- The action `galAction` is nontrivial: complex conjugation acts on `𝔾ₘ(ℂ) = ℂˣ` by
`x ↦ x⁻¹`, which moves `2`. -/
theorem galAction_conjAe_ne_one : galAction.toMonoidHom Complex.conjAe ≠ 1 := fun h => by
  have := congrArg (fun a : Aut (gmFunctor ℂ) =>
    Units.val (α := ℂ) ((a.hom.app (CommAlgCat.of ℂ ℂ)).hom (Units.mk0 (2 : ℂ) two_ne_zero))) h
  simp [galAction, gmPowHom, gmPow, galSign, conjAe_ne_one, unitsPow] at this
  change ((Units.mk0 (2 : ℂ) two_ne_zero)⁻¹ : ℂˣ).val = (Units.mk0 (2 : ℂ) two_ne_zero).val at this
  norm_num at this

end LanglandsDual

namespace HopfAlgebra

variable {H : Type*} [CommRing H] [HopfAlgebra ℂ H]

/-- The decomposition of `ℂ` concentrated in one Hodge type `(p, q)` is internal. -/
theorem isInternal_single (p q : ℤ) :
    DirectSum.IsInternal (fun i : {pq : ℤ × ℤ // pq.1 + pq.2 = p + q} =>
      if i.1 = (p, q) then (⊤ : Submodule ℂ ℂ) else ⊥) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top, iSupIndep_def]
  refine ⟨fun i => ?_, eq_top_iff.2 (le_iSup_of_le ⟨(p, q), rfl⟩ (by simp))⟩
  by_cases h : i.1 = (p, q)
  · have hb : (⨆ (j) (_ : j ≠ i), if j.1 = (p, q) then (⊤ : Submodule ℂ ℂ) else ⊥) = ⊥ :=
      iSup₂_eq_bot.2 fun j hj => if_neg fun hj' => hj (Subtype.ext (hj'.trans h.symm))
    rw [hb]
    exact disjoint_bot_right
  · rw [if_neg h]
    exact disjoint_bot_left

/-- The trivial representation `ℂ`, of Hodge type `(0, 1)`, is a Hodge representation of weight
`1` on which `t ∈ U(1)` acts by `t` (for any `U(1)`-action on `𝔊`). -/
theorem exists_hodgeRepresentation_zero_one (act : Circle → H ≃ₐc[ℂ] H) :
    ∃ ρ : HodgeRepresentation act (0 + 1) ℂ,
      ρ.hodge ⟨(0, 1), rfl⟩ = ⊤ ∧ ∀ t : Circle, ρ.circleAction t 1 = t := by
  refine ⟨{
    coaction := (TensorProduct.mk ℂ ℂ H).flip 1
    coassoc := by ext; simp [Algebra.TensorProduct.one_def]
    counit := by ext; simp
    hodge := fun i => if i.1 = (0, 1) then ⊤ else ⊥
    isInternal := isInternal_single 0 1
    circleAction := fun t => (t : ℂ) • LinearMap.id
    circleAction_apply := fun t i v hv => by
      by_cases h : i.1 = (0, 1)
      · simp [show i.1.2 = 1 from congrArg Prod.snd h]
      · rw [if_neg h] at hv
        rw [(Submodule.mem_bot ℂ).1 hv]
        simp
    compat := fun t => by
      ext
      have h1 : (act t : H → H) 1 = 1 := map_one (act t)
      simp [TensorProduct.smul_tmul']
      exact congrArg ((t : ℂ) ⊗ₜ[ℂ] ·) h1 }, by simp, fun t => by simp⟩

/-- On a Hodge representation of weight `1` concentrated in type `(1, 0)`, `U(1)` acts trivially
(`t` acts by `t^q = t^0`). -/
theorem circleAction_eq_one_of_hodge_one_zero (act : Circle → H ≃ₐc[ℂ] H)
    (ρ : HodgeRepresentation act 1 ℂ) (h : ρ.hodge ⟨(1, 0), rfl⟩ = ⊤) (t : Circle) :
    ρ.circleAction t 1 = 1 := by
  rw [ρ.circleAction_apply t ⟨(1, 0), rfl⟩ 1 (h ▸ Submodule.mem_top)]
  simp

noncomputable section

/-- The coordinate ring `ℂ[X] = Sym(ℂ)` of the additive group `𝔾ₐ`. -/
abbrev GaCoord := SymmetricAlgebra ℂ ℂ

/-- The coordinate `X` of `𝔾ₐ` (primitive: `Δ X = X ⊗ 1 + 1 ⊗ X`). -/
noncomputable abbrev gaX : GaCoord := SymmetricAlgebra.ι ℂ ℂ 1

/-- The antipode `X ↦ -X` of `𝔾ₐ`, i.e. inversion `x ↦ -x`. -/
noncomputable def gaAntipode : GaCoord →ₐ[ℂ] GaCoord :=
  SymmetricAlgebra.lift (-SymmetricAlgebra.ι ℂ ℂ)

/-- `ℂ[X]` is the Hopf algebra of `𝔾ₐ` (Mathlib's bialgebra on `Sym(ℂ)` with antipode
`X ↦ -X`). -/
noncomputable instance : HopfAlgebra ℂ GaCoord :=
  HopfAlgebra.ofAlgHom gaAntipode
    (SymmetricAlgebra.algHom_ext <| LinearMap.ext fun x => by
      simp [gaAntipode, SymmetricAlgebra.algebraMapInv_ι])
    (SymmetricAlgebra.algHom_ext <| LinearMap.ext fun x => by
      simp [gaAntipode, SymmetricAlgebra.algebraMapInv_ι])

/-- `t ∈ U(1)` acting on `𝔾ₐ` by `x ↦ t x`: the comorphism `X ↦ t X`. -/
noncomputable def gaScale (t : Circle) : GaCoord →ₐ[ℂ] GaCoord :=
  SymmetricAlgebra.lift ((t : ℂ) • SymmetricAlgebra.ι ℂ ℂ)

theorem gaScale_mul (s t : Circle) : (gaScale s).comp (gaScale t) = gaScale (s * t) :=
  SymmetricAlgebra.algHom_ext <| LinearMap.ext fun x => by
    simp [gaScale, smul_smul, mul_comm]

theorem gaScale_one : gaScale 1 = AlgHom.id ℂ GaCoord :=
  SymmetricAlgebra.algHom_ext <| LinearMap.ext fun x => by simp [gaScale]

/-- The `U(1)`-action on `𝔾ₐ = Spec ℂ[X]` by scaling, `X ↦ t X`, as Hopf algebra
automorphisms. -/
noncomputable def gaAct (t : Circle) : GaCoord ≃ₐc[ℂ] GaCoord :=
  BialgEquiv.ofAlgEquiv
    (AlgEquiv.ofAlgHom (gaScale t) (gaScale t⁻¹)
      (by rw [gaScale_mul, mul_inv_cancel, gaScale_one])
      (by rw [gaScale_mul, inv_mul_cancel, gaScale_one]))
    (SymmetricAlgebra.algHom_ext <| LinearMap.ext fun x => by
      simp [gaScale, SymmetricAlgebra.algebraMapInv_ι])
    (SymmetricAlgebra.algHom_ext <| LinearMap.ext fun x => by
      simp [gaScale, TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add])

theorem gaAct_apply (t : Circle) (x : GaCoord) :
    CoalgEquivClass.toCoalgEquiv (gaAct t) x = gaScale t x :=
  rfl

/-- `gaAct` is an action of `U(1)`: `(s t) · x = s · (t · x)`. -/
theorem gaAct_mul_apply (s t : Circle) (x : GaCoord) :
    gaAct (s * t) x = gaAct s (gaAct t x) :=
  congr($((gaScale_mul s t).symm) x)

/-- The `U(1)`-action on `𝔾ₐ` is nontrivial: `t · X = t X`. -/
theorem gaAct_apply_X (t : Circle) : gaAct t gaX = (t : ℂ) • gaX := by
  simp [gaAct, gaScale]

/-- The representation `x ↦ [[1, x], [0, 1]]` of `𝔾ₐ` on `ℂ²`, as the coaction
`v ↦ v ⊗ 1 + N v ⊗ X` with `N (a, b) = (b, 0)`. -/
noncomputable def gaCoaction : ℂ × ℂ →ₗ[ℂ] (ℂ × ℂ) ⊗[ℂ] GaCoord :=
  (TensorProduct.mk ℂ (ℂ × ℂ) GaCoord).flip 1 +
    (TensorProduct.mk ℂ (ℂ × ℂ) GaCoord).flip gaX ∘ₗ LinearMap.inl ℂ ℂ ℂ ∘ₗ LinearMap.snd ℂ ℂ ℂ

/-- The Hodge decomposition `ℂ² = V^{0,1} ⊕ V^{1,0}` (first, resp. second, coordinate). -/
def gaHodge (i : {pq : ℤ × ℤ // pq.1 + pq.2 = 1}) : Submodule ℂ (ℂ × ℂ) :=
  if i.1 = (0, 1) then LinearMap.range (LinearMap.inl ℂ ℂ ℂ)
  else if i.1 = (1, 0) then LinearMap.range (LinearMap.inr ℂ ℂ ℂ) else ⊥

theorem gaHodge_isInternal : DirectSum.IsInternal gaHodge := by
  have hc := LinearMap.isCompl_range_inl_inr (R := ℂ) (M := ℂ) (M₂ := ℂ)
  have h01 : gaHodge ⟨(0, 1), rfl⟩ = LinearMap.range (LinearMap.inl ℂ ℂ ℂ) := if_pos rfl
  have h10 : gaHodge ⟨(1, 0), rfl⟩ = LinearMap.range (LinearMap.inr ℂ ℂ ℂ) := by
    simp [gaHodge]
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top, iSupIndep_def]
  refine ⟨fun i => ?_, eq_top_iff.2 ?_⟩
  · by_cases hi : i.1 = (0, 1)
    · have : (⨆ (j) (_ : j ≠ i), gaHodge j) ≤ LinearMap.range (LinearMap.inr ℂ ℂ ℂ) :=
        iSup₂_le fun j hj => by
          unfold gaHodge
          rw [if_neg fun h => hj (Subtype.ext (h.trans hi.symm))]
          split_ifs
          · exact le_rfl
          · exact bot_le
      rw [show gaHodge i = _ from if_pos hi]
      exact hc.disjoint.mono_right this
    by_cases hi' : i.1 = (1, 0)
    · have : (⨆ (j) (_ : j ≠ i), gaHodge j) ≤ LinearMap.range (LinearMap.inl ℂ ℂ ℂ) :=
        iSup₂_le fun j hj => by
          unfold gaHodge
          split_ifs with h1 h2
          · exact le_rfl
          · exact absurd (Subtype.ext (h2.trans hi'.symm)) hj
          · exact bot_le
      rw [show gaHodge i = LinearMap.range (LinearMap.inr ℂ ℂ ℂ) by simp [gaHodge, hi']]
      exact hc.symm.disjoint.mono_right this
    · rw [show gaHodge i = ⊥ by simp [gaHodge, hi, hi']]
      exact disjoint_bot_left
  · rw [← hc.sup_eq_top, ← h01, ← h10]
    exact sup_le (le_iSup gaHodge _) (le_iSup gaHodge _)

/-- `t ∈ U(1)` acts on `ℂ² = V^{0,1} ⊕ V^{1,0}` by `(a, b) ↦ (t a, b)`. -/
noncomputable def gaCircleAction (t : Circle) : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ :=
  LinearMap.prodMap ((t : ℂ) • LinearMap.id) LinearMap.id

/-- The standard unipotent representation `x ↦ [[1, x], [0, 1]]` of `𝔾ₐ` on `ℂ²`, with `U(1)`
scaling `𝔾ₐ`, is a Hodge representation of weight `1` with types `(0, 1) ⊕ (1, 0)`
(`V^{0,1}` the first coordinate, `V^{1,0}` the second). -/
theorem exists_hodgeRepresentation_gaCoaction :
    ∃ ρ : HodgeRepresentation gaAct 1 (ℂ × ℂ), ρ.coaction = gaCoaction ∧
      ρ.hodge ⟨(0, 1), rfl⟩ = LinearMap.range (LinearMap.inl ℂ ℂ ℂ) ∧
      ρ.hodge ⟨(1, 0), rfl⟩ = LinearMap.range (LinearMap.inr ℂ ℂ ℂ) := by
  refine ⟨{
    coaction := gaCoaction
    coassoc := by
      ext
      · simp [gaCoaction, Algebra.TensorProduct.one_def, gaX, Prod.mk_zero_zero]
      · simp [gaCoaction, TensorProduct.tmul_add, Algebra.TensorProduct.one_def, gaX,
          Prod.mk_zero_zero]
        abel
    counit := by
      ext <;> simp [gaCoaction, gaX, Prod.mk_zero_zero]
    hodge := gaHodge
    isInternal := gaHodge_isInternal
    circleAction := gaCircleAction
    circleAction_apply t i v hv := by
      unfold gaHodge at hv
      split_ifs at hv with h1 h2
      · obtain ⟨a, rfl⟩ := hv
        simp [gaCircleAction, h1]
      · obtain ⟨b, rfl⟩ := hv
        simp [gaCircleAction, h2]
      · rw [(Submodule.mem_bot ℂ).1 hv]
        simp
    compat t := by
      ext
      · simp [gaCoaction, gaCircleAction, gaAct_apply, Prod.mk_zero_zero]
      · simp [gaCoaction, gaCircleAction, gaAct_apply, gaScale, gaX, TensorProduct.tmul_smul,
          TensorProduct.smul_tmul'] }, rfl,
    show gaHodge ⟨(0, 1), rfl⟩ = _ from if_pos rfl, by simp [gaHodge]⟩

/-- Inhabitant: the unipotent representation `x ↦ [[1, x], [0, 1]]` of `𝔾ₐ` on `ℂ²`, with `U(1)`
scaling `𝔾ₐ` and Hodge types `(0, 1) ⊕ (1, 0)`, is a Hodge representation of weight `1`. -/
theorem nonempty_hodgeRepresentation_gaCoaction :
    Nonempty (HodgeRepresentation gaAct 1 (ℂ × ℂ)) :=
  let ⟨ρ, _⟩ := exists_hodgeRepresentation_gaCoaction
  ⟨ρ⟩

/-- Non-instance (exercises `compat`): the same coaction of `𝔾ₐ` on `ℂ²` with the Hodge types
swapped (`V^{1,0}` the first coordinate, `V^{0,1}` the second) is not a Hodge representation of
weight `1`: `compat` at `(0, 1)` would force `t² = 1` for every `t ∈ U(1)`. -/
theorem not_exists_hodgeRepresentation_gaCoaction_swap :
    ¬ ∃ ρ : HodgeRepresentation gaAct 1 (ℂ × ℂ), ρ.coaction = gaCoaction ∧
      ρ.hodge ⟨(1, 0), rfl⟩ = LinearMap.range (LinearMap.inl ℂ ℂ ℂ) ∧
      ρ.hodge ⟨(0, 1), rfl⟩ = LinearMap.range (LinearMap.inr ℂ ℂ ℂ) := by
  rintro ⟨ρ, hδ, h10, h01⟩
  let ev : GaCoord →ₐ[ℂ] ℂ := SymmetricAlgebra.lift (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
  let Φ : (ℂ × ℂ) ⊗[ℂ] GaCoord →ₗ[ℂ] ℂ :=
    TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₂ ev.toLinearMap ∘ₗ LinearMap.fst ℂ ℂ ℂ)
  have hΦ : ∀ v h, Φ (v ⊗ₜ h) = v.1 * ev h := fun _ _ => rfl
  have hevX : ev gaX = 1 := by simp [ev, gaX]
  have hinl : ∀ t : Circle, ρ.circleAction t (1, 0) = (1, 0) := fun t => by
    rw [ρ.circleAction_apply t ⟨(1, 0), rfl⟩ (1, 0) (h10 ▸ ⟨1, rfl⟩)]
    simp
  have hinr : ∀ t : Circle, ρ.circleAction t (0, 1) = ((t : ℂ) • (0, 1) : ℂ × ℂ) := fun t => by
    rw [ρ.circleAction_apply t ⟨(0, 1), rfl⟩ (0, 1) (h01 ▸ ⟨1, rfl⟩)]
    simp
  have key : ∀ t : Circle, (t : ℂ) * (t : ℂ) = 1 := fun t => by
    have h := congrArg (fun f => Φ (f (0, 1))) (ρ.compat t)
    simp only [LinearMap.comp_apply, hinr, map_smul, hδ] at h
    simpa [gaCoaction, hΦ, hinl, hinr, hevX, gaAct_apply, gaScale, ev, gaX,
      TensorProduct.smul_tmul', TensorProduct.tmul_smul] using h
  have hI := key (Circle.exp (Real.pi / 2))
  rw [Circle.coe_exp, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I,
    Complex.I_mul_I] at hI
  norm_num at hI

end

end HopfAlgebra

