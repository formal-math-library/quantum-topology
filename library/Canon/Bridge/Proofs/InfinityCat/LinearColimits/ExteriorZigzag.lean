import Canon.Bridge.Proofs.InfinityCat.BarContraction.FacePairs
import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.FacePairing
import Canon.Bridge.Proofs.InfinityCat.LinearColimits.BarMap
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.FreeCounit
import Canon.InfinityCat.LinearAdjunction
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.RelativeAdjoint.FibreRestriction

/-!
# Zigzags from free linear functors to exterior products

Let `F ⊣ G` be linear over `A` between `A` and `C`, giving maps of bar constructions of `B`, and
let `σ` be the section contracting the bar construction of `B` with `A`.  An object `v` over `[0]`
of the bar construction of `B` and `C` gives two coCartesian edges out of one object, to `σ b` and
to the image of `v` under `G`.  Followed by the counit they give a map `θ` from the exterior
product at the image of `σ b` to that at `v`, whose transpose is invertible under base change and
the projection formula.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, proof of
Theorem 4.7.

## Main results

* `InfinityCat.IsExteriorProduct.exists_zigzag`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite Limits
open CartesianMonoidalCategory (fst)
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory

namespace InfinityCat

/-- The counit of an adjunction is universal, up to an equality of objects. -/
private theorem bijective_map_comp_counit {X Y : Type*} [Category X] [Category Y] {F : X ⥤ Y}
    {G : Y ⥤ X} (adj : F ⊣ G) {x : X} {y : Y} (h : x = G.obj y) (ε : F.obj x ⟶ y)
    (hε : ε = eqToHom (congrArg F.obj h) ≫ adj.counit.app y) (V : X) :
    Function.Bijective fun z : V ⟶ x => F.map z ≫ ε := by
  subst h
  rw [eqToHom_refl, Category.id_comp] at hε
  subst hε
  exact (congrArg Function.Bijective (funext fun z => adj.homEquiv_counit V y z)).mp
    (adj.homEquiv V y).symm.bijective

namespace leftModuleOfFunctor

variable {A : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {D : SymmetricMonoidalInfinityCategory.{u}}
  {g : A ⟶ associativeMonoidalTotal D.proj}
  {hg : IsMonoidalFunctor p (associativeMonoidal D.proj) g} {hp : IsCoCartesianFibration p}
  {y y' : (fibre (toAlgebra (associativeMonoidal D.proj) g ≫ p)
    (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) _⦋0⦌}
  {v₀ v₀' v₁ v₁' c : (tensoredUnderlying p (toAlgebra (associativeMonoidal D.proj) g) :
    SSet.{u}) _⦋0⦌}

/-- Universality of the map given by a face pair moves along equalities and an isomorphism. -/
private theorem bijective_of_faces_congr
    {E : FacePair (toAlgebra (associativeMonoidal D.proj) g ≫ p) y v₀ v₁}
    {E' : FacePair (toAlgebra (associativeMonoidal D.proj) g ≫ p) y' v₀' v₁'} (hy : y = y')
    (h₀ : v₀ = v₀') (h₁ : v₁ = v₁') (he₀ : E.face₀.edge = E'.face₀.edge)
    (he₁ : E.face₁.edge = E'.face₁.edge)
    (ε : HomotopyCategory.mk (V := (truncation 2).obj (tensoredUnderlying p
      (toAlgebra (associativeMonoidal D.proj) g) : SSet.{u})) v₁ ⟶ HomotopyCategory.mk c)
    (e : Edge v₁' c) (hε : ε = eqToHom (congrArg _ h₁) ≫ HomotopyCategory.homMk e.toTruncated)
    (hb : ∀ V, Function.Bijective fun z : V ⟶ HomotopyCategory.mk
        (V := (truncation 2).obj (deltaUnderlying 1 p : SSet.{u})) (entry.app _ y) =>
      (entryColours hg.1).map z ▷ (markedColours hg.1).obj (HomotopyCategory.mk v₀) ≫
        (actionIso hg hp E).inv ≫ (markedColours hg.1).map ε)
    {n : Colours (isOperatorCategory_homotopyIndex D)}
    (k : n ≅ (markedColours hg.1).obj (HomotopyCategory.mk v₀'))
    (V : ((truncation 2).obj (deltaUnderlying 1 p : SSet.{u})).HomotopyCategory) :
    Function.Bijective fun z : V ⟶ HomotopyCategory.mk
        (V := (truncation 2).obj (deltaUnderlying 1 p : SSet.{u})) (entry.app _ y') =>
      (entryColours hg.1).map z ▷ n ≫ 𝟙 _ ▷ n ≫ _ ◁ k.hom ≫ (actionIso hg hp E').inv ≫
        (markedColours hg.1).map (HomotopyCategory.homMk e.toTruncated) := by
  subst hy h₀ h₁
  obtain rfl : E = E' := by
    obtain ⟨a, b, _, _, _, _⟩ := E
    obtain ⟨a', b', _, _, _, _⟩ := E'
    obtain rfl : a = a' := Edge.ext he₀
    obtain rfl : b = b' := Edge.ext he₁
    rfl
  rw [eqToHom_refl, Category.id_comp] at hε
  subst hε
  refine (congrArg Function.Bijective (funext fun z => ?_)).mp
    ((whiskerLeftIso ((entryColours hg.1).obj V) k).symm.homFromEquiv.bijective.comp (hb V))
  simp only [Function.comp_apply, Iso.homFromEquiv_apply, Iso.symm_inv, whiskerLeftIso_hom,
    id_whiskerRight, Category.id_comp]
  exact whisker_exchange_assoc _ _ _

end leftModuleOfFunctor

open functorBar

variable {𝒜 B C E : SymmetricMonoidalInfinityCategory.{u}}
  {f : associativeMonoidalTotal 𝒜.proj ⟶ associativeMonoidalTotal B.proj}
  {g : associativeMonoidalTotal 𝒜.proj ⟶ associativeMonoidalTotal C.proj}
  {P : functorBar (associativeMonoidal B.proj) (associativeMonoidal C.proj) f g ⟶
    (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u})}
  {bf : B.total ⟶ E.total} {cf : C.total ⟶ E.total}
  (O : IsExteriorProduct.Operations P (associativeMonoidal 𝒜.proj) bf cf)
  (hbf : IsSymmetricMonoidalFunctor B E bf) (hcf : IsSymmetricMonoidalFunctor C E cf)
  (hf : IsMonoidalFunctor (associativeMonoidal 𝒜.proj) (associativeMonoidal B.proj) f)
  (hg : IsMonoidalFunctor (associativeMonoidal 𝒜.proj) (associativeMonoidal C.proj) g)

open leftModuleOfFunctor (toAlgebra) in
include O in
/-- **The zigzag at an object over `[0]`**: two coCartesian edges, to the section and to the image
under the right adjoint, and a map of values with invertible transpose. -/
theorem IsExteriorProduct.exists_zigzag
    (hPinv : ∀ e, IsCoCartesianEdge (IsExteriorProduct.barProj f g (associativeMonoidal 𝒜.proj)) e →
      IsInvertibleEdge (Edge.mk' (P.app _ e)))
    [hM : Quasicategory (leftModuleOfFunctor (associativeMonoidal 𝒜.proj)
      (𝟙 (associativeMonoidalTotal 𝒜.proj)))]
    [hN : Quasicategory (leftModuleOfFunctor (associativeMonoidal C.proj) g)]
    [hD' : Quasicategory (functorBar (associativeMonoidal B.proj) (associativeMonoidal 𝒜.proj) f
      (𝟙 (associativeMonoidalTotal 𝒜.proj)))]
    [hD : Quasicategory (functorBar (associativeMonoidal B.proj) (associativeMonoidal C.proj) f g)]
    [hT : Quasicategory (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u})]
    [Quasicategory (fibre (IsExteriorProduct.barProj f g (associativeMonoidal 𝒜.proj))
      (NDelta.pt fun _ => ⦋0⦌) : SSet.{u})]
    {F : (⟨_, hM⟩ : SSet.QCat.{u}) ⟶ ⟨_, hN⟩} {G : (⟨_, hN⟩ : SSet.QCat.{u}) ⟶ ⟨_, hM⟩}
    {adjL : InfinityCat.Adjunction F G}
    (hadj : IsLinearAdjunction (associativeMonoidal 𝒜.proj) (toAlgebra _ (𝟙 _)) (toAlgebra _ g)
      adjL)
    (adjB : InfinityCat.Adjunction (C := ⟨_, hD'⟩) (D := ⟨_, hD⟩)
      (ObjectProperty.homMk (barMap (rightModuleOfFunctor.toAlgebra _ f) F.hom hadj.1.1))
      (ObjectProperty.homMk (barMap (rightModuleOfFunctor.toAlgebra _ f) G.hom hadj.2.1.1)))
    (hc₁ : adjB.counit ≫ pullback.fst _ _ = fst _ _ ≫ pullback.fst _ _)
    (hc₂ : adjB.counit ≫ pullback.snd _ _ = (pullback.snd _ _ ▷ Δ[1]) ≫ adjL.counit)
    {U : SSet.QCat.{u}}
    {σ₀ : U.obj ⟶ fibre (IsExteriorProduct.barProj f (𝟙 (associativeMonoidalTotal 𝒜.proj))
      (associativeMonoidal 𝒜.proj)) (NDelta.pt fun _ => ⦋0⦌)}
    {μ : functorBar (associativeMonoidal B.proj) (associativeMonoidal 𝒜.proj) f
      (𝟙 (associativeMonoidalTotal 𝒜.proj)) ⟶ U.obj}
    {h₁ h₂ : functorBar (associativeMonoidal B.proj) (associativeMonoidal 𝒜.proj) f
      (𝟙 (associativeMonoidalTotal 𝒜.proj)) ⊗ Δ[1] ⟶
        functorBar (associativeMonoidal B.proj) (associativeMonoidal 𝒜.proj) f (𝟙 _)}
    (h₀ : ι₀ ≫ h₁ = ι₀ ≫ h₂) (h₁₁ : ι₁ ≫ h₁ = 𝟙 _) (h₂₁ : ι₁ ≫ h₂ = μ ≫ σ₀ ≫ (fibre _ _).ι)
    (hq₁ : h₁ ≫ IsExteriorProduct.barProj f (𝟙 _) (associativeMonoidal 𝒜.proj) =
      IsExteriorProduct.barProj f (𝟙 _) (associativeMonoidal 𝒜.proj) ▷ Δ[1] ≫
        nerveHomotopy (NatTrans.op DeltaN.skipMarked : DeltaN.addMarked.{u}.op ⟶ 𝟭 _))
    (hq₂ : h₂ ≫ IsExteriorProduct.barProj f (𝟙 _) (associativeMonoidal 𝒜.proj) =
      IsExteriorProduct.barProj f (𝟙 _) (associativeMonoidal 𝒜.proj) ▷ Δ[1] ≫
        nerveHomotopy DeltaN.lastVertex)
    (hk₁ : ∀ v, IsCoCartesianEdge (IsExteriorProduct.barProj f (𝟙 _) (associativeMonoidal 𝒜.proj))
      (SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const v) (𝟙 Δ[1]) ≫ h₁)))
    (hk₂ : ∀ v, IsCoCartesianEdge (IsExteriorProduct.barProj f (𝟙 _) (associativeMonoidal 𝒜.proj))
      (SSet.yonedaEquiv (CartesianMonoidalCategory.lift (SSet.const v) (𝟙 Δ[1]) ≫ h₂)))
    (hunit : ∀ b, Nonempty ((leftModuleOfFunctor.markedColours
        (IsMonoidalFunctor.id (associativeMonoidal 𝒜.proj)).1).obj
      (HomotopyCategory.mk ((fibreSnd (associativeMonoidal 𝒜.proj) f (𝟙 _) _).app _
        (σ₀.app _ b))) ≅ 𝟙_ _))
    {g'} (adjg : entryColours hg.1 ⊣ g') {p'} (adjp : colourMap hbf ⊣ p')
    (he : entryColours hf.1 ⋙ colourMap hbf =
      entryColours hg.1 ⋙ colourMap hcf)
    [∀ X, IsIso (CategoryTheory.Adjunction.exchangeMap adjg adjp (eqToHom he) X)]
    [∀ X Y, IsIso (adjp.projectionMap X Y)]
    {n n' : Colours (isOperatorCategory_homotopyIndex C)} [ExactPairing n n']
    [(mapHomotopyCategory ((truncation 2).map (σ₀ ≫ fibreMap (barMap (rightModuleOfFunctor.toAlgebra
        (associativeMonoidal B.proj) f) F.hom hadj.1.1)
      (barMap_barToBase F.hom hadj.1.1) _)) ⋙ IsExteriorProduct.fstColours hf.1).IsEquivalence]
    (u : mapHomotopyCategory ((truncation 2).map (σ₀ ≫ fibreMap (barMap
        (rightModuleOfFunctor.toAlgebra (associativeMonoidal B.proj) f) F.hom hadj.1.1)
      (barMap_barToBase F.hom hadj.1.1) _)) ⋙ IsExteriorProduct.sndColours hg.1 ≅
        (Functor.const _).obj n)
    {K : (⟨_, hT⟩ : SSet.QCat.{u}) ⟶ U}
    (adjK : InfinityCat.Adjunction
      ((ObjectProperty.homMk (σ₀ ≫ (fibre _ _).ι) : U ⟶ (⟨_, hD'⟩ : SSet.QCat.{u})) ≫
        (ObjectProperty.homMk (barMap (rightModuleOfFunctor.toAlgebra
            (associativeMonoidal B.proj) f) F.hom hadj.1.1) :
                (⟨_, hD'⟩ : SSet.QCat.{u}) ⟶ ⟨_, hD⟩) ≫
          (ObjectProperty.homMk P : (⟨_, hD⟩ : SSet.QCat.{u}) ⟶ ⟨_, hT⟩)) K)
    (v : (functorBar (associativeMonoidal B.proj) (associativeMonoidal C.proj) f g) _⦋0⦌)
    (hv : v ∈ (fibre (IsExteriorProduct.barProj f g (associativeMonoidal 𝒜.proj))
      (NDelta.pt fun _ => ⦋0⦌)).obj (op ⦋0⦌)) :
    ∃ (b : U.obj _⦋0⦌) (x : (functorBar (associativeMonoidal B.proj)
        (associativeMonoidal 𝒜.proj) f (𝟙 _)) _⦋0⦌)
      (e₀ : Edge x ((σ₀ ≫ (fibre _ _).ι).app _ b))
      (e₁ : Edge x ((barMap (rightModuleOfFunctor.toAlgebra
          (associativeMonoidal B.proj) f) G.hom hadj.2.1.1).app _ v))
      (θ : Edge ((σ₀ ≫ (fibre _ _).ι ≫ barMap (rightModuleOfFunctor.toAlgebra
          (associativeMonoidal B.proj) f) F.hom hadj.1.1 ≫ P).app _ b) (P.app _ v)),
      (IsCoCartesianEdge (IsExteriorProduct.barProj f (𝟙 _) (associativeMonoidal 𝒜.proj)) e₀.edge ∧
        IsCoCartesianEdge (IsExteriorProduct.barProj f (𝟙 _) (associativeMonoidal 𝒜.proj))
          e₁.edge) ∧
      HomotopyCategory.homMk (e₁.map (barMap (rightModuleOfFunctor.toAlgebra
          (associativeMonoidal B.proj) f) F.hom hadj.1.1 ≫ P)).toTruncated ≫
          HomotopyCategory.homMk ((TwoCells.componentEdge
            (f := (ObjectProperty.homMk (barMap (rightModuleOfFunctor.toAlgebra
                (associativeMonoidal B.proj) f) G.hom hadj.2.1.1) :
              (⟨_, hD⟩ : SSet.QCat.{u}) ⟶ ⟨_, hD'⟩) ≫ (ObjectProperty.homMk (barMap
                (rightModuleOfFunctor.toAlgebra (associativeMonoidal B.proj) f) F.hom hadj.1.1) :
              (⟨_, hD'⟩ : SSet.QCat.{u}) ⟶ ⟨_, hD⟩))
            (g := 𝟙 (⟨_, hD⟩ : SSet.QCat.{u})) adjB.counit adjB.ι₀_counit adjB.ι₁_counit v).map
              P).toTruncated =
        HomotopyCategory.homMk (e₀.map (barMap (rightModuleOfFunctor.toAlgebra
            (associativeMonoidal B.proj) f) F.hom hadj.1.1 ≫ P)).toTruncated ≫
          HomotopyCategory.homMk θ.toTruncated ∧
      IsIso (adjK.homotopyCategoryAdjunction.unit.app (HomotopyCategory.mk b) ≫
        HomotopyCategory.homMk (θ.map K.hom).toTruncated) := by
  have hp := isDeltaMonoidal_associativeMonoidal (hq := 𝒜.isSymmetricMonoidal) 𝒜.proj
  have hqB := isDeltaMonoidal_associativeMonoidal (hq := B.isSymmetricMonoidal) B.proj
  have hqC := isDeltaMonoidal_associativeMonoidal (hq := C.isSymmetricMonoidal) C.proj
  have hpc := hp.isCoCartesianFibration
  have hid := IsMonoidalFunctor.id (associativeMonoidal 𝒜.proj)
  have hR := hf.isCoCartesianFibration_rightModule hpc hqB.isCoCartesianFibration
  have hcart : ∀ e, IsCoCartesianEdge
      (IsExteriorProduct.barProj f (𝟙 _) (associativeMonoidal 𝒜.proj)) e →
      IsCoCartesianEdge (IsExteriorProduct.barProj f g (associativeMonoidal 𝒜.proj))
        ((barMap (rightModuleOfFunctor.toAlgebra (associativeMonoidal B.proj) f) F.hom hadj.1.1).app
            _ e) := fun e he' =>
    isCoCartesianEdge_barMap hR
      (fun _ h => hf.isCoCartesianEdge_rightModule_toAlgebra hpc hqB.isCoCartesianFibration h)
      (hid.isLeftTensored_module hp hp) (hg.isLeftTensored_module hp hqC) hadj.1 he'
  let v' : (fibre (IsExteriorProduct.barProj f g (associativeMonoidal 𝒜.proj))
    (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) _⦋0⦌ := ⟨v, hv⟩
  let w₀ := (fibreMap (barMap (rightModuleOfFunctor.toAlgebra
      (associativeMonoidal B.proj) f) G.hom hadj.2.1.1) (barMap_barToBase G.hom hadj.2.1.1) _).app _
          v'
  obtain ⟨y, v₀, hv₀, ⟨F₀⟩⟩ := exists_facePair_of_contraction
    (q := IsExteriorProduct.barProj f (𝟙 _) (associativeMonoidal 𝒜.proj))
    (μ := μ) (σ := σ₀ ≫ (fibre _ _).ι)
    (by rw [Category.assoc]; exact (congrArg (σ₀ ≫ ·) (fibre_ι_comp _ _)).trans (comp_const _ _))
    h₀ h₁₁ h₂₁ hq₁ hq₂ hk₁ hk₂ w₀
  let b := μ.app _ w₀.1
  obtain rfl : v₀ = σ₀.app _ b := Subtype.ext hv₀
  let F₁ := F₀.map (barMap (rightModuleOfFunctor.toAlgebra
      (associativeMonoidal B.proj) f) F.hom hadj.1.1) (barMap_barToBase F.hom hadj.1.1) hcart
  let κ := TwoCells.componentEdge
    (f := (ObjectProperty.homMk (barMap (rightModuleOfFunctor.toAlgebra
        (associativeMonoidal B.proj) f) G.hom hadj.2.1.1) :
      (⟨_, hD⟩ : SSet.QCat.{u}) ⟶ ⟨_, hD'⟩) ≫ (ObjectProperty.homMk
        (barMap (rightModuleOfFunctor.toAlgebra (associativeMonoidal B.proj) f) F.hom hadj.1.1) :
          (⟨_, hD'⟩ : SSet.QCat.{u}) ⟶ ⟨_, hD⟩))
    (g := 𝟙 (⟨_, hD⟩ : SSet.QCat.{u})) adjB.counit adjB.ι₀_counit adjB.ι₁_counit v
  let π₁ : functorBar (associativeMonoidal B.proj) (associativeMonoidal C.proj) f g ⟶
      rightModuleOfFunctor (associativeMonoidal B.proj) f := pullback.fst _ _
  have hκ₁ : π₁.app _ κ.edge = (Edge.id (π₁.app _ v)).edge :=
    ((SSet.yonedaEquiv_comp _ π₁).symm.trans (congrArg SSet.yonedaEquiv
        ((Category.assoc _ _ _).trans
      (congrArg (CartesianMonoidalCategory.lift (SSet.const v) (𝟙 Δ[1]) ≫ ·) hc₁)))).trans
        ((component_fst_comp π₁ v).trans (Edge.id_edge _).symm)
  have hκ : κ.edge ∈ (fibre (IsExteriorProduct.barProj f g (associativeMonoidal 𝒜.proj))
      (NDelta.pt fun _ => ⦋0⦌)).obj (op ⦋1⦌) := by
    refine range_le_fibre _ _ (CartesianMonoidalCategory.lift (SSet.const v) (𝟙 Δ[1]) ≫ adjB.counit)
      ?_ (op ⦋1⦌) ⟨_, rfl⟩
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((congrArg (adjB.counit ≫ ·)
      (rfl : IsExteriorProduct.barProj f g (associativeMonoidal 𝒜.proj) = π₁ ≫
        rightModuleOfFunctor.toAlgebra _ f ≫ associativeMonoidal 𝒜.proj)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hc₁).trans
        (Category.assoc _ _ _))))).trans ?_)
    refine (CartesianMonoidalCategory.lift_fst_assoc _ _ _).trans ((SSet.const_comp _ _).trans ?_)
    exact congrArg SSet.const ((vertex_mem_fibre_iff _ _ _).1 hv)
  let ε : Edge ((fibreMap (barMap (rightModuleOfFunctor.toAlgebra
      (associativeMonoidal B.proj) f) F.hom hadj.1.1) (barMap_barToBase F.hom hadj.1.1) _).app _ w₀)
      v' :=
    Edge.mk ⟨κ.edge, hκ⟩ (Subtype.ext κ.src_eq) (Subtype.ext κ.tgt_eq)
  have : IsIso ((rightModuleOfFunctor.markedColours hf.1).map (HomotopyCategory.homMk
      (ε.map (fibreFst (associativeMonoidal 𝒜.proj) f g _)).toTruncated)) := by
    have := quasicategory_nDelta_one.{u}
    have := hR.1
    have : Quasicategory (tensoredUnderlying (associativeMonoidal 𝒜.proj)
        (rightModuleOfFunctor.toAlgebra (associativeMonoidal B.proj) f) : SSet.{u}) :=
      quasicategory_fibre _ _
    have := (SSet.isInvertibleEdge_iff_isIso_homMk _).1 ((isInvertibleEdge_iff_edge _).1
      (isInvertibleEdge_of_edge_eq (f := Edge.id ((fibreFst (associativeMonoidal 𝒜.proj) f g _).app
          _ v')) (f' := ε.map (fibreFst (associativeMonoidal 𝒜.proj) f g _))
        (Subtype.ext hκ₁.symm) (isInvertibleEdge_id _)))
    infer_instance
  have hinv₀ := (SSet.isInvertibleEdge_iff_isIso_homMk _).1 ((isInvertibleEdge_iff_edge _).1
    (isInvertibleEdge_of_edge_eq (f := Edge.mk' _) (f' := F₁.face₀.map P) rfl
      (hPinv _ F₁.isCoCartesian_face₀)))
  let εD : Edge ((fibreMap (barMap (rightModuleOfFunctor.toAlgebra (associativeMonoidal B.proj) f)
      F.hom hadj.1.1) (barMap_barToBase F.hom hadj.1.1) _).app _ w₀).1 v :=
    Edge.mk κ.edge κ.src_eq κ.tgt_eq
  let εP := εD.map P
  let k₀ := HomotopyCategory.homMk (F₁.face₀.map P).toTruncated
  let k₁ := HomotopyCategory.homMk (F₁.face₁.map P).toTruncated
  let kε := HomotopyCategory.homMk εP.toTruncated
  obtain ⟨θ, hθ⟩ := TwoCells.exists_homMk_eq
    (E := (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}))
    (inv k₀ ≫ k₁ ≫ kε)
  have hθ' : HomotopyCategory.homMk (F₁.face₀.map P).toTruncated ≫
      HomotopyCategory.homMk θ.toTruncated = HomotopyCategory.homMk (F₁.face₁.map P).toTruncated ≫
        HomotopyCategory.homMk εP.toTruncated := by
    exact (congrArg (k₀ ≫ ·) hθ).trans (IsIso.hom_inv_id_assoc k₀ (k₁ ≫ kε))
  refine ⟨b, y.1, F₀.face₀, F₀.face₁, θ,
    ⟨F₀.isCoCartesian_face₀, F₀.isCoCartesian_face₁⟩, hθ'.symm, ?_⟩
  have : (assocColours E).IsEquivalence := isEquivalence_assocColours E
  obtain ⟨-, FC, hFC₀, hFC₁⟩ :=
    IsExteriorProduct.exists_facePair_components hpc hf hg F₁
  let S := mapHomotopyCategory ((truncation 2).map (σ₀ ≫ fibreMap (barMap
      (rightModuleOfFunctor.toAlgebra (associativeMonoidal B.proj) f) F.hom hadj.1.1)
    (barMap_barToBase F.hom hadj.1.1) _))
  let H := HoCat.functor ((ObjectProperty.homMk (σ₀ ≫ (fibre _ _).ι) : U ⟶
    (⟨_, hD'⟩ : SSet.QCat.{u})) ≫ (ObjectProperty.homMk (barMap (rightModuleOfFunctor.toAlgebra
        (associativeMonoidal B.proj) f) F.hom hadj.1.1) :
      (⟨_, hD'⟩ : SSet.QCat.{u}) ⟶ ⟨_, hD⟩) ≫
        (ObjectProperty.homMk P : (⟨_, hD⟩ : SSet.QCat.{u}) ⟶ ⟨_, hT⟩))
  let β : H ⋙ assocColours E ≅ S ⋙ IsExteriorProduct.valueColours P
      (associativeMonoidal 𝒜.proj) := NatIso.ofComponents (fun _ => Iso.refl _) fun {z z'} h => by
    obtain ⟨z, rfl⟩ := HomotopyCategory.mk_surjective z
    obtain ⟨z', rfl⟩ := HomotopyCategory.mk_surjective z'
    have := U.property
    obtain ⟨k, rfl⟩ := TwoCells.exists_homMk_eq (E := U.obj) h
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  let F₁' : FacePair (IsExteriorProduct.barProj f g (associativeMonoidal 𝒜.proj))
      ((fibreMap (barMap (rightModuleOfFunctor.toAlgebra (associativeMonoidal B.proj) f) F.hom
        hadj.1.1) (barMap_barToBase F.hom hadj.1.1) _).app _ y)
      (S.obj (HomotopyCategory.mk b)).as.as
      ((fibreMap (barMap (rightModuleOfFunctor.toAlgebra (associativeMonoidal B.proj) f) F.hom
        hadj.1.1) (barMap_barToBase F.hom hadj.1.1) _).app _ w₀) := F₁
  have : IsIso (IsExteriorProduct.valueMap P F₁'.face₀) := Functor.map_isIso (assocColours E) k₀
  have hent : ∀ t : (fibre (IsExteriorProduct.barProj f g (associativeMonoidal 𝒜.proj))
      (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) _⦋0⦌,
      rightModuleOfFunctor.entry.app _ ((fibreFst (associativeMonoidal 𝒜.proj) f g _).app _ t) =
        leftModuleOfFunctor.entry.app _
          ((fibreSnd (associativeMonoidal 𝒜.proj) f g _).app _ t) := fun t =>
    Subtype.ext (congrArg (fun φ : _ ⟶ associativeMonoidalTotal 𝒜.proj => φ.app _ t.1)
      pullback.condition)
  let yF := (fibreMap (barMap (rightModuleOfFunctor.toAlgebra
      (associativeMonoidal B.proj) f) F.hom hadj.1.1) (barMap_barToBase F.hom hadj.1.1) _).app _ y
  refine IsExteriorProduct.Operations.isIso_unit_comp_map_of_facePair O hbf hcf hf hg hpc
    adjg adjp (eqToHom he) adjK.homotopyCategoryAdjunction β (S := S) u
    (n' := n') (b := HomotopyCategory.mk b) F₁' ε FC hFC₀ hFC₁
    (r := HomotopyCategory.mk (leftModuleOfFunctor.entry.app _
      ((fibreSnd (associativeMonoidal 𝒜.proj) f g _).app _ yF)))
    (eqToIso (congrArg (fun t => (entryColours hf.1).obj
      (HomotopyCategory.mk t)) (hent yF).symm)) (Iso.refl _) ?_ ?_ (Iso.refl _)
    (HomotopyCategory.homMk θ.toTruncated) ?_
  · simp [eqToHom_map]
  · -- universality of the counit
    obtain ⟨-, F₀C, hF₀C₀, hF₀C₁⟩ :=
      IsExteriorProduct.exists_facePair_components hpc hf hid F₀
    obtain ⟨jb⟩ := hunit b
    have hsnd : ∀ s, fibreMap (barMap (rightModuleOfFunctor.toAlgebra
        (associativeMonoidal B.proj) f)
        F.hom hadj.1.1) (barMap_barToBase F.hom hadj.1.1) s ≫
          fibreSnd (associativeMonoidal 𝒜.proj) f g s =
        fibreSnd (associativeMonoidal 𝒜.proj) f (𝟙 _) s ≫
          fibreMap F.hom hadj.1.comp_base s := fun s =>
      (cancel_mono (fibre _ s).ι).1
        (congrArg ((fibre _ s).ι ≫ ·) (barMap_snd F.hom hadj.1.1))
    let vs := (fibreSnd (associativeMonoidal 𝒜.proj) f g _).app _ v'
    have := quasicategory_nDelta_one.{u}
    have := (hid.isLeftTensored_module hp hp).isCoCartesianFibration.1
    have := (hg.isLeftTensored_module hp hqC).isCoCartesianFibration.1
    have : Quasicategory (fibre (toAlgebra (associativeMonoidal 𝒜.proj) (𝟙 _) ≫
        associativeMonoidal 𝒜.proj) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) := quasicategory_fibre _ _
    have : Quasicategory (fibre (toAlgebra (associativeMonoidal C.proj) g ≫
        associativeMonoidal 𝒜.proj) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) := quasicategory_fibre _ _
    obtain ⟨hlF, hlG, hη, hε, hσ, hτ⟩ := id hadj
    obtain ⟨adjf, hadjf⟩ := exists_adjunction_fibreMap
      (qC := toAlgebra (associativeMonoidal 𝒜.proj) (𝟙 _) ≫ associativeMonoidal 𝒜.proj)
      (qD := toAlgebra (associativeMonoidal C.proj) g ≫ associativeMonoidal 𝒜.proj)
      hlF.comp_base hlG.comp_base adjL (by rw [reassoc_of% hη]) (by rw [reassoc_of% hε])
      (hσ.imp fun _ h => ⟨by rw [reassoc_of% h.1], h.2⟩)
      (hτ.imp fun _ h => ⟨by rw [reassoc_of% h.1], h.2⟩) (NDelta.pt fun _ => ⦋0⦌)
    let adjh := adjf.homotopyCategoryAdjunction
    have hGs : (fibreSnd (associativeMonoidal 𝒜.proj) f (𝟙 _) _).app _ w₀ =
        (fibreMap G.hom hlG.comp_base _).app _ vs :=
      Subtype.ext (congrArg (fun φ : _ ⟶ leftModuleOfFunctor (associativeMonoidal 𝒜.proj) (𝟙 _) =>
        φ.app _ v) (barMap_snd G.hom hlG.1))
    let cnt : HomotopyCategory.mk (V := (truncation 2).obj (tensoredUnderlying
        (associativeMonoidal 𝒜.proj) (toAlgebra (associativeMonoidal C.proj) g) : SSet.{u}))
        (hlF.underlying.app _ ((fibreMap G.hom hlG.comp_base _).app _ vs)) ⟶
          HomotopyCategory.mk vs := adjh.counit.app (HomotopyCategory.mk vs)
    let ε₁ := eqToHom (congrArg (fun t => HomotopyCategory.mk (V := (truncation 2).obj
        (tensoredUnderlying (associativeMonoidal 𝒜.proj)
          (toAlgebra (associativeMonoidal C.proj) g) : SSet.{u})) (hlF.underlying.app _ t)) hGs) ≫
      cnt
    have huniv := bijective_map_comp_counit adjh (congrArg HomotopyCategory.mk hGs) ε₁ rfl
    intro V
    have hsw : hlF.underlying.app _ ((fibreSnd (associativeMonoidal 𝒜.proj) f (𝟙 _) _).app _ w₀) =
        (fibreSnd (associativeMonoidal 𝒜.proj) f g _).app _
          ((fibreMap (barMap (rightModuleOfFunctor.toAlgebra (associativeMonoidal B.proj) f) F.hom
            hadj.1.1) (barMap_barToBase F.hom hadj.1.1) _).app _ w₀) :=
      (congrArg (fun φ => φ.app _ w₀) (hsnd _)).symm
    have hε₁ : ε₁ = eqToHom (congrArg (HomotopyCategory.mk (V := (truncation 2).obj
        (tensoredUnderlying (associativeMonoidal 𝒜.proj)
          (toAlgebra (associativeMonoidal C.proj) g) : SSet.{u}))) hsw) ≫
        HomotopyCategory.homMk
          (ε.map (fibreSnd (associativeMonoidal 𝒜.proj) f g _)).toTruncated := by
      let QA : SSet.QCat.{u} := ⟨fibre (toAlgebra (associativeMonoidal 𝒜.proj) (𝟙 _) ≫
        associativeMonoidal 𝒜.proj) (NDelta.pt fun _ => ⦋0⦌), inferInstance⟩
      let QC : SSet.QCat.{u} := ⟨fibre (toAlgebra (associativeMonoidal C.proj) g ≫
        associativeMonoidal 𝒜.proj) (NDelta.pt fun _ => ⦋0⦌), inferInstance⟩
      let kf := TwoCells.componentEdge
        (f := (ObjectProperty.homMk (fibreMap G.hom hlG.comp_base _) : QC ⟶ QA) ≫
          (ObjectProperty.homMk (fibreMap F.hom hlF.comp_base _) : QA ⟶ QC))
        (g := 𝟙 QC) adjf.counit adjf.ι₀_counit adjf.ι₁_counit vs
      have hedge : (ε.map (fibreSnd (associativeMonoidal 𝒜.proj) f g _)).edge = kf.edge := by
        refine Subtype.ext ?_
        refine ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)).trans
          (SSet.yonedaEquiv_comp (CartesianMonoidalCategory.lift (SSet.const vs) (𝟙 Δ[1]) ≫
            adjf.counit) (fibre (toAlgebra (associativeMonoidal C.proj) g ≫
              associativeMonoidal 𝒜.proj) (NDelta.pt fun _ => ⦋0⦌)).ι)
        refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hc₂).trans ?_)
        refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hadjf))).symm
        refine (CartesianMonoidalCategory.lift_whiskerRight_assoc _ _ _ _).trans (Eq.trans ?_
          (CartesianMonoidalCategory.lift_whiskerRight_assoc _ _ _ _).symm)
        exact congrArg (fun c => CartesianMonoidalCategory.lift c (𝟙 Δ[1]) ≫ adjL.counit)
          ((SSet.const_comp _ _).trans (SSet.const_comp vs (fibre (toAlgebra
            (associativeMonoidal C.proj) g ≫ associativeMonoidal 𝒜.proj)
              (NDelta.pt fun _ => ⦋0⦌)).ι).symm)
      refine ((congrArg (eqToHom _ ≫ ·) (TwoCells.eqToHom_homMk_eqToHom
        (ε.map (fibreSnd (associativeMonoidal 𝒜.proj) f g _)).toTruncated kf.toTruncated hedge ?_
          rfl).symm).trans ?_)
      · exact (congrArg HomotopyCategory.mk (hsw.symm.trans
          (congrArg (hlF.underlying.app _) hGs))).symm
      · exact (eqToHom_trans_assoc _ _ _).trans
          (congrArg (eqToHom _ ≫ ·) (Category.comp_id _))
    exact leftModuleOfFunctor.bijective_of_faces_congr
      (E := F₀C.map F.hom hadj.1.comp_base hadj.1.2)
      (congrArg (fun φ => φ.app _ y) (hsnd _)).symm
      (congrArg (fun φ => φ.app _ (σ₀.app _ b)) (hsnd _)).symm
      (congrArg (fun φ => φ.app _ w₀) (hsnd _)).symm
      (((congrArg (F.hom.app _) hF₀C₀).trans (congrArg
        (fun φ : _ ⟶ leftModuleOfFunctor (associativeMonoidal C.proj) g => φ.app _ F₀.face₀.edge)
          (barMap_snd F.hom hadj.1.1)).symm).trans hFC₀.symm)
      (((congrArg (F.hom.app _) hF₀C₁).trans (congrArg
        (fun φ : _ ⟶ leftModuleOfFunctor (associativeMonoidal C.proj) g => φ.app _ F₀.face₁.edge)
          (barMap_snd F.hom hadj.1.1)).symm).trans hFC₁.symm)
      ε₁ (ε.map (fibreSnd (associativeMonoidal 𝒜.proj) f g _))
      hε₁ (leftModuleOfFunctor.bijective_freeCounit hg hadj.1 F₀C jb ε₁ huniv)
      (u.app (HomotopyCategory.mk b)).symm V
  · refine (congrArg (IsExteriorProduct.valueMap P F₁'.face₀ ≫ ·)
      ((Category.id_comp _).trans (Category.comp_id _))).trans ?_
    exact ((assocColours E).map_comp k₀ _).symm.trans
      ((congrArg (assocColours E).map hθ').trans ((assocColours E).map_comp k₁ kε))

end InfinityCat
