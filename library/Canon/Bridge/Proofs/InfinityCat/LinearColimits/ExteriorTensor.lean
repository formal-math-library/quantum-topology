import Canon.Bridge.Proofs.InfinityCat.BarContraction.FreeSection
import Canon.Bridge.Proofs.InfinityCat.BarContraction.SectionRestriction
import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.Balanced
import Canon.Bridge.Proofs.InfinityCat.LinearColimits.BarAdjunction
import Canon.Bridge.Proofs.InfinityCat.LinearColimits.BarEnds
import Canon.Bridge.Proofs.InfinityCat.LinearColimits.ExteriorRightAdjoint
import Canon.Bridge.Proofs.InfinityCat.LinearColimits.ExteriorZigzag
import Canon.Bridge.Proofs.InfinityCat.LinearColimits.SectionEquivalence
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.UnitColour
import Canon.Lemmas.InfinityCat.CompactRetract
import Canon.Lemmas.InfinityCat.MonoidalTensorExists
import Canon.Lemmas.InfinityCat.PrLDuality.RightFamilies
import Canon.Lemmas.InfinityCat.Transport.Equivalence

/-!
# Exterior products as relative tensor products

An exterior product of `B` and `C` over `A` with values in `E` exhibits the underlying
infinity-category of `E` as the stable relative tensor product when these are compactly generated
and stable, compact generators of `C` give linear adjunctions with `A` whose right adjoints
preserve colimits, values at compact objects are compact and generate, and the square satisfies
base change and the projection formula.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, proof of
Theorem 4.7.

## Main results

* `InfinityCat.IsExteriorProduct.isStableRelativeTensor_of_free`.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite Limits
open CartesianMonoidalCategory (fst snd lift)
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory
open scoped Cardinal

namespace InfinityCat

open functorBar

/-- The underlying functor of a left adjoint in a linear adjunction preserves small colimits. -/
private theorem IsLinearAdjunction.preservesSmallColimits_underlying {A : SSet.{u}}
    {p : A ⟶ NDelta.{u} 1} {N₀ N₁ : SSet.QCat.{u}} {l₀ : N₀.obj ⟶ A} {l₁ : N₁.obj ⟶ A}
    {F : N₀ ⟶ N₁} {G : N₁ ⟶ N₀} {adj : InfinityCat.Adjunction F G}
    (h : IsLinearAdjunction p l₀ l₁ adj) [InnerFibration (l₀ ≫ p)] [InnerFibration (l₁ ≫ p)] :
    SSet.PreservesSmallColimits.{w} h.1.underlying := by
  have := quasicategory_nDelta_one.{u}
  have : Quasicategory (fibre (l₀ ≫ p) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) :=
    quasicategory_fibre _ _
  have : Quasicategory (fibre (l₁ ≫ p) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) :=
    quasicategory_fibre _ _
  have : Quasicategory (tensoredUnderlying p l₀ : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (tensoredUnderlying p l₁ : SSet.{u}) := quasicategory_fibre _ _
  obtain ⟨hlF, hlG, hη, hε, hs, ht⟩ := id h
  obtain ⟨adjf, -⟩ := exists_adjunction_fibreMap (qC := l₀ ≫ p) (qD := l₁ ≫ p)
    hlF.comp_base hlG.comp_base adj (by rw [reassoc_of% hη]) (by rw [reassoc_of% hε])
    (hs.imp fun _ k => ⟨by rw [reassoc_of% k.1], k.2⟩)
    (ht.imp fun _ k => ⟨by rw [reassoc_of% k.1], k.2⟩) (NDelta.pt fun _ => ⦋0⦌)
  exact preservesSmallColimits_of_adjunction (C := (tensoredUnderlying p l₀ : SSet.{u}))
    (D := (tensoredUnderlying p l₁ : SSet.{u})) adjf

/-- An object with an invertible edge to a compact one is compact. -/
private theorem isCardinalCompact_of_edge {D : SSet.{u}} [Quasicategory D] {x y : D _⦋0⦌}
    (e : Edge x y) (he : IsInvertibleEdge e) {κ : Cardinal.{w}}
    (hy : SSet.IsCardinalCompact.{w} κ y) : SSet.IsCardinalCompact.{w} κ x := by
  have := (SSet.isInvertibleEdge_iff_isIso_homMk _).1 ((isInvertibleEdge_iff_edge _).1 he)
  exact isCardinalCompact_of_retract (asIso (HomotopyCategory.homMk e.toTruncated)).retract hy

/-- The restriction to free objects has a right adjoint, where the ends of the section are an
equivalence and a compact object. -/
private theorem exists_rightAdjoint_section {A M N : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}
    {l : N ⟶ A} {B₀ T : SSet.QCat.{u}} [Quasicategory (tensoredUnderlying p r : SSet.{u})]
    [Quasicategory (tensoredUnderlying p l : SSet.{u})]
    {P : pullback r l ⟶ T.obj} (hP : IsBalancedCocontinuous.{w} p r l P)
    (hBg : IsCompactlyGenerated.{w} B₀.obj) (hBs : IsStableCategory B₀.obj)
    {v : B₀.obj ⟶ (tensoredUnderlying p r : SSet.{u})} (hv : IsEquivalence v)
    (hTg : IsCompactlyGenerated.{w} T.obj) (hTs : IsStableCategory T.obj)
    {n : (tensoredUnderlying p l : SSet.{u}) _⦋0⦌} (hn : SSet.IsCardinalCompact.{w} ℵ₀ n)
    {s : B₀.obj ⟶ (fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u})}
    (hs : AreNaturallyEquivalent (s ≫ barEnds p r l) (lift v (SSet.const n)))
    {Sb : Set (B₀.obj _⦋0⦌)}
    (hSb : ∀ b ∈ Sb, SSet.IsCardinalCompact.{w} ℵ₀ b) (hSbdet : DetectsInvertible Sb)
    (hcpt : ∀ x, SSet.IsCardinalCompact.{w} ℵ₀ ((barEnds p r l ≫ fst _ _).app _ x) →
      SSet.IsCardinalCompact.{w} ℵ₀ ((barEnds p r l ≫ snd _ _).app _ x) →
      SSet.IsCardinalCompact.{w} ℵ₀
        (((fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ P).app _ x)) :
    ∃ K : T ⟶ B₀, Nonempty (InfinityCat.Adjunction
        (ObjectProperty.homMk (s ≫ (fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ P) :
          B₀ ⟶ T) K) ∧
      ∀ (Z : SSet.QCat.{u}), ∀ g ∈ (cocontinuousFunctors.{w} B₀.obj Z.obj).obj (op ⦋0⦌),
        (funQCatPre Z K).hom.app _ g ∈
          (cocontinuousFunctors.{w} T.obj Z.obj).obj (op ⦋0⦌) := by
  have hPS : ∀ b ∈ Sb, SSet.IsCardinalCompact.{w} ℵ₀
      ((s ≫ (fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ P).app _ b) := by
    intro b hb
    obtain ⟨e, he⟩ := hs.exists_edge b
    have h₁ : SSet.IsCardinalCompact.{w} ℵ₀ ((barEnds p r l ≫ fst _ _).app _ (s.app _ b)) := by
      have := isCardinalCompact_of_edge (e.map (fst _ _)) (he.map _)
        ((hv.isCardinalCompact_iff ℵ₀ b).2 (hSb b hb))
      exact this
    have h₂ : SSet.IsCardinalCompact.{w} ℵ₀ ((barEnds p r l ≫ snd _ _).app _ (s.app _ b)) := by
      have hn' : SSet.IsCardinalCompact.{w} ℵ₀
          ((SSet.const (X := B₀.obj) n).app (op ⦋0⦌) b) := by
        rwa [const_app_vertex]
      have := isCardinalCompact_of_edge (e.map (snd _ _)) (he.map _) hn'
      exact this
    exact hcpt (s.app _ b) h₁ h₂
  obtain ⟨-, K, hK, -, hKc⟩ := exists_rightAdjoint_partialValue (B := B₀) (T := T) hP hBg hBs hv hTg
    hTs hs Sb hSb hSbdet hPS
  exact ⟨K, hK, hKc⟩

variable {𝒜 B C E : SymmetricMonoidalInfinityCategory.{u}}
  {f : associativeMonoidalTotal 𝒜.proj ⟶ associativeMonoidalTotal B.proj}
  {g : associativeMonoidalTotal 𝒜.proj ⟶ associativeMonoidalTotal C.proj}
  {P : functorBar (associativeMonoidal B.proj) (associativeMonoidal C.proj) f g ⟶
    (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u})}
  {hB : associativeMonoidalTotal B.proj ⟶ associativeMonoidalTotal E.proj}
  {hC : associativeMonoidalTotal C.proj ⟶ associativeMonoidalTotal E.proj}
  {bf : B.total ⟶ E.total} {cf : C.total ⟶ E.total}

/-- **An exterior product is the stable relative tensor product** when compact generators of `C`
have free linear adjunctions, values at compact objects are compact and generate, and base change
and the projection formula hold. -/
theorem IsExteriorProduct.isStableRelativeTensor_of_free
    (hP : IsExteriorProduct (associativeMonoidal B.proj) (associativeMonoidal C.proj)
      (associativeMonoidal E.proj) f g hB hC (associativeMonoidal 𝒜.proj) P)
    (hBb : hB ≫ pullback.fst E.proj (NDelta.cut 1) = pullback.fst B.proj (NDelta.cut 1) ≫ bf)
    (hCc : hC ≫ pullback.fst E.proj (NDelta.cut 1) = pullback.fst C.proj (NDelta.cut 1) ≫ cf)
    (hbf : IsSymmetricMonoidalFunctor B E bf) (hcf : IsSymmetricMonoidalFunctor C E cf)
    (hbal : IsBalancedCocontinuous.{w} (associativeMonoidal 𝒜.proj)
      (rightModuleOfFunctor.toAlgebra (associativeMonoidal B.proj) f)
      (leftModuleOfFunctor.toAlgebra (associativeMonoidal C.proj) g) P)
    (hBg : IsCompactlyGenerated.{w} (deltaUnderlying 1 (associativeMonoidal B.proj) : SSet.{u}))
    (hBs : IsStableCategory (deltaUnderlying 1 (associativeMonoidal B.proj) : SSet.{u}))
    {Sb : Set ((deltaUnderlying 1 (associativeMonoidal B.proj) : SSet.{u}) _⦋0⦌)}
    (hSb : ∀ b ∈ Sb, SSet.IsCardinalCompact.{w} ℵ₀ b) (hSbdet : DetectsInvertible Sb)
    (hEg : IsCompactlyGenerated.{w} (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}))
    (hEs : IsStableCategory (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}))
    {S : Set ((tensoredUnderlying (associativeMonoidal 𝒜.proj)
      (leftModuleOfFunctor.toAlgebra (associativeMonoidal C.proj) g) : SSet.{u}) _⦋0⦌)}
    [Small.{w} S] (hS : GeneratesUnderColimits (fun K : SSet.{u} => ∀ n, Small.{w} (K.obj n)) S)
    (hSc : ∀ n ∈ S, SSet.IsCardinalCompact.{w} ℵ₀ n)
    (hcpt : ∀ v, SSet.IsCardinalCompact.{w} ℵ₀
        ((fibreFst (associativeMonoidal 𝒜.proj) f g (NDelta.pt fun _ => ⦋0⦌)).app _ v) →
      SSet.IsCardinalCompact.{w} ℵ₀
        ((fibreSnd (associativeMonoidal 𝒜.proj) f g (NDelta.pt fun _ => ⦋0⦌)).app _ v) →
      SSet.IsCardinalCompact.{w} ℵ₀ (((fibre _ _).ι ≫ P).app _ v))
    (hgen : GeneratesUnderColimits (fun K : SSet.{u} => ∀ n, Small.{w} (K.obj n))
      {s | ∃ (k : (functorBar (associativeMonoidal B.proj) (associativeMonoidal C.proj) f g) _⦋0⦌)
        (e : Edge (P.app _ k) s), IsInvertibleEdge e})
    [hM : Quasicategory (leftModuleOfFunctor (associativeMonoidal 𝒜.proj)
      (𝟙 (associativeMonoidalTotal 𝒜.proj)))]
    [hN : Quasicategory (leftModuleOfFunctor (associativeMonoidal C.proj) g)]
    (hfree : ∀ n ∈ S, ∃ (n' : Colours (isOperatorCategory_homotopyIndex C))
      (F : (⟨_, hM⟩ : SSet.QCat.{u}) ⟶ ⟨_, hN⟩) (G : (⟨_, hN⟩ : SSet.QCat.{u}) ⟶ ⟨_, hM⟩)
      (adjL : InfinityCat.Adjunction F G)
      (hL : IsLinearAdjunction (associativeMonoidal 𝒜.proj) (leftModuleOfFunctor.toAlgebra _ (𝟙 _))
        (leftModuleOfFunctor.toAlgebra _ g) adjL),
      Nonempty (ExactPairing ((assocColours C).obj (HomotopyCategory.mk
        (V := (truncation 2).obj (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{u}))
        ((leftModuleOfFunctor.fibreSource hP.2.1.1 0).app _ n))) n') ∧
      (∀ {T₂}, IsMonoidalProduct (associativeMonoidal C.proj) T₂ →
        AreNaturallyEquivalent (hL.1.underlying ≫ leftModuleOfFunctor.fibreSource hP.2.1.1 0)
          (lift (leftModuleOfFunctor.fibreSource (IsMonoidalFunctor.id _).1 0 ≫
            fibreMap g hP.2.1.1 (NDelta.corolla 1))
            (SSet.const ((leftModuleOfFunctor.fibreSource hP.2.1.1 0).app _ n)) ≫ T₂)) ∧
      SSet.PreservesSmallColimits.{w} hL.2.1.underlying)
    {g'} (adjg : entryColours hP.2.1.1 ⊣ g') {p'} (adjp : colourMap hbf ⊣ p')
    (he : entryColours hP.1.1 ⋙ colourMap hbf =
      entryColours hP.2.1.1 ⋙ colourMap hcf)
    [∀ X, IsIso (CategoryTheory.Adjunction.exchangeMap adjg adjp (eqToHom he) X)]
    [∀ X Y, IsIso (adjp.projectionMap X Y)] :
    IsStableRelativeTensor.{w} (associativeMonoidal 𝒜.proj)
      (rightModuleOfFunctor.toAlgebra (associativeMonoidal B.proj) f)
      (leftModuleOfFunctor.toAlgebra (associativeMonoidal C.proj) g) P := by
  obtain ⟨hf, hg, hhB, hhC, hfg, -⟩ := id hP
  obtain ⟨O⟩ := IsExteriorProduct.nonempty_operations hP hBb hCc
  have hp := isDeltaMonoidal_associativeMonoidal (hq := 𝒜.isSymmetricMonoidal) 𝒜.proj
  have hqB := isDeltaMonoidal_associativeMonoidal (hq := B.isSymmetricMonoidal) B.proj
  have hqC := isDeltaMonoidal_associativeMonoidal (hq := C.isSymmetricMonoidal) C.proj
  have hqE := isDeltaMonoidal_associativeMonoidal (hq := E.isSymmetricMonoidal) E.proj
  have hid := IsMonoidalFunctor.id (associativeMonoidal 𝒜.proj)
  have hpc := hp.isCoCartesianFibration
  have := quasicategory_nDelta_one.{u}
  have hR := hf.isCoCartesianFibration_rightModule hpc hqB.isCoCartesianFibration
  have hr : ∀ e, IsCoCartesianEdge
      (rightModuleOfFunctor.toAlgebra (associativeMonoidal B.proj) f ≫
        associativeMonoidal 𝒜.proj) e → IsCoCartesianEdge (associativeMonoidal 𝒜.proj)
          ((rightModuleOfFunctor.toAlgebra (associativeMonoidal B.proj) f).app _ e) := fun _ h =>
    hf.isCoCartesianEdge_rightModule_toAlgebra hpc hqB.isCoCartesianFibration h
  have hM₀ := hid.isLeftTensored_module hp hp
  have hN₀ := hg.isLeftTensored_module hp hqC
  have := hR.1
  have := hM₀.isCoCartesianFibration.1
  have := hN₀.isCoCartesianFibration.1
  have hbar := isCoCartesianFibration_barToBase hpc hqB.isCoCartesianFibration
    hqC.isCoCartesianFibration hf hg
  have hbar' := isCoCartesianFibration_barToBase hpc hqB.isCoCartesianFibration
    hpc hf hid
  have hD : Quasicategory (functorBar (associativeMonoidal B.proj) (associativeMonoidal C.proj)
      f g) := by
    have := hbar.1
    exact quasicategory_of_innerFibration
      (IsExteriorProduct.barProj f g (associativeMonoidal 𝒜.proj))
  have hD' : Quasicategory (functorBar (associativeMonoidal B.proj) (associativeMonoidal 𝒜.proj)
      f (𝟙 (associativeMonoidalTotal 𝒜.proj))) := by
    have := hbar'.1
    exact quasicategory_of_innerFibration
      (IsExteriorProduct.barProj f (𝟙 _) (associativeMonoidal 𝒜.proj))
  have : Quasicategory (fibre (IsExteriorProduct.barProj f g (associativeMonoidal 𝒜.proj))
      (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) := by
    have := hbar.1
    exact quasicategory_fibre _ _
  have hends := isEquivalence_barEnds
    (r := rightModuleOfFunctor.toAlgebra (associativeMonoidal B.proj) f) hp
    (leftModuleOfFunctor.isIsofibration_toAlgebra (f := g) hpc hqC.isCoCartesianFibration)
  have hends' := isEquivalence_barEnds
    (r := rightModuleOfFunctor.toAlgebra (associativeMonoidal B.proj) f) hp
    (leftModuleOfFunctor.isIsofibration_toAlgebra (q := associativeMonoidal 𝒜.proj)
      (f := 𝟙 (associativeMonoidalTotal 𝒜.proj)) hpc hpc)
  obtain ⟨hR₀, hU, v, huv, hvu⟩ := rightModuleOfFunctor.isEquivalence_fibreSource hp hqB hf
  obtain ⟨hN₁, hV, l, hul, hlu⟩ := leftModuleOfFunctor.isEquivalence_fibreSource hp hqC hg
  have := hR₀
  have := hN₁
  obtain ⟨P₀, hP₀⟩ := IsExteriorProduct.exists_exteriorProduct hqB hf hid
    (IsMonoidalFunctor.id (associativeMonoidal B.proj)) hf
    ((Category.comp_id f).trans (Category.id_comp f).symm)
  obtain ⟨σ, h₁, h₂, hσb, hσP, h₀, h₁₁, h₂₁, hq₁, hq₂, hk₁, hk₂, σ₀, hσ₀, hfst, a₀, ha₀, hsnd⟩ :=
    functorBar.exists_contraction hp hqB hf hP₀
  subst hσ₀
  refine (isStableRelativeTensor_iff hbal).2
    ⟨⟨hEg.1, ?_⟩, hEs, fun Z hZ hZp hZs => ?_⟩
  · obtain ⟨-, hc, hl, S', hS', hcpt', hgen'⟩ := hEg
    exact ⟨hc, hl, ℵ₀, S', Cardinal.isRegular_aleph0, hS', hcpt', hgen'⟩
  have hZc : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K Z :=
    fun K hK => hZp.hasColimitsOfShape hK
  have : Quasicategory (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}) := hEg.1
  obtain ⟨T₂, hT₂⟩ := hqC.exists_isMonoidalProduct
  choose n' F G adjL hL hex hform hGc using hfree
  let F' := fun i : S => F i.1 i.2
  let G' := fun i : S => G i.1 i.2
  let hL' := fun i : S => hL i.1 i.2
  let sec := fun i : S => freeSection (hL' i).1 σ₀
  choose adjB hc₁ hc₂ using fun i : S => (hL' i).exists_barAdjunction
    (r := rightModuleOfFunctor.toAlgebra (associativeMonoidal B.proj) f) (hC := hD') (hD := hD)
  have hFc : ∀ i : S, SSet.PreservesSmallColimits.{w} (hL' i).1.underlying := fun i =>
    (hL' i).preservesSmallColimits_underlying
  have hsec : ∀ i : S, AreNaturallyEquivalent
      (rightModuleOfFunctor.markedSource hf.1 ≫ sec i ≫ barEnds (associativeMonoidal 𝒜.proj)
        (rightModuleOfFunctor.toAlgebra (associativeMonoidal B.proj) f)
        (leftModuleOfFunctor.toAlgebra (associativeMonoidal C.proj) g))
      (lift (𝟙 _) (SSet.const i.1)) := by
    intro i
    obtain ⟨m, ⟨e, he'⟩, hm⟩ :=
      exists_areNaturallyEquivalent_freeSection_barEnds (hf := hf) (hL' i).1 hp
      hqB hqC hg hfst (areNaturallyEquivalent_freeSection_snd (hL' i).1 hg hsnd hqC ha₀ hT₂
        (hform i.1 i.2 hT₂))
    refine hm.trans ?_
    refine AreNaturallyEquivalent.prod_lift (areNaturallyEquivalent_refl _) ?_
    obtain ⟨e₁, he₁⟩ := hul.exists_edge m
    obtain ⟨e₂, he₂⟩ := hul.exists_edge i.1
    exact (areNaturallyEquivalent_const_of_edge e₁ he₁).trans
      ((areNaturallyEquivalent_const_of_edge (e.map l) (he'.map l)).trans
        (areNaturallyEquivalent_const_of_edge e₂ he₂).symm)
  have hU' : ∀ i : S, AreNaturallyEquivalent (sec i ≫ barEnds (associativeMonoidal 𝒜.proj)
      (rightModuleOfFunctor.toAlgebra (associativeMonoidal B.proj) f)
      (leftModuleOfFunctor.toAlgebra (associativeMonoidal C.proj) g))
      (lift v (SSet.const i.1)) := by
    intro i
    have h := (hsec i).comp_left v
    have h' := hvu.comp_right (sec i ≫ barEnds (associativeMonoidal 𝒜.proj)
      (rightModuleOfFunctor.toAlgebra (associativeMonoidal B.proj) f)
      (leftModuleOfFunctor.toAlgebra (associativeMonoidal C.proj) g))
    simp only [Category.assoc, Category.id_comp, CartesianMonoidalCategory.comp_lift,
      Category.comp_id, comp_const] at h h'
    exact h'.symm.trans h
  let UQ : SSet.QCat.{u} := ⟨_, hU⟩
  let TQ : SSet.QCat.{u} := ⟨_, hEg.1⟩
  have hK₀ : ∀ i : S, ∃ K : TQ ⟶ UQ, Nonempty (InfinityCat.Adjunction
      ((ObjectProperty.homMk (σ₀ ≫ (fibre _ _).ι) : UQ ⟶ (⟨_, hD'⟩ : SSet.QCat.{u})) ≫
        (ObjectProperty.homMk (barMap (rightModuleOfFunctor.toAlgebra
          (associativeMonoidal B.proj) f) (F' i).hom (hL' i).1.1) :
            (⟨_, hD'⟩ : SSet.QCat.{u}) ⟶ ⟨_, hD⟩) ≫
          (ObjectProperty.homMk P : (⟨_, hD⟩ : SSet.QCat.{u}) ⟶ TQ)) K) ∧
      ∀ g₁ ∈ (cocontinuousFunctors.{w} UQ.obj Z).obj (op ⦋0⦌),
        (funQCatPre ⟨Z, hZ⟩ K).hom.app _ g₁ ∈
          (cocontinuousFunctors.{w} TQ.obj Z).obj (op ⦋0⦌) := by
    intro i
    obtain ⟨K, ⟨aK⟩, hKc⟩ := exists_rightAdjoint_section (B₀ := UQ) (T := TQ) hbal hBg hBs
      (v := v) ⟨hU, hR₀, _, hvu.symm, huv.symm⟩ hEg hEs (hSc i.1 i.2) (hU' i) hSb hSbdet
      fun x h h' => hcpt x h h'
    refine ⟨K, ⟨?_⟩, hKc ⟨Z, hZ⟩⟩
    have hP' : sec i ≫ (fibre _ _).ι ≫ P = (σ₀ ≫ (fibre _ _).ι) ≫
        barMap (rightModuleOfFunctor.toAlgebra (associativeMonoidal B.proj) f) (F' i).hom
          (hL' i).1.1 ≫ P :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ P) ((freeSection_ι (hL' i).1 σ₀).trans
        (Category.assoc _ _ _).symm)).trans (Category.assoc _ _ _))
    have hP'' : (ObjectProperty.homMk (sec i ≫ (fibre _ _).ι ≫ P) : UQ ⟶ TQ) =
        (ObjectProperty.homMk (σ₀ ≫ (fibre _ _).ι) : UQ ⟶ (⟨_, hD'⟩ : SSet.QCat.{u})) ≫
          (ObjectProperty.homMk (barMap (rightModuleOfFunctor.toAlgebra
            (associativeMonoidal B.proj) f) (F' i).hom (hL' i).1.1) :
              (⟨_, hD'⟩ : SSet.QCat.{u}) ⟶ ⟨_, hD⟩) ≫
            (ObjectProperty.homMk P : (⟨_, hD⟩ : SSet.QCat.{u}) ⟶ TQ) :=
      ObjectProperty.hom_ext _ hP'
    exact cast (congrArg (fun φ => InfinityCat.Adjunction φ K) hP'') aK
  choose K hK₁ hK₂ using hK₀
  have adjK := fun i => (hK₁ i).some
  refine isEquivalence_balancedRestriction_of_sections (N₀ := ⟨_, hM⟩) (N := ⟨_, hN⟩) (B := UQ)
    (T := TQ) (Z := ⟨Z, hZ⟩) hR hr hM₀ hN₀ hbar' hbar hends' hends hZc hbal hgen (μ := P₀)
    (fun e he' => IsExteriorProduct.isInvertibleEdge_app hqB hpc hqB.isCoCartesianFibration hpc
      hP₀ he') hσP h₀ h₁₁ h₂₁ hk₁ hk₂
    (fun H hH => preservesSmallColimits_section_comp hp hqB hf hZc hfst hsnd hH)
    (rightModuleOfFunctor.markedSource hf.1) hS (F := F') (G := G') (fun i => (hL' i).1)
    (fun i => (hL' i).2.1) hFc (fun i => hGc i.1 i.2) (fun i => ?_) adjB adjK hK₂
    fun i w₀ hw₀ => ?_
  · rw [Category.assoc]
    exact hsec i
  · have := isEquivalence_freeSection_fstColours (S := sec i) hqB hf.1
      (areNaturallyEquivalent_freeSection_fst (hL' i).1 hfst)
    let ni : Colours (isOperatorCategory_homotopyIndex C) := (assocColours C).obj
      (HomotopyCategory.mk
        (V := (truncation 2).obj (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{u}))
        ((leftModuleOfFunctor.fibreSource hg.1 0).app _ i.1))
    obtain ⟨uu⟩ : Nonempty (mapHomotopyCategory ((truncation 2).map (sec i)) ⋙
        IsExteriorProduct.sndColours hg.1 ≅ (Functor.const _).obj ni) :=
      nonempty_iso_freeSection_sndColours (S := sec i) hqB hqC hg.1
        (areNaturallyEquivalent_freeSection_snd (hL' i).1 hg hsnd hqC ha₀ hT₂ (hform i.1 i.2 hT₂))
    have : ExactPairing ni (n' i.1 i.2) := (hex i.1 i.2).some
    have := hpc.1
    have : Quasicategory (deltaUnderlying 1 (associativeMonoidal 𝒜.proj) : SSet.{u}) :=
      quasicategory_fibre _ _
    exact IsExteriorProduct.exists_zigzag O hbf hcf hf hg (fun e he' =>
      IsExteriorProduct.isInvertibleEdge_app hqE hpc hqB.isCoCartesianFibration
        hqC.isCoCartesianFibration hP he') (hL' i) (adjB i) (hc₁ i) (hc₂ i) h₀ h₁₁ h₂₁ hq₁ hq₂
      hk₁ hk₂ (fun b => by
        obtain ⟨e, he'⟩ := hsnd.exists_edge b
        let e' : Edge (X := (deltaUnderlying 1 (associativeMonoidal 𝒜.proj) : SSet.{u}))
            ((leftModuleOfFunctor.fibreSource (IsMonoidalFunctor.id _).1 0).app _
              ((fibreSnd (associativeMonoidal 𝒜.proj) f (𝟙 _) _).app _ (σ₀.app _ b))) a₀ :=
          Edge.mk e.edge e.src_eq (e.tgt_eq.trans (const_app_vertex _ _))
        have := (SSet.isInvertibleEdge_iff_isIso_homMk e').1 ((isInvertibleEdge_iff_edge _).1
          (isInvertibleEdge_of_edge_eq (f := e) (f' := e') rfl he'))
        exact leftModuleOfFunctor.nonempty_markedColours_obj_iso_unit _ ha₀
          (asIso (HomotopyCategory.homMk e'.toTruncated)))
      adjg adjp he (n := ni) (n' := n' i.1 i.2) uu (adjK i) w₀ hw₀

end InfinityCat
