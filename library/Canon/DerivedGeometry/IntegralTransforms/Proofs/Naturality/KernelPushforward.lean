import Canon.DerivedGeometry.IntegralTransforms.Proofs.Naturality.CompositeTransform
import Canon.DerivedGeometry.IntegralTransforms.Proofs.Naturality.RestrictedTransform
import Canon.DerivedGeometry.IntegralTransforms.Proofs.Naturality.UnitEvaluation

/-!
# Integral transforms of pushed forward kernels

Let `k : D ⟶ E` be a monoidal functor with a colimit-preserving right adjoint `G`.  The transform
of `k` for `D` over itself is that of the identity after `G`, by the projection formula.
Restricting along `hB : B ⟶ D` and following by the right adjoint of `hC : C ⟶ D` turns this into
the statement that the transform of `G K` for `(hB, hC)` is the transform of `K` for the
composites with `k`.

## Main results

* `IntegralKernel.exists_isIntegralTransform_pushforward`
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp fibreMap
  IsPresentable IsCompactlyGenerated
open InfinityCat InfinityCat.leftModuleOfFunctor InfinityCat.SymmetricMonoidalInfinityCategory

namespace IntegralKernel

/-- The composite of two functors of underlying infinity-categories with right adjoints has one. -/
theorem exists_rightAdjoint_comp {C D E : SSet.{u}} {qC : C ⟶ NDelta.{u} 1}
    {qD : D ⟶ NDelta.{u} 1} {qE : E ⟶ NDelta.{u} 1} {hC : C ⟶ D} {hD : D ⟶ E}
    {h₁ : hC ≫ qD = qC} {h₂ : hD ≫ qE = qD} (h₁₂ : (hC ≫ hD) ≫ qE = qC)
    [hC₀ : Quasicategory (deltaUnderlying 1 qC : SSet.{u})]
    [hD₀ : Quasicategory (deltaUnderlying 1 qD : SSet.{u})]
    [hE₀ : Quasicategory (deltaUnderlying 1 qE : SSet.{u})]
    {G₁ : (⟨_, hD₀⟩ : QCat.{u}) ⟶ ⟨_, hC₀⟩} {G₂ : (⟨_, hE₀⟩ : QCat.{u}) ⟶ ⟨_, hD₀⟩}
    (adj₁ : InfinityCat.Adjunction (ObjectProperty.homMk (fibreMap hC h₁ (NDelta.corolla 1)) :
      (⟨_, hC₀⟩ : QCat.{u}) ⟶ ⟨_, hD₀⟩) G₁)
    (adj₂ : InfinityCat.Adjunction (ObjectProperty.homMk (fibreMap hD h₂ (NDelta.corolla 1)) :
      (⟨_, hD₀⟩ : QCat.{u}) ⟶ ⟨_, hE₀⟩) G₂) :
    ∃ (_ : Quasicategory (deltaUnderlying 1 qC : SSet.{u}))
      (_ : Quasicategory (deltaUnderlying 1 qE : SSet.{u}))
      (G : (deltaUnderlying 1 qE : SSet.{u}) ⟶ deltaUnderlying 1 qC),
      Nonempty (InfinityCat.Adjunction (C := ⟨_, ‹_›⟩) (D := ⟨_, ‹_›⟩)
        (ObjectProperty.homMk (fibreMap (hC ≫ hD) h₁₂ (NDelta.corolla 1)))
        (ObjectProperty.homMk G)) := by
  have e : fibreMap (hC ≫ hD) h₁₂ (NDelta.corolla.{u} 1) =
      fibreMap hC h₁ (NDelta.corolla 1) ≫ fibreMap hD h₂ (NDelta.corolla 1) :=
    (cancel_mono (fibre qE (NDelta.corolla.{u} 1)).ι).1 rfl
  refine ⟨hC₀, hE₀, (G₂ ≫ G₁).hom, ?_⟩
  rw [e]
  exact InfinityCat.Adjunction.nonempty_comp adj₁ adj₂

variable {A C D E : SymmetricMonoidalInfinityCategory.{u}} {B : SSet.{u}}
  {qB : B ⟶ NDelta.{u} 1} {f : associativeMonoidalTotal A.proj ⟶ B}
  {g : associativeMonoidalTotal A.proj ⟶ associativeMonoidalTotal C.proj}
  {hB : B ⟶ associativeMonoidalTotal D.proj}
  {hC : associativeMonoidalTotal C.proj ⟶ associativeMonoidalTotal D.proj}
  {k : associativeMonoidalTotal D.proj ⟶ associativeMonoidalTotal E.proj}

/-- The map to `D` over itself of `B` as tensored over `A` through `f`, where `f ≫ hB` is `a`. -/
theorem exists_moduleMap_self
    {a : associativeMonoidalTotal A.proj ⟶ associativeMonoidalTotal D.proj}
    (hhB : IsMonoidalFunctor qB (associativeMonoidal D.proj) hB) (ha : f ≫ hB = a) :
    ∃ S : leftModuleOfFunctor qB f ⟶ leftModuleOfFunctor (associativeMonoidal D.proj) (𝟙 _),
      S ≫ toAlgebra (associativeMonoidal D.proj) (𝟙 _) = toAlgebra qB f ≫ a ∧
        S ≫ arrow (associativeMonoidal D.proj) (𝟙 _) =
          arrow qB f ≫ (ihom (Δ[1] : SSet.{u})).map hB := by
  subst ha
  obtain ⟨S, hS, hSa⟩ := hhB.exists_moduleMap f
  refine ⟨S ≫ pullback.map (f ≫ hB) (selfTensored.toOperad _) (𝟙 _) (selfTensored.toOperad _)
    (f ≫ hB) (𝟙 _) (𝟙 _) (by simp) (by simp), ?_, ?_⟩
  · rw [Category.assoc, toAlgebra, pullback.lift_fst, ← toAlgebra, reassoc_of% hS]
  · rw [Category.assoc, ← hSa]
    refine congrArg (S ≫ ·) ?_
    rw [arrow, pullback.lift_snd_assoc, Category.comp_id]
    rfl

variable (hgen : IsCompactlyGenerated.{w} (underlying A.proj : SSet.{u}))
  (hdual : ∀ x : (underlying A.proj : SSet.{u}) _⦋0⦌,
    IsCardinalCompact.{w} Cardinal.aleph0 x → IsDualisable A.proj x)
  (hDgen : IsCompactlyGenerated.{w} (underlying D.proj : SSet.{u}))
  (hDdual : ∀ x : (underlying D.proj : SSet.{u}) _⦋0⦌,
    IsCardinalCompact.{w} Cardinal.aleph0 x → IsDualisable D.proj x)

include hgen hdual hDgen hDdual in
/-- **The transform of a pushed forward kernel.** Transforms for `(hB, hC)` after a right adjoint
of `k` are transforms for `(hB ≫ k, hC ≫ k)`. -/
theorem exists_isIntegralTransform_pushforward (hCp : C.IsPresentablySymmetricMonoidal.{w})
    (hDp : D.IsPresentablySymmetricMonoidal.{w}) (hEp : E.IsPresentablySymmetricMonoidal.{w})
    (hqB : IsDeltaMonoidal 1 qB) (hf : IsMonoidalFunctor (associativeMonoidal A.proj) qB f)
    (hg : IsMonoidalFunctor (associativeMonoidal A.proj) (associativeMonoidal C.proj) g)
    (hhB : IsMonoidalFunctor qB (associativeMonoidal D.proj) hB)
    (hhC : IsMonoidalFunctor (associativeMonoidal C.proj) (associativeMonoidal D.proj) hC)
    (hk : IsMonoidalFunctor (associativeMonoidal D.proj) (associativeMonoidal E.proj) k)
    (hgc : SSet.PreservesSmallColimits.{w} (fibreMap g hg.1 (NDelta.corolla 1)))
    (hBc : SSet.PreservesSmallColimits.{w} (fibreMap hB hhB.1 (NDelta.corolla 1)))
    (hkc : SSet.PreservesSmallColimits.{w} (fibreMap k hk.1 (NDelta.corolla 1)))
    [hC₀ : Quasicategory (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{u})]
    [hD₀ : Quasicategory (deltaUnderlying 1 (associativeMonoidal D.proj) : SSet.{u})]
    [hE₀ : Quasicategory (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u})]
    {G₁ : (⟨_, hD₀⟩ : QCat.{u}) ⟶ ⟨_, hC₀⟩}
    (adj₁ : InfinityCat.Adjunction (ObjectProperty.homMk (fibreMap hC hhC.1 (NDelta.corolla 1)) :
      (⟨_, hC₀⟩ : QCat.{u}) ⟶ ⟨_, hD₀⟩) G₁)
    (hG₁ : SSet.PreservesSmallColimits.{w} G₁.hom)
    {G : (⟨_, hE₀⟩ : QCat.{u}) ⟶ ⟨_, hD₀⟩}
    (adj : InfinityCat.Adjunction (ObjectProperty.homMk (fibreMap k hk.1 (NDelta.corolla 1)) :
      (⟨_, hD₀⟩ : QCat.{u}) ⟶ ⟨_, hE₀⟩) G)
    (hG : SSet.PreservesSmallColimits.{w} G.hom)
    {Φ : (deltaUnderlying 1 (associativeMonoidal D.proj) : SSet.{u}) ⟶
      cocontinuousLinearFunctors.{w} (associativeMonoidal A.proj) (toAlgebra qB f)
        (toAlgebra (associativeMonoidal C.proj) g)}
    (hΦ : IsIntegralTransform (associativeMonoidal A.proj) qB f g hB hC hhC.1 Φ)
    (h₁₂ : (hC ≫ k) ≫ associativeMonoidal E.proj = associativeMonoidal C.proj) :
    ∃ Ψ, IsIntegralTransform.{w} (associativeMonoidal A.proj) qB f g (hB ≫ k) (hC ≫ k) h₁₂ Ψ ∧
      AreNaturallyEquivalent (G.hom ≫ Φ) Ψ := by
  have hfg : f ≫ hB = g ≫ hC := hΦ.2.2.2.2.1
  have := A.isSymmetricMonoidal
  have := C.isSymmetricMonoidal
  have := D.isSymmetricMonoidal
  have := E.isSymmetricMonoidal
  let pA := associativeMonoidal A.proj
  let pC := associativeMonoidal C.proj
  let pD := associativeMonoidal D.proj
  let pE := associativeMonoidal E.proj
  have hp := isDeltaMonoidal_associativeMonoidal A.proj
  have hqC := isDeltaMonoidal_associativeMonoidal C.proj
  have hqD := isDeltaMonoidal_associativeMonoidal D.proj
  have hqE := isDeltaMonoidal_associativeMonoidal E.proj
  have hid := IsMonoidalFunctor.id pD
  have hgD : IsMonoidalFunctor pA pD (g ≫ hC) :=
    ⟨hg.comp_proj hhC, fun e he => hhC.2 _ (hg.2 e he)⟩
  -- the projection formula over `D` itself
  obtain ⟨Φk, Φ₁, hΦk, hΦ₁, hk₁⟩ :=
    areNaturallyEquivalent_self hDgen hDdual hDp hEp hk hkc adj hG
  -- restriction along `hB`
  obtain ⟨S, hS, hSa⟩ := exists_moduleMap_self (f := f) hhB hfg
  let Rm : leftModuleOfFunctor pD (g ≫ hC) ⟶ leftModuleOfFunctor pD (𝟙 _) :=
    pullback.map _ _ _ _ (g ≫ hC) (𝟙 _) (𝟙 _) (by simp) (by simp)
  have hRm : Rm ≫ toAlgebra pD (𝟙 _) = toAlgebra pD (g ≫ hC) ≫ g ≫ hC := pullback.lift_fst _ _ _
  have hRma : Rm ≫ arrow pD (𝟙 _) = arrow pD (g ≫ hC) := by
    rw [arrow, pullback.lift_snd_assoc, Category.comp_id]
    rfl
  obtain ⟨Res, hRes⟩ := exists_restriction hqD hp hqD hqB hqD hid hf hid hgD hhB hgD hS hSa
    hRm hRma (Category.comp_id _) hBc
  -- following by the linear right adjoint of `hC`
  obtain ⟨φ, hφa, hM, hN, R, a, ha, hR, -⟩ := exists_moduleMap_rightAdjoint_of_dualisables
    hgen hdual hCp hDp hg hhC hgc adj₁ hG₁
  have hval := IsLinearAdjunction.isRightAdjointValue hp hqC hqD hg hhC hφa ha
  have hκ : a.counit ≫ toAlgebra pD (g ≫ hC) = fst _ _ ≫ toAlgebra pD (g ≫ hC) := ha.2.2.2.1
  let L := cocontinuousPostcomposition.{w} (r := toAlgebra qB f) ha.2.1 hR
  have hL : L ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ (ihom _).map R := rfl
  have step : ∀ {hB' : B ⟶ associativeMonoidalTotal E.proj}
      (Φ₀ : (deltaUnderlying 1 pE : SSet.{u}) ⟶ cocontinuousLinearFunctors.{w} pD
        (toAlgebra pD (𝟙 _)) (toAlgebra pD (𝟙 _))),
      IsIntegralTransform pD pD (𝟙 _) (𝟙 _) k k hk.1 Φ₀ → hB ≫ k = hB' →
      IsIntegralTransform pA qB f g hB' (hC ≫ k) h₁₂ ((Φ₀ ≫ Res) ≫ L) := by
    rintro _ Φ₀ hΦ₀ rfl
    exact isIntegralTransform_comp hp hqC hqD hqE hg hhC hφa a.ι₀_counit a.ι₁_counit hκ hval h₁₂
      (exists_rightAdjoint_comp h₁₂ adj₁ adj)
      (isIntegralTransform_of_restricted hSa hRma hf hgD
        ⟨hhB.comp_proj hk, fun e he => hk.2 _ (hhB.2 e he)⟩
        (hfg.trans (Category.comp_id _).symm) (Category.comp_id _) rfl hΦ₀
        ((Category.assoc _ _ _).trans (congrArg (Φ₀ ≫ ·) hRes)))
      ((Category.assoc _ _ _).trans (congrArg ((Φ₀ ≫ Res) ≫ ·) hL))
  refine ⟨(Φk ≫ Res) ≫ L, step Φk hΦk rfl, ?_⟩
  -- the identity of `D` gives back `Φ`
  have hΦ₂ : IsIntegralTransform pA qB f g (hB ≫ 𝟙 _) (hC ≫ 𝟙 _)
      ((congrArg (· ≫ pD) (Category.comp_id hC)).trans hhC.1) ((Φ₁ ≫ Res) ≫ L) :=
    isIntegralTransform_comp hp hqC hqD hqD hg hhC hφa a.ι₀_counit a.ι₁_counit hκ hval _
      ⟨hC₀, hD₀, G₁.hom, by
        have e : fibreMap (hC ≫ 𝟙 _) ((congrArg (· ≫ pD) (Category.comp_id hC)).trans hhC.1)
            (NDelta.corolla.{u} 1) = fibreMap hC hhC.1 (NDelta.corolla 1) :=
          (cancel_mono (fibre pD (NDelta.corolla.{u} 1)).ι).1
            (congrArg ((fibre pC (NDelta.corolla.{u} 1)).ι ≫ ·) (Category.comp_id hC))
        rw [e]
        exact ⟨adj₁⟩⟩
      (isIntegralTransform_of_restricted hSa hRma hf hgD
        ⟨(congrArg (· ≫ pD) (Category.comp_id hB)).trans hhB.1,
          fun e he => hid.2 _ (hhB.2 e he)⟩
        (hfg.trans (Category.comp_id _).symm) (Category.comp_id _) rfl hΦ₁
        ((Category.assoc _ _ _).trans (congrArg (Φ₁ ≫ ·) hRes)))
      ((Category.assoc _ _ _).trans (congrArg ((Φ₁ ≫ Res) ≫ ·) hL))
  have key : ∀ {b : B ⟶ associativeMonoidalTotal D.proj}
      {c : associativeMonoidalTotal C.proj ⟶ associativeMonoidalTotal D.proj} (h : c ≫ pD = pC)
      (Ψ : (deltaUnderlying 1 pD : SSet.{u}) ⟶ cocontinuousLinearFunctors.{w} pA
        (toAlgebra qB f) (toAlgebra pC g)), b = hB → c = hC →
      IsIntegralTransform pA qB f g b c h Ψ → AreNaturallyEquivalent Φ Ψ := by
    rintro b c h Ψ rfl rfl hΨ
    exact hΦ.areNaturallyEquivalent hp hqB hqC hqD hΨ
  have huniq := key _ _ (Category.comp_id hB) (Category.comp_id hC) hΦ₂
  have := (isIsofibration_toAlgebra (f := g) hp.isCoCartesianFibration
    hqC.isCoCartesianFibration).2.2.1
  have : Quasicategory (cocontinuousLinearFunctors.{w} pA (toAlgebra qB f) (toAlgebra pC g) :
      SSet.{u}) :=
    quasicategory_linearFunctorsOn (p := pA) (r := toAlgebra qB f) (s := toAlgebra pC g) fun F =>
      ∃ h : IsLinearFunctor pA (toAlgebra qB f) (toAlgebra pC g) F,
        SSet.PreservesSmallColimits.{w} h.underlying
  refine (huniq.comp_left G.hom).trans ?_
  refine (congrArg₂ AreNaturallyEquivalent ?_ (Category.assoc _ _ _).symm).mp
    (hk₁.comp_right (Res ≫ L)).symm
  simp only [Category.assoc]

end IntegralKernel
