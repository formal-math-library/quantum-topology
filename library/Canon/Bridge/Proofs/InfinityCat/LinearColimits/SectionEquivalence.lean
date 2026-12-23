import Canon.Bridge.Proofs.InfinityCat.BarContraction.FullyFaithful
import Canon.Bridge.Proofs.InfinityCat.LinearColimits.BarMap
import Canon.Bridge.Proofs.InfinityCat.LinearColimits.FreeBalancedGeneration
import Canon.Bridge.Proofs.InfinityCat.LinearColimits.RestrictionColimits
import Canon.Bridge.Proofs.InfinityCat.LinearColimits.RestrictionEquivalence
import Canon.Lemmas.InfinityCat.SmallColimits

/-!
# Relative tensor products recognised on a contracted bar construction

Let the bar construction of `M` and `N₀` over `A` contract onto `B` by a section `σ₀`, and let
linear adjunctions join `N₀` to `N`, the sections they give generating `N`.  A balanced functor `P`
out of the bar construction of `M` and `N` whose values generate its target is then universal
among balanced functors into a cocomplete quasicategory as soon as its restrictions to the
sections have right adjoints and the transposes of the zigzags are invertible.

See more: Ben-Zvi–Francis–Nadler, proof of Theorem 4.7.

## Main results

* `InfinityCat.isEquivalence_balancedRestriction_of_sections`.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

variable {A M : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {N₀ N B T Z : SSet.QCat.{u}}
  {l₀ : N₀.obj ⟶ A} {l : N.obj ⟶ A}
  [hD' : Quasicategory (pullback r l₀)] [hD : Quasicategory (pullback r l)]
  [Quasicategory (tensoredUnderlying p r : SSet.{u})]
  [Quasicategory (tensoredUnderlying p l₀ : SSet.{u})]
  [Quasicategory (tensoredUnderlying p l : SSet.{u})]

/-- **Relative tensor products recognised on a contracted bar construction.** -/
theorem isEquivalence_balancedRestriction_of_sections
    (hR : IsCoCartesianFibration (r ≫ p))
    (hr : ∀ e, IsCoCartesianEdge (r ≫ p) e → IsCoCartesianEdge p (r.app _ e))
    (hl₀ : IsLeftTensored p l₀) (hl : IsLeftTensored p l)
    (hbar' : IsCoCartesianFibration (barToBase p r l₀))
    (hbar : IsCoCartesianFibration (barToBase p r l))
    (hends' : IsEquivalence (barEnds p r l₀)) (hends : IsEquivalence (barEnds p r l))
    (hZ : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K Z.obj)
    {P : pullback r l ⟶ T.obj} (hP : IsBalancedCocontinuous.{w} p r l P)
    (hgen : GeneratesUnderColimits (fun K : SSet.{u} => ∀ n, Small.{w} (K.obj n))
      {t | ∃ (k : (pullback r l) _⦋0⦌) (e : Edge (P.app _ k) t), IsInvertibleEdge e})
    {σ₀ : B.obj ⟶ (fibre (barToBase p r l₀) (NDelta.pt fun _ => ⦋0⦌) : SSet.{u})}
    {μ : pullback r l₀ ⟶ B.obj}
    (hμ : ∀ e, IsCoCartesianEdge (barToBase p r l₀) e →
      IsInvertibleEdge (Edge.mk' (μ.app _ e)))
    (hσμ : AreNaturallyEquivalent ((σ₀ ≫ (fibre _ _).ι) ≫ μ) (𝟙 _))
    {h₁ h₂ : pullback r l₀ ⊗ Δ[1] ⟶ pullback r l₀} (h₀ : ι₀ ≫ h₁ = ι₀ ≫ h₂) (h₁₁ : ι₁ ≫ h₁ = 𝟙 _)
    (h₂₁ : ι₁ ≫ h₂ = μ ≫ σ₀ ≫ (fibre _ _).ι)
    (hk₁ : ∀ v, IsCoCartesianEdge (barToBase p r l₀)
      (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ h₁)))
    (hk₂ : ∀ v, IsCoCartesianEdge (barToBase p r l₀)
      (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ h₂)))
    (hσc : ∀ H : pullback r l₀ ⟶ Z.obj, IsBalancedCocontinuous.{w} p r l₀ H →
      SSet.PreservesSmallColimits.{w} (σ₀ ≫ (fibre _ _).ι ≫ H))
    (w₀ : (tensoredUnderlying p r : SSet.{u}) ⟶ B.obj)
    {S : Set ((tensoredUnderlying p l : SSet.{u}) _⦋0⦌)} [Small.{w} S]
    (hS : GeneratesUnderColimits (fun K : SSet.{u} => ∀ n, Small.{w} (K.obj n)) S)
    {F : S → (N₀ ⟶ N)} {G : S → (N ⟶ N₀)}
    (hF : ∀ i, IsLinearFunctor p l₀ l (F i).hom) (hG : ∀ i, IsLinearFunctor p l l₀ (G i).hom)
    (hFc : ∀ i, SSet.PreservesSmallColimits.{w} (hF i).underlying)
    (hGc : ∀ i, SSet.PreservesSmallColimits.{w} (hG i).underlying)
    (hs : ∀ i : S, AreNaturallyEquivalent
      ((w₀ ≫ σ₀ ≫ fibreMap (barMap r (F i).hom (hF i).1) (barMap_barToBase (F i).hom (hF i).1) _) ≫
        barEnds p r l) (lift (𝟙 _) (SSet.const i.1)))
    (adj : ∀ i, Adjunction (C := ⟨pullback r l₀, hD'⟩) (D := ⟨pullback r l, hD⟩)
      (ObjectProperty.homMk (barMap r (F i).hom (hF i).1))
      (ObjectProperty.homMk (barMap r (G i).hom (hG i).1)))
    {K : S → (T ⟶ B)}
    (adjK : ∀ i, Adjunction
      ((ObjectProperty.homMk (σ₀ ≫ (fibre _ _).ι) : B ⟶ (⟨_, hD'⟩ : SSet.QCat.{u})) ≫
        (ObjectProperty.homMk (barMap r (F i).hom (hF i).1) :
          (⟨_, hD'⟩ : SSet.QCat.{u}) ⟶ ⟨_, hD⟩) ≫
          (ObjectProperty.homMk P : (⟨_, hD⟩ : SSet.QCat.{u}) ⟶ T)) (K i))
    (hK : ∀ i, ∀ g ∈ (cocontinuousFunctors.{w} B.obj Z.obj).obj (op ⦋0⦌),
      (funQCatPre Z (K i)).hom.app _ g ∈ (cocontinuousFunctors.{w} T.obj Z.obj).obj (op ⦋0⦌))
    (hzig : ∀ i, ∀ v ∈ (fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌)).obj (op ⦋0⦌),
      ∃ (b : B.obj _⦋0⦌) (x : (pullback r l₀) _⦋0⦌)
        (e₀ : Edge x ((σ₀ ≫ (fibre _ _).ι).app _ b))
        (e₁ : Edge x ((barMap r (G i).hom (hG i).1).app _ v))
        (θ : Edge ((σ₀ ≫ (fibre _ _).ι ≫ barMap r (F i).hom (hF i).1 ≫ P).app _ b) (P.app _ v)),
      (IsCoCartesianEdge (barToBase p r l₀) e₀.edge ∧
        IsCoCartesianEdge (barToBase p r l₀) e₁.edge) ∧
      HomotopyCategory.homMk (e₁.map (barMap r (F i).hom (hF i).1 ≫ P)).toTruncated ≫
          HomotopyCategory.homMk ((TwoCells.componentEdge
            (f := (ObjectProperty.homMk (barMap r (G i).hom (hG i).1) :
              (⟨_, hD⟩ : SSet.QCat.{u}) ⟶ ⟨_, hD'⟩) ≫
                (ObjectProperty.homMk (barMap r (F i).hom (hF i).1) :
                  (⟨_, hD'⟩ : SSet.QCat.{u}) ⟶ ⟨_, hD⟩))
            (g := 𝟙 (⟨_, hD⟩ : SSet.QCat.{u})) (adj i).counit
            (adj i).ι₀_counit (adj i).ι₁_counit v).map P).toTruncated =
        HomotopyCategory.homMk (e₀.map (barMap r (F i).hom (hF i).1 ≫ P)).toTruncated ≫
          HomotopyCategory.homMk θ.toTruncated ∧
      IsIso ((adjK i).homotopyCategoryAdjunction.unit.app (HomotopyCategory.mk b) ≫
        HomotopyCategory.homMk (θ.map (K i).hom).toTruncated)) :
    IsEquivalence (balancedRestriction hP Z.obj) := by
  have := Z.property
  have := T.property
  let SB : Set ((funQCat B.obj Z).obj _⦋0⦌) :=
    {x | SSet.PreservesSmallColimits.{w} ((homVertexEquiv B.obj Z.obj).symm x)}
  let SD' : Set ((funQCat (pullback r l₀) Z).obj _⦋0⦌) :=
    {x | IsBalancedCocontinuous.{w} p r l₀ ((homVertexEquiv _ Z.obj).symm x)}
  let σ : B ⟶ (⟨_, hD'⟩ : SSet.QCat.{u}) := ObjectProperty.homMk (σ₀ ≫ (fibre _ _).ι)
  let Fb (i : S) : (⟨_, hD'⟩ : SSet.QCat.{u}) ⟶ ⟨_, hD⟩ :=
    ObjectProperty.homMk (barMap r (F i).hom (hF i).1)
  let Gb (i : S) : (⟨_, hD⟩ : SSet.QCat.{u}) ⟶ ⟨_, hD'⟩ :=
    ObjectProperty.homMk (barMap r (G i).hom (hG i).1)
  have hσ : ∀ x ∈ SD', (funQCatPre Z σ).hom.app _ x ∈ SB := fun x hx => by
    show SSet.PreservesSmallColimits.{w} ((σ₀ ≫ (fibre _ _).ι) ≫ (homVertexEquiv _ Z.obj).symm x)
    rw [Category.assoc]
    exact hσc _ hx
  have hFS : ∀ i g,
      IsBalancedCocontinuous.{w} p r l ((homVertexEquiv (pullback r l) Z.obj).symm g) →
      (funQCatPre Z (Fb i)).hom.app _ g ∈ SD' := fun i g hg =>
    hg.comp_barMap hR hr hl₀ hl (hF i) (hFc i)
  have hGS : ∀ i, ∀ g ∈ SD', IsBalancedCocontinuous.{w} p r l
      ((homVertexEquiv (pullback r l) Z.obj).symm ((funQCatPre Z (Gb i)).hom.app _ g)) :=
    fun i g hg => IsBalancedCocontinuous.comp_barMap hR hr hl hl₀ (hG i) (hGc i) hg
  have hX : SSet.IsCocomplete.{w} (cocontinuousFunctors.{w} T.obj Z.obj : SSet.{u}) := by
    rw [cocontinuousFunctors_eq_colimitPreserving]
    exact isCocomplete_of_hasColimitsOfShape fun K hK q => by
      obtain ⟨h, x, hq, hh, -⟩ := exists_isColimitCocone_colimitPreserving (hZ K hK) q
      exact ⟨h, x, hq, hh⟩
  refine isEquivalence_balancedRestriction_of_free (σ := σ) (F := Fb) (G := Gb) hP hbar hX
    (preservesSmallColimits_balancedRestriction hbar hZ hP)
    (isConservative_balancedRestriction hP hgen fun _ hs => hs) adj adjK hσ ?_ hFS hGS
    (fun i g hg => hK i g ((mem_cocontinuousFunctors_iff g).2 hg)) ?_ ?_
  · exact isFullyFaithful_fullQCatMap_pre (D := ⟨_, hD'⟩) (B := B) (E := Z) (σ := σ)
      (μ := μ) (q := barToBase p r l₀) hμ hσμ h₀ h₁₁ h₂₁ hk₁ hk₂
      (fun x hx => hx.1) hσ
  · intro i v hv
    obtain ⟨b, x, e₀, e₁, θ, ⟨hc₀, hc₁⟩, heq, hiso⟩ := hzig i v hv
    exact ⟨b, x, e₀, e₁, θ, fun y hy => ⟨isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl
      (hy.1 _ hc₀), isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hy.1 _ hc₁)⟩, heq, hiso⟩
  · refine mem_smallColimitClosure_free_balancedFunctors hbar hends hZ ?_ adj hFS hGS ?_
    · intro d
      obtain ⟨h, x, hd, hh, -⟩ := exists_isColimitCocone_balancedFunctors hbar' hends' hZ
        small_natNerve d
      exact ⟨h, x, hd, hh⟩
    · intro x y e he
      refine isInvertibleEdge_balancedFunctors_of_pre hbar hends hZ hS
        (s := fun i => w₀ ≫ σ₀ ≫
          fibreMap (barMap r (F i).hom (hF i).1) (barMap_barToBase (F i).hom (hF i).1) _)
        hs e fun i => ?_
      exact isInvertibleEdge_of_edge_eq
        (f := (e.map ((balancedFunctors.{w} p r l Z.obj).ι ≫
          (funQCatPre Z (Fb i)).hom)).map
            ((MonoidalClosed.pre (w₀ ≫ σ₀ ≫ (fibre _ _).ι)).app Z.obj)) rfl ((he i).map _)

end InfinityCat
