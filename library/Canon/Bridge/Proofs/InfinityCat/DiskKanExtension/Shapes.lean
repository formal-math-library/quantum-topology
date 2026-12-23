/-
Shapes along which a ⊗-presentable symmetric monoidal infinity-category keeps colimits.
-/
import Canon.Bridge.Proofs.InfinityCat.CofinalColimits
import Canon.Bridge.Proofs.InfinityCat.DiskKanExtension.ProductColimits
import Canon.Bridge.Proofs.InfinityCat.GoodBridge.Straightened
import Canon.InfinityCat.TensorPresentable
import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.LeftTensored

/-!
# Shapes along which a ⊗-presentable infinity-category keeps colimits

A small-cofinal shape is a weakly contractible simplicial set with a small right anodyne part.
In the straightening of a symmetric monoidal infinity-category whose underlying infinity-category
has small colimits and whose tensor product keeps them in one variable, diagrams on such shapes
have colimits kept by tensoring with an object, and the shapes are closed under finite products.

See more: Lurie, *Higher topos theory*, Proposition 4.1.1.8; *Higher algebra*, Remark 4.8.1.24.

## Main definitions and results

* `InfinityCat.Rectification.IsSmallContractibleShape`
* `InfinityCat.Rectification.exists_isColimitCylinder_underlying`
* `InfinityCat.Rectification.isGoodShapes_isSmallContractibleShape`
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

noncomputable section

namespace SSet

variable {K X : SSet.{u}}

/-- Over a shape that is cofinal over the point constant cylinders are colimit cylinders. -/
theorem IsCofinal.isColimitCylinder_const [Quasicategory X] (hK : IsCofinal (toPt_o K))
    (x : X _⦋0⦌) : IsColimitCylinder (const x : K ⊗ Δ[1] ⟶ X) x := by
  have hpt : IsColimitCylinder (const x : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ X) x := by
    let H : Homotopy (const x : (Δ[0] : SSet.{u}) ⟶ X) (const x) :=
      Homotopy.ofCylinder (const x) (comp_const _ _) (comp_const _ _)
    exact ⟨const x, H, rfl, isColimitCocone_ofHomotopy_of_isTerminal stdSimplex.isTerminalObj₀ H
      (stdSimplex.objEquiv.symm (𝟙 _)) (isEquivalenceEdge_of_edge_eq (e := Edge.id x)
        (congrArg (fun a => X.map (Quiver.Hom.op a) x) (Subsingleton.elim _ _))
        ⟨{ inv := Edge.id x, homInvId := Edge.CompStruct.idComp _,
           invHomId := Edge.CompStruct.idComp _ }⟩)⟩
  have h := (hK.isColimitCylinder_precomp_iff (comp_const _ _)).2 hpt
  rwa [comp_const] at h

end SSet

namespace InfinityCat

variable {K X Y : SSet.{u}}

/-- A quasicategory with the colimit cocones of small diagrams has their colimit cylinders. -/
theorem exists_isColimitCylinder_of_exists_isColimitCocone [Quasicategory X] {p : K ⟶ X}
    (h : ∃ c : (SSet.coconeSpace p) _⦋0⦌, SSet.IsColimitCocone c) :
    ∃ k z, ι₀ ≫ k = p ∧ IsColimitCylinder k z :=
  h.elim fun c hc ↦ ⟨_, _, ι₀_coconeCylinder c,
    isColimitCocone_iff_isColimitCylinder.1 (isColimitCocone_of_sset hc)⟩

/-- A functor that keeps the colimit cocones of small diagrams keeps their colimit cylinders. -/
theorem isColimitCylinder_comp_of_preservesSmallColimits [Quasicategory X] [Quasicategory Y]
    {G : X ⟶ Y} (hG : SSet.PreservesSmallColimits.{w} G) (hK : ∀ m, Small.{w} (K.obj m))
    {k : K ⊗ Δ[1] ⟶ X} {z : X _⦋0⦌} (hk : IsColimitCylinder k z) :
    IsColimitCylinder (k ≫ G) (G.app _ z) := by
  have hk' := isColimitCocone_iff_isColimitCylinder.2 hk
  obtain ⟨c, hc₁, hc₂⟩ := exists_coconeCylinder_eq k z rfl hk'.1
  have hc : IsColimitCocone (coconeCylinder c) (coconeApex c) := by rw [hc₁, hc₂]; exact hk'
  have h := isColimitCocone_iff_isColimitCylinder.1 (isColimitCocone_of_sset
    ((mapsToColimit_iff G c).1 (hG K hK _ c hc.sset)))
  rwa [coconeCylinder_coconeSpaceMap, coconeApex_coconeSpaceMap, hc₁, hc₂] at h

namespace Rectification

/-- A weakly contractible shape with a small right anodyne part. -/
def IsSmallContractibleShape (K : SSet.{u + 1}) : Prop :=
  (∃ (K' : SSet.{u + 1}) (i : K' ⟶ K), (∀ m, Small.{u} (K'.obj m)) ∧ SSet.rightAnodyne i) ∧
    SSet.IsCofinal (toPt_o K)

/-- A finite product of weakly contractible shapes with small right anodyne parts is one. -/
theorem IsSmallContractibleShape.pi {n : ℕ} (L : Fin n → SSet.{u + 1})
    (h : ∀ i, IsSmallContractibleShape (L i)) : IsSmallContractibleShape (∏ᶜ L) := by
  choose K' g hs hg using fun i ↦ (h i).1
  refine ⟨⟨∏ᶜ K', Limits.Pi.map g, fun m ↦ ?_, rightAnodyne_piMap g hg⟩, ?_⟩
  · have := fun i ↦ hs i m
    exact small_of_injective (f := fun x i ↦ (Pi.π K' i).app m x) fun x y e ↦
      Concrete.isLimit_ext _ (isLimitOfPreserves ((evaluation _ _).obj m) (productIsProduct K')) x y
        fun ⟨j⟩ ↦ congrFun e j
  · have he : toPt_o (∏ᶜ L) = Limits.Pi.map (fun i ↦ toPt_o (L i)) ≫ toPt_o _ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    have : IsIso (toPt_o (∏ᶜ fun _ : Fin n ↦ (Δ[0] : SSet.{u + 1}))) :=
      ⟨Pi.lift fun _ ↦ 𝟙 _, Pi.hom_ext _ _ fun _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _,
        stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    rw [he]
    exact (SSet.IsCofinal.piMap _ fun i ↦ (h i).2).comp (isCofinal_of_rightAnodyne (rightAnodyne.of_isIso _))

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} (hq : IsSymmetricMonoidal q)

/-- Tensoring with an object keeps the colimits of small diagrams when the tensor functors of the
infinity-category keep them. -/
theorem tensorPreserves_of_small
    (hten : ∀ (y : (underlying q : SSet.{u + 1}) _⦋0⦌)
      (G : (underlying q : SSet.{u + 1}) ⟶ underlying q),
      IsCompatibleWithColimitsOfShape.IsTensorFunctor q (NFin.rho 2) (NFin.fold 2) 1
          (fun _ => y) G →
        SSet.PreservesSmallColimits.{u} G)
    {K : SSet.{u + 1}} (hK : ∀ m, Small.{u} (K.obj m)) :
    (symmetricMonoidal hq).TensorPreserves K := by
  intro P hP y d k z _ hk
  have := (symmetricMonoidal hq).isQuasicategory
  have hc := hq.isCoCartesianFibration
  have := hc.1
  have : ∀ m, Quasicategory (fibre q (NFin.pt m) : SSet.{u + 1}) := fun m => quasicategory_fibre q _
  obtain ⟨hε, hnat⟩ := comparison_straighten hq
  let ε : ∀ m, (symmetricMonoidal hq).diagram.obj (Canon.SegalGamma.mk m) ⟶ (fibre q (NFin.pt m) : SSet.{u + 1}) :=
    fun m => evalFibre q (FinPtd.of.{u + 1} m)
  have hε : ∀ m, IsCategoricalEquivalence_o (ε m) := hε
  obtain ⟨F, hF, -, -, G₀, hG₀, hG⟩ := hq.segal 2
  obtain ⟨T, hT⟩ := hc.exists_isAssociatedFunctor (NFin.fold 2)
  have hρ : ∀ i, AreNaturallyEquivalent ((symmetricMonoidal hq).projMap i ≫ ε 1) (ε 2 ≫ F i) :=
    fun i => hnat (Canon.SegalGamma.proj 2 i) (F i) (hF i)
  have hfold : AreNaturallyEquivalent ((symmetricMonoidal hq).tensor ≫ ε 1) (ε 2 ≫ T) :=
    hnat ⟨fun _ => some 0⟩ T hT
  let y' : (fibre q (NFin.pt 1) : SSet.{u + 1}) _⦋0⦌ := (ε 1).app _ y
  let L : (fibre q (NFin.pt 1) : SSet.{u + 1}) ⟶ fibre q (NFin.pt 2) :=
    Pi.lift ![SSet.const y', 𝟙 _] ≫ G₀
  have hL : ∀ i, AreNaturallyEquivalent (L ≫ F i) (![SSet.const y', 𝟙 _] i) := fun i => by
    simpa [L] using (hG.comp_right (Pi.π _ i)).comp_left (Pi.lift ![SSet.const y', 𝟙 _])
  have hpres := hten y' (L ≫ T) ⟨F, T, L, hF, hT, rfl, hL 1, fun j => by
    obtain ⟨j, hj⟩ := j
    obtain rfl : j = 0 := by omega
    exact hL 0⟩
  let a : (symmetricMonoidal hq).underlying ⟶ (symmetricMonoidal hq).diagram.obj (Canon.SegalGamma.mk 2) := lift (SSet.const y) (𝟙 _) ≫ P
  have hcomp : AreEquivalentMaps (a ≫ ε 2 ≫ Pi.lift F)
      (ε 1 ≫ Pi.lift ![SSet.const y', 𝟙 _]) := by
    refine .pi fun i => ?_
    obtain ⟨Hi, hHi⟩ := areNaturallyEquivalent_iff.1 (hρ i)
    have hi : AreEquivalentMaps (a ≫ ε 2 ≫ F i) ((a ≫ (symmetricMonoidal hq).projMap i) ≫ ε 1) :=
      ((AreEquivalentMaps.of_homotopy Hi hHi).symm.precomp a).trans
        (.of_eq (Category.assoc _ _ _).symm)
    simp only [Category.assoc, Pi.lift_π]
    refine hi.trans ?_
    fin_cases i
    · refine ((hP.1.precomp (lift (SSet.const y) (𝟙 _))).postcomp (ε 1)).trans ?_ |> fun h =>
        (AreEquivalentMaps.of_eq (by simp [a])).trans h
      exact .of_eq (by simp [y', const_comp, comp_const])
    · refine ((hP.2.precomp (lift (SSet.const y) (𝟙 _))).postcomp (ε 1)).trans ?_ |> fun h =>
        (AreEquivalentMaps.of_eq (by simp [a])).trans h
      exact .of_eq (by simp)
  obtain ⟨K₁, hK₁⟩ := areNaturallyEquivalent_iff.1 hfold
  obtain ⟨K₂, hK₂⟩ := areNaturallyEquivalent_iff.1 hG₀
  have e : AreEquivalentMaps ((lift (SSet.const y) (𝟙 _) ≫ P ≫ (symmetricMonoidal hq).tensor) ≫ ε 1)
      (ε 1 ≫ L ≫ T) := by
    refine AreEquivalentMaps.trans (.of_eq (by simp [a]))
      (((AreEquivalentMaps.of_homotopy K₁ hK₁).precomp a).trans ?_)
    refine (((AreEquivalentMaps.of_homotopy K₂ hK₂).postcomp T).precomp (a ≫ ε 2)).trans ?_ |>
      fun h => (AreEquivalentMaps.of_eq (by simp [a])).trans h
    refine AreEquivalentMaps.trans (.of_eq (by simp [a])) ((hcomp.postcomp (G₀ ≫ T)).trans
      (.of_eq (by simp [L])))
  obtain ⟨H, eH, -⟩ := hk.exists_homotopy
  have h₁ : ι₁ ≫ k = SSet.const z := eH ▸ H.h₁
  have hkε := (isColimitCylinder_comp_iff_of_isCategoricalEquivalence (hε 1) h₁).2 hk
  have himg := isColimitCylinder_comp_of_preservesSmallColimits hpres hK hkε
  refine (isColimitCylinder_comp_iff_of_isCategoricalEquivalence (hε 1)
    (by rw [← Category.assoc, h₁, SSet.const_comp])).1 ?_
  rw [Category.assoc]
  refine (IsColimitCylinder.comp_iff_of_equivalent h₁ e).2 ?_
  rwa [← Category.assoc]

/-- Tensoring with an object keeps colimits along shapes with small right anodyne parts. -/
theorem tensorPreserves_of_rightAnodyne {S : Canon.SymmetricMonoidalQuasicategory.{u}}
    {K' K : SSet.{u}} {i : K' ⟶ K} (hi : SSet.rightAnodyne i) (h : S.TensorPreserves K') :
    S.TensorPreserves K := by
  intro P hP y d k z _ hk
  have := S.isQuasicategory
  have : Mono i := rightAnodyne_le_monomorphisms _ hi
  obtain ⟨H, eH, -⟩ := hk.exists_homotopy
  have h₁ : ι₁ ≫ k = SSet.const z := eH ▸ H.h₁
  refine (IsColimitCylinder.precomp_iff_rightAnodyne
    (by rw [← Category.assoc, h₁, SSet.const_comp]) i hi).1 ?_
  rw [← Category.assoc]
  exact h P hP y _ _ z rfl ((IsColimitCylinder.precomp_iff_rightAnodyne h₁ i hi).2 hk)

/-- Diagrams on shapes with small right anodyne parts have colimits in the underlying value of
the straightening when the underlying infinity-category has small colimits. -/
theorem exists_isColimitCylinder_underlying
    (hcol : ∀ (K : SSet.{u + 1}), (∀ m, Small.{u} (K.obj m)) →
      ∀ p : K ⟶ (underlying q : SSet.{u + 1}),
        ∃ c : (SSet.coconeSpace p) _⦋0⦌, SSet.IsColimitCocone c)
    {K : SSet.{u + 1}} (hK : IsSmallContractibleShape K)
    (d : K ⟶ (symmetricMonoidal hq).underlying) :
    ∃ k z, ι₀ ≫ k = d ∧ IsColimitCylinder k z := by
  obtain ⟨⟨K', i, hs, hi⟩, -⟩ := hK
  let S := symmetricMonoidal hq
  have := S.isQuasicategory
  have := hq.isCoCartesianFibration.1
  have : Quasicategory (fibre q (NFin.pt 1) : SSet.{u + 1}) := quasicategory_fibre q _
  have : Mono i := rightAnodyne_le_monomorphisms _ hi
  let ε : S.underlying ⟶ (fibre q (NFin.pt 1) : SSet.{u + 1}) :=
    evalFibre q (FinPtd.of.{u + 1} 1)
  have hε : IsCategoricalEquivalence_o ε := (comparison_straighten hq).1 1
  obtain ⟨k', z', e₀, hk'⟩ := exists_isColimitCylinder_of_exists_isColimitCocone
    (X := (fibre q (NFin.pt 1) : SSet.{u + 1})) (hcol K' hs ((i ≫ d) ≫ ε))
  obtain ⟨H', eH', -⟩ := hk'.exists_homotopy
  obtain ⟨k, z, hk₀, hk₁, L, e, hL, he, hLe⟩ := exists_cylinder_of_homotopy
    hε.hasHomotopyLifts (i ≫ d) (eH' ▸ H'.h₁)
    (Homotopy.ofCylinder (Homotopy.constant ((i ≫ d) ≫ ε)).h (Homotopy.constant _).h₀
      ((Homotopy.constant _).h₁.trans e₀.symm))
    fun x => isEquivalenceEdge_of_edge_eq (e := (Homotopy.constant ((i ≫ d) ≫ ε)).track x) rfl
      (Homotopy.isInvertible_constant ((i ≫ d) ≫ ε) x)
  have hk := (isColimitCylinder_comp_iff_of_isCategoricalEquivalence hε hk₁).1
    ((IsColimitCylinder.iff_of_homotopy L hL e he hLe).2 hk')
  obtain ⟨k₂, hk₂₀, hk₂₁, hk₂⟩ := exists_cylinder_extension_rightAnodyne i hi d hk₀ hk₁
  exact ⟨k₂, z, hk₂₀, (IsColimitCylinder.precomp_iff_rightAnodyne hk₂₁ i hi).1 (hk₂ ▸ hk)⟩

/-- The weakly contractible shapes with small right anodyne parts are good for the straightening
of an infinity-category whose tensor functors keep small colimits. -/
theorem isGoodShapes_isSmallContractibleShape
    (hten : ∀ (y : (underlying q : SSet.{u + 1}) _⦋0⦌)
      (G : (underlying q : SSet.{u + 1}) ⟶ underlying q),
      IsCompatibleWithColimitsOfShape.IsTensorFunctor q (NFin.rho 2) (NFin.fold 2) 1
          (fun _ => y) G →
        SSet.PreservesSmallColimits.{u} G) :
    (symmetricMonoidal hq).IsGoodShapes IsSmallContractibleShape.{u} where
  const hK _ x := by
    have := (symmetricMonoidal hq).isQuasicategory
    exact hK.2.isColimitCylinder_const x
  tensor hK := by
    obtain ⟨⟨K', i, hs, hi⟩, -⟩ := hK
    exact tensorPreserves_of_rightAnodyne hi (tensorPreserves_of_small hq hten hs)
  prod L hL := IsSmallContractibleShape.pi L hL

end Rectification

end InfinityCat
