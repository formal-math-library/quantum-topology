import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothInvariance
import Canon.Lemmas.DerivedGeometry.SmoothDescent.ProductModulesExtension
import Canon.Lemmas.DerivedGeometry.SmoothPoints.RelatedClasses
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.LevelBundle
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.LevelFlat
import Canon.Lemmas.DerivedGeometry.SupportConditions.LevelClasses
import Canon.Lemmas.InfinityCat.SegalConservative

/-!
# The edges of the levels are flat out of the one-point set

Let dg points at the levels of a smooth point be naturally equivalent to the levels, and let their
algebras be joined to the semifree models of the levels of a retraction and a second map.  Along a
map out of the one-point set the maps of algebras at both ends are flat: the levels map smoothly
out of the point, and the models are flat where the middle and third algebras map flatly.

## Main results

* `DerivedGeometry.Prestack.isSmooth_edge_of_areNaturallyEquivalent`: smooth edges move along
  natural equivalences.
* `DerivedGeometry.SupportConditions.isFlatMap_levelEdges`: both ends are flat.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open InfinityCat.MapEdge (component)
open SSet.Truncated.HomotopyCategory (homMk)
open DerivedGeometry.tuplePower (SmallIndex singleton)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {W : Prestack k}

/-- **Smooth edges move along natural equivalences.** -/
theorem isSmooth_edge_of_areNaturallyEquivalent {K : SSet.{u + 1}} {F G : K ⟶ W.points}
    (h : AreNaturallyEquivalent F G) {x y : K _⦋0⦌} (e : Edge x y)
    (he : animatedAlgebras.IsSmooth (W.proj.app _ (e.map F).edge)) :
    animatedAlgebras.IsSmooth (W.proj.app _ (e.map G).edge) := by
  have := animatedAlgebras.quasicategory k
  have := W.quasicategory_points
  obtain ⟨H, h₀, h₁, hH⟩ := h
  have k₀ : ι₀ ≫ H ≫ W.proj = F ≫ W.proj := by rw [← Category.assoc, h₀]
  have k₁ : ι₁ ≫ H ≫ W.proj = G ≫ W.proj := by rw [← Category.assoc, h₁]
  have hc : ∀ z, IsInvertibleEdge (component (H ≫ W.proj) k₀ k₁ z) := fun z => by
    refine isInvertibleEdge_of_edge_eq (f := (component H h₀ h₁ z).map W.proj) ?_
      ((isInvertibleEdge_of_edge_eq (f := Edge.mk' _) (f' := component H h₀ h₁ z) rfl
        (hH z)).map W.proj)
    show _ = SSet.yonedaEquiv _
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    rfl
  obtain ⟨I⟩ := (hc x).nonempty_invStruct
  have hI : IsInvertibleEdge I.inv := ⟨_, _, ⟨I.invHomId⟩, ⟨I.homInvId⟩⟩
  refine animatedAlgebras.IsSmooth.of_homMk_eq (e := e.map (F ≫ W.proj))
    (e' := e.map (G ≫ W.proj)) hI (hc y) ?_ he
  refine Eq.symm ((congrArg (homMk I.inv.toTruncated ≫ ·)
    (homMk_component_square (H ≫ W.proj) k₀ k₁ e).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ homMk (e.map (G ≫ W.proj)).toTruncated) ?_).trans (Category.id_comp _))))
  exact ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨I.invHomId⟩).trans
    (SSet.Truncated.HomotopyCategory.homMk_id _)

end DerivedGeometry.Prestack

namespace DerivedGeometry.SupportConditions

variable {k : Type u} [Field k] {Y : Prestack k} {z₀ : Y.points _⦋0⦌}
  {LY : nerve SmallIndex.{u} ⟶ Y.points}

/-- **The edges of the levels out of the one-point set are smooth.** -/
theorem isSmooth_levels_edge (hz : Prestack.IsSmoothPoint Y z₀)
    (htuple : ∀ T : SmallIndex.{u}, ∃ c : ((Y.pointPowers z₀).obj
        (op (AsSmall.down.obj T).1)) _⦋0⦌, IsStronglyInitial c ∧
      ((tuplePower.image _).app (op (AsSmall.down.obj T).1)).app _ c =
        LY.app (op ⦋0⦌) (nerveEquiv.symm T) ∧
      ∀ θ : singleton.{u} ⟶ T, ∃ ω : Edge (identityPoint z₀)
          ((tuplePower.member _ ((AsSmall.down.map θ).hom PUnit.unit)).app _ c),
        (forgetEdge ω).edge = ((nerve.edgeMk θ).map LY).edge)
    {T : SmallIndex.{u}} (θ : singleton.{u} ⟶ T) :
    animatedAlgebras.IsSmooth (Y.proj.app _ ((nerve.edgeMk θ).map LY).edge) := by
  obtain ⟨c, hc, -, hω⟩ := htuple T
  obtain ⟨ω, hω⟩ := hω θ
  exact (congrArg (fun E => animatedAlgebras.IsSmooth (Y.proj.app (op ⦋1⦌) E)) hω).mp
    (Prestack.isSmooth_memberEdge hz _ _ c hc ω)

variable [CharZero k] {FA FB FC : SmallIndex.{u} ⥤ CommAlgCat.{u} k} (ε : FB ⟶ FA) (γ : FB ⟶ FC)

/-- **Both ends are flat along the maps out of the one-point set.** -/
theorem isFlatMap_levelEdges (hz : Prestack.IsSmoothPoint Y z₀)
    (htuple : ∀ T : SmallIndex.{u}, ∃ c : ((Y.pointPowers z₀).obj
        (op (AsSmall.down.obj T).1)) _⦋0⦌, IsStronglyInitial c ∧
      ((tuplePower.image _).app (op (AsSmall.down.obj T).1)).app _ c =
        LY.app (op ⦋0⦌) (nerveEquiv.symm T) ∧
      ∀ θ : singleton.{u} ⟶ T, ∃ ω : Edge (identityPoint z₀)
          ((tuplePower.member _ ((AsSmall.down.map θ).hom PUnit.unit)).app _ c),
        (forgetEdge ω).edge = ((nerve.edgeMk θ).map LY).edge)
    {Lv : nerve SmallIndex.{u} ⟶ (Prestack.dgPoints Y : SSet.{u + 1})}
    (he : AreNaturallyEquivalent LY (Lv ≫ Prestack.dgPoints.point Y))
    (hB : ∀ {j : SmallIndex.{u}} (θ : singleton.{u} ⟶ j), (FB.map θ).hom.toRingHom.Flat)
    (hC : ∀ {j : SmallIndex.{u}} (θ : singleton.{u} ⟶ j), (FC.map θ).hom.toRingHom.Flat)
    (hker : ∀ {j : SmallIndex.{u}} (θ : singleton.{u} ⟶ j), RingHom.ker (ε.app j).hom =
      (RingHom.ker (ε.app singleton).hom).map (FB.map θ).hom)
    (H : nerve SmallIndex.{u} ⊗ Δ[1] ⟶ DGAlgebra k)
    (h₀ : ι₀ ≫ H = Lv ≫ Prestack.dgPoints.algebra Y)
    (h₁ : ι₁ ≫ H = CoherentNerve.nerveToCoherent
      ((levelDiagram ε γ ⋙ semifreeResolutionMaps k) ⋙ algebraConstantForms k))
    {a b : SmallIndex.{u}} (f : a ⟶ b) (ha : a = singleton.{u}) (i : Fin 2)
    {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ : R.1 ⟶ S.1)
    (hφ : (algebraEdge φ).edge =
      (lift (𝟙 (nerve SmallIndex.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ H).app
        (op ⦋1⦌) (ComposableArrows.mk₁ f)) :
    CommDGAlgCat.IsFlatMap φ := by
  subst ha
  fin_cases i
  · have hφ' : (algebraEdge φ).edge =
        (Lv ≫ Prestack.dgPoints.algebra Y).app (op ⦋1⦌) (ComposableArrows.mk₁ f) := by
      rw [hφ, ← h₀]
      rfl
    exact (Prestack.isFlatMap_and_smooth_of_edge ((nerve.edgeMk f).map Lv) hφ'
      (Prestack.isSmooth_edge_of_areNaturallyEquivalent he (nerve.edgeMk f)
        (isSmooth_levels_edge hz htuple f))).1
  · have hφ' : (algebraEdge φ).edge = (algebraEdge
        (((levelDiagram ε γ ⋙ semifreeResolutionMaps k).map f).hom)).edge := by
      rw [hφ, ← algebraEdge_nerveToCoherent, ← h₁]
      rfl
    obtain rfl := eq_of_algebraVertex_eq ((algebraEdge φ).src_eq.symm.trans
      ((congrArg ((DGAlgebra k).δ 1) hφ').trans (algebraEdge _).src_eq))
    obtain rfl := eq_of_algebraVertex_eq ((algebraEdge φ).tgt_eq.symm.trans
      ((congrArg ((DGAlgebra k).δ 0) hφ').trans (algebraEdge _).tgt_eq))
    rw [eq_of_algebraEdge_eq hφ']
    exact isFlatMap_semifreeResolutionMaps (fibreNerve_map_algebraMap ε γ)
      (G := AsSmall.down ⋙ ObjectProperty.ι _) (fun j => (AsSmall.down.obj j).2)
      (levelComparison ε γ) (fun φ => levelComparison_naturality ε γ φ)
      (fun j m hm x hx => eq_zero_of_mem_exteriorDeg k _ _ hm hx)
      (isHomologyBijective_levelComparison ε γ)
      (isCartesian_conormalBundle ε γ hB hker) f (flat_fibreNerve_map ε γ f (hC f) (hker f))

end DerivedGeometry.SupportConditions
