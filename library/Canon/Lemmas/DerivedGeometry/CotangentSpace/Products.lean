import Canon.Lemmas.DerivedGeometry.CotangentSpace.FamiliesMaps
import Canon.Lemmas.DerivedGeometry.CotangentSpace.FamiliesProducts
import Canon.Lemmas.DerivedGeometry.CotangentSpace.SelfIntersection
import Canon.Lemmas.InfinityCat.LeftFibrationProducts

/-!
# The cotangent space of a product

The deformations of a point of a product of prestacks are the families of deformations of its
parts, and the maps out of a direct sum of complexes are the families of maps out of its summands.
So the cotangent space of a product, of any number of prestacks, is the direct sum.

## Main results

* `MainEquivalence.nonempty_isLimit_deformations`: the deformations.
* `MainEquivalence.isCotangentSpace_of_isLimit`: the cotangent space.
-/

universe v u

open CategoryTheory Simplicial Opposite Limits SSet MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry EnrichedDGCategory LanglandsSpectral
open DerivedGeometry.Prestack (IsCotangentSpace deformations)
open DerivedGeometry.CotangentSpacePoint (pointVertex)
open FurtherNotions (chainCycles deformationsLift)

noncomputable section

namespace MainEquivalence

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k}

section Edges

variable {Y Y' : Prestack k} {σ : Y.points _⦋0⦌} {σ' : Y'.points _⦋0⦌}

variable (K Y σ) in
/-- The edges of the deformations of a point. -/
def edgesOver : (Δ[1] : SSet.{u + 1}) ⊗ (deformationsOver K Y σ).left ⟶ Y.points :=
  MonoidalClosed.uncurry ((deformations K Y σ).ι ≫ pullback.fst _ _)

/-- The edges lie over the augmentations. -/
theorem edgesOver_proj : edgesOver K Y σ ≫ Y.proj =
    Δ[1] ◁ (deformationsOver K Y σ).hom ≫ MonoidalClosed.uncurry (augmentations K) := by
  rw [edgesOver, ← MonoidalClosed.uncurry_natural_right, Category.assoc, pullback.condition,
    ← MonoidalClosed.uncurry_natural_left]
  exact congrArg MonoidalClosed.uncurry (Category.assoc _ _ _).symm

/-- The edges end at the point. -/
theorem lift_edgesOver : lift (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1))) (𝟙 _) ≫
    edgesOver K Y σ = SSet.const σ := by
  rw [edgesOver, ← comp_evalAt_uncurry]
  ext n x
  obtain ⟨φ, hφ⟩ := x.2
  obtain rfl : φ = (SimplexCategory.isTerminalZero.from n.unop).op :=
    Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)
  exact hφ.symm

/-- Maps to the deformations are determined by their edges. -/
theorem deformationsOver_hom_ext {T : Over (nerve (SimplicialObject (ModuleCat.{u} K)))}
    {f g : T ⟶ deformationsOver K Y σ}
    (h : Δ[1] ◁ f.left ≫ edgesOver K Y σ = Δ[1] ◁ g.left ≫ edgesOver K Y σ) : f = g := by
  refine Over.OverMorphism.ext ((cancel_mono (deformations K Y σ).ι).1 (pullback.hom_ext ?_ ?_))
  · rw [edgesOver, ← MonoidalClosed.uncurry_natural_left,
      ← MonoidalClosed.uncurry_natural_left] at h
    simpa only [Category.assoc] using MonoidalClosed.uncurry_injective h
  · exact (Category.assoc _ _ _).trans (((Over.w f).trans (Over.w g).symm).trans
      (Category.assoc _ _ _).symm)

/-- The edges of the deformations of an image. -/
theorem deformationsMap_edgesOver (f : Y.obj ⟶ Y'.obj) (hf : f.left.app _ σ = σ') :
    Δ[1] ◁ (deformationsMap (K := K) f hf).left ≫ edgesOver K Y' σ' =
      edgesOver K Y σ ≫ f.left := by
  rw [edgesOver, edgesOver, ← MonoidalClosed.uncurry_natural_left,
    ← MonoidalClosed.uncurry_natural_right, ← Category.assoc, deformationsMap_ι, Category.assoc,
    Category.assoc, augmentedEdgesMap, pullback.lift_fst]

/-- The edges of the deformations of a family. -/
theorem deformationsLift_edgesOver {R : SSet.{u + 1}}
    (r : R ⟶ nerve (SimplicialObject (ModuleCat.{u} K))) (c : (Δ[1] : SSet.{u + 1}) ⊗ R ⟶ Y.points)
    (hc : c ≫ Y.proj = Δ[1] ◁ r ≫ MonoidalClosed.uncurry (augmentations K))
    (h₁ : lift (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1))) (𝟙 R) ≫ c = SSet.const σ) :
    Δ[1] ◁ (deformationsLift r c hc h₁).left ≫ edgesOver K Y σ = c := by
  have h : (deformationsLift r c hc h₁).left ≫ (deformations K Y σ).ι =
      FurtherNotions.edgesLift r c hc := FurtherNotions.toPaths_ι r c hc h₁
  rw [edgesOver, ← MonoidalClosed.uncurry_natural_left, reassoc_of% h, FurtherNotions.edgesLift,
    pullback.lift_fst, MonoidalClosed.uncurry_curry]

end Edges

section Products

variable {I : Type v}

/-- Maps to a product over a simplicial set are determined by their parts. -/
theorem left_hom_ext_of_isLimit {B R : SSet.{u}} {V : I → Over B} {P : Over B} {p : ∀ i, P ⟶ V i}
    (hP : IsLimit (Fan.mk P p)) {f g : R ⟶ P.left} (h : f ≫ P.hom = g ≫ P.hom)
    (h' : ∀ i, f ≫ (p i).left = g ≫ (p i).left) : f = g :=
  congrArg Over.Hom.left (Fan.IsLimit.hom_ext hP (Over.homMk f h : Over.mk (g ≫ P.hom) ⟶ P)
    (Over.homMk g) fun i => Over.OverMorphism.ext (h' i))

variable {Y : I → Prestack k} {P : Prestack k} {p : ∀ i, P.obj ⟶ (Y i).obj}
  (hP : IsLimit (Fan.mk P.obj p)) {σ : P.points _⦋0⦌} (hσ : P.proj.app _ σ = pointVertex K)
  {τ : ∀ i, (Y i).points _⦋0⦌} (hp : ∀ i, (p i).left.app _ σ = τ i)

/-- The values at a point of a family of paths, after a map. -/
theorem lift_const_whiskerLeft {R R' Z : SSet.{u}} (v : (Δ[1] : SSet.{u}) _⦋0⦌) (r : R ⟶ R')
    (c : (Δ[1] : SSet.{u}) ⊗ R' ⟶ Z) :
    lift (SSet.const v) (𝟙 R) ≫ Δ[1] ◁ r ≫ c = r ≫ lift (SSet.const v) (𝟙 R') ≫ c := by
  rw [lift_whiskerLeft_assoc, comp_lift_assoc, SSet.comp_const, Category.id_comp, Category.comp_id]

include hP hσ in
/-- **The deformations of a point of a product are the families of deformations of its parts.** -/
theorem nonempty_isLimit_deformations : Nonempty (IsLimit (Fan.mk (deformationsOver K P σ)
    fun i => deformationsMap (K := K) (p i) (hp i))) := by
  have key : ∀ s : Fan fun i => deformationsOver K (Y i) (τ i), ∃ r : s.pt ⟶ deformationsOver K P σ,
      ∀ i, r ≫ deformationsMap (p i) (hp i) = s.proj i := fun s => by
    let e (i : I) : Over.mk (Δ[1] ◁ s.pt.hom ≫ MonoidalClosed.uncurry (augmentations K)) ⟶
        (Y i).obj := Over.homMk (Δ[1] ◁ (s.proj i).left ≫ edgesOver K (Y i) (τ i)) (by
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) edgesOver_proj).trans ?_)
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, Over.w]
      rfl)
    let c := (Fan.IsLimit.lift hP e).left
    have hc : c ≫ P.proj = _ := Over.w (Fan.IsLimit.lift hP e)
    have hci : ∀ i, c ≫ (p i).left = (e i).left := fun i =>
      congrArg Over.Hom.left (Fan.IsLimit.fac hP e i)
    have h₁ : lift (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1))) (𝟙 s.pt.left) ≫ c =
        SSet.const σ := by
      refine left_hom_ext_of_isLimit hP ?_ fun i => ?_
      · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hc).trans
          ((lift_const_whiskerLeft _ _ _).trans ?_))
        rw [← comp_evalAt_uncurry, DerivedGeometry.CotangentSpacePoint.augmentations_evalAt_one,
          SSet.comp_const, SSet.const_comp]
        exact congrArg SSet.const hσ.symm
      · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hci i)).trans
          ((lift_const_whiskerLeft _ _ _).trans ?_))
        rw [lift_edgesOver, SSet.comp_const, SSet.const_comp, hp]
    refine ⟨deformationsLift s.pt.hom c hc h₁, fun i => deformationsOver_hom_ext ?_⟩
    rw [Over.comp_left, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      deformationsMap_edgesOver]
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (p i).left)
      (deformationsLift_edgesOver s.pt.hom c hc h₁))).trans (hci i)
  choose r hr using key
  refine ⟨Fan.IsLimit.mk _ r hr fun s m hm => deformationsOver_hom_ext
    (left_hom_ext_of_isLimit hP ?_ fun i => ?_)⟩
  · have h : ∀ m : s.pt ⟶ deformationsOver K P σ, (Δ[1] ◁ m.left ≫ edgesOver K P σ) ≫ P.obj.hom =
        Δ[1] ◁ s.pt.hom ≫ MonoidalClosed.uncurry (augmentations K) := fun m => by
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) edgesOver_proj).trans ?_)
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, Over.w]
    exact (h m).trans (h (r s)).symm
  · have h : ∀ m : s.pt ⟶ deformationsOver K P σ, (Δ[1] ◁ m.left ≫ edgesOver K P σ) ≫ (p i).left =
        Δ[1] ◁ (m ≫ deformationsMap (p i) (hp i)).left ≫ edgesOver K (Y i) (τ i) := fun m => by
      rw [Over.comp_left, MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc,
        deformationsMap_edgesOver]
    exact (h m).trans ((congrArg (fun z : s.pt ⟶ deformationsOver K (Y i) (τ i) => Δ[1] ◁ z.left ≫
      edgesOver K (Y i) (τ i)) ((hm i).trans (hr s i).symm)).trans (h (r s)).symm)

include hP hσ hp in
/-- **The cotangent space of a product** is the direct sum. -/
theorem isCotangentSpace_of_isLimit {L : I → ChainComplex (ModuleCat.{u} K) ℤ}
    (hL : ∀ i, IsCotangentSpace K (Y i) (τ i) (L i)) {S : ChainComplex (ModuleCat.{u} K) ℤ}
    (j : ∀ i, L i ⟶ S) (h : ∀ n (T : ModuleCat.{u} K) (y : ∀ i, (L i).X n ⟶ T),
      ∃! z : S.X n ⟶ T, ∀ i, (j i).f n ≫ z = y i)
    (hSp : ∀ i, Projective (S.X i)) (hSb : ∃ n : ℤ, ∀ i < n, IsZero (S.X i)) :
    IsCotangentSpace K P σ S := by
  have lD := leftFibrations_deformationsOver hσ
  have lY := fun i => leftFibrations_deformationsOver (hL i).1
  have key : ∀ i, ∃ g : deformationsOver K (Y i) (τ i) ⟶ diagramNerve (mapsDiagram (L i)),
      IsEquivalenceOver (deformationsOver K (Y i) (τ i)).hom (diagramNerve (mapsDiagram (L i))).hom
        g.left := fun i => by
    obtain ⟨-, -, -, d, hd⟩ := hL i
    let d' : deformationsOver K (Y i) (τ i) ⟶ mapsFromOver (L i) := Over.homMk d hd.1
    have hd' := FurtherTheory.RelativeMapping.isWeakEquivalence_fibreMapAt
      (leftFibrations_mapsFromOver (L i)) d' hd
    obtain ⟨f, hf⟩ := exists_fibrewiseInverse (leftFibrations_mapsDiagram (L i))
      (leftFibrations_mapsFromOver (L i)) (familiesMaps (L i))
        (isWeakEquivalence_familiesMaps (L i))
    exact ⟨d' ≫ f, isEquivalenceOver_of_isWeakEquivalence_fibres (lY i)
      (leftFibrations_mapsDiagram (L i)) _ fun b =>
        isWeakEquivalence_overFibreMap_comp (hd' b) (hf b)⟩
  choose g hg using key
  obtain ⟨hD⟩ := nonempty_isLimit_deformations hP hσ hp
  obtain ⟨hS⟩ := nonempty_isLimit_familiesDiagram j h (chainCycles K)
  let G : deformationsOver K P σ ⟶ diagramNerve (mapsDiagram S) :=
    Fan.IsLimit.lift hS fun i => deformationsMap (p i) (hp i) ≫ g i
  have hG := isEquivalenceOver_of_isLimit hD hS lY (fun i => leftFibrations_mapsDiagram (L i))
    (f := G) (g := g) (Fan.IsLimit.fac hS _) hg
  exact ⟨hσ, hSp, hSb, (G ≫ familiesMaps S).left, hG.comp
    (isEquivalenceOver_of_isWeakEquivalence_fibres (leftFibrations_mapsDiagram S)
      (leftFibrations_mapsFromOver S) (familiesMaps S) (isWeakEquivalence_familiesMaps S))
    (leftFibrations.isCoCartesianFibration lD)⟩

end Products

end MainEquivalence

end
