import Canon.Lemmas.ComplementaryLemmas.DerivedArtin.Levels
import Canon.Lemmas.DerivedGeometry.ZariskiOpenEdges
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.LocalFibrewise
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues

/-!
# `m`-Artin stacks along equivalences

An equivalence of prestacks carries affine opens to affine opens, Zariski atlases to Zariski atlases
and `m`-Artin stacks to `m`-Artin stacks.

## Main results

* `ComplementaryLemmas.DerivedArtin.isAffineOpenPoint_app`: affine opens.
* `ComplementaryLemmas.DerivedArtin.isArtin_of_isEquivalence`: `m`-Artin stacks.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
open ComplementaryLemmas.DerivedScheme

noncomputable section

namespace ComplementaryLemmas.DerivedArtin

/-- Zariski opens pull back along maps of prestacks. -/
theorem isZariskiOpen_preimage {k : Type u} [CommRing k] {B X X' : SSet.{u + 1}}
    {π : B ⟶ nerve (CommAlgCat.{u} k)} {p : X ⟶ B} {P : Set (X _⦋0⦌)} (hP : IsZariskiOpen π p P)
    (G : X' ⟶ X) : IsZariskiOpen π (G ≫ p) {x | G.app _ x ∈ P} := fun x =>
  have ⟨W, hW⟩ := hP (G.app _ x)
  ⟨W, fun _ e => hW _ (e.map G)⟩

variable {k : Type u} [CommRing k] {Y Y' : Prestack k} {F : Y ⟶ Y'}

/-- An equivalence of prestacks has an inverse over the animated algebras. -/
theorem exists_inverse (hF : InfinityCat.IsEquivalence (Hom.points F)) :
    ∃ G : Y'.points ⟶ Y.points, G ≫ Y.proj = Y'.proj ∧
      AreNaturallyEquivalent (𝟙 _) (Hom.points F ≫ G) ∧
        AreNaturallyEquivalent (G ≫ Hom.points F) (𝟙 _) :=
  have := animatedAlgebras.quasicategory k
  have ⟨_, G, hG, h, h'⟩ := hF.isEquivalenceOver (leftFibrations.isCoCartesianFibration Y.property)
    (leftFibrations.isCoCartesianFibration Y'.property) (Hom.points_proj F)
  ⟨G, hG, h.areNaturallyEquivalent, h'.areNaturallyEquivalent⟩

/-- **An equivalence carries affine opens to affine opens.** -/
theorem isAffineOpenPoint_app (hF : InfinityCat.IsEquivalence (Hom.points F)) {y : AffineOver Y.obj}
    (hy : IsAffineOpenPoint Y y) : IsAffineOpenPoint Y' ((Hom.points F).app _ y) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  have := quasicategory_of_leftFibrations Y'.property
  obtain ⟨G, hG, hFG, hGF⟩ := exists_inverse hF
  obtain ⟨P, hP, hmem, hinit⟩ := hy
  have hFP (x : AffineOver Y.obj) (hx : x ∈ P) : G.app _ ((Hom.points F).app _ x) ∈ P :=
    have ⟨e, _⟩ := hFG.exists_edge x
    hP.mem_of_edge e hx
  -- the equivalence restricts to the points in the open and in its preimage under the inverse
  let A := InfinityCat.fullSubcomplex Y.points P
  let A' := InfinityCat.fullSubcomplex Y'.points {x | G.app _ x ∈ P}
  let f : (A : SSet.{u + 1}) ⟶ (A' : SSet.{u + 1}) := Subcomplex.lift (A.ι ≫ Hom.points F)
    (range_le_fullSubcomplex _ fun x => hFP x.1 ((vertex_mem_fullSubcomplex_iff _).1 x.2))
  let g : (A' : SSet.{u + 1}) ⟶ (A : SSet.{u + 1}) := Subcomplex.lift (A'.ι ≫ G)
    (range_le_fullSubcomplex _ fun x =>
      (vertex_mem_fullSubcomplex_iff (P := {x | G.app _ x ∈ P}) x.1).1 x.2)
  have hf : f ≫ A'.ι = A.ι ≫ Hom.points F := Subcomplex.lift_ι _ _
  have hg : g ≫ A.ι = A'.ι ≫ G := Subcomplex.lift_ι _ _
  have hfe : InfinityCat.IsEquivalence f := by
    refine ⟨inferInstance, inferInstance, g, areNaturallyEquivalent_of_comp_ι ?_,
      areNaturallyEquivalent_of_comp_ι ?_⟩
    · rw [Category.id_comp, Category.assoc, hg, reassoc_of% hf]
      exact hFG.comp_left A.ι
    · rw [Category.id_comp, Category.assoc, hf, reassoc_of% hg]
      exact hGF.comp_left A'.ι
  have hP' := isZariskiOpen_preimage hP G
  rw [hG] at hP'
  exact ⟨_, hP', (f.app _ ⟨y, hmem⟩).2, hfe.isStronglyInitial_app hinit⟩

/-- **An equivalence carries disjoint unions of affine schemes** to such unions. -/
theorem isDisjointAtlas_app (hF : InfinityCat.IsEquivalence (Hom.points F)) {ι : Type u}
    {y : ι → AffineOver Y.obj} (hy : IsDisjointAtlas Y y) :
    IsDisjointAtlas Y' fun i => (Hom.points F).app _ (y i) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Y.property
  have := quasicategory_of_leftFibrations Y'.property
  obtain ⟨G, hG, hFG, hGF⟩ := exists_inverse hF
  have hr (x : AffineOver Y'.obj) : pointRing (animatedAlgebras.piZero k) Y'.proj x =
      pointRing (animatedAlgebras.piZero k) Y.proj (G.app _ x) := by
    rw [← hG]
    rfl
  obtain ⟨⟨ho, hc⟩, hd⟩ := hy
  refine ⟨⟨fun i => isAffineOpenPoint_app hF (ho i), fun x hx => ?_⟩, fun i j x ⟨a⟩ ⟨b⟩ => ?_⟩
  · rw [hr] at hx
    obtain ⟨i, ⟨e⟩⟩ := hc _ hx
    obtain ⟨d, -⟩ := hGF.exists_edge x
    obtain ⟨c, -⟩ := InfinityCat.exists_compStruct (e.map (Hom.points F)) d
    exact ⟨i, ⟨c⟩⟩
  · rw [hr]
    obtain ⟨a', -⟩ := hFG.exists_edge (y i)
    obtain ⟨b', -⟩ := hFG.exists_edge (y j)
    obtain ⟨a'', -⟩ := InfinityCat.exists_compStruct a' (a.map G)
    obtain ⟨b'', -⟩ := InfinityCat.exists_compStruct b' (b.map G)
    exact hd i j _ ⟨a''⟩ ⟨b''⟩

/-- An equivalence carries derived stacks to derived stacks. -/
theorem isDerivedStack_of_isEquivalence (hF : InfinityCat.IsEquivalence (Hom.points F))
    (hY : IsDerivedStack Y.obj) : IsDerivedStack Y'.obj := by
  have := animatedAlgebras.quasicategory k
  have := fun {T : SSet.{u + 1}} (r : T ⟶ animatedAlgebras k) => Y.property.kanComplex_mapOver r
  have := fun {T : SSet.{u + 1}} (r : T ⟶ animatedAlgebras k) => Y'.property.kanComplex_mapOver r
  obtain ⟨h, G, hG, ⟨-, Ψ, hΨ₀, hΨ₁, hΨ, -⟩, -, Φ, hΦ₀, hΦ₁, hΦ, -⟩ := hF.isEquivalenceOver
    (leftFibrations.isCoCartesianFibration Y.property)
    (leftFibrations.isCoCartesianFibration Y'.property) (Hom.points_proj F)
  rw [Category.assoc, h, hG] at hΦ
  rw [Category.id_comp] at hΨ
  have hw {T : SSet.{u + 1}} (r : T ⟶ animatedAlgebras k) :
      HigherCat.IsWeakEquivalence (mapOver.postcomp r G hG) :=
    mapOver.isWeakEquivalence_postcomp r G hG _ h Φ hΦ₀ hΦ₁ hΦ Ψ hΨ₀ hΨ₁ hΨ
  refine (isDerivedStack_iff Y'.property).2 fun c => ?_
  have hc := (isDerivedStack_iff Y.property).1 hY c
  rw [isLocalAlong_iff_isEquivalence_precomp, isEquivalence_iff_isWeakEquivalence] at hc ⊢
  refine HigherCat.IsWeakEquivalence.of_comp_right (hw _) ?_
  rw [← mapOver.postcomp_precomp]
  exact (hw _).comp hc

/-- An equivalence of prestacks has an inverse among the maps of prestacks. -/
theorem exists_isEquivalence_symm (hF : InfinityCat.IsEquivalence (Hom.points F)) :
    ∃ G : Y' ⟶ Y, InfinityCat.IsEquivalence (Hom.points G) :=
  have := hF.1
  have := hF.2.1
  have ⟨G, hG, hFG, hGF⟩ := exists_inverse hF
  ⟨ObjectProperty.homMk (Over.homMk G hG), hF.2.1, hF.1, Hom.points F, hGF.symm, hFG.symm⟩

variable [Algebra ℚ k]

/-- **An equivalence carries `m`-Artin stacks to `m`-Artin stacks.** -/
theorem isArtin_of_isEquivalence (m : ℕ) : ∀ {Y Y' : Prestack k} (F : Y ⟶ Y'),
    InfinityCat.IsEquivalence (Hom.points F) → IsArtin m Y → IsArtin m Y' := by
  have := animatedAlgebras.quasicategory k
  induction m with
  | zero => exact fun F hF ⟨hY, ι, y, hy⟩ =>
      ⟨isDerivedStack_of_isEquivalence hF hY, ι, _, isDisjointAtlas_app hF hy⟩
  | succ m ih =>
    intro Y Y' F hF hY
    have := quasicategory_of_leftFibrations Y'.property
    have hl := hY.isArtinOfLevel
    have hl' := isArtinOfLevel_of_isEquivalence _ Y.property Y'.property F.hom hF hl
    obtain ⟨hY, hd, ι, hι, v, hv, hs⟩ := hY
    have hY' := isDerivedStack_of_isEquivalence hF hY
    refine ⟨hY', fun z' => ?_, ι, hι, fun i => (Hom.points F).app _ (v i), fun i => ?_, ?_⟩
    · obtain ⟨p', rfl⟩ : ∃ p', (pairsIso Y').hom.app _ p' = z' :=
        ⟨(pairsIso Y').inv.app _ z', ConcreteCategory.congr_hom
          (NatTrans.congr_app (pairsIso Y').inv_hom_id (op ⦋0⦌)) z'⟩
      obtain ⟨p, Φ, hΦ⟩ := exists_isEquivalence_diagonalFibre Y.property Y'.property F.hom hF p'
      obtain ⟨Φ₁, h₁⟩ := exists_isEquivalence_baseChange_diagonal Y p
      obtain ⟨Φ₂, h₂⟩ := exists_isEquivalence_baseChange_diagonal Y' p'
      let D : Prestack k := ⟨diagonalFibre Y.obj p, leftFibrations_diagonalFibre Y.property p⟩
      let Ψ : D ⟶ baseChange (prod.lift (𝟙 Y) (𝟙 Y)) ((pairsIso Y).hom.app _ p) :=
        ObjectProperty.homMk Φ₁
      obtain ⟨G, hG⟩ := exists_isEquivalence_symm (F := Ψ) h₁
      exact ih (Y := D) (ObjectProperty.homMk (Φ ≫ Φ₂)) (hΦ.comp h₂) (ih G hG (hd _))
    · exact (Prestack.isSmoothOver_iff hY' hl').2 ((isSmoothOfLevel_iff_of_isEquivalence _
        Y.property Y'.property F.hom hF (Edge.id _) (isInvertibleEdge_id _)).1
          ((Prestack.isSmoothOver_iff hY hl).1 (hv i)))
    · exact isJointlySurjective_app_of_isEquivalence hF (by rwa [Hom.points_proj F])

end ComplementaryLemmas.DerivedArtin
