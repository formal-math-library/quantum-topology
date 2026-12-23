/-
Arrows into the model with a corner of their unit.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.UnitCuts
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.DualTranspose

/-!
# Existence of unit corners

Let `x` have a dual `y` with `x ⊗ y` in the model and let `f` be a non-zero arrow to `x` out of a
unit. Transposing a right adjoint of `f` gives an arrow from a unit to `y` with a cut unit. Its
pair with an equivalence out of `x` then has a cut unit, as an adjunction along the span of the
tensor product, and so has its product, an arrow from `x` to `x ⊗ y`.

* `HigherFusion.exists_cutsUnit_third`: cut units of products.
* `HigherFusion.FusEmbedding.exists_hasUnitCorner`: **unit corners into the model.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading TensorCat
open CobordismLow.DimensionTwo.DualPart FusionFieldTheory.Dualizable
open scoped Bicategory MonoidalCategory

noncomputable section

namespace HigherFusion

/-- The units over objects are unit objects. -/
theorem isUnitObj_unitUnder {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hD : IsSymmetricMonoidalComplete D) (c : (D.obj (1 : ℕ)).Obj) :
    IsUnitObj D (unitUnder c) := by
  refine ⟨hD.1, objMap (D.map (gammaToZero 1)) c, ?_⟩
  have hz : (gammaFromZero : @Quiver.Hom SegalGamma _ _ _) = SegalGamma.unitHom (1 : ℕ) :=
    SegalGamma.hom_zero_ext _ _
  rw [← hz]
  exact (congrArg (fun f => objMap f c) (D.map_comp (gammaToZero 1) gammaFromZero)) ▸
    IsEquivalentObj.refl _ _

section Generic

variable {n : ℕ} {A B D : NUpleSimplicialSpace.{0} (n + 3)}

/-- Endomorphisms of the class of an arrow and of its 1-morphism correspond. -/
theorem nontrivial_hom_iff_nontrivial_end {X : NUpleSimplicialSpace.{0} (n + 3)}
    (hX : IsCompleteNFoldSegal X) {x y : X.Obj}
    {F : markedObj (n := n + 1) hX x ⟶ markedObj (n := n + 1) hX y}
    {p : hoCat (X.homSpace x y)} (i : F ≅ (arrowHom hX x y).obj p) :
    Nontrivial (F ⟶ F) ↔ Nontrivial (End p) :=
  ((i.homCongr i).trans
    (Functor.FullyFaithful.ofFullyFaithful (arrowHom hX x y)).homEquiv.symm).nontrivial_congr

/-- An adjoint of an arrow with more than one endomorphism has more than one endomorphism. -/
theorem nontrivial_end_rightAdjoint {X : NUpleSimplicialSpace.{0} (n + 3)}
    {hX : IsCompleteNFoldSegal X} {x y : X.Obj} {p : hoCat (X.homSpace x y)}
    {q : hoCat (X.homSpace y x)}
    (adj : Bicategory.Adjunction ((arrowHom hX x y).obj p) ((arrowHom hX y x).obj q))
    (h : Nontrivial (End p)) : Nontrivial (End q) :=
  (nontrivial_hom_iff_nontrivial_end hX (Iso.refl _)).1
    ((Bicategory.conjugateEquiv adj adj).nontrivial_congr.1
      ((nontrivial_hom_iff_nontrivial_end hX (Iso.refl _)).2 h))

/-- The image of the 1-morphism of an arrow is the 1-morphism of the class of its image. -/
theorem nonempty_image_iso_of_homMk_eq {X Y : NUpleSimplicialSpace.{0} (n + 3)}
    {hX : IsCompleteNFoldSegal X} (hY : IsCompleteNFoldSegal Y) (γ : X ⟶ Y) {x y : X.Obj}
    {u : (X.homSpace x y).Obj} {q : (Y.homSpace (objMap γ x) (objMap γ y)).Obj}
    (h : hoCat.homMk (objMap (homSpaceMap γ x y) u) = hoCat.homMk q) :
    Nonempty ((arrowImage (n := n + 1) hX hY γ x y).obj ((arrowHom hX x y).obj (hoCat.mk u)) ≅
      (arrowHom hY _ _).obj (hoCat.mk q)) := by
  obtain ⟨e⟩ := nonempty_image_arrowHom_iso (hX := hX) hY γ x y
  obtain ⟨i⟩ := nonempty_iso_of_homMk_eq hY h
  exact ⟨(e.app (hoCat.mk u) :) ≪≫ ((arrowHom hY _ _).mapIso i :)⟩

set_option maxHeartbeats 1000000 in
/-- **Products with equivalences keep cut units.** An invertible class and a class with an adjoint
class compose to an arrow whose adjunctions include one with a cut unit, when those of the second
class have cut units. -/
theorem exists_cutsUnit_third (s : CompSpan A B D) (hD : IsCompleteNFoldSegal D)
    {a a' : A.Obj} {b b' : B.Obj} {d d' : D.Obj} (τ : s.Point a b d) (τ' : s.Point a' b' d')
    {k : hoCat (A.homSpace a a')} (hk : IsIso (hoCat.homMk k.as))
    {l : hoCat (B.homSpace b b')} {ψ : hoCat.mk b' ⟶ hoCat.mk b}
    (hl : IsAdjointPair s.isPairSpan.snd_complete (hoCat.homMk l.as) ψ)
    (hcut : ∀ {F : markedObj (n := n + 1) s.isPairSpan.snd_complete b ⟶
        markedObj (n := n + 1) s.isPairSpan.snd_complete b'}
      {G : markedObj (n := n + 1) s.isPairSpan.snd_complete b' ⟶
        markedObj (n := n + 1) s.isPairSpan.snd_complete b}
      (adj : Bicategory.Adjunction F G), Nonempty (F ≅ (arrowHom _ b b').obj l) →
        CutsUnit s.isPairSpan.snd_complete adj) :
    ∃ (F : markedObj (n := n + 1) hD d ⟶ markedObj (n := n + 1) hD d')
      (G : markedObj (n := n + 1) hD d' ⟶ markedObj (n := n + 1) hD d)
      (adj : Bicategory.Adjunction F G), CutsUnit hD adj := by
  have hA := s.isPairSpan.fst_complete
  have hB := s.isPairSpan.snd_complete
  have hP := isCompleteNFoldSegal_apex s.isPairSpan
  obtain ⟨k', hk'⟩ := hoCat.exists_homMk_eq hA.1.isSegalSpace_zeroSlice (inv (hoCat.homMk k.as))
  obtain ⟨l', hl'⟩ := hoCat.exists_homMk_eq hB.1.isSegalSpace_zeroSlice ψ
  obtain ⟨u, hu₁, hu₂, -⟩ := exists_witness_arrowComp s.isPairSpan τ τ' k l
  obtain ⟨w, hw₁, hw₂, -⟩ :=
    exists_witness_arrowComp s.isPairSpan τ' τ (hoCat.mk k') (hoCat.mk l')
  obtain ⟨t, rfl, rfl, rfl⟩ := τ
  obtain ⟨t', rfl, rfl, rfl⟩ := τ'
  rw [homSpaceMapOfEq_rfl] at hu₁ hu₂ hw₁ hw₂
  obtain ⟨p, q, hp, -, ⟨R⟩⟩ := s.isPairSpan.isAdjointPair_third hP hP (𝟙 s.apex) u w
    (isAdjointPair_congr hu₁ (hw₁.trans hk') (isAdjointPair_of_isIso hA (hoCat.homMk k.as)))
    (isAdjointPair_congr hu₂ (hw₂.trans hl') hl)
  have he : objMap (homSpaceMap (𝟙 s.apex) t t') u = u := by
    rw [homSpaceMap_id]
    rfl
  obtain ⟨i⟩ := nonempty_iso_of_homMk_eq hP (a := p) (a' := u)
    (hp.trans (congrArg hoCat.homMk he))
  let adj := R.ofIsoLeft ((arrowHom hP t t').mapIso i)
  obtain ⟨eα⟩ := nonempty_image_arrowHom_iso (hX := hP) hA s.first t t'
  have : IsIso (hoCat.homMk (objMap (homSpaceMap s.first t t') u)) := hu₁ ▸ hk
  obtain ⟨e, ⟨j⟩⟩ := exists_equivalence_markedHom (n := n + 1) hA
    (objMap (homSpaceMap s.first t t') u)
  have hu' := ((imageAdjunction hA s.first adj).isIso_unit_and_counit e
    (j ≪≫ (eα.app (hoCat.mk u)).symm)).1
  exact ⟨_, _, imageAdjunction hD s.third adj, (CutsUnit.of_legs s.isPairSpan hP
    (@cutsUnit_of_isIso _ _ _ _ _ _ _ _ hu')
    (hcut _ (nonempty_image_iso_of_homMk_eq hB s.second hu₂))).image
      hD s.third⟩

end Generic

namespace FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- **An arrow into the model with a unit corner**, out of an object with a dual, the product of
the two being in the model, and with a non-zero arrow to it from a unit. -/
theorem exists_hasUnitCorner {u x y : (E.part.obj (1 : ℕ)).Obj} (hu : IsUnitObj E.part u)
    (hxy : @ExactPairing _ _ (tensorCategory E.part_complete) (hoCat.mk x) (hoCat.mk y))
    (m : (E.model.obj (1 : ℕ)).Obj)
    (hm : letI := tensorCategory E.part_complete
      Nonempty (hoCat.mk (objMap (E.incl.app (1 : ℕ)) m) ≅ hoCat.mk x ⊗ hoCat.mk y))
    (f : ((E.part.obj (1 : ℕ)).homSpace u x).Obj)
    (hf : ¬ Subsingleton (End (hoCat.mk (((E.part.obj (1 : ℕ)).homSpace u x).idHom f)))) :
    ∃ a : ((E.part.obj (1 : ℕ)).homSpace x (objMap (E.incl.app (1 : ℕ)) m)).Obj,
      HasUnitCorner (n := 0) (E.part_complete.2 (1 : ℕ)) a := by
  let mC := tensorCategory E.part_complete
  let sC := (FusionFieldTheory.segalDiagram_hoDiagram E.part_complete).symmetricCategory
  have hA := E.part_complete.2 (1 : ℕ)
  have hA₁ := admitsAdjointCells_one_of_isFullyDualizable E.isPart.2.1.2
  have hA₂ := admitsAdjointCells_homSpace E.isPart.2.1.2
  obtain ⟨g, adj, -, -⟩ := exists_adjunction_hasPartner (n := 0) hA hA₁ hA₂ f
  obtain ⟨Q, hQ, -⟩ := exists_transposition E.part_complete (p := y) (q := x)
    (@BraidedCategory.exactPairing_swap _ _ mC sC.toBraidedCategory _ _ hxy) hu
  let τ := tensorRightUnit E.part_complete x
  have := (hQ τ).1
  let k := (Q τ).objPreimage (hoCat.mk g)
  have hk : Nontrivial (End k) :=
    ((Functor.FullyFaithful.ofFullyFaithful (Q τ)).homEquiv.trans
      (((Q τ).objObjPreimageIso (hoCat.mk g)).homCongr
        ((Q τ).objObjPreimageIso (hoCat.mk g)))).nontrivial_congr.2
      (nontrivial_end_rightAdjoint adj (E.nontrivial_end hu f hf))
  obtain ⟨x₁, y₁, d, τ₁, ⟨ix⟩, ⟨iy⟩⟩ := CompSpan.exists_point (tensorSpan E.part_complete) x y
  obtain ⟨κ, hκ⟩ := exists_hoCat_homMk_eq E.part_complete ix.inv
  obtain ⟨j, hj⟩ := exists_hoCat_homMk_eq E.part_complete iy.inv
  have : IsIso (hoCat.homMk j.as) := hj ▸ inferInstance
  let R := compRight hA (unitUnder x) j
  have : R.IsEquivalence := isEquivalence_compRight hA j.as
  have hl : Nontrivial (End (R.obj k)) :=
    (Functor.FullyFaithful.ofFullyFaithful R).homEquiv.nontrivial_congr.1 hk
  obtain ⟨ψ, hψ⟩ := exists_isAdjointPair_of_admitsAdjointCells hA hA₁
    (hoCat.homMk (R.obj k).as)
  obtain ⟨F, G, A₀, hcut⟩ := exists_cutsUnit_third (n := 0) (tensorSpan E.part_complete) hA τ τ₁
    (k := κ) (hκ ▸ inferInstance) (l := R.obj k) hψ fun adj i =>
      have := (nontrivial_hom_iff_nontrivial_end _ i.some).2 hl
      E.cutsUnit_of_nontrivial (isUnitObj_unitUnder E.part_complete x) adj
  obtain ⟨ξ, hξ⟩ := exists_hoCat_homMk_eq E.part_complete
    ((asIso (pointHom E.part_complete τ₁)).symm ≪≫ MonoidalCategory.tensorIso ix iy ≪≫
      hm.some.symm).hom
  have : IsIso (hoCat.homMk ξ.as) := hξ ▸ inferInstance
  obtain ⟨e, -⟩ := exists_equivalence_markedHom (n := 1) hA ξ.as
  let A₁ : Bicategory.Adjunction e.hom e.inv :=
    ⟨e.unit.hom, e.counit.hom, e.left_triangle_hom, e.right_triangle_hom⟩
  have : IsIso A₁.unit := inferInstanceAs (IsIso e.unit.hom)
  exact (hcut.comp_right A₁).exists_hasUnitCorner fun θ =>
    hasPartner_of_admitsAdjointCells hA hA₂ θ

end FusEmbedding

end HigherFusion

end
