import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.MixedMarking

/-!
# Maps of adjunctions of simplicial spaces

A map of adjunctions is a pair of maps commuting with both adjoints and with the units. It takes
universal arrows to universal arrows, and so mixed maps marked for the first adjunction to mixed
maps marked for the second.

## Main definitions

* `HigherFusion.AdjunctionMap`
* `HigherFusion.AdjunctionMap.mixedMap`

## Main results

* `HigherFusion.AdjunctionMap.mapπ₀_mem_universalClasses`
* `HigherFusion.AdjunctionMap.mapsTo_markedClasses`
-/

open Canon Canon.SimplicialSpace
open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (lift)
open SSet.Subcomplex (range homOfLE)
open HigherFusion.Condensation (postcomp_precomp)

namespace HigherFusion

variable {C₀ C₁ D₀ D₁ : SimplicialSpace.{0}}

/-- A pair of maps commuting with the adjoints and with the units. -/
structure AdjunctionMap (A : SegalAdjunction C₀ C₁) (A' : SegalAdjunction D₀ D₁) where
  /-- The map of sources. -/
  app₀ : C₀ ⟶ D₀
  /-- The map of targets. -/
  app₁ : C₁ ⟶ D₁
  left_comm : A.left ≫ app₁ = app₀ ≫ A'.left
  right_comm : A.right ≫ app₀ = app₁ ≫ A'.right
  unit_comm : A.unit ≫ app₀ = app₀ ▷ discreteSpace Δ[1] ≫ A'.unit

namespace AdjunctionMap

variable {A : SegalAdjunction C₀ C₁} {A' : SegalAdjunction D₀ D₁} (g : AdjunctionMap A A')

/-- The map of arrows out of the image of the left adjoints. -/
noncomputable def arrowsMap : A.arrows ⟶ A'.arrows :=
  pullback.map _ _ _ _ (g.app₀.app (op ⦋0⦌)) (g.app₁.app (op ⦋1⦌)) (g.app₁.app (op ⦋0⦌))
    (NatTrans.congr_app g.left_comm (op ⦋0⦌)) (face₁_naturality g.app₁ 1)

theorem unit_value : cylinderSimplex A.unit ≫ g.app₀.app (op ⦋1⦌) =
    g.app₀.app (op ⦋0⦌) ≫ cylinderSimplex A'.unit := by
  rw [← cylinderSimplex_comp, g.unit_comm, cylinderSimplex_whiskerRight]

/-- The map of triangles over the arrows. -/
noncomputable def transposesMap : A.transposes ⟶ A'.transposes :=
  pullback.lift (pullback.fst _ _ ≫ g.arrowsMap) (pullback.snd _ _ ≫ g.app₀.app (op ⦋2⦌)) (by
    have h := pullback.condition (f := A.transposePair)
      (g := pullback.lift (C₀.face₂ 2) (C₀.face₂ 0) δ_two_δ_zero)
    refine pullback.hom_ext ?_ ?_
    · have h' := congrArg (fun f ↦ f ≫ pullback.fst _ _ ≫ g.app₀.app (op ⦋1⦌)) h
      simp only [Category.assoc, SegalAdjunction.transposePair_fst, pullback.lift_fst,
        SegalAdjunction.transposePair_fst_assoc, pullback.lift_fst_assoc, g.unit_value,
        arrowsMap, pullback.map] at h' ⊢
      rw [h']
      exact congrArg (_ ≫ ·) (g.app₀.naturality (SimplexCategory.δ (2 : Fin 3)).op)
    · have h' := congrArg (fun f ↦ f ≫ pullback.snd _ _ ≫ g.app₀.app (op ⦋1⦌)) h
      have e : A.right.app (op ⦋1⦌) ≫ g.app₀.app (op ⦋1⦌) =
          g.app₁.app (op ⦋1⦌) ≫ A'.right.app (op ⦋1⦌) :=
        NatTrans.congr_app g.right_comm (op ⦋1⦌)
      simp only [Category.assoc, SegalAdjunction.transposePair_snd, pullback.lift_snd,
        SegalAdjunction.transposePair_snd_assoc, pullback.lift_snd_assoc, e,
        arrowsMap, pullback.map] at h' ⊢
      rw [h']
      exact congrArg (_ ≫ ·) (g.app₀.naturality (SimplexCategory.δ (0 : Fin 3)).op))

/-- A map of adjunctions takes universal arrows to universal arrows. -/
theorem mapπ₀_mem_universalClasses {c : SSet.π₀ A.arrows} (hc : c ∈ A.universalClasses) :
    SSet.mapπ₀ g.arrowsMap c ∈ A'.universalClasses := by
  obtain ⟨q, ⟨f, hf, hinv⟩, rfl⟩ := hc
  refine ⟨SSet.mapπ₀ g.transposesMap q,
    ⟨(g.app₀.app (op ⦋1⦌)).app (op ⦋0⦌) f, ?_, hinv.map g.app₀⟩, ?_⟩
  · have e : g.transposesMap ≫ A'.transposeLong = A.transposeLong ≫ g.app₀.app (op ⦋1⦌) := by
      rw [SegalAdjunction.transposeLong, SegalAdjunction.transposeLong, transposesMap,
        pullback.lift_snd_assoc, Category.assoc, Category.assoc]
      exact congrArg (_ ≫ ·) (g.app₀.naturality (SimplexCategory.δ (1 : Fin 3)).op).symm
    rw [← SSet.mapπ₀_comp_apply, e, SSet.mapπ₀_comp_apply, ← hf, SSet.mapπ₀_mk]
  · rw [← SSet.mapπ₀_comp_apply, transposesMap, pullback.lift_fst, SSet.mapπ₀_comp_apply]

variable {K : SSet.{0}} (L P : K.Subcomplex)

/-- The map of mixed maps. -/
noncomputable def mixedMap : mixedMaps A.left L P ⟶ mixedMaps A'.left L P :=
  pullback.map _ _ _ _ (mapSpace.postcomp _ g.app₀) (mapSpace.postcomp _ g.app₁)
    (mapSpace.postcomp _ g.app₁)
    (by rw [← mapSpace.postcomp_comp, ← mapSpace.postcomp_comp, g.left_comm])
    (postcomp_precomp _ _).symm

@[reassoc (attr := simp)]
theorem mixedMap_fst :
    g.mixedMap L P ≫ pullback.fst _ _ = pullback.fst _ _ ≫ mapSpace.postcomp _ g.app₀ :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem mixedMap_snd :
    g.mixedMap L P ≫ pullback.snd _ _ = pullback.snd _ _ ≫ mapSpace.postcomp _ g.app₁ :=
  pullback.lift_snd _ _ _

variable {L P}

/-- The map of mixed maps respects restriction. -/
theorem mixedMap_restrict {Q : K.Subcomplex} (h : P ≤ Q) :
    g.mixedMap L Q ≫ mixedRestrict A'.left L h = mixedRestrict A.left L h ≫ g.mixedMap L P :=
  pullback.hom_ext (by simp [postcomp_precomp]) (by simp [postcomp_precomp])

/-- The map of mixed maps respects values at edges. -/
theorem mixedMap_arrowValue (f : Δ[1] ⟶ K) (hf : range f ≤ P)
    (hu : range (SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ f) ≤ L ⊓ P) :
    g.mixedMap L P ≫ arrowValue A' L f hf hu = arrowValue A L f hf hu ≫ g.arrowsMap := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (g.mixedMap L P ≫ ·)
      (mixedValue_fst A'.left L f _ hf hu)).trans (Eq.trans ?_
        ((congrArg (mixedValue A.left L f _ hf hu ≫ ·) (pullback.lift_fst _ _ _)).symm.trans
          (Category.assoc _ _ _).symm)))
    rw [mixedMap_fst_assoc, postcomp_faceValue]
    exact (mixedValue_fst_assoc A.left L f _ hf hu _).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (g.mixedMap L P ≫ ·)
      (mixedValue_snd A'.left L f _ hf hu)).trans (Eq.trans ?_
        ((congrArg (mixedValue A.left L f _ hf hu ≫ ·) (pullback.lift_snd _ _ _)).symm.trans
          (Category.assoc _ _ _).symm)))
    rw [mixedMap_snd_assoc, postcomp_faceValue]
    exact (mixedValue_snd_assoc A.left L f _ hf hu _).symm

variable {K' : SSet.{0}} (L₀ : K.Subcomplex) (M N : Set (K _⦋1⦌)) {φ : K' ⟶ K}
  (Q : K'.Subcomplex)

/-- A map of adjunctions takes marked mixed maps to marked ones. -/
theorem mapsTo_markedClasses :
    markedClasses A L₀ M N φ Q ⊆
      SSet.mapπ₀ (g.mixedMap (L₀.preimage φ) Q) ⁻¹' markedClasses A' L₀ M N φ Q := by
  refine fun c hc ↦ ⟨fun f hf hm ↦ ?_, fun f hf hu hm ↦ ?_⟩
  · obtain ⟨e, he, hinv⟩ := hc.1 f hf hm
    refine ⟨(g.app₁.app (op ⦋1⦌)).app (op ⦋0⦌) e, ?_, hinv.map g.app₁⟩
    rw [← SSet.mapπ₀_comp_apply, mixedMap_snd_assoc, postcomp_faceValue, ← Category.assoc,
      SSet.mapπ₀_comp_apply, ← he, SSet.mapπ₀_mk]
  · have := g.mapπ₀_mem_universalClasses (hc.2 f hf hu hm)
    rw [← SSet.mapπ₀_comp_apply] at this
    rw [Set.mem_preimage, ← SSet.mapπ₀_comp_apply, mixedMap_arrowValue]
    exact this

end AdjunctionMap

end HigherFusion
